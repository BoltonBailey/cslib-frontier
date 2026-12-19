/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3State
import CslibFrontier.Foundations.Data.List.ZipIdxFind
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Tactic.SuppCases

/-!
# BR93 Hop 3 relational DDH coupling

Internal module proving `simPreChallenger_couple_ddh`: for fixed presampled exponents `(α, β, γ)`
and guessed target indices `(iStar, jStar)`, the no-forgery presampled BR93 challenger couples
identically (up to dead-state masking) with `ddhSimHandler` on the DDH challenge triple
`(α • g, β • g, (if ideal then γ else α * β) • g)`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Coupling environment, invariants, and step combinators -/

private theorem br93Op_beq_iff (a b : BR93Op) : (a == b) = true ↔ a = b :=
  beq_iff_eq

private structure CplEnv where
  F : PrimeOrderGroupFamily
  S : WordSignatureScheme
  n : ℕ
  d : F.Desc
  pkA : List Bool
  skA : List Bool
  pkB : List Bool
  skB : List Bool
  iStar : ℕ
  jStar : ℕ
  ideal : Bool
  α : ZMod (F.order d)
  β : ZMod (F.order d)
  γ : ZMod (F.order d)

private def CplEnv.uWord (E : CplEnv) : List Bool :=
  E.F.encode E.d (E.α • E.F.generator E.d)

private def CplEnv.vWord (E : CplEnv) : List Bool :=
  E.F.encode E.d (E.β • E.F.generator E.d)

private def CplEnv.wWord (E : CplEnv) : List Bool :=
  E.F.encode E.d ((if E.ideal then E.γ else E.α * E.β) • E.F.generator E.d)

private def CplEnv.realKey (E : CplEnv) : List Bool :=
  E.F.encode E.d ((E.α * E.β) • E.F.generator E.d)

private def CplEnv.ctx (E : CplEnv) : DDHSimCtx E.F :=
  ⟨E.n, E.d, E.uWord, E.vWord, E.wWord, E.pkA, E.skA, E.pkB, E.skB, E.iStar, E.jStar⟩

private noncomputable def CplEnv.h1 (E : CplEnv) :
    BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
  simPreChallenger E.F E.S E.n E.d E.pkA E.skA E.pkB E.skB E.iStar E.jStar E.ideal
    (PMF.pure E.α) (PMF.pure E.β) (PMF.pure E.γ)

private noncomputable def CplEnv.h2 (E : CplEnv) :
    BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
  fun q ds => ProbComp.eval (ddhSimHandler E.F E.S E.ctx q ds)

private def CplEnv.bad1 (E : CplEnv) (s : BR93State) : Bool :=
  (s.tested && !isTargetPair E.iStar E.jStar s) ||
  (match s.alice[E.iStar]? with
    | some a => a.revealed && a.share1 == E.uWord && a.share2 == E.vWord
    | none => false) ||
  (match s.bob[E.jStar]? with
    | some b => b.revealed && b.share1 == E.uWord && b.share2 == E.vWord
    | none => false)

private def CplEnv.bad2 (E : CplEnv) (ds : DDHSimState) : Bool :=
  ds.aborted || (ds.st.tested && !isTargetPair E.iStar E.jStar ds.st)

private def CplEnv.Dead1 (E : CplEnv) (s : BR93State) : Prop :=
  br93AuthInv E.uWord E.vWord E.iStar E.jStar s ∧ E.bad1 s = true

private def CplEnv.Dead2 (E : CplEnv) (ds : DDHSimState) : Prop :=
  ddhAuthInv ds.st ∧ E.bad2 ds = true

private structure SlotRel (ignoreKey : Bool) (a b : BR93Slot) : Prop where
  msg1 : a.msg1 = b.msg1
  msg2 : a.msg2 = b.msg2
  share1 : a.share1 = b.share1
  share2 : a.share2 = b.share2
  phase : a.phase = b.phase
  revealed : a.revealed = b.revealed
  sessionKey : ignoreKey = false → a.sessionKey = b.sessionKey

private theorem SlotRel.weaken {ig₁ ig₂ : Bool} {a b : BR93Slot} (h : SlotRel ig₁ a b)
    (hig : ig₂ = false → ig₁ = false) : SlotRel ig₂ a b :=
  ⟨h.msg1, h.msg2, h.share1, h.share2, h.phase, h.revealed, fun h2 => h.sessionKey (hig h2)⟩

private theorem SlotRel.matchesPartner_eq {ig₁ ig₂ : Bool} {a₁ a₂ b₁ b₂ : BR93Slot}
    (ha : SlotRel ig₁ a₁ a₂) (hb : SlotRel ig₂ b₁ b₂) :
    a₁.matchesPartner b₁ = a₂.matchesPartner b₂ := by
  simp [BR93Slot.matchesPartner, ha.phase, ha.share1, ha.share2, hb.phase, hb.share1, hb.share2]

private structure TableRel (target : ℕ) (usedW : Bool)
    (NeEx : BR93Slot → BR93Slot → Prop) (EqEx : Bool → BR93Slot → BR93Slot → Prop)
    (l₁ l₂ : List BR93Slot) : Prop where
  len : l₁.length = l₂.length
  at_ : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length),
    SlotRel (k == target && usedW) l₁[k] l₂[k]
  ne : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), k ≠ target → NeEx l₁[k] l₂[k]
  eq : ∀ (h1 : target < l₁.length) (h2 : target < l₂.length), EqEx usedW l₁[target] l₂[target]
  bound : usedW = true → target < l₁.length

private theorem TableRel.append {target : ℕ} {uW newW uW' : Bool} {NeEx EqEx}
    {l₁ l₂ : List BR93Slot} (hT : TableRel target uW NeEx EqEx l₁ l₂)
    (huW : uW' = (uW || newW)) {sl1 sl2 : BR93Slot} (hNewW : newW = true → l₁.length = target)
    (hSlot : SlotRel newW sl1 sl2) (hNe : l₁.length ≠ target → NeEx sl1 sl2)
    (hEq : l₁.length = target → EqEx newW sl1 sl2) :
    TableRel target uW' NeEx EqEx (l₁ ++ [sl1]) (l₂ ++ [sl2]) := by
  subst huW
  have hStep {k : ℕ} {P : BR93Slot → BR93Slot → Prop}
      (hk1 : k < (l₁ ++ [sl1]).length) (hk2 : k < (l₂ ++ [sl2]).length)
      (hOld : ∀ (h1 : k < l₁.length) (h2 : k < l₂.length), P l₁[k] l₂[k])
      (hNew : k = l₁.length → P sl1 sl2) : P (l₁ ++ [sl1])[k] (l₂ ++ [sl2])[k] := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hk1)) with hk | rfl
    · simpa only [List.getElem_append_left hk, List.getElem_append_left (hT.len ▸ hk)] using
        hOld hk (hT.len ▸ hk)
    · simpa only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hT.len), hT.len, Nat.sub_self,
        List.getElem_cons_zero] using hNew rfl
  refine ⟨by simp [hT.len], fun k h1 h2 => hStep h1 h2
      (fun a b => (hT.at_ k a b).weaken (by grind))
      (fun hk => hSlot.weaken (by grind)),
    fun k h1 h2 hne => hStep h1 h2 (fun a b => hT.ne k a b hne) fun hk => hNe (hk ▸ hne),
    fun h1 h2 => hStep h1 h2 (fun a b => by
      have hnwF : newW = false := Bool.eq_false_iff.mpr fun h => absurd (hNewW h) (by omega)
      simpa only [hnwF, Bool.or_false] using hT.eq a b) fun hk => by
      have hUWf : uW = false := Bool.eq_false_iff.mpr fun h => absurd (hT.bound h) (by omega)
      simpa only [hUWf, Bool.false_or] using hEq hk.symm,
    fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · simpa using Nat.lt_succ_of_lt (hT.bound h)
      · simp [hNewW h]⟩

private theorem TableRel.set {target : ℕ} {uW newW uW' : Bool} {NeEx EqEx}
    {l₁ l₂ : List BR93Slot} (hT : TableRel target uW NeEx EqEx l₁ l₂)
    (huW : uW' = (uW || newW)) {idx : ℕ} (hi : idx < l₁.length) {sl1 sl2 : BR93Slot}
    (hNewW : newW = true → idx = target)
    (hSlot : SlotRel (idx == target && uW') sl1 sl2)
    (hNe : idx ≠ target → NeEx sl1 sl2) (hEq : idx = target → EqEx uW' sl1 sl2) :
    TableRel target uW' NeEx EqEx (l₁.set idx sl1) (l₂.set idx sl2) := by
  subst huW
  have hStep {k : ℕ} {P : BR93Slot → BR93Slot → Prop}
      (hk1 : k < (l₁.set idx sl1).length) (hk2 : k < (l₂.set idx sl2).length)
      (hOther : k ≠ idx → ∀ (h1 : k < l₁.length) (h2 : k < l₂.length), P l₁[k] l₂[k])
      (hSame : k = idx → P sl1 sl2) : P (l₁.set idx sl1)[k] (l₂.set idx sl2)[k] := by
    by_cases hki : k = idx
    · subst hki
      simpa only [List.getElem_set_self] using hSame rfl
    · simpa only [List.getElem_set_ne (Ne.symm hki)] using
        hOther hki (by simpa using hk1) (by simpa using hk2)
  refine ⟨by simp [hT.len], fun k h1 h2 => hStep h1 h2
      (fun _ a b => (hT.at_ k a b).weaken (by grind)) (fun hk => hk ▸ hSlot),
    fun k h1 h2 hne => hStep h1 h2 (fun _ a b => hT.ne k a b hne) fun hk => hNe (hk ▸ hne),
    fun h1 h2 => hStep h1 h2 (fun hne a b => by
      have hnwF : newW = false := Bool.eq_false_iff.mpr fun h => hne (hNewW h).symm
      simpa only [hnwF, Bool.or_false] using hT.eq a b) fun hk => hEq hk.symm,
    fun h => by
      simp only [List.length_set]
      rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · exact hT.bound h
      · exact hNewW h ▸ hi⟩

private def AliceNe (E : CplEnv) (a₁ a₂ : BR93Slot) : Prop :=
  a₁.ephState = a₂.ephState ∧
  a₁.share1 = E.F.smul (E.d, ofBits a₁.ephState, E.F.encode E.d (E.F.generator E.d))

private def AliceEq (E : CplEnv) (uW : Bool) (a₁ a₂ : BR93Slot) : Prop :=
  a₁.ephState = encNat E.α.val ∧
  (a₁.phase = .finished → a₁.share2 = E.vWord →
    uW = true ∧ a₂.sessionKey = E.wWord ∧ a₁.sessionKey = E.realKey) ∧
  (uW = true → a₁.phase = .finished ∧ a₁.share2 = E.vWord)

private def BobNe (E : CplEnv) (b₁ b₂ : BR93Slot) : Prop :=
  b₁.share2 = E.F.smul (E.d, ofBits b₂.ephState, E.F.encode E.d (E.F.generator E.d))

private def BobEq (E : CplEnv) (uW : Bool) (b₁ b₂ : BR93Slot) : Prop :=
  (b₁.share1 = E.uWord → uW = true ∧ b₂.sessionKey = E.wWord ∧ b₁.sessionKey = E.realKey) ∧
  (uW = true → b₁.share1 = E.uWord)

private structure CoreRel (E : CplEnv) (s : BR93State) (ds : DDHSimState) : Prop where
  notAborted : ds.aborted = false
  corruptedAlice : s.corruptedAlice = ds.st.corruptedAlice
  corruptedBob : s.corruptedBob = ds.st.corruptedBob
  tested : s.tested = ds.st.tested
  testRole : s.testRole = ds.st.testRole
  testIdx : s.testIdx = ds.st.testIdx
  alice : TableRel E.iStar ds.aliceUsedW (AliceNe E) (AliceEq E) s.alice ds.st.alice
  bob : TableRel E.jStar ds.bobUsedW (BobNe E) (BobEq E) s.bob ds.st.bob

private theorem CoreRel.slots_len {E : CplEnv} {s : BR93State} {ds : DDHSimState}
    (hr : CoreRel E s ds) (role : Role) :
    (s.slots role).length = (ds.st.slots role).length := by
  cases role <;> simp [BR93State.slots, hr.alice.len, hr.bob.len]

private structure CplRel (E : CplEnv) (s : BR93State) (ds : DDHSimState) : Prop where
  inv1 : br93AuthInv E.uWord E.vWord E.iStar E.jStar s
  inv2 : ddhAuthInv ds.st
  core : CoreRel E s ds

private def CplEnv.StepProp (E : CplEnv) (q : BR93Op × List Bool)
    (s : BR93State) (ds : DDHSimState) : Prop :=
  (∃ μ : PMF (List Bool × BR93State × DDHSimState),
    μ.map (fun (a, s₁', _) => (a, s₁')) = E.h1 q s ∧
    μ.map (fun (a, _, s₂') => (a, s₂')) = E.h2 q ds ∧
    ∀ a' s₁' s₂', (a', s₁', s₂') ∈ μ.support →
      CplRel E s₁' s₂' ∨ (E.Dead1 s₁' ∧ E.Dead2 s₂')) ∨
  ((∀ a' s₁', (a', s₁') ∈ (E.h1 q s).support → E.Dead1 s₁') ∧
   (∀ a' s₂', (a', s₂') ∈ (E.h2 q ds).support → E.Dead2 s₂'))

private theorem CplRel.couple_pmf {E : CplEnv} {q : BR93Op × List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds)
    (μ : PMF (List Bool × BR93State × DDHSimState))
    (h1 : μ.map (fun (a, s₁, _) => (a, s₁)) = E.h1 q s)
    (h2 : μ.map (fun (a, _, s₂) => (a, s₂)) = E.h2 q ds)
    (hcore : ∀ a s₁ s₂, (a, s₁, s₂) ∈ μ.support → CoreRel E s₁ s₂) :
    E.StepProp q s ds :=
  Or.inl ⟨μ, h1, h2, fun a s₁ s₂ hm => Or.inl
    ⟨br93AuthInv_pres_pre E.F E.S E.n E.d E.pkA E.skA E.pkB E.skB E.iStar E.jStar E.ideal
        E.α E.β E.γ q s hr.inv1 a s₁
        (by
          change (a, s₁) ∈ (E.h1 q s).support
          rw [← h1]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, s₁, s₂), hm, rfl⟩),
      ddhAuthInv_pres E.F E.S E.ctx q ds hr.inv2 a s₂
        (by
          change (a, s₂) ∈ (E.h2 q ds).support
          rw [← h2]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, s₁, s₂), hm, rfl⟩),
      hcore a s₁ s₂ hm⟩⟩

private theorem ddhCpl_pure_step {E : CplEnv} {q : BR93Op × List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds)
    (a : List Bool) (s' : BR93State) (ds' : DDHSimState)
    (h1eq : E.h1 q s = PMF.pure (a, s'))
    (h2eq : ddhSimHandler E.F E.S E.ctx q ds = pure (a, ds'))
    (hcore : CoreRel E s' ds') : E.StepProp q s ds :=
  hr.couple_pmf (PMF.pure (a, s', ds')) (by simp [h1eq]) (by simp [CplEnv.h2, h2eq])
    fun _ _ _ hm => by
      supp_cases hm
      exact hcore

private theorem ddhCpl_couple_map {E : CplEnv} {q : BR93Op × List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds) {ι : Type} (c : ProbComp ι)
    (ans : ι → List Bool) (f₁ : ι → BR93State) (f₂ : ι → DDHSimState)
    (h1eq : E.h1 q s = (ProbComp.eval c).map fun x => (ans x, f₁ x))
    (h2eq : ddhSimHandler E.F E.S E.ctx q ds = c >>= fun x => pure (ans x, f₂ x))
    (hcore : ∀ x ∈ (ProbComp.eval c).support, CoreRel E (f₁ x) (f₂ x)) : E.StepProp q s ds :=
  hr.couple_pmf ((ProbComp.eval c).map fun x => (ans x, f₁ x, f₂ x))
    (by simp [h1eq, PMF.map_comp, Function.comp_def])
    (by simp [CplEnv.h2, h2eq, PMF.map, PMF.bind_bind, Function.comp_def]) fun _ _ _ hm => by
      supp_cases hm with ⟨x, hx, rfl, rfl, rfl⟩
      exact hcore x hx

private theorem ddhCpl_couple_bind_map {E : CplEnv} {q : BR93Op × List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds) {ι₁ ι₂ : Type}
    (c₁ : ProbComp ι₁) (c₂ : ι₁ → ProbComp ι₂) (ans : ι₁ → ι₂ → List Bool)
    (f₁ : ι₁ → ι₂ → BR93State) (f₂ : ι₁ → ι₂ → DDHSimState)
    (h1eq : E.h1 q s = (ProbComp.eval c₁).bind fun e =>
      (ProbComp.eval (c₂ e)).map fun y => (ans e y, f₁ e y))
    (h2eq : ddhSimHandler E.F E.S E.ctx q ds =
      c₁ >>= fun e => c₂ e >>= fun y => pure (ans e y, f₂ e y))
    (hcore : ∀ e ∈ (ProbComp.eval c₁).support, ∀ y ∈ (ProbComp.eval (c₂ e)).support,
      CoreRel E (f₁ e y) (f₂ e y)) : E.StepProp q s ds :=
  hr.couple_pmf ((ProbComp.eval c₁).bind fun e =>
      (ProbComp.eval (c₂ e)).map fun y => (ans e y, f₁ e y, f₂ e y))
    (by simp [h1eq, PMF.map_bind, PMF.map_comp, Function.comp_def])
    (by simp [CplEnv.h2, h2eq, PMF.map, PMF.bind_bind, Function.comp_def]) fun _ _ _ hm => by
      supp_cases hm with ⟨e, he, y, hy, rfl, rfl, rfl⟩
      exact hcore e he y hy

private theorem ddhCpl_dead_step {E : CplEnv} {q : BR93Op × List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds)
    (h1 : ∀ a' s', (a', s') ∈ (E.h1 q s).support → E.bad1 s' = true)
    (h2 : ∀ a' ds', (a', ds') ∈ (E.h2 q ds).support → E.bad2 ds' = true) :
    E.StepProp q s ds :=
  Or.inr ⟨fun a' s' hm => ⟨br93AuthInv_pres_pre E.F E.S E.n E.d E.pkA E.skA E.pkB E.skB
      E.iStar E.jStar E.ideal E.α E.β E.γ q s hr.inv1 a' s' hm, h1 a' s' hm⟩,
    fun a' ds' hm => ⟨ddhAuthInv_pres E.F E.S E.ctx q ds hr.inv2 a' ds' hm, h2 a' ds' hm⟩⟩

/-! ### List, lookup, and `isTargetPair` helpers -/

private theorem CoreRel.any_slots_eq {E : CplEnv} {s : BR93State} {ds : DDHSimState}
    (hr : CoreRel E s ds) (r : Role) (p₁ p₂ : BR93Slot → Bool)
    (hpt : ∀ {ig a b}, SlotRel ig a b → p₁ a = p₂ b) :
    (s.slots r).any p₁ = (ds.st.slots r).any p₂ := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, List.mem_iff_getElem]
  have hlen := hr.slots_len r
  have hat : ∀ k (h1 : k < (s.slots r).length) (h2 : k < (ds.st.slots r).length),
      p₁ (s.slots r)[k] = p₂ (ds.st.slots r)[k] := fun k h1 h2 => by
    cases r
    · exact hpt (hr.alice.at_ k h1 h2)
    · exact hpt (hr.bob.at_ k h1 h2)
  exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, h⟩ => ⟨_, ⟨k, hlen ▸ hk, rfl⟩, hat k hk (hlen ▸ hk) ▸ h⟩,
    fun ⟨_, ⟨k, hk, rfl⟩, h⟩ => ⟨_, ⟨k, hlen.symm ▸ hk, rfl⟩, (hat k (hlen.symm ▸ hk) hk).symm ▸ h⟩⟩

private theorem ddhCpl_isTargetPair_eq {E : CplEnv} {s : BR93State} {ds : DDHSimState}
    (hr : CoreRel E s ds) (t : Bool) (tr : Role) (ti : ℕ) :
    isTargetPair E.iStar E.jStar { s with tested := t, testRole := tr, testIdx := ti } =
      isTargetPair E.iStar E.jStar { ds.st with tested := t, testRole := tr, testIdx := ti } := by
  have hFind {l₁ l₂ : List BR93Slot} (hl : l₁.length = l₂.length) (p : BR93Slot → Bool) (idx : ℕ)
      (hpt : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), p l₁[k] = p l₂[k]) :
      (match l₁.zipIdx.find? fun x => p x.1 with | none => false | some x => x.2 == idx) =
      (match l₂.zipIdx.find? fun x => p x.1 with | none => false | some x => x.2 == idx) := by
    have hf := Cslib.List.find?_zipIdx_map_snd_eq hl p hpt
    cases h1 : l₁.zipIdx.find? (fun x => p x.1) <;>
      cases h2 : l₂.zipIdx.find? (fun x => p x.1) <;> simp_all
  unfold isTargetPair
  cases t
  · rfl
  · cases tr
    · simp only [Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      split_ifs
      · rfl
      · by_cases hlt : ti < s.alice.length
        · have hlt2 := hr.alice.len ▸ hlt
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
          dsimp only
          rw [(hr.alice.at_ ti hlt hlt2).share1, (hr.alice.at_ ti hlt hlt2).share2]
          exact hFind hr.bob.len
            (fun b => b.share1 == ds.st.alice[ti].share1 && b.share2 == ds.st.alice[ti].share2)
            E.jStar fun k h1 h2 => by
              simp [(hr.bob.at_ k h1 h2).share1, (hr.bob.at_ k h1 h2).share2]
        · simp [Nat.le_of_not_lt hlt, Nat.le_of_not_lt (hr.alice.len ▸ hlt)]
    · simp only [Bool.not_true, show (Role.right == .left) = false from rfl, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs
      · rfl
      · by_cases hlt : ti < s.bob.length
        · have hlt2 := hr.bob.len ▸ hlt
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
          dsimp only
          rw [(hr.bob.at_ ti hlt hlt2).share1]
          exact hFind hr.alice.len (fun a => a.share1 == ds.st.bob[ti].share1) E.iStar
            fun k h1 h2 => by simp [(hr.alice.at_ k h1 h2).share1]
        · simp [Nat.le_of_not_lt hlt, Nat.le_of_not_lt (hr.bob.len ▸ hlt)]

private theorem ddhCpl_target_key_spec {E : CplEnv} {s : BR93State} {ds : DDHSimState}
    (hr : CplRel E s ds) (forBob : Bool) (p : BR93Slot → Bool) (peerShare : List Bool)
    (hany : (if forBob then ds.st.alice else ds.st.bob).any p = true)
    (hp : ∀ sl, p sl = true → (if forBob then sl.share1 else sl.share2) = peerShare) :
    let l := if forBob then ds.st.alice else ds.st.bob
    let excl := if forBob then E.iStar else E.jStar
    let eSelf := if forBob then E.β else E.α
    let wSelf := if forBob then E.vWord else E.uWord
    let wPeer := if forBob then E.uWord else E.vWord
    let usedW := peerShare == wPeer
    let key2 := if usedW then E.wWord
      else match l.zipIdx.find? fun y => p y.1 && y.2 != excl with
        | some y => E.F.smul (E.d, ofBits y.1.ephState, wSelf)
        | none => []
    (usedW = false → E.F.smul (E.d, eSelf.val, peerShare) = key2) ∧
    (peerShare = wPeer →
      usedW = true ∧ key2 = E.wWord ∧ E.F.smul (E.d, eSelf.val, peerShare) = E.realKey) ∧
    (usedW = true → peerShare = wPeer) := by
  intro l excl eSelf wSelf wPeer usedW key2
  have hExcl : ∀ hk : excl < l.length, peerShare ≠ wPeer → p l[excl] = false := by
    intro hk hne
    refine Bool.eq_false_iff.mpr fun hpt => hne ?_
    cases forBob with
    | true =>
      simp only [l, excl, wPeer, ↓reduceIte] at hk hpt ⊢
      exact (hp _ hpt).symm.trans ((hr.core.alice.at_ E.iStar (hr.core.alice.len.symm ▸ hk)
        hk).share1.symm.trans (hr.inv1.2.2.1 (hr.core.alice.len.symm ▸ hk)))
    | false =>
      simp only [l, excl, wPeer, Bool.false_eq_true, ↓reduceIte] at hk hpt ⊢
      exact (hp _ hpt).symm.trans ((hr.core.bob.at_ E.jStar (hr.core.bob.len.symm ▸ hk)
        hk).share2.symm.trans (hr.inv1.2.2.2.1 (hr.core.bob.len.symm ▸ hk)))
  have hShare : ∀ k (hk : k < l.length), p l[k] = true → k ≠ excl →
      peerShare = E.F.encode E.d ((ofBits l[k].ephState : ZMod (E.F.order E.d)) •
        E.F.generator E.d) := by
    intro k hk hpt hkne
    cases forBob with
    | true =>
      simp only [l, excl, ↓reduceIte] at hk hpt hkne ⊢
      obtain ⟨heph, hsm⟩ := hr.core.alice.ne k (hr.core.alice.len.symm ▸ hk) hk hkne
      rw [← hp _ hpt]
      simp only [↓reduceIte]
      rw [← (hr.core.alice.at_ k (hr.core.alice.len.symm ▸ hk) hk).share1, hsm, heph,
        E.F.smul_encode]
    | false =>
      simp only [l, excl, Bool.false_eq_true, ↓reduceIte] at hk hpt hkne ⊢
      rw [← hp _ hpt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← (hr.core.bob.at_ k (hr.core.bob.len.symm ▸ hk) hk).share2,
        hr.core.bob.ne k (hr.core.bob.len.symm ▸ hk) hk hkne, E.F.smul_encode]
  refine ⟨fun hnu => ?_, fun hEq => ⟨by simp [usedW, hEq], by simp [key2, usedW, hEq], by
    rw [hEq]
    cases forBob <;> simp only [eSelf, wPeer, CplEnv.uWord, CplEnv.vWord, CplEnv.realKey,
      Bool.false_eq_true, ↓reduceIte, E.F.smul_encode, ZMod.natCast_zmod_val, smul_smul,
      mul_comm]⟩, fun hu => beq_iff_eq.mp hu⟩
  have hne := beq_eq_false_iff_ne.mp hnu
  simp only [key2, hnu, Bool.false_eq_true, ↓reduceIte]
  cases hf : l.zipIdx.find? fun y => p y.1 && y.2 != excl with
  | none =>
    rcases List.any_eq_true.mp hany with ⟨_, hmem, hps⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
    have hkne : k ≠ excl := fun h => by
      subst h
      rw [hExcl hk hne] at hps
      cases hps
    have hNone := List.find?_eq_none.mp hf (l[k]'hk, k)
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
    dsimp only [l] at hNone
    simp [hps, hkne] at hNone
  | some y =>
    rcases y with ⟨sl, k⟩
    obtain ⟨hk, hsl, hpred⟩ := Cslib.List.spec_of_find?_zipIdx_eq_some hf
    simp only [Bool.and_eq_true, bne_iff_ne] at hpred
    rw [hShare k hk (hsl ▸ hpred.1) hpred.2, ← hsl]
    cases forBob <;> simp only [eSelf, wSelf, CplEnv.uWord, CplEnv.vWord, Bool.false_eq_true,
      ↓reduceIte, E.F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]

private theorem ddhCpl_spec_of_isTargetPair {E : CplEnv} {s : BR93State}
    (hinv : br93AuthInv E.uWord E.vWord E.iStar E.jStar s)
    (hTP : isTargetPair E.iStar E.jStar s = true) {tsl : BR93Slot}
    (htget : s.getSlot s.testRole s.testIdx = some tsl) :
    s.tested = true ∧ ∃ (hiLt : E.iStar < s.alice.length) (hjLt : E.jStar < s.bob.length),
      s.alice[E.iStar].share1 = E.uWord ∧ s.bob[E.jStar].share2 = E.vWord ∧
      (s.testRole = .left → s.testIdx = E.iStar ∧ s.alice[E.iStar] = tsl ∧
        s.bob[E.jStar].share1 = tsl.share1 ∧ s.bob[E.jStar].share2 = tsl.share2 ∧
        tsl.share2 = E.vWord) ∧
      (s.testRole = .right → s.testIdx = E.jStar ∧ s.bob[E.jStar] = tsl ∧
        tsl.share1 = E.uWord ∧ tsl.share2 = E.vWord) := by
  have htested : s.tested = true := by
    unfold isTargetPair at hTP
    cases h : s.tested <;> simp_all
  refine ⟨htested, ?_⟩
  unfold isTargetPair at hTP
  simp only [htested, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTP
  cases hr : s.testRole with
  | left =>
    simp only [hr, beq_self_eq_true, ↓reduceIte] at hTP
    have hidx : s.testIdx = E.iStar := by
      by_contra hne
      simp [bne_iff_ne.mpr hne] at hTP
    simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at htget
    simp only [hidx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hidx ▸ htget] at hTP
    obtain ⟨hiLt, haEq⟩ := List.getElem?_eq_some_iff.mp (hidx ▸ htget)
    cases hf : s.bob.zipIdx.find? fun p =>
        p.1.share1 == tsl.share1 && p.1.share2 == tsl.share2 with
    | none => simp [hf] at hTP
    | some x =>
      rcases x with ⟨bSl, j'⟩
      simp only [hf, beq_iff_eq] at hTP
      subst hTP
      obtain ⟨hjLt, hbEq, hbM⟩ := Cslib.List.spec_of_find?_zipIdx_eq_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hbM
      have hb1 := (congrArg BR93Slot.share1 hbEq).trans hbM.1
      have hb2 := (congrArg BR93Slot.share2 hbEq).trans hbM.2
      exact ⟨hiLt, hjLt, hinv.2.2.1 hiLt, hinv.2.2.2.1 hjLt,
        fun _ => ⟨hidx, haEq, hb1, hb2, hb2.symm.trans (hinv.2.2.2.1 hjLt)⟩,
        (fun hc => nomatch hc)⟩
  | right =>
    simp only [hr, show (Role.right == .left) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hTP
    have hidx : s.testIdx = E.jStar := by
      by_contra hne
      simp [bne_iff_ne.mpr hne] at hTP
    simp only [BR93State.getSlot, BR93State.slots, hr,
      show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at htget
    simp only [hidx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hidx ▸ htget] at hTP
    obtain ⟨hjLt, hbEq⟩ := List.getElem?_eq_some_iff.mp (hidx ▸ htget)
    cases hf : s.alice.zipIdx.find? fun p => p.1.share1 == tsl.share1 with
    | none => simp [hf] at hTP
    | some x =>
      rcases x with ⟨aSl, i'⟩
      simp only [hf, beq_iff_eq] at hTP
      subst hTP
      obtain ⟨hiLt, haEq, haM⟩ := Cslib.List.spec_of_find?_zipIdx_eq_some hf
      simp only [beq_iff_eq] at haM
      have ha1 := (congrArg BR93Slot.share1 haEq).trans haM
      exact ⟨hiLt, hjLt, hinv.2.2.1 hiLt, hinv.2.2.2.1 hjLt, (fun hc => nomatch hc),
        fun _ => ⟨hidx, hbEq, ha1.symm.trans (hinv.2.2.1 hiLt),
          (congrArg BR93Slot.share2 hbEq).symm.trans (hinv.2.2.2.1 hjLt)⟩⟩

private theorem ddhCpl_bad1_false_of_tp {E : CplEnv} {s : BR93State}
    (hinv : br93AuthInv E.uWord E.vWord E.iStar E.jStar s)
    (hTP : isTargetPair E.iStar E.jStar s = true) : E.bad1 s = false := by
  have htested : s.tested = true := by
    unfold isTargetPair at hTP
    cases h : s.tested <;> simp_all
  obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hinv.2.2.2.2.1 htested
  obtain ⟨_, hiLt, hjLt, hAiU, _, hL, hR⟩ := ddhCpl_spec_of_isTargetPair hinv hTP htget
  simp only [CplEnv.bad1, htested, hTP, Bool.not_true, Bool.and_false, Bool.false_or,
    List.getElem?_eq_getElem hiLt, List.getElem?_eq_getElem hjLt]
  cases hr : s.testRole with
  | left =>
    obtain ⟨_, haEq, hb1, hb2, _⟩ := hL hr
    simp only [BR93State.hasPartnerRevealed, hr, beq_self_eq_true, ↓reduceIte,
      List.any_eq_false] at htnpr
    have hmem := htnpr s.bob[E.jStar] (List.getElem_mem hjLt)
    simp only [BR93Slot.matchesPartner, hb1, hb2, htfin, hinv.2.2.2.2.2 _ (List.getElem_mem hjLt),
      beq_self_eq_true, Bool.true_and] at hmem
    simp [haEq, htrev, Bool.eq_false_iff.mpr hmem]
  | right =>
    obtain ⟨_, hbEq, ht1, ht2⟩ := hR hr
    simp only [hbEq, htrev, Bool.false_and, Bool.or_false]
    by_cases h2 : s.alice[E.iStar].share2 = E.vWord
    · simp only [BR93State.hasPartnerRevealed, hr, show (Role.right == .left) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.any_eq_false] at htnpr
      have hmem := htnpr s.alice[E.iStar] (List.getElem_mem hiLt)
      cases hrv : s.alice[E.iStar].revealed
      · simp
      · simp [BR93Slot.matchesPartner, hAiU.trans ht1.symm, h2.trans ht2.symm, htfin,
          (hinv.2.1 _ (List.getElem_mem hiLt)).2.1 hrv, hrv] at hmem
    · simp [beq_false_of_ne h2]

private theorem ddhCpl_dead1_pres_slot {l l' : List BR93Slot} {idx : ℕ} {u v : List Bool}
    (h : (match l[idx]? with
      | some sl => sl.revealed && sl.share1 == u && sl.share2 == v
      | none => false) = true)
    (hmono : ∀ hlt : idx < l.length, l[idx].revealed = true →
      ∃ hlt' : idx < l'.length, l'[idx].share1 = l[idx].share1 ∧ l'[idx].share2 = l[idx].share2 ∧
        l'[idx].revealed = true) :
    (match l'[idx]? with
      | some sl => sl.revealed && sl.share1 == u && sl.share2 == v
      | none => false) = true := by
  cases hget : l[idx]? with
  | none => simp [hget] at h
  | some sl =>
    simp only [hget, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
    obtain ⟨hlt', h1, h2, hrev⟩ := hmono hlt (heq ▸ h.1.1)
    simp only [List.getElem?_eq_getElem hlt', hrev, h1, h2, heq, h.1.2, h.2,
      beq_self_eq_true, Bool.and_self]

private theorem ddhCpl_getSlot_rel {E : CplEnv} {s : BR93State} {ds : DDHSimState}
    (hr : CoreRel E s ds) (role : Role) (idx : ℕ) (hlt : idx < (s.slots role).length) :
    ∃ hlt2 : idx < (ds.st.slots role).length,
      s.getSlot role idx = some (s.slots role)[idx] ∧
      ds.st.getSlot role idx = some (ds.st.slots role)[idx] ∧
      SlotRel ((role == .left && idx == E.iStar && ds.aliceUsedW) ||
        (role == .right && idx == E.jStar && ds.bobUsedW))
        (s.slots role)[idx] (ds.st.slots role)[idx] := by
  have hLen := hr.slots_len role
  refine ⟨hLen ▸ hlt, by simp [BR93State.getSlot, List.getElem?_eq_getElem hlt],
    by simp [BR93State.getSlot, List.getElem?_eq_getElem (hLen ▸ hlt)], ?_⟩
  cases role
  · rw [show (Role.left == .left && idx == E.iStar && ds.aliceUsedW ||
      Role.left == .right && idx == E.jStar && ds.bobUsedW) = (idx == E.iStar && ds.aliceUsedW) by
      simp]
    exact hr.alice.at_ idx hlt (hLen ▸ hlt)
  · rw [show (Role.right == .left && idx == E.iStar && ds.aliceUsedW ||
      Role.right == .right && idx == E.jStar && ds.bobUsedW) = (idx == E.jStar && ds.bobUsedW) by
      simp]
    exact hr.bob.at_ idx hlt (hLen ▸ hlt)

/-! ### Per-operation coupling steps -/

private theorem ddhCpl_step_sendInit {E : CplEnv} {req : List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds) :
    E.StepProp (.sendInit, req) s ds := by
  let sh (e : ℕ) := E.F.smul (E.d, e, E.F.encode E.d (E.F.generator E.d))
  let slA (ep sh1 sig : List Bool) : BR93Slot :=
    ⟨ep, encSignedShareMsg ⟨sh1, sig⟩, [], sh1, [], .running, [], false⟩
  by_cases hi : s.alice.length = E.iStar
  · exact ddhCpl_couple_map hr (E.S.sign E.skA (encSignedDHAuthPayload (.init E.pkA E.pkB E.uWord)))
      (fun sig => encSignedShareMsg ⟨E.uWord, sig⟩)
      (fun sig => { s with alice := s.alice ++ [slA (encNat E.α.val) E.uWord sig] })
      (fun sig => { ds with st := { ds.st with alice := ds.st.alice ++ [slA [] E.uWord sig] } })
      (by simp only [CplEnv.h1, simPreChallenger, hi, beq_self_eq_true, ↓reduceIte, PMF.pure_map,
        PMF.pure_bind, E.F.smul_encode, ZMod.natCast_zmod_val, CplEnv.uWord, slA])
      (by simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
        reduceCtorEq, ↓reduceIte, hr.core.alice.len.symm.trans hi, beq_self_eq_true, CplEnv.ctx,
        slA])
      fun sig _ => { hr.core with alice := (hr.core.alice.append (Bool.or_false _).symm
        (fun h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ (fun h => (h hi).elim)
        (fun _ => ⟨rfl, (fun h _ => by cases h), (fun h => by cases h)⟩)) }
  · exact ddhCpl_couple_bind_map hr (E.F.sampleExp E.n E.d)
      (fun e => E.S.sign E.skA (encSignedDHAuthPayload (.init E.pkA E.pkB (sh e))))
      (fun e sig => encSignedShareMsg ⟨sh e, sig⟩)
      (fun e sig => { s with alice := s.alice ++ [slA (encNat e) (sh e) sig] })
      (fun e sig => { ds with
        st := { ds.st with alice := ds.st.alice ++ [slA (encNat e) (sh e) sig] } })
      (by simp only [CplEnv.h1, simPreChallenger, beq_false_of_ne hi, Bool.false_eq_true,
        ↓reduceIte, sh, slA])
      (by simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
        reduceCtorEq, ↓reduceIte, beq_false_of_ne (hr.core.alice.len ▸ hi), CplEnv.ctx, sh, slA])
      fun e _ sig _ => { hr.core with alice := (hr.core.alice.append (Bool.or_false _).symm
        (fun h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        (fun _ => ⟨rfl, by simp only [slA, sh, show ofBits (encNat e) = e from
          Decoder.nat.decode_enc e]⟩) fun heq => (hi heq).elim) }

private theorem ddhCpl_step_sendRespond {E : CplEnv} {req : List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds) :
    E.StepProp (.sendRespond, req) s ds := by
  let sh (e : ℕ) := E.F.smul (E.d, e, E.F.encode E.d (E.F.generator E.d))
  set w := decSignedShareMsg.decode req with hw
  let slB (ep sh2 sk sig : List Bool) : BR93Slot :=
    ⟨ep, req, encSignedShareMsg ⟨sh2, sig⟩, w.share, sh2, .finished, sk, false⟩
  set vOk := encSignedShareMsg w == req &&
    E.S.verify E.pkA (encSignedDHAuthPayload (.init E.pkA E.pkB w.share)) w.sig with hvOk
  have hAnyW : (s.alice.any fun a => a.share1 == w.share) =
      (ds.st.alice.any fun a => a.share1 == w.share) :=
    hr.core.any_slots_eq .left _ _ fun h => by simp [h.share1]
  by_cases hok : (vOk && (s.alice.any fun a => a.share1 == w.share)) = true
  · have hok2 : (vOk && (ds.st.alice.any fun a => a.share1 == w.share)) = true := hAnyW ▸ hok
    obtain ⟨hv, ha⟩ := Bool.and_eq_true _ _ |>.mp hok
    by_cases hj : s.bob.length = E.jStar
    · obtain ⟨hKM, hEqU, hUW⟩ := ddhCpl_target_key_spec hr true (fun a => a.share1 == w.share)
        w.share (hAnyW ▸ ha) fun _ h => beq_iff_eq.mp h
      simp only [↓reduceIte] at hKM hEqU hUW
      let key2 := if w.share == E.uWord then E.wWord else match ds.st.alice.zipIdx.find?
          fun p => p.1.share1 == w.share && p.2 != E.iStar with
        | some p => E.F.smul (E.d, ofBits p.1.ephState, E.vWord) | none => []
      exact ddhCpl_couple_map hr
        (E.S.sign E.skB (encSignedDHAuthPayload (.respond E.pkA E.pkB w.share E.vWord)))
        (fun sig => encRespondReply ⟨encSignedShareMsg ⟨E.vWord, sig⟩, true⟩)
        (fun sig => { s with bob := s.bob ++ [slB [] E.vWord (E.F.smul (E.d, E.β.val, w.share))
          sig] })
        (fun sig => { ds with st := { ds.st with bob := ds.st.bob ++ [slB [] E.vWord key2 sig] }
                              bobUsedW := ds.bobUsedW || (w.share == E.uWord) })
        (by simp only [CplEnv.h1, simPreChallenger, ← hw, ← hvOk, hv, ↓reduceIte, ha, Bool.not_true,
          Bool.false_eq_true, hj, beq_self_eq_true, PMF.pure_map, PMF.pure_bind, E.F.smul_encode,
          ZMod.natCast_zmod_val, CplEnv.vWord, slB])
        (by
          simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
            reduceCtorEq, ↓reduceIte, ← hw, CplEnv.ctx, ← hvOk, hok2,
            hr.core.bob.len.symm.trans hj, beq_self_eq_true, key2, slB]
          rfl)
        fun sig _ => { hr.core with bob := (hr.core.bob.append rfl (fun _ => hj)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hKM⟩ (fun hne => (hne hj).elim) fun _ => ⟨hEqU, hUW⟩) }
    · exact ddhCpl_couple_bind_map hr (E.F.sampleExp E.n E.d)
        (fun e => E.S.sign E.skB (encSignedDHAuthPayload (.respond E.pkA E.pkB w.share (sh e))))
        (fun e sig => encRespondReply ⟨encSignedShareMsg ⟨sh e, sig⟩, true⟩)
        (fun e sig => { s with bob := s.bob ++ [slB [] (sh e) (E.F.smul (E.d, e, w.share)) sig] })
        (fun e sig => { ds with
          st := { ds.st with bob := ds.st.bob ++ [slB (encNat e) (sh e)
            (E.F.smul (E.d, e, w.share)) sig] } })
        (by simp only [CplEnv.h1, simPreChallenger, ← hw, ← hvOk, hv, ↓reduceIte, ha, Bool.not_true,
          Bool.false_eq_true, beq_false_of_ne hj, sh, slB])
        (by simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
          reduceCtorEq, ↓reduceIte, ← hw, CplEnv.ctx, ← hvOk, hok2,
          beq_false_of_ne (hr.core.bob.len ▸ hj), sh, slB])
        fun e _ sig _ => { hr.core with bob := (hr.core.bob.append (Bool.or_false _).symm
          (fun h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          (fun _ => by simp only [BobNe, slB, sh, show ofBits (encNat e) = e from
            Decoder.nat.decode_enc e]) (fun h => (hj h).elim)) }
  · exact ddhCpl_pure_step hr (encRespondReply ⟨[], false⟩) s ds
      (by
        simp only [CplEnv.h1, simPreChallenger, ← hw, ← hvOk]
        split_ifs <;> grind)
      (by simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
        reduceCtorEq, ↓reduceIte, ← hw, CplEnv.ctx, ← hvOk,
        ite_eq_right (by simpa only [hAnyW] using hok)]) hr.core

private theorem ddhCpl_step_finish_alice {E : CplEnv} {req : List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds) :
    E.StepProp (.sendFinish, req) s ds := by
  rcases hf : decBR93FinishReq.decode req with ⟨idx, msg2⟩
  by_cases hlt : idx < s.alice.length
  · have hlt2 : idx < ds.st.alice.length := hr.core.alice.len ▸ hlt
    have hSl := hr.core.alice.at_ idx hlt hlt2
    set w1 := decSignedShareMsg.decode s.alice[idx].msg1 with hw1
    set w2 := decSignedShareMsg.decode msg2 with hw2
    let pB (b : BR93Slot) := b.share1 == w1.share && b.share2 == w2.share
    have hAnyB : s.bob.any pB = ds.st.bob.any pB :=
      hr.core.any_slots_eq .right pB pB fun h => by simp [pB, h.share1, h.share2]
    set vOk := encSignedShareMsg w2 == msg2 && E.S.verify E.pkB
      (encSignedDHAuthPayload (.respond E.pkA E.pkB w1.share w2.share)) w2.sig with hvOk
    by_cases hok : (s.alice[idx].phase == .running && vOk && s.bob.any pB) = true
    · obtain ⟨⟨hrun, hv⟩, ha⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hok
      have hok2 : (vOk && ds.st.bob.any pB) = true := by simp [hv, ← hAnyB, ha]
      let key1 := E.F.smul (E.d, ofBits s.alice[idx].ephState, w2.share)
      let key2 := if idx == E.iStar then if w2.share == E.vWord then E.wWord else
          match ds.st.bob.zipIdx.find? fun p => pB p.1 && p.2 != E.jStar with
          | some p => E.F.smul (E.d, ofBits p.1.ephState, E.uWord) | none => []
        else E.F.smul (E.d, ofBits (ds.st.alice[idx]'hlt2).ephState, w2.share)
      let newW := idx == E.iStar && w2.share == E.vWord
      refine ddhCpl_pure_step hr (encBool true) (s.finishSlot idx s.alice[idx] msg2 w2.share key1)
        { ds with st := ds.st.finishSlot idx (ds.st.alice[idx]'hlt2) msg2 w2.share key2
                  aliceUsedW := ds.aliceUsedW || newW }
        (by simp only [CplEnv.h1, simPreChallenger, simBR93Challenger, hf,
          List.getElem?_eq_getElem hlt, hrun, beq_self_eq_true, ↓reduceIte, ← hw1, ← hw2, ← hvOk,
          hv, ha, Bool.not_true, Bool.and_false, Bool.false_eq_true, pB, key1])
        (by simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
              reduceCtorEq, ↓reduceIte, hf, List.getElem?_eq_getElem hlt2, ← hSl.phase, hrun,
              beq_self_eq_true, ← hSl.msg1, ← hw1, ← hw2, CplEnv.ctx, ← hvOk, hok2, pB]
            cases hi : (idx == E.iStar) <;> simp only [hi, Bool.false_eq_true, ↓reduceIte, key2,
              newW, Bool.true_and, Bool.false_and, Bool.or_false, pB]
            rfl) ?_
      by_cases hi : idx = E.iStar
      · subst hi
        obtain ⟨hKM, hEqV, hUW⟩ := ddhCpl_target_key_spec hr false pB w2.share (hAnyB ▸ ha)
          fun _ h => beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
        have hAUWf : ds.aliceUsedW = false := by grind [AliceEq, hr.core.alice.eq hlt hlt2]
        simp only [Bool.false_eq_true, ↓reduceIte, key1, key2, newW, (hr.core.alice.eq hlt hlt2).1,
          show ofBits (encNat E.α.val) = E.α.val from Decoder.nat.decode_enc E.α.val,
          beq_self_eq_true, Bool.true_and] at hKM hEqV hUW ⊢
        exact { hr.core with alice := (hr.core.alice.set rfl hlt (fun _ => rfl)
          ⟨hSl.msg1, rfl, hSl.share1, rfl, rfl, hSl.revealed,
            fun h => hKM (by simpa [hAUWf] using h)⟩ (fun h => (h rfl).elim)
          fun _ => ⟨(hr.core.alice.eq hlt hlt2).1, fun _ hV => by simpa [hAUWf] using hEqV hV,
            fun hu => ⟨rfl, hUW (by simpa [hAUWf] using hu)⟩⟩) }
      · exact { hr.core with alice := (hr.core.alice.set rfl hlt (by simp [newW, hi])
          ⟨hSl.msg1, rfl, hSl.share1, rfl, rfl, hSl.revealed, fun _ => by simp [key1, key2,
            beq_false_of_ne hi, (hr.core.alice.ne idx hlt hlt2 hi).1]⟩
          (fun _ => hr.core.alice.ne idx hlt hlt2 hi) fun h => (hi h).elim) }
    · exact ddhCpl_pure_step hr (encBool false) s ds
        (by simp only [CplEnv.h1, simPreChallenger, simBR93Challenger, hf,
              List.getElem?_eq_getElem hlt, ← hw1, ← hw2, ← hvOk]
            split_ifs <;> grind)
        (by simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
              reduceCtorEq, ↓reduceIte, hf, List.getElem?_eq_getElem hlt2, ← hSl.phase, ← hSl.msg1,
              ← hw1, ← hw2, ← hvOk, CplEnv.ctx]
            split_ifs <;> grind) hr.core
  · exact ddhCpl_pure_step hr (encBool false) s ds (by simp [CplEnv.h1, simPreChallenger,
      simBR93Challenger, hf, Nat.le_of_not_lt hlt]) (by simp [ddhSimHandler, hr.core.notAborted,
      reduceCtorEq, hf, Nat.le_of_not_lt (hr.core.alice.len ▸ hlt)]) hr.core

private theorem ddhCpl_step_reveal {E : CplEnv} {req : List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds) :
    E.StepProp (.reveal, req) s ds := by
  rcases hreq : decBR93SessionRef.decode req with ⟨role, idx⟩
  by_cases hlt : idx < (s.slots role).length
  · obtain ⟨hlt2, hget1r, hget2r, hSlot⟩ := ddhCpl_getSlot_rel hr.core role idx hlt
    set sl1 := (s.slots role)[idx] with hsl1
    set sl2 := (ds.st.slots role)[idx] with hsl2
    have htpEq : s.isTestedOrPartner role idx sl1 = ds.st.isTestedOrPartner role idx sl2 := by
      simp only [BR93State.isTestedOrPartner, hr.core.tested, hr.core.testRole, hr.core.testIdx]
      split_ifs <;> try rfl
      · by_cases h : ds.st.testIdx < s.alice.length
        · simp [h, hr.core.alice.len ▸ h, (hr.core.alice.at_ _ h _).matchesPartner_eq hSlot]
        · simp [h, ← hr.core.alice.len]
      · by_cases h : ds.st.testIdx < s.bob.length
        · simp [h, hr.core.bob.len ▸ h, hSlot.matchesPartner_eq (hr.core.bob.at_ _ h _)]
        · simp [h, ← hr.core.bob.len]
    cases hok : sl1.phase == .finished && !s.isTestedOrPartner role idx sl1
    · exact ddhCpl_pure_step hr [] s ds (by simp [CplEnv.h1, simPreChallenger, simBR93Challenger,
        BR93State.revealStep, hreq, hget1r, hok]) (by simp only [ddhSimHandler, hr.core.notAborted,
        Bool.false_eq_true, br93Op_beq_iff, reduceCtorEq, ↓reduceIte, hreq, hget2r, ← hSlot.phase,
        ← htpEq, hok]) hr.core
    · cases habTrig : (role == .left && idx == E.iStar && ds.aliceUsedW) ||
          (role == .right && idx == E.jStar && ds.bobUsedW)
      · refine ddhCpl_pure_step hr sl1.sessionKey (s.setSlot role idx { sl1 with revealed := true })
          { ds with st := ds.st.setSlot role idx { sl2 with revealed := true } }
          (by simp [CplEnv.h1, simPreChallenger, simBR93Challenger, BR93State.revealStep,
            hreq, hget1r, hok])
          (by simp only [ddhSimHandler, hr.core.notAborted, Bool.false_eq_true, br93Op_beq_iff,
            reduceCtorEq, ↓reduceIte, hreq, hget2r, ← hSlot.phase, ← htpEq, hok, CplEnv.ctx,
            habTrig, BR93State.revealStep, hSlot.sessionKey habTrig]) ?_
        rw [hsl1, hsl2]
        let hRev {ig} : SlotRel ig { (s.slots role)[idx] with revealed := true }
            { (ds.st.slots role)[idx] with revealed := true } :=
          ⟨hSlot.msg1, hSlot.msg2, hSlot.share1, hSlot.share2, hSlot.phase, rfl,
            fun _ => hSlot.sessionKey habTrig⟩
        cases role
        · exact { hr.core with alice := (hr.core.alice.set (Bool.or_false _).symm hlt
            (fun h => by cases h) hRev (fun hne => hr.core.alice.ne _ hlt hlt2 hne)
            fun hi => hi.symm ▸ hr.core.alice.eq (hi ▸ hlt) (hi ▸ hlt2)) }
        · exact { hr.core with bob := (hr.core.bob.set (Bool.or_false _).symm hlt
            (fun h => by cases h) hRev (fun hne => hr.core.bob.ne _ hlt hlt2 hne)
            fun hi => hi.symm ▸ hr.core.bob.eq (hi ▸ hlt) (hi ▸ hlt2)) }
      · refine ddhCpl_dead_step hr (fun _ _ hm => ?_) (fun _ _ hm => ?_)
        · supp_cases hm [CplEnv.h1, simPreChallenger, simBR93Challenger, BR93State.revealStep,
            hreq, hget1r, hok]
          cases role
          · obtain ⟨rfl, huw⟩ : idx = E.iStar ∧ ds.aliceUsedW = true := by simpa using habTrig
            have hl : E.iStar < s.alice.length := hlt
            simp [CplEnv.bad1, BR93State.setSlot, BR93State.slots, hsl1, List.getElem?_set_self hl,
              hr.inv1.2.2.1 hl, ((hr.core.alice.eq hl hlt2).2.2 huw).2]
          · obtain ⟨rfl, huw⟩ : idx = E.jStar ∧ ds.bobUsedW = true := by simpa using habTrig
            have hl : E.jStar < s.bob.length := hlt
            simp [CplEnv.bad1, BR93State.setSlot, BR93State.slots, hsl1, List.getElem?_set_self hl,
              hr.inv1.2.2.2.1 hl, (hr.core.bob.eq hl hlt2).2 huw]
        · supp_cases hm [CplEnv.h2, ddhSimHandler, hr.core.notAborted, br93Op_beq_iff,
            reduceCtorEq, hreq, hget2r, ← hSlot.phase, ← htpEq, hok, CplEnv.ctx, habTrig]
          simp [CplEnv.bad2]
  · exact ddhCpl_pure_step hr [] s ds (by simp [CplEnv.h1, simPreChallenger, simBR93Challenger,
      BR93State.revealStep, hreq, BR93State.getSlot, Nat.le_of_not_lt hlt]) (by simp [ddhSimHandler,
      hr.core.notAborted, reduceCtorEq, hreq, BR93State.getSlot,
      Nat.le_of_not_lt (hr.core.slots_len role ▸ hlt)]) hr.core

private theorem ddhCpl_step_test {E : CplEnv} {req : List Bool}
    {s : BR93State} {ds : DDHSimState} (hr : CplRel E s ds) :
    E.StepProp (.test, req) s ds := by
  rcases hreq : decBR93SessionRef.decode req with ⟨role, idx⟩
  have hprEq {ig} {sl1 sl2} (hS : SlotRel ig sl1 sl2) :
      s.hasPartnerRevealed role sl1 = ds.st.hasPartnerRevealed role sl2 := by
    cases role
    · exact hr.core.any_slots_eq .right _ _ fun h => by simp [hS.matchesPartner_eq h, h.revealed]
    · exact hr.core.any_slots_eq .left _ _ fun h => by simp [h.matchesPartner_eq hS, h.revealed]
  match htc1 : s.testCheck req with
  | none =>
    have htc2 : ds.st.testCheck req = none := by
      simp only [BR93State.testCheck, hreq, ← hr.core.tested, ← hr.core.corruptedAlice,
        ← hr.core.corruptedBob] at htc1 ⊢
      split_ifs at htc1 ⊢
      · rfl
      · by_cases hlt : idx < (s.slots role).length
        · obtain ⟨_, h1, h2, hSlot⟩ := ddhCpl_getSlot_rel hr.core role idx hlt
          simpa [h1, h2, hSlot.phase, hSlot.revealed, hprEq hSlot] using htc1
        · simp [BR93State.getSlot, Nat.le_of_not_lt (hr.core.slots_len role ▸ hlt)]
    exact ddhCpl_pure_step hr [] s ds
      (by simp [CplEnv.h1, simPreChallenger, simBR93Challenger, htc1])
      (by simp [ddhSimHandler, hr.core.notAborted, reduceCtorEq, htc2]) hr.core
  | some (sl1, s') =>
    obtain ⟨hnt, hca, hcb, hg1, hf1, hnr, hnp, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc1
    simp only [hreq] at hg1 hnp
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hg1
    obtain ⟨hlt2, _, hget2, hSlot⟩ := ddhCpl_getSlot_rel hr.core role idx hlt
    let s1 : BR93State := { s with tested := true, testRole := role, testIdx := idx }
    let ds' := { ds with st := { ds.st with tested := true, testRole := role, testIdx := idx } }
    have htc2 : ds.st.testCheck req = some ((ds.st.slots role)[idx], ds'.st) := by
      simp [BR93State.testCheck, hreq, ← hr.core.tested, ← hr.core.corruptedAlice,
        ← hr.core.corruptedBob, hnt, hca, hcb, hget2, ← hSlot.phase, ← hSlot.revealed,
        ← hprEq hSlot, hf1, hnr, hnp, ds']
    cases hTP : isTargetPair E.iStar E.jStar s1
    · refine ddhCpl_dead_step hr (fun _ _ hm => ?_) (fun _ _ hm => ?_)
      · simp only [CplEnv.h1, simPreChallenger, simBR93Challenger, htc1, hreq, PMF.pure_map] at hm
        cases E.ideal <;> split_ifs at hm <;> supp_cases hm <;> simp [CplEnv.bad1, s1, hTP]
      · supp_cases hm [CplEnv.h2, ddhSimHandler, hr.core.notAborted, br93Op_beq_iff,
          reduceCtorEq, htc2]
        simp [CplEnv.bad2, ds', (ddhCpl_isTargetPair_eq hr.core true role idx).symm.trans hTP]
    · have hinv1' := (BR93StateStep.test s role idx _ hnt hg1 hf1 hnr hnp).br93AuthInv hr.inv1
      obtain ⟨_, _, _, _, _, hL, hR⟩ := ddhCpl_spec_of_isTargetPair hinv1' hTP hg1
      have hTgt : (ds.st.slots role)[idx].sessionKey = E.wWord ∧ (s.slots role)[idx].sessionKey =
          E.realKey ∧ s.isAuthenticated role (s.slots role)[idx] = true := by
        cases role
        · obtain ⟨rfl, _, _, _, hsh2V⟩ := hL rfl
          obtain ⟨_, hk2, hk1⟩ := (hr.core.alice.eq hlt hlt2).2.1 hf1 hsh2V
          obtain ⟨b, hb, hm⟩ := List.any_eq_true.mp ((hr.inv1.2.1 _ (List.getElem_mem hlt)).2.2 hf1)
          exact ⟨hk2, hk1, List.any_eq_true.mpr ⟨b, hb, by
            simp_all [BR93Slot.matchesPartner, BR93State.slots, hr.inv1.2.2.2.2.2 b hb]⟩⟩
        · obtain ⟨rfl, _, hsh1U, _⟩ := hR rfl
          obtain ⟨_, hk2, hk1⟩ := (hr.core.bob.eq hlt hlt2).1 hsh1U
          exact ⟨hk2, hk1, by
            simpa [BR93State.isAuthenticated, BR93State.slots] using
              hr.inv1.1 _ (List.getElem_mem hlt)⟩
      exact ddhCpl_pure_step hr (encSilentOption encBits (some E.wWord)) s1 ds'
        (by cases hId : E.ideal <;> simp [CplEnv.h1, simPreChallenger, simBR93Challenger, htc1,
          hreq, hId, hTgt.2.1, hTgt.2.2, CplEnv.wWord, CplEnv.realKey, s1])
        (by simp [ddhSimHandler, hr.core.notAborted, reduceCtorEq, htc2, hTgt.1, ds'])
        { hr.core with tested := rfl, testRole := rfl, testIdx := rfl }

/-! ### Main DDH relational coupling theorem -/

/-- Exact relational coupling for fixed `(α, β, γ)` between `simPreChallenger (pure α) (pure β)
(pure γ)` and `ddhSimHandler` on `(α • g, β • g, (if ideal then γ else α * β) • g)`. -/
theorem simPreChallenger_couple_ddh (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (adversary : BR93Adversary) (α β γ : ZMod (F.order d)) :
    let wExp : ZMod (F.order d) := if ideal then γ else α * β
    let ctx : DDHSimCtx F :=
      ⟨n, d, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
        F.encode d (wExp • F.generator d), pkA, skA, pkB, skB, iStar, jStar⟩
    (ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ))
      (adversary n []) {}).map
        (fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
          isTargetPair iStar jStar p.2) =
    (ProbOracleComp.runWith (fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds))
      (adversary n []) {}).map
        (fun out => out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
          !out.2.aborted && isTargetPair iStar jStar out.2.st) := by
  intro wExp ctx
  let E : CplEnv := ⟨F, S, n, d, pkA, skA, pkB, skB, iStar, jStar, ideal, α, β, γ⟩
  refine ProbOracleComp.runWith_map_eq_of_rel_dead E.h1 E.h2 (CplRel E) E.Dead1 E.Dead2 _ _
    (fun _ s ds hr => by simp [hr.core.corruptedAlice, hr.core.corruptedBob, hr.core.notAborted,
      show isTargetPair iStar jStar s = isTargetPair iStar jStar ds.st from
        (ddhCpl_isTargetPair_eq hr.core s.tested s.testRole s.testIdx).trans
          (by rw [hr.core.tested, hr.core.testRole, hr.core.testIdx])])
    (fun _ s ⟨hinv, hbad⟩ => by simp [show isTargetPair iStar jStar s = false from
      Bool.eq_false_iff.mpr fun h => absurd (hbad.symm.trans
        (ddhCpl_bad1_false_of_tp (E := E) hinv h)) (by decide)])
    (fun _ ds ⟨_, hbad⟩ => by
      rcases Bool.or_eq_true _ _ |>.mp hbad with hab | ht <;> simp_all [CplEnv.bad2, E])
    (fun q s ⟨hinv, hbad⟩ a s' hm => by
      have hM := simPreChallenger_step_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ q s a s' hm
      refine ⟨br93AuthInv_pres_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ q s hinv a s' hm, ?_⟩
      simp only [CplEnv.bad1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbad ⊢
      rcases hbad with (ht | hArev) | hBrev
      · exact Or.inl (Or.inl ⟨(hM.2.2.1 ht.1).1, (isTargetPair_eq_of_mono iStar jStar s s' ht.1
          (hM.2.2.1 ht.1)
          (fun k hk => match hM.2.2.2.1 k hk with | ⟨hk', a1, a2, _⟩ => ⟨hk', a1, a2⟩)
          (fun k hk => match hM.2.2.2.2 k hk with | ⟨hk', b1, b2, _⟩ => ⟨hk', b1, b2⟩)
          (match hinv.2.2.2.2.1 ht.1 with | ⟨sl, g, f, _, _⟩ => ⟨sl, g, f⟩) hinv.1
          fun x hx hf => (hinv.2.1 x hx).2.2 hf).trans ht.2⟩)
      · exact Or.inl (Or.inr (ddhCpl_dead1_pres_slot hArev fun hlt hrv =>
          let ⟨hlt', h1, h2, hrv'⟩ := hM.2.2.2.1 iStar hlt
          ⟨hlt', h1, (h2 ((hinv.2.1 _ (List.getElem_mem hlt)).2.1 hrv)).1, hrv' hrv⟩))
      · exact Or.inr (ddhCpl_dead1_pres_slot hBrev fun hlt hrv =>
          let ⟨hlt', h1, h2, hrv'⟩ := hM.2.2.2.2 jStar hlt
          ⟨hlt', h1, h2, hrv' hrv⟩))
    (fun q ds ⟨hinv, hbad⟩ a ds' hm => by
      have hM := ddhSimHandler_step_mono F S ctx q ds a ds' hm
      refine ⟨ddhAuthInv_pres F S ctx q ds hinv a ds' hm, ?_⟩
      simp only [CplEnv.bad2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbad ⊢
      exact hbad.imp hM.1 fun ht => ⟨(hM.2.2.2.1 ht.1).1, (isTargetPair_eq_of_mono iStar jStar
        ds.st ds'.st ht.1 (hM.2.2.2.1 ht.1) hM.2.2.2.2.1 hM.2.2.2.2.2 (hinv.2.2 ht.1) hinv.1
        fun x hx hf => (hinv.2.1 x hx).2 hf).trans ht.2⟩)
    (fun ⟨op, req⟩ s ds hr => ?_) (adversary n []) {} {}
    ⟨by simp [br93AuthInv], by simp [ddhAuthInv], ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, by simp, by simp, by simp, by simp⟩, ⟨rfl, by simp, by simp, by simp, by simp⟩⟩⟩
  cases op with
  | getParams =>
    exact ddhCpl_pure_step hr (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩) s ds rfl
      (by simp [E, ddhSimHandler, hr.core.notAborted, CplEnv.ctx]) hr.core
  | sendInit => exact ddhCpl_step_sendInit hr
  | sendRespond => exact ddhCpl_step_sendRespond hr
  | sendFinish => exact ddhCpl_step_finish_alice hr
  | reveal => exact ddhCpl_step_reveal hr
  | corrupt =>
    cases ht : s.tested <;> cases hrl : (decRole.decode req == .left)
    all_goals
      exact ddhCpl_pure_step hr [] _ _
        (by simp [CplEnv.h1, simPreChallenger, simBR93Challenger, BR93State.corruptStep, ht, hrl]
            rfl)
        (by simp [ddhSimHandler, hr.core.notAborted, BR93State.corruptStep,
              hr.core.tested ▸ ht, hrl]
            rfl)
        (by first | exact { hr.core with notAborted := rfl }
                  | exact { hr.core with notAborted := rfl, tested := rfl, corruptedAlice := rfl }
                  | exact { hr.core with notAborted := rfl, tested := rfl, corruptedBob := rfl })
  | test => exact ddhCpl_step_test hr

end Cslib.Crypto.Protocols.AKE
