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

private theorem br93Op_beq_iff (a b : BR93Op) : (a == b) = true ↔ a = b :=
  beq_iff_eq

private def ddhCplCtx (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) : DDHSimCtx F :=
  let wExp : ZMod (F.order d) := if ideal then γ else α * β
  ⟨n, d, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
    F.encode d (wExp • F.generator d), pkA, skA, pkB, skB, iStar, jStar⟩

private def ddhCplBad1 (uWord vWord : List Bool) (iStar jStar : ℕ) (s : BR93State) : Bool :=
  (s.tested && !isTargetPair iStar jStar s) ||
  (match s.alice[iStar]? with
    | some a => a.revealed && a.share1 == uWord && a.share2 == vWord
    | none => false) ||
  (match s.bob[jStar]? with
    | some b => b.revealed && b.share1 == uWord && b.share2 == vWord
    | none => false)

private def ddhCplBad2 (iStar jStar : ℕ) (ds : DDHSimState) : Bool :=
  ds.aborted || (ds.st.tested && !isTargetPair iStar jStar ds.st)

private def ddhCplDead1 (uWord vWord : List Bool) (iStar jStar : ℕ) (s : BR93State) : Prop :=
  br93AuthInv uWord vWord iStar jStar s ∧ ddhCplBad1 uWord vWord iStar jStar s = true

private def ddhCplDead2 (iStar jStar : ℕ) (ds : DDHSimState) : Prop :=
  ddhAuthInv ds.st ∧ ddhCplBad2 iStar jStar ds = true

private structure DDHCplSlotRel (ignoreKey : Bool) (a b : BR93Slot) : Prop where
  msg1 : a.msg1 = b.msg1
  msg2 : a.msg2 = b.msg2
  share1 : a.share1 = b.share1
  share2 : a.share2 = b.share2
  phase : a.phase = b.phase
  revealed : a.revealed = b.revealed
  sessionKey : ignoreKey = false → a.sessionKey = b.sessionKey

private structure DDHCplRel (F : PrimeOrderGroupFamily) (d : F.Desc) (iStar jStar : ℕ)
    (ideal : Bool) (α β γ : ZMod (F.order d)) (s : BR93State) (ds : DDHSimState) : Prop where
  inv1 : br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
    iStar jStar s
  inv2 : ddhAuthInv ds.st
  notAborted : ds.aborted = false
  notBad1 : ddhCplBad1 (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
    iStar jStar s = false
  notBad2 : ddhCplBad2 iStar jStar ds = false
  corruptedAlice : s.corruptedAlice = ds.st.corruptedAlice
  corruptedBob : s.corruptedBob = ds.st.corruptedBob
  tested : s.tested = ds.st.tested
  testRole : s.testRole = ds.st.testRole
  testIdx : s.testIdx = ds.st.testIdx
  aliceLen : s.alice.length = ds.st.alice.length
  bobLen : s.bob.length = ds.st.bob.length
  aliceAt : ∀ k (h1k : k < s.alice.length) (h2k : k < ds.st.alice.length),
    DDHCplSlotRel (k == iStar && ds.aliceUsedW) s.alice[k] ds.st.alice[k]
  aliceNe : ∀ k (h1k : k < s.alice.length) (h2k : k < ds.st.alice.length), k ≠ iStar →
    s.alice[k].ephState = ds.st.alice[k].ephState ∧
    s.alice[k].share1 = F.smul (d, ofBits s.alice[k].ephState, F.encode d (F.generator d))
  aliceEq : ∀ k (h1k : k < s.alice.length) (h2k : k < ds.st.alice.length), k = iStar →
    s.alice[k].ephState = encNat α.val ∧
    (s.alice[k].phase = .finished → s.alice[k].share2 = F.encode d (β • F.generator d) →
      ds.aliceUsedW = true ∧
      ds.st.alice[k].sessionKey = F.encode d ((if ideal then γ else α * β) • F.generator d) ∧
      s.alice[k].sessionKey = F.encode d ((α * β) • F.generator d)) ∧
    (ds.aliceUsedW = true →
      s.alice[k].phase = .finished ∧ s.alice[k].share2 = F.encode d (β • F.generator d))
  bobAt : ∀ k (h1k : k < s.bob.length) (h2k : k < ds.st.bob.length),
    DDHCplSlotRel (k == jStar && ds.bobUsedW) s.bob[k] ds.st.bob[k]
  bobNe : ∀ k (h1k : k < s.bob.length) (h2k : k < ds.st.bob.length), k ≠ jStar →
    s.bob[k].share2 = F.smul (d, ofBits ds.st.bob[k].ephState, F.encode d (F.generator d))
  bobEq : ∀ k (h1k : k < s.bob.length) (h2k : k < ds.st.bob.length), k = jStar →
    (s.bob[k].share1 = F.encode d (α • F.generator d) →
      ds.bobUsedW = true ∧
      ds.st.bob[k].sessionKey = F.encode d ((if ideal then γ else α * β) • F.generator d) ∧
      s.bob[k].sessionKey = F.encode d ((α * β) • F.generator d)) ∧
    (ds.bobUsedW = true → s.bob[k].share1 = F.encode d (α • F.generator d))
  aliceUsedWBound : ds.aliceUsedW = true → iStar < s.alice.length
  bobUsedWBound : ds.bobUsedW = true → jStar < s.bob.length

private def ddhCplStepProp (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (q : BR93Op × List Bool)
    (s : BR93State) (ds : DDHSimState) : Prop :=
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  let rel := DDHCplRel F d iStar jStar ideal α β γ
  let dead1 := ddhCplDead1 ctx.uWord ctx.vWord iStar jStar
  let dead2 := ddhCplDead2 iStar jStar
  (∃ μ : PMF (List Bool × BR93State × DDHSimState),
    μ.map (fun (a, s₁', _) => (a, s₁')) = h1 q s ∧
    μ.map (fun (a, _, s₂') => (a, s₂')) = h2 q ds ∧
    ∀ a' s₁' s₂', (a', s₁', s₂') ∈ μ.support → rel s₁' s₂' ∨ (dead1 s₁' ∧ dead2 s₂')) ∨
  ((∀ a' s₁', (a', s₁') ∈ (h1 q s).support → dead1 s₁') ∧
   (∀ a' s₂', (a', s₂') ∈ (h2 q ds).support → dead2 s₂'))

private theorem ddhCpl_pure_step {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q : BR93Op × List Bool}
    {s : BR93State} {ds : DDHSimState} (a : List Bool) (s' : BR93State) (ds' : DDHSimState)
    (h1eq : simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s = PMF.pure (a, s'))
    (h2eq : ProbComp.eval (ddhSimHandler F S
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds) = PMF.pure (a, ds'))
    (hnext : DDHCplRel F d iStar jStar ideal α β γ s' ds') :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ q s ds := by
  left
  refine ⟨PMF.pure (a, s', ds'), by simp [h1eq], by simp [h2eq], fun a' s₁' s₂' hm => ?_⟩
  supp_cases hm
  exact Or.inl hnext

private theorem ddhCpl_couple_map {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q : BR93Op × List Bool} {s : BR93State} {ds : DDHSimState}
    {ι : Type*} (μ : PMF ι) (ans : ι → List Bool) (f₁ : ι → BR93State) (f₂ : ι → DDHSimState)
    (h1eq : simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s = μ.map fun x => (ans x, f₁ x))
    (h2eq : ProbComp.eval (ddhSimHandler F S
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds) =
      μ.map fun x => (ans x, f₂ x))
    (hrel : ∀ x ∈ μ.support,
      (ans x, f₁ x) ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support →
      (ans x, f₂ x) ∈ (ProbComp.eval (ddhSimHandler F S
        (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds)).support →
      DDHCplRel F d iStar jStar ideal α β γ (f₁ x) (f₂ x)) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ q s ds := by
  left
  refine ⟨μ.map fun x => (ans x, f₁ x, f₂ x),
    by simp [h1eq, PMF.map_comp, Function.comp_def],
    by simp [h2eq, PMF.map_comp, Function.comp_def], fun a' s₁' s₂' hm => ?_⟩
  supp_cases hm with ⟨x, hx, rfl, rfl, rfl⟩
  exact Or.inl (hrel x hx
    (h1eq.symm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩)
    (h2eq.symm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩))

private theorem ddhCpl_couple_bind_map {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q : BR93Op × List Bool} {s : BR93State} {ds : DDHSimState}
    {ι₁ ι₂ : Type*} (μ₁ : PMF ι₁) (μ₂ : ι₁ → PMF ι₂) (ans : ι₁ → ι₂ → List Bool)
    (f₁ : ι₁ → ι₂ → BR93State) (f₂ : ι₁ → ι₂ → DDHSimState)
    (h1eq : simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s =
      μ₁.bind fun e => (μ₂ e).map fun y => (ans e y, f₁ e y))
    (h2eq : ProbComp.eval (ddhSimHandler F S
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds) =
      μ₁.bind fun e => (μ₂ e).map fun y => (ans e y, f₂ e y))
    (hrel : ∀ e ∈ μ₁.support, ∀ y ∈ (μ₂ e).support,
      (ans e y, f₁ e y) ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support →
      (ans e y, f₂ e y) ∈ (ProbComp.eval (ddhSimHandler F S
        (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds)).support →
      DDHCplRel F d iStar jStar ideal α β γ (f₁ e y) (f₂ e y)) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ q s ds := by
  left
  refine ⟨μ₁.bind fun e => (μ₂ e).map fun y => (ans e y, f₁ e y, f₂ e y),
    by simp [h1eq, PMF.map_bind, PMF.map_comp, Function.comp_def],
    by simp [h2eq, PMF.map_bind, PMF.map_comp, Function.comp_def], fun a' s₁' s₂' hm => ?_⟩
  supp_cases hm with ⟨e, he, y, hy, rfl, rfl, rfl⟩
  exact Or.inl (hrel e he y hy
    (h1eq.symm ▸ (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨e, he, (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩⟩)
    (h2eq.symm ▸ (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨e, he, (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩⟩))

private theorem ddhCpl_any_eq {l₁ l₂ : List BR93Slot} (hlen : l₁.length = l₂.length)
    (p₁ p₂ : BR93Slot → Bool)
    (hpt : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), p₁ l₁[k] = p₂ l₂[k]) :
    l₁.any p₁ = l₂.any p₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hpk⟩
    exact ⟨l₂[k]'(hlen ▸ hk), ⟨k, hlen ▸ hk, rfl⟩, (hpt k hk (hlen ▸ hk)) ▸ hpk⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, hpk⟩
    exact ⟨l₁[k]'(hlen.symm ▸ hk), ⟨k, hlen.symm ▸ hk, rfl⟩, (hpt k (hlen.symm ▸ hk) hk).symm ▸ hpk⟩

private theorem ddhCpl_find?_zipIdx_eq_idx {l₁ l₂ : List BR93Slot} (hlen : l₁.length = l₂.length)
    (p : BR93Slot → Bool) (idx : ℕ)
    (hpt : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), p l₁[k] = p l₂[k]) :
    (match l₁.zipIdx.find? fun x => p x.1 with | none => false | some x => x.2 == idx) =
      (match l₂.zipIdx.find? fun x => p x.1 with | none => false | some x => x.2 == idx) := by
  have hf := Cslib.List.find?_zipIdx_map_snd_eq hlen p hpt
  cases h1 : l₁.zipIdx.find? fun x => p x.1 <;> cases h2 : l₂.zipIdx.find? fun x => p x.1
  · rfl
  · simp [h1, h2] at hf
  · simp [h1, h2] at hf
  · simp only [h1, h2, Option.map_some, Option.some.injEq] at hf
    simp [hf]

private theorem ddhCpl_isTargetPair_eq {s₁ s₂ : BR93State} {iStar jStar : ℕ}
    (ht : s₁.tested = s₂.tested) (htr : s₁.testRole = s₂.testRole) (hti : s₁.testIdx = s₂.testIdx)
    (hAl : s₁.alice.length = s₂.alice.length) (hBl : s₁.bob.length = s₂.bob.length)
    (hA : ∀ k (h1 : k < s₁.alice.length) (h2 : k < s₂.alice.length),
      s₁.alice[k].share1 = s₂.alice[k].share1 ∧ s₁.alice[k].share2 = s₂.alice[k].share2)
    (hB : ∀ k (h1 : k < s₁.bob.length) (h2 : k < s₂.bob.length),
      s₁.bob[k].share1 = s₂.bob[k].share1 ∧ s₁.bob[k].share2 = s₂.bob[k].share2) :
    isTargetPair iStar jStar s₁ = isTargetPair iStar jStar s₂ := by
  unfold isTargetPair
  rw [ht, htr, hti]
  by_cases hnt : (!s₂.tested) = true
  · simp [hnt]
  · rw [ite_eq_right hnt, ite_eq_right hnt]
    cases s₂.testRole
    · simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hi : (s₂.testIdx != iStar) = true
      · simp [hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
        by_cases hlt : s₂.testIdx < s₁.alice.length
        · have hlt2 : s₂.testIdx < s₂.alice.length := hAl ▸ hlt
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
          obtain ⟨s1, s2⟩ := hA s₂.testIdx hlt hlt2
          dsimp only
          rw [s1, s2]
          exact ddhCpl_find?_zipIdx_eq_idx hBl
            (fun b => b.share1 == s₂.alice[s₂.testIdx].share1 &&
              b.share2 == s₂.alice[s₂.testIdx].share2) jStar fun k hk1 hk2 => by
                obtain ⟨b1, b2⟩ := hB k hk1 hk2
                simp [b1, b2]
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            List.getElem?_eq_none (Nat.le_of_not_lt (hAl ▸ hlt))]
    · simp only [show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : (s₂.testIdx != jStar) = true
      · simp [hj]
      · rw [ite_eq_right hj, ite_eq_right hj]
        by_cases hlt : s₂.testIdx < s₁.bob.length
        · have hlt2 : s₂.testIdx < s₂.bob.length := hBl ▸ hlt
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
          obtain ⟨s1, _⟩ := hB s₂.testIdx hlt hlt2
          dsimp only
          rw [s1]
          exact ddhCpl_find?_zipIdx_eq_idx hAl
            (fun a => a.share1 == s₂.bob[s₂.testIdx].share1) iStar fun k hk1 hk2 => by
              obtain ⟨a1, _⟩ := hA k hk1 hk2
              simp [a1]
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            List.getElem?_eq_none (Nat.le_of_not_lt (hBl ▸ hlt))]

private theorem ddhCpl_target_key_spec {F : PrimeOrderGroupFamily} {d : F.Desc} {iStar jStar : ℕ}
    {ideal : Bool} {α β γ : ZMod (F.order d)} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) (forBob : Bool)
    (p : BR93Slot → Bool) (peerShare : List Bool)
    (hany : (if forBob then ds.st.alice else ds.st.bob).any p = true)
    (hp : ∀ sl, p sl = true → (if forBob then sl.share1 else sl.share2) = peerShare) :
    let l := if forBob then ds.st.alice else ds.st.bob
    let excl := if forBob then iStar else jStar
    let eSelf := if forBob then β else α
    let ePeer := if forBob then α else β
    let usedW := peerShare == F.encode d (ePeer • F.generator d)
    let key2 := if usedW then F.encode d ((if ideal then γ else α * β) • F.generator d)
      else match l.zipIdx.find? fun y => p y.1 && y.2 != excl with
        | some y => F.smul (d, ofBits y.1.ephState, F.encode d (eSelf • F.generator d))
        | none => []
    (usedW = false → F.smul (d, eSelf.val, peerShare) = key2) ∧
    (peerShare = F.encode d (ePeer • F.generator d) →
      usedW = true ∧
      key2 = F.encode d ((if ideal then γ else α * β) • F.generator d) ∧
      F.smul (d, eSelf.val, peerShare) = F.encode d ((α * β) • F.generator d)) ∧
    (usedW = true → peerShare = F.encode d (ePeer • F.generator d)) := by
  intro l excl eSelf ePeer usedW key2
  have hExcl : ∀ hk : excl < l.length,
      peerShare ≠ F.encode d (ePeer • F.generator d) → p l[excl] = false := by
    intro hk hne
    refine Bool.eq_false_iff.mpr fun hpt => hne ?_
    cases forBob with
    | true =>
      simp only [l, excl, ePeer, ↓reduceIte] at hk hpt ⊢
      exact (hp _ hpt).symm.trans ((hr.aliceAt iStar (hr.aliceLen.symm ▸ hk) hk).share1.symm.trans
        (hr.inv1.2.2.1 (hr.aliceLen.symm ▸ hk)))
    | false =>
      simp only [l, excl, ePeer, Bool.false_eq_true, ↓reduceIte] at hk hpt ⊢
      exact (hp _ hpt).symm.trans ((hr.bobAt jStar (hr.bobLen.symm ▸ hk) hk).share2.symm.trans
        (hr.inv1.2.2.2.1 (hr.bobLen.symm ▸ hk)))
  have hShare : ∀ k (hk : k < l.length), p l[k] = true → k ≠ excl →
      peerShare = F.encode d ((ofBits l[k].ephState : ZMod (F.order d)) • F.generator d) := by
    intro k hk hpt hkne
    cases forBob with
    | true =>
      simp only [l, excl, ↓reduceIte] at hk hpt hkne ⊢
      obtain ⟨heph, hsm⟩ := hr.aliceNe k (hr.aliceLen.symm ▸ hk) hk hkne
      rw [← hp _ hpt]
      simp only [↓reduceIte]
      rw [← (hr.aliceAt k (hr.aliceLen.symm ▸ hk) hk).share1, hsm, heph, F.smul_encode]
    | false =>
      simp only [l, excl, Bool.false_eq_true, ↓reduceIte] at hk hpt hkne ⊢
      rw [← hp _ hpt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← (hr.bobAt k (hr.bobLen.symm ▸ hk) hk).share2,
        hr.bobNe k (hr.bobLen.symm ▸ hk) hk hkne, F.smul_encode]
  refine ⟨fun hnu => ?_, fun hEq => ⟨by simp [usedW, hEq], by simp [key2, usedW, hEq], by
    rw [hEq]
    cases forBob <;> simp only [eSelf, ePeer, Bool.false_eq_true, ↓reduceIte, F.smul_encode,
      ZMod.natCast_zmod_val, smul_smul, mul_comm]⟩, fun hu => beq_iff_eq.mp hu⟩
  have hne := beq_eq_false_iff_ne.mp hnu
  simp only [key2, hnu, Bool.false_eq_true, ↓reduceIte]
  cases hf : l.zipIdx.find? fun y => p y.1 && y.2 != excl with
  | none =>
    rcases List.any_eq_true.mp hany with ⟨sl, hmem, hps⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
    have hkl : k < l.length := hk
    have hkne : k ≠ excl := fun h => by
      subst h
      rw [hExcl hkl hne] at hps
      cases hps
    have hmemZ : (l[k]'hkl, k) ∈ l.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hkl)
    have hNone := List.find?_eq_none.mp hf _ hmemZ
    dsimp only [l] at hNone
    simp [hps, hkne] at hNone
  | some y =>
    rcases y with ⟨sl, k⟩
    obtain ⟨hk, hsl, hpred⟩ := Cslib.List.spec_of_find?_zipIdx_eq_some hf
    simp only [Bool.and_eq_true, bne_iff_ne] at hpred
    rw [hShare k hk (hsl ▸ hpred.1) hpred.2, ← hsl]
    simp only [F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]

private theorem ddhCpl_spec_of_isTargetPair {uWord vWord : List Bool} {iStar jStar : ℕ}
    {s : BR93State} (hinv : br93AuthInv uWord vWord iStar jStar s)
    (hTP : isTargetPair iStar jStar s = true) {tsl : BR93Slot}
    (htget : s.getSlot s.testRole s.testIdx = some tsl) :
    s.tested = true ∧ ∃ (hiLt : iStar < s.alice.length) (hjLt : jStar < s.bob.length),
      s.alice[iStar].share1 = uWord ∧ s.bob[jStar].share2 = vWord ∧
      (s.testRole = .left → s.testIdx = iStar ∧ s.alice[iStar] = tsl ∧
        s.bob[jStar].share1 = tsl.share1 ∧ s.bob[jStar].share2 = tsl.share2 ∧
        tsl.share2 = vWord) ∧
      (s.testRole = .right → s.testIdx = jStar ∧ s.bob[jStar] = tsl ∧
        tsl.share1 = uWord ∧ tsl.share2 = vWord) := by
  have htested : s.tested = true := by
    unfold isTargetPair at hTP
    cases hst : s.tested
    · simp [hst] at hTP
    · rfl
  refine ⟨htested, ?_⟩
  unfold isTargetPair at hTP
  simp only [htested, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTP
  cases hr : s.testRole with
  | left =>
    simp only [hr, beq_self_eq_true, ↓reduceIte] at hTP
    have hidx : s.testIdx = iStar := by
      by_contra hne
      simp [bne_iff_ne.mpr hne] at hTP
    simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at htget
    simp only [hidx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hidx ▸ htget] at hTP
    have hiLt : iStar < s.alice.length := (List.getElem?_eq_some_iff.mp (hidx ▸ htget)).1
    have haEq := Option.some.inj ((List.getElem?_eq_getElem hiLt).symm.trans (hidx ▸ htget))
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
    have hidx : s.testIdx = jStar := by
      by_contra hne
      simp [bne_iff_ne.mpr hne] at hTP
    simp only [BR93State.getSlot, BR93State.slots, hr,
      show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at htget
    simp only [hidx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hidx ▸ htget] at hTP
    have hjLt : jStar < s.bob.length := (List.getElem?_eq_some_iff.mp (hidx ▸ htget)).1
    have hbEq := Option.some.inj ((List.getElem?_eq_getElem hjLt).symm.trans (hidx ▸ htget))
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

private theorem ddhCpl_bad1_false_of_tp (uWord vWord : List Bool) (iStar jStar : ℕ)
    (s : BR93State) (hinv : br93AuthInv uWord vWord iStar jStar s)
    (hTP : isTargetPair iStar jStar s = true) :
    ddhCplBad1 uWord vWord iStar jStar s = false := by
  have htested : s.tested = true := by
    unfold isTargetPair at hTP
    cases hst : s.tested
    · simp [hst] at hTP
    · rfl
  obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hinv.2.2.2.2.1 htested
  obtain ⟨_, hiLt, hjLt, hAiU, hBjV, hL, hR⟩ := ddhCpl_spec_of_isTargetPair hinv hTP htget
  simp only [ddhCplBad1, htested, hTP, Bool.not_true, Bool.and_false, Bool.false_or,
    List.getElem?_eq_getElem hiLt, List.getElem?_eq_getElem hjLt]
  cases hr : s.testRole with
  | left =>
    obtain ⟨_, haEq, hb1, hb2, _⟩ := hL hr
    have hbRev : s.bob[jStar].revealed = false := by
      simp only [BR93State.hasPartnerRevealed, hr, beq_self_eq_true, ↓reduceIte,
        List.any_eq_false] at htnpr
      have hmem := htnpr s.bob[jStar] (List.getElem_mem hjLt)
      simp only [BR93Slot.matchesPartner, hb1, hb2, htfin, hinv.2.2.2.2.2 _ (List.getElem_mem hjLt),
        beq_self_eq_true, Bool.true_and] at hmem
      exact Bool.eq_false_iff.mpr hmem
    simp [haEq, htrev, hbRev]
  | right =>
    obtain ⟨_, hbEq, ht1, ht2⟩ := hR hr
    simp only [hbEq, htrev, Bool.false_and, Bool.or_false]
    by_cases h2 : s.alice[iStar].share2 = vWord
    · have har : s.alice[iStar].revealed = false := by
        simp only [BR93State.hasPartnerRevealed, hr,
          show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.any_eq_false] at htnpr
        have hmem := htnpr s.alice[iStar] (List.getElem_mem hiLt)
        cases hrv : s.alice[iStar].revealed
        · rfl
        · have haFin := (hinv.2.1 _ (List.getElem_mem hiLt)).2.1 hrv
          simp [BR93Slot.matchesPartner, hAiU.trans ht1.symm, h2.trans ht2.symm, htfin, haFin,
            hrv] at hmem
      simp [har]
    · simp [beq_false_of_ne h2]

private theorem ddhCpl_h1_tp {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q s a s'}
    (hinv : br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support)
    (hst : s.tested = true) :
    isTargetPair iStar jStar s' = isTargetPair iStar jStar s := by
  have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
  exact isTargetPair_eq_of_mono iStar jStar s s' hst (hMono.2.2.1 hst)
    (fun k hk => match hMono.2.2.2.1 k hk with | ⟨hk', a1, a2, _⟩ => ⟨hk', a1, a2⟩)
    (fun k hk => match hMono.2.2.2.2 k hk with | ⟨hk', b1, b2, _⟩ => ⟨hk', b1, b2⟩)
    (match hinv.2.2.2.2.1 hst with | ⟨sl, g, f, _, _⟩ => ⟨sl, g, f⟩)
    hinv.1 (fun x hx hf => (hinv.2.1 x hx).2.2 hf)

private theorem ddhCpl_h2_tp {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {ctx : DDHSimCtx F} {q ds a ds'} (hinv : ddhAuthInv ds.st)
    (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support)
    (hst : ds.st.tested = true) :
    isTargetPair ctx.iStar ctx.jStar ds'.st = isTargetPair ctx.iStar ctx.jStar ds.st := by
  have hMono := ddhSimHandler_step_mono F S ctx q ds a ds' hm
  exact isTargetPair_eq_of_mono ctx.iStar ctx.jStar ds.st ds'.st hst (hMono.2.2.2.1 hst)
    hMono.2.2.2.2.1 hMono.2.2.2.2.2 (hinv.2.2 hst) hinv.1
    (fun x hx hf => (hinv.2.1 x hx).2 hf)

private theorem ddhCpl_bad2_step {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {ctx : DDHSimCtx F} {q ds a ds'} (hinv : ddhAuthInv ds.st) (hab : ds.aborted = false)
    (hbad : ddhCplBad2 ctx.iStar ctx.jStar ds = false)
    (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support)
    (hab' : ds'.aborted = false) (htEq : ds'.st.tested = ds.st.tested) :
    ddhCplBad2 ctx.iStar ctx.jStar ds' = false := by
  simp only [ddhCplBad2, hab', Bool.false_or, htEq]
  cases hst : ds.st.tested
  · rfl
  · simpa [ddhCplBad2, hab, hst, ddhCpl_h2_tp hinv hm hst] using hbad

private theorem ddhCpl_bad1_test_step {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q s a s'}
    (hinv : br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s)
    (hbt : (s.tested && !isTargetPair iStar jStar s) = false)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support)
    (htEq : s'.tested = s.tested) :
    (s'.tested && !isTargetPair iStar jStar s') = false := by
  rw [htEq]
  cases hst : s.tested
  · rfl
  · simpa [hst, ddhCpl_h1_tp hinv hm hst] using hbt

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
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    have heq := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
    obtain ⟨hlt', h1, h2, hrev⟩ := hmono hlt (heq ▸ h.1.1)
    simp only [List.getElem?_eq_getElem hlt', hrev, h1, h2, heq, h.1.2, h.2,
      beq_self_eq_true, Bool.and_self]

private theorem ddhCpl_step_send_alice {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q : BR93Op × List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) {a : List Bool} {sl1 sl2 : BR93Slot}
    (h1m : (a, { s with alice := s.alice ++ [sl1] }) ∈
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support)
    (h2m : (a, { ds with st := { ds.st with alice := ds.st.alice ++ [sl2] } }) ∈
      (ProbComp.eval (ddhSimHandler F S
        (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds)).support)
    (hrev : sl1.revealed = false) (hslot : DDHCplSlotRel false sl1 sl2)
    (hneNew : s.alice.length ≠ iStar →
      sl1.ephState = sl2.ephState ∧
      sl1.share1 = F.smul (d, ofBits sl1.ephState, F.encode d (F.generator d)))
    (heqNew : s.alice.length = iStar → sl1.ephState = encNat α.val ∧ sl1.phase = .running) :
    DDHCplRel F d iStar jStar ideal α β γ
      { s with alice := s.alice ++ [sl1] }
      { ds with st := { ds.st with alice := ds.st.alice ++ [sl2] } } := by
  have hbad1 := hr.notBad1
  simp only [ddhCplBad1, Bool.or_eq_false_iff] at hbad1
  refine ⟨br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ q s hr.inv1 _ _ h1m,
    ddhAuthInv_pres F S _ q ds hr.inv2 _ _ h2m, hr.notAborted, ?_,
    ddhCpl_bad2_step hr.inv2 hr.notAborted hr.notBad2 h2m hr.notAborted rfl,
    hr.corruptedAlice, hr.corruptedBob, hr.tested, hr.testRole, hr.testIdx,
    by simp [hr.aliceLen], hr.bobLen, fun k hk1 hk2 => ?_, fun k hk1 hk2 hne => ?_,
    fun k hk1 hk2 heq => ?_, hr.bobAt, hr.bobNe, hr.bobEq,
    fun h => by simpa using Nat.lt_succ_of_lt (hr.aliceUsedWBound h), hr.bobUsedWBound⟩
  · simp only [ddhCplBad1, Bool.or_eq_false_iff]
    refine ⟨⟨ddhCpl_bad1_test_step hr.inv1 hbad1.1.1 h1m rfl, ?_⟩, hbad1.2⟩
    by_cases hlt : iStar < s.alice.length
    · rw [List.getElem?_append_left hlt]
      exact hbad1.1.2
    · by_cases heq : s.alice.length = iStar
      · rw [List.getElem?_append_right (by omega)]
        simp [heq, hrev]
      · rw [List.getElem?_eq_none (by simp; omega)]
  · by_cases hklt : k < s.alice.length
    · simp only [List.getElem_append_left hklt, List.getElem_append_left (hr.aliceLen ▸ hklt)]
      exact hr.aliceAt k hklt (hr.aliceLen ▸ hklt)
    · have hkeq : k = s.alice.length := by
        simp only [List.length_append, List.length_singleton] at hk1
        omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hr.aliceLen), hr.aliceLen, Nat.sub_self,
        List.getElem_cons_zero]
      exact ⟨hslot.msg1, hslot.msg2, hslot.share1, hslot.share2, hslot.phase, hslot.revealed,
        fun _ => hslot.sessionKey rfl⟩
  · by_cases hklt : k < s.alice.length
    · simp only [List.getElem_append_left hklt, List.getElem_append_left (hr.aliceLen ▸ hklt)]
      exact hr.aliceNe k hklt (hr.aliceLen ▸ hklt) hne
    · have hkeq : k = s.alice.length := by
        simp only [List.length_append, List.length_singleton] at hk1
        omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hr.aliceLen), hr.aliceLen, Nat.sub_self,
        List.getElem_cons_zero]
      exact hneNew hne
  · by_cases hklt : k < s.alice.length
    · simp only [List.getElem_append_left hklt, List.getElem_append_left (hr.aliceLen ▸ hklt)]
      exact hr.aliceEq k hklt (hr.aliceLen ▸ hklt) heq
    · have hkeq : k = s.alice.length := by
        simp only [List.length_append, List.length_singleton] at hk1
        omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hr.aliceLen), hr.aliceLen, Nat.sub_self,
        List.getElem_cons_zero]
      obtain ⟨heph, hrun⟩ := heqNew heq
      have hAUWf : ds.aliceUsedW = false :=
        Bool.eq_false_iff.mpr fun h => absurd (hr.aliceUsedWBound h) (by omega)
      exact ⟨heph, fun hfin _ => absurd (hrun.symm.trans hfin) (by decide),
        fun h => absurd (hAUWf.symm.trans h) (by decide)⟩

private theorem ddhCpl_step_send_bob {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q : BR93Op × List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) {a : List Bool} {sl1 sl2 : BR93Slot}
    {newW : Bool} (hNewW : newW = true → s.bob.length = jStar)
    (h1m : (a, { s with bob := s.bob ++ [sl1] }) ∈
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support)
    (h2m : (a, { ds with
        st := { ds.st with bob := ds.st.bob ++ [sl2] }
        bobUsedW := ds.bobUsedW || newW }) ∈
      (ProbComp.eval (ddhSimHandler F S
        (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds)).support)
    (hrev : sl1.revealed = false) (hslot : DDHCplSlotRel newW sl1 sl2)
    (hneNew : s.bob.length ≠ jStar →
      sl1.share2 = F.smul (d, ofBits sl2.ephState, F.encode d (F.generator d)))
    (heqNew : s.bob.length = jStar →
      (sl1.share1 = F.encode d (α • F.generator d) →
        newW = true ∧
        sl2.sessionKey = F.encode d ((if ideal then γ else α * β) • F.generator d) ∧
        sl1.sessionKey = F.encode d ((α * β) • F.generator d)) ∧
      (newW = true → sl1.share1 = F.encode d (α • F.generator d))) :
    DDHCplRel F d iStar jStar ideal α β γ
      { s with bob := s.bob ++ [sl1] }
      { ds with
          st := { ds.st with bob := ds.st.bob ++ [sl2] }
          bobUsedW := ds.bobUsedW || newW } := by
  have hbad1 := hr.notBad1
  simp only [ddhCplBad1, Bool.or_eq_false_iff] at hbad1
  refine ⟨br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ q s hr.inv1 _ _ h1m,
    ddhAuthInv_pres F S _ q ds hr.inv2 _ _ h2m, hr.notAborted, ?_,
    ddhCpl_bad2_step hr.inv2 hr.notAborted hr.notBad2 h2m hr.notAborted rfl,
    hr.corruptedAlice, hr.corruptedBob, hr.tested, hr.testRole, hr.testIdx,
    hr.aliceLen, by simp [hr.bobLen], hr.aliceAt, hr.aliceNe, hr.aliceEq,
    fun k hk1 hk2 => ?_, fun k hk1 hk2 hne => ?_, fun k hk1 hk2 heq => ?_,
    hr.aliceUsedWBound, fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · simpa using Nat.lt_succ_of_lt (hr.bobUsedWBound h)
      · simp [hNewW h]⟩
  · simp only [ddhCplBad1, Bool.or_eq_false_iff]
    refine ⟨⟨ddhCpl_bad1_test_step hr.inv1 hbad1.1.1 h1m rfl, hbad1.1.2⟩, ?_⟩
    by_cases hlt : jStar < s.bob.length
    · rw [List.getElem?_append_left hlt]
      exact hbad1.2
    · by_cases heq : s.bob.length = jStar
      · rw [List.getElem?_append_right (by omega)]
        simp [heq, hrev]
      · rw [List.getElem?_eq_none (by simp; omega)]
  · by_cases hklt : k < s.bob.length
    · simp only [List.getElem_append_left hklt, List.getElem_append_left (hr.bobLen ▸ hklt)]
      have hOld := hr.bobAt k hklt (hr.bobLen ▸ hklt)
      refine ⟨hOld.msg1, hOld.msg2, hOld.share1, hOld.share2, hOld.phase, hOld.revealed,
        fun h => hOld.sessionKey (by cases hnw : newW <;> simp_all)⟩
    · have hkeq : k = s.bob.length := by
        simp only [List.length_append, List.length_singleton] at hk1
        omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hr.bobLen), hr.bobLen, Nat.sub_self,
        List.getElem_cons_zero]
      refine ⟨hslot.msg1, hslot.msg2, hslot.share1, hslot.share2, hslot.phase, hslot.revealed,
        fun h => hslot.sessionKey (by
          by_cases hnw : newW = true
          · simp [← hr.bobLen, hNewW hnw, hnw] at h
          · exact Bool.eq_false_iff.mpr hnw)⟩
  · by_cases hklt : k < s.bob.length
    · simp only [List.getElem_append_left hklt, List.getElem_append_left (hr.bobLen ▸ hklt)]
      exact hr.bobNe k hklt (hr.bobLen ▸ hklt) hne
    · have hkeq : k = s.bob.length := by
        simp only [List.length_append, List.length_singleton] at hk1
        omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hr.bobLen), hr.bobLen, Nat.sub_self,
        List.getElem_cons_zero]
      exact hneNew hne
  · by_cases hklt : k < s.bob.length
    · simp only [List.getElem_append_left hklt, List.getElem_append_left (hr.bobLen ▸ hklt)]
      have hnwF : newW = false := Bool.eq_false_iff.mpr fun h => absurd (hNewW h) (by omega)
      simpa only [hnwF, Bool.or_false] using hr.bobEq k hklt (hr.bobLen ▸ hklt) heq
    · have hkeq : k = s.bob.length := by
        simp only [List.length_append, List.length_singleton] at hk1
        omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hr.bobLen), hr.bobLen, Nat.sub_self,
        List.getElem_cons_zero]
      have hBUWf : ds.bobUsedW = false :=
        Bool.eq_false_iff.mpr fun h => absurd (hr.bobUsedWBound h) (by omega)
      simpa only [hBUWf, Bool.false_or] using heqNew heq

private theorem mem_support_of_eq_pure {α : Type*} {p : PMF α} {a : α} (h : p = PMF.pure a) :
    a ∈ p.support := by simp [h]

private theorem ddhCpl_step_sendInit {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {req : List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.sendInit, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  have hna : ds.aborted ≠ true := by simp [hr.notAborted]
  let sh (e : ℕ) := F.smul (d, e, F.encode d (F.generator d))
  let slA (ep sh1 sig : List Bool) : BR93Slot :=
    ⟨ep, encSignedShareMsg ⟨sh1, sig⟩, [], sh1, [], .running, [], false⟩
  by_cases hi : s.alice.length = iStar
  · exact ddhCpl_couple_map
      (ProbComp.eval (S.sign skA (encSignedDHAuthPayload (.init pkA pkB ctx.uWord))))
      (fun sig => encSignedShareMsg ⟨ctx.uWord, sig⟩)
      (fun sig => { s with alice := s.alice ++ [slA (encNat α.val) ctx.uWord sig] })
      (fun sig => { ds with st := { ds.st with alice := ds.st.alice ++ [slA [] ctx.uWord sig] } })
      (by simp only [simPreChallenger, hi, beq_self_eq_true, ↓reduceIte, PMF.pure_map,
        PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, ctx, ddhCplCtx, slA])
      (by rw [ddhSimHandler, ite_eq_right hna]
          simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, hr.aliceLen.symm.trans hi,
            beq_self_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, ctx, ddhCplCtx, PMF.map,
            Function.comp_def, slA])
      fun sig _ h1m h2m => ddhCpl_step_send_alice hr h1m h2m rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ (fun h => (h hi).elim) fun _ => ⟨rfl, rfl⟩
  · exact ddhCpl_couple_bind_map (ProbComp.eval (F.sampleExp n d))
      (fun e => ProbComp.eval (S.sign skA (encSignedDHAuthPayload (.init pkA pkB (sh e)))))
      (fun e sig => encSignedShareMsg ⟨sh e, sig⟩)
      (fun e sig => { s with alice := s.alice ++ [slA (encNat e) (sh e) sig] })
      (fun e sig => { ds with
        st := { ds.st with alice := ds.st.alice ++ [slA (encNat e) (sh e) sig] } })
      (by simp only [simPreChallenger, beq_false_of_ne hi, Bool.false_eq_true, ↓reduceIte,
        sh, slA])
      (by rw [ddhSimHandler, ite_eq_right hna]
          simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, beq_false_of_ne (hr.aliceLen ▸ hi),
            Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, ddhCplCtx, PMF.map,
            Function.comp_def, sh, slA])
      fun e _ sig _ h1m h2m => ddhCpl_step_send_alice hr h1m h2m rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ (fun _ => ⟨rfl, by simp only [slA, sh,
          show ofBits (encNat e) = e from Decoder.nat.decode_enc e]⟩) fun heq => (hi heq).elim

private theorem ddhCpl_step_sendRespond {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {req : List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.sendRespond, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  have hna : ds.aborted ≠ true := by simp [hr.notAborted]
  let sh (e : ℕ) := F.smul (d, e, F.encode d (F.generator d))
  set w := decSignedShareMsg.decode req with hw
  let slB (ep sh2 sk sig : List Bool) : BR93Slot :=
    ⟨ep, req, encSignedShareMsg ⟨sh2, sig⟩, w.share, sh2, .finished, sk, false⟩
  have hAnyW := ddhCpl_any_eq hr.aliceLen (fun a => a.share1 == w.share)
    (fun a => a.share1 == w.share) fun k h1 h2 => by simp [(hr.aliceAt k h1 h2).share1]
  by_cases hok : (encSignedShareMsg w == req && S.verify pkA
      (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
      (s.alice.any fun a => a.share1 == w.share)) = true
  · simp only [Bool.and_eq_true] at hok
    have hok2 : (encSignedShareMsg w == req && S.verify pkA (encSignedDHAuthPayload
        (.init pkA pkB w.share)) w.sig && (ds.st.alice.any fun a => a.share1 == w.share)) =
        true := by simp only [Bool.and_eq_true, hok.1.1, hok.1.2, ← hAnyW, hok.2, and_self]
    by_cases hj : s.bob.length = jStar
    · obtain ⟨hKM, hEqU, hUW⟩ := ddhCpl_target_key_spec hr true (fun a => a.share1 == w.share)
        w.share (hAnyW ▸ hok.2) fun _ h => beq_iff_eq.mp h
      simp only [↓reduceIte] at hKM hEqU hUW
      let key2 := if w.share == ctx.uWord then ctx.wWord else match ds.st.alice.zipIdx.find?
          fun p => p.1.share1 == w.share && p.2 != iStar with
        | some p => F.smul (d, ofBits p.1.ephState, ctx.vWord) | none => []
      exact ddhCpl_couple_map
        (ProbComp.eval (S.sign skB (encSignedDHAuthPayload (.respond pkA pkB w.share ctx.vWord))))
        (fun sig => encRespondReply ⟨encSignedShareMsg ⟨ctx.vWord, sig⟩, true⟩)
        (fun sig => { s with
          bob := s.bob ++ [slB [] ctx.vWord (F.smul (d, β.val, w.share)) sig] })
        (fun sig => { ds with st := { ds.st with bob := ds.st.bob ++ [slB [] ctx.vWord key2 sig] }
                              bobUsedW := ds.bobUsedW || (w.share == ctx.uWord) })
        (by simp only [simPreChallenger, ← hw, hok.1.1, hok.1.2, Bool.and_self, ↓reduceIte,
          hok.2, Bool.not_true, Bool.false_eq_true, hj, beq_self_eq_true, PMF.pure_map,
          PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, ctx, ddhCplCtx, slB])
        (by rw [ddhSimHandler, ite_eq_right hna]
            simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, ← hw, ctx, ddhCplCtx, hok2,
              hr.bobLen.symm.trans hj, beq_self_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.map, Function.comp_def, key2, slB]
            rfl)
        fun sig _ h1m h2m => ddhCpl_step_send_bob hr (fun _ => hj) h1m h2m rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hKM⟩ (fun hne => (hne hj).elim) fun _ => ⟨hEqU, hUW⟩
    · exact ddhCpl_couple_bind_map (ProbComp.eval (F.sampleExp n d))
        (fun e => ProbComp.eval (S.sign skB
          (encSignedDHAuthPayload (.respond pkA pkB w.share (sh e)))))
        (fun e sig => encRespondReply ⟨encSignedShareMsg ⟨sh e, sig⟩, true⟩)
        (fun e sig => { s with bob := s.bob ++ [slB [] (sh e) (F.smul (d, e, w.share)) sig] })
        (fun e sig => { ds with
          st := { ds.st with
            bob := ds.st.bob ++ [slB (encNat e) (sh e) (F.smul (d, e, w.share)) sig] }
          bobUsedW := ds.bobUsedW || false })
        (by simp only [simPreChallenger, ← hw, hok.1.1, hok.1.2, Bool.and_self, ↓reduceIte,
          hok.2, Bool.not_true, Bool.false_eq_true, beq_false_of_ne hj, sh, slB])
        (by rw [ddhSimHandler, ite_eq_right hna]
            simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, ← hw, ddhCplCtx, hok2,
              beq_false_of_ne (hr.bobLen ▸ hj), Bool.false_eq_true, Bool.or_false,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, sh, slB])
        fun e _ sig _ h1m h2m => ddhCpl_step_send_bob hr (newW := false) (fun h => by cases h)
          h1m h2m rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ (fun _ => by simp only [slB,
            sh, show ofBits (encNat e) = e from Decoder.nat.decode_enc e]) fun h => (hj h).elim
  · exact ddhCpl_pure_step (encRespondReply ⟨[], false⟩) s ds
      (by simp only [simPreChallenger, ← hw]
          split_ifs <;> grind)
      (by rw [ddhSimHandler, ite_eq_right hna]
          simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, ← hw, ddhCplCtx,
            ite_eq_right (by simpa only [hAnyW] using hok), ProbComp.eval_pure]) hr

private theorem ddhCpl_step_finish_alice {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {req : List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds)
    (hlt : (decBR93FinishReq.decode req).sessionIdx < s.alice.length)
    (hrun : s.alice[(decBR93FinishReq.decode req).sessionIdx].phase = .running)
    {key2 : List Bool} {newW : Bool}
    (hNewW : newW = true → (decBR93FinishReq.decode req).sessionIdx = iStar)
    (h1ok : let f := decBR93FinishReq.decode req
      let w1 := decSignedShareMsg.decode s.alice[f.sessionIdx].msg1
      let w2 := decSignedShareMsg.decode f.message
      encSignedShareMsg w2 = f.message ∧
      S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig = true ∧
      (s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) = true)
    (h2spec : let f := decBR93FinishReq.decode req
      let w1 := decSignedShareMsg.decode s.alice[f.sessionIdx].msg1
      let w2 := decSignedShareMsg.decode f.message
      let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
      (if f.sessionIdx == iStar then
        if w2.share == ctx.vWord then ctx.wWord else match ds.st.bob.zipIdx.find?
          fun p => p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != jStar with
          | some p => F.smul (d, ofBits p.1.ephState, ctx.uWord) | none => []
       else F.smul (d, ofBits (ds.st.alice[f.sessionIdx]'(hr.aliceLen ▸ hlt)).ephState, w2.share)) =
         key2 ∧
      (f.sessionIdx == iStar && w2.share == ctx.vWord) = newW)
    (hKey : let f := decBR93FinishReq.decode req
      newW = false →
      F.smul (d, ofBits s.alice[f.sessionIdx].ephState, (decSignedShareMsg.decode f.message).share)
        = key2)
    (heqNew : let f := decBR93FinishReq.decode req
      let sh2 := (decSignedShareMsg.decode f.message).share
      f.sessionIdx = iStar →
      (sh2 = F.encode d (β • F.generator d) →
        newW = true ∧
        key2 = F.encode d ((if ideal then γ else α * β) • F.generator d) ∧
        F.smul (d, ofBits s.alice[f.sessionIdx].ephState, sh2) =
          F.encode d ((α * β) • F.generator d)) ∧
      (newW = true → sh2 = F.encode d (β • F.generator d))) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.sendFinish, req) s ds := by
  set f := decBR93FinishReq.decode req with hf
  set w1 := decSignedShareMsg.decode s.alice[f.sessionIdx].msg1 with hw1
  set w2 := decSignedShareMsg.decode f.message with hw2
  set key1 := F.smul (d, ofBits s.alice[f.sessionIdx].ephState, w2.share)
  simp only [← hf, ← hw1, ← hw2] at hrun h1ok h2spec hKey heqNew
  have hlt2 : f.sessionIdx < ds.st.alice.length := hr.aliceLen ▸ hlt
  have hSl := hr.aliceAt f.sessionIdx hlt hlt2
  have hAnyB := ddhCpl_any_eq hr.bobLen (fun b => b.share1 == w1.share && b.share2 == w2.share)
    (fun b => b.share1 == w1.share && b.share2 == w2.share)
    fun k h1 h2 => by simp [(hr.bobAt k h1 h2).share1, (hr.bobAt k h1 h2).share2]
  have h1eq : simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) (.sendFinish, req) s =
      PMF.pure (encBool true, s.finishSlot f.sessionIdx s.alice[f.sessionIdx]
        f.message w2.share key1) := by
    simp only [simPreChallenger, simBR93Challenger, ← hf, List.getElem?_eq_getElem hlt]
    rw [show (s.alice[f.sessionIdx].phase == .running) = true by simp [hrun], ite_eq_left rfl,
      ← hw1, ← hw2, show (encSignedShareMsg w2 == f.message &&
        S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig) = true by
        simp only [h1ok.1, h1ok.2.1, beq_self_eq_true, Bool.and_self], ite_eq_left rfl]
    simp only [h1ok.2.2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, key1]
  have h2eq : ProbComp.eval (ddhSimHandler F S
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) (.sendFinish, req) ds) =
      PMF.pure (encBool true, { ds with
        st := ds.st.finishSlot f.sessionIdx (ds.st.alice[f.sessionIdx]'hlt2) f.message w2.share key2
        aliceUsedW := ds.aliceUsedW || newW }) := by
    have hna : ds.aborted ≠ true := by simp [hr.notAborted]
    rw [ddhSimHandler, ite_eq_right hna]
    simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, ← hf, List.getElem?_eq_getElem hlt2,
      ← hSl.phase, hrun, beq_self_eq_true, ← hSl.msg1, ← hw1, ← hw2, ddhCplCtx,
      show (encSignedShareMsg w2 == f.message &&
        S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig &&
        (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true by
        simp only [Bool.and_eq_true, beq_iff_eq, h1ok.1, h1ok.2.1, ← hAnyB, h1ok.2.2, and_self]]
    rw [← h2spec.1, ← h2spec.2]
    by_cases hi : (f.sessionIdx == iStar) = true
    · simp only [hi, ↓reduceIte, ProbComp.eval_pure, Bool.true_and, ddhCplCtx]
      rfl
    · simp only [Bool.eq_false_iff.mpr hi, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        Bool.false_and, Bool.or_false, ddhCplCtx]
  have h1m := mem_support_of_eq_pure h1eq
  have h2m := mem_support_of_eq_pure h2eq
  have hbad1 := hr.notBad1
  simp only [ddhCplBad1, Bool.or_eq_false_iff] at hbad1
  have hrevF : s.alice[f.sessionIdx].revealed = false := Bool.eq_false_iff.mpr fun hc =>
    absurd (hrun.symm.trans ((hr.inv1.2.1 _ (List.getElem_mem hlt)).2.1 hc)) (by decide)
  have hAUWf : f.sessionIdx = iStar → ds.aliceUsedW = false := fun hi =>
    Bool.eq_false_iff.mpr fun hu =>
      absurd (hrun.symm.trans ((hr.aliceEq f.sessionIdx hlt hlt2 hi).2.2 hu).1) (by decide)
  refine ddhCpl_pure_step (encBool true) _ _ h1eq h2eq
    ⟨br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ (.sendFinish, req) s
      hr.inv1 _ _ h1m, ddhAuthInv_pres F S _ (.sendFinish, req) ds hr.inv2 _ _ h2m, hr.notAborted,
      ?_, ddhCpl_bad2_step hr.inv2 hr.notAborted hr.notBad2 h2m hr.notAborted rfl,
      hr.corruptedAlice, hr.corruptedBob, hr.tested, hr.testRole, hr.testIdx,
      by simp [BR93State.finishSlot, hr.aliceLen], hr.bobLen,
      fun k hk1 hk2 => ?_, fun k hk1 hk2 hne => ?_, fun k hk1 hk2 heq => ?_,
      hr.bobAt, hr.bobNe, hr.bobEq, fun h => by
        simp only [BR93State.finishSlot, List.length_set]
        rcases Bool.or_eq_true _ _ |>.mp h with h | h
        · exact hr.aliceUsedWBound h
        · exact hNewW h ▸ hlt, hr.bobUsedWBound⟩
  · simp only [ddhCplBad1, Bool.or_eq_false_iff]
    refine ⟨⟨ddhCpl_bad1_test_step hr.inv1 hbad1.1.1 h1m rfl, ?_⟩, hbad1.2⟩
    by_cases hi : f.sessionIdx = iStar
    · rw [BR93State.finishSlot, ← hi, List.getElem?_set_self hlt]
      simp [hrevF]
    · simp only [BR93State.finishSlot, List.getElem?_set_ne hi]
      exact hbad1.1.2
  · simp only [BR93State.finishSlot, List.length_set] at hk1 hk2
    by_cases hki : k = f.sessionIdx
    · rcases hki with rfl
      simp only [BR93State.finishSlot, List.getElem_set_self]
      have hOld := hr.aliceAt f.sessionIdx hk1 hk2
      refine ⟨hOld.msg1, rfl, hOld.share1, rfl, rfl, hOld.revealed, fun h => hKey ?_⟩
      by_cases hnw : newW = true
      · simp [hNewW hnw, hnw] at h
      · exact Bool.eq_false_iff.mpr hnw
    · simp only [BR93State.finishSlot, List.getElem_set_ne (Ne.symm hki)]
      have hOld := hr.aliceAt k hk1 hk2
      refine ⟨hOld.msg1, hOld.msg2, hOld.share1, hOld.share2, hOld.phase, hOld.revealed,
        fun h => hOld.sessionKey (by cases hnw : newW <;> simp_all)⟩
  · simp only [BR93State.finishSlot, List.length_set] at hk1 hk2
    by_cases hki : k = f.sessionIdx
    · rcases hki with rfl
      simpa only [BR93State.finishSlot, List.getElem_set_self] using hr.aliceNe _ hk1 hk2 hne
    · simpa only [BR93State.finishSlot, List.getElem_set_ne (Ne.symm hki)] using
        hr.aliceNe k hk1 hk2 hne
  · simp only [BR93State.finishSlot, List.length_set] at hk1 hk2
    by_cases hki : k = f.sessionIdx
    · rcases hki with rfl
      simp only [BR93State.finishSlot, List.getElem_set_self, hAUWf heq, Bool.false_or]
      obtain ⟨hA, hB⟩ := heqNew heq
      exact ⟨(hr.aliceEq _ hk1 hk2 heq).1, fun _ hV => hA hV, fun hu => ⟨trivial, hB hu⟩⟩
    · simp only [BR93State.finishSlot, List.getElem_set_ne (Ne.symm hki)]
      have hnwF : newW = false := Bool.eq_false_iff.mpr fun h => hki (heq.trans (hNewW h).symm)
      simpa only [hnwF, Bool.or_false] using hr.aliceEq k hk1 hk2 heq

private theorem ddhCpl_getSlot_rel {F : PrimeOrderGroupFamily} {d : F.Desc} {iStar jStar : ℕ}
    {ideal : Bool} {α β γ : ZMod (F.order d)} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) (role : Role) (idx : ℕ)
    (hlt : idx < (s.slots role).length) :
    ∃ hlt2 : idx < (ds.st.slots role).length,
      s.getSlot role idx = some (s.slots role)[idx] ∧
      ds.st.getSlot role idx = some (ds.st.slots role)[idx] ∧
      DDHCplSlotRel (if role == .left then idx == iStar && ds.aliceUsedW
        else idx == jStar && ds.bobUsedW) (s.slots role)[idx] (ds.st.slots role)[idx] := by
  have hLen : (s.slots role).length = (ds.st.slots role).length := by
    cases role <;> simp [BR93State.slots, hr.aliceLen, hr.bobLen]
  refine ⟨hLen ▸ hlt, by simp [BR93State.getSlot, List.getElem?_eq_getElem hlt],
    by simp [BR93State.getSlot, List.getElem?_eq_getElem (hLen ▸ hlt)], ?_⟩
  cases role
  · exact hr.aliceAt idx hlt (hLen ▸ hlt)
  · exact hr.bobAt idx hlt (hLen ▸ hlt)

private theorem ddhCpl_getSlot_opt_rel {F : PrimeOrderGroupFamily} {d : F.Desc}
    {iStar jStar : ℕ} {ideal : Bool} {α β γ : ZMod (F.order d)} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) (target : Role) (idx : ℕ) :
    ((s.slots target)[idx]? = none ∧ (ds.st.slots target)[idx]? = none) ∨
    ∃ a b, (s.slots target)[idx]? = some a ∧ (ds.st.slots target)[idx]? = some b ∧
      a.share1 = b.share1 ∧ a.share2 = b.share2 ∧ a.phase = b.phase := by
  have hLen : (s.slots target).length = (ds.st.slots target).length := by
    cases target <;> simp [BR93State.slots, hr.aliceLen, hr.bobLen]
  by_cases hlt : idx < (s.slots target).length
  · obtain ⟨hlt2, _, _, h⟩ := ddhCpl_getSlot_rel hr target idx hlt
    exact Or.inr ⟨_, _, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2,
      h.share1, h.share2, h.phase⟩
  · exact Or.inl ⟨List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      List.getElem?_eq_none (Nat.le_of_not_lt (hLen ▸ hlt))⟩

private theorem ddhCpl_abortCond_eq (role : Role) (idx iStar jStar : ℕ) (a b : Bool) :
    ((role == .left && idx == iStar && a) || (role == .right && idx == jStar && b)) =
    (if role == .left then idx == iStar && a else idx == jStar && b) := by
  cases role <;> simp

private theorem ddhCpl_setSlot_rev_eq (s : BR93State) (role target : Role) {idx : ℕ}
    (hlt : idx < (s.slots role).length) (k : ℕ)
    (hk : k < ((s.setSlot role idx { (s.slots role)[idx] with revealed := true }).slots
      target).length) :
    ∃ hk' : k < (s.slots target).length,
      ((s.setSlot role idx { (s.slots role)[idx] with revealed := true }).slots target)[k] =
        if target == role && k == idx then { (s.slots target)[k] with revealed := true }
        else (s.slots target)[k] := by
  cases role <;> cases target <;>
    simp only [BR93State.setSlot, BR93State.slots, beq_self_eq_true, ↓reduceIte,
      show (Role.right == .left) = false from rfl, show (Role.left == .right) = false from rfl,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, List.length_set] at hk ⊢
  · refine ⟨hk, ?_⟩
    by_cases hki : k = idx
    · subst hki
      simp [List.getElem_set_self]
    · simp [List.getElem_set_ne (Ne.symm hki), beq_false_of_ne hki]
  · exact ⟨hk, trivial⟩
  · exact ⟨hk, trivial⟩
  · refine ⟨hk, ?_⟩
    by_cases hki : k = idx
    · subst hki
      simp [List.getElem_set_self]
    · simp [List.getElem_set_ne (Ne.symm hki), beq_false_of_ne hki]

private theorem ddhCpl_slotRel_of_rev {s s2 : BR93State} (role target : Role) {idx : ℕ}
    (hlt1 : idx < (s.slots role).length) (hlt2 : idx < (s2.slots role).length)
    {ig : Bool} (k : ℕ)
    (hk1 : k < ((s.setSlot role idx { (s.slots role)[idx] with revealed := true }).slots
      target).length)
    (hk2 : k < ((s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).slots
      target).length)
    (hOld : ∀ (h1 : k < (s.slots target).length) (h2 : k < (s2.slots target).length),
      DDHCplSlotRel ig (s.slots target)[k] (s2.slots target)[k]) :
    DDHCplSlotRel ig
      ((s.setSlot role idx { (s.slots role)[idx] with revealed := true }).slots target)[k]
      ((s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).slots target)[k] := by
  obtain ⟨h1', e1⟩ := ddhCpl_setSlot_rev_eq s role target hlt1 k hk1
  obtain ⟨h2', e2⟩ := ddhCpl_setSlot_rev_eq s2 role target hlt2 k hk2
  have h := hOld h1' h2'
  rw [e1, e2]
  split_ifs
  · exact ⟨h.msg1, h.msg2, h.share1, h.share2, h.phase, rfl, h.sessionKey⟩
  · exact h

private theorem ddhCpl_setSlot_rev_fields (s : BR93State) (role target : Role) {idx : ℕ}
    (hlt : idx < (s.slots role).length) (k : ℕ)
    (hk : k < ((s.setSlot role idx { (s.slots role)[idx] with revealed := true }).slots
      target).length) :
    ∃ hk' : k < (s.slots target).length,
      let x := ((s.setSlot role idx { (s.slots role)[idx] with revealed := true }).slots target)[k]
      let y := (s.slots target)[k]
      x.ephState = y.ephState ∧ x.share1 = y.share1 ∧ x.share2 = y.share2 ∧
      x.phase = y.phase ∧ x.sessionKey = y.sessionKey := by
  obtain ⟨hk', he⟩ := ddhCpl_setSlot_rev_eq s role target hlt k hk
  refine ⟨hk', ?_⟩
  dsimp only
  rw [he]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ddhCpl_isTargetPair_eq_of_rel {F : PrimeOrderGroupFamily} {d : F.Desc}
    {iStar jStar : ℕ} {ideal : Bool} {α β γ : ZMod (F.order d)} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) :
    (∀ t tr ti, isTargetPair iStar jStar { s with tested := t, testRole := tr, testIdx := ti } =
      isTargetPair iStar jStar { ds.st with tested := t, testRole := tr, testIdx := ti }) ∧
    isTargetPair iStar jStar s = isTargetPair iStar jStar ds.st :=
  ⟨fun _ _ _ => ddhCpl_isTargetPair_eq rfl rfl rfl hr.aliceLen hr.bobLen
      (fun k h1 h2 => ⟨(hr.aliceAt k h1 h2).share1, (hr.aliceAt k h1 h2).share2⟩)
      (fun k h1 h2 => ⟨(hr.bobAt k h1 h2).share1, (hr.bobAt k h1 h2).share2⟩),
    ddhCpl_isTargetPair_eq hr.tested hr.testRole hr.testIdx hr.aliceLen hr.bobLen
      (fun k h1 h2 => ⟨(hr.aliceAt k h1 h2).share1, (hr.aliceAt k h1 h2).share2⟩)
      (fun k h1 h2 => ⟨(hr.bobAt k h1 h2).share1, (hr.bobAt k h1 h2).share2⟩)⟩

private theorem ddhCpl_setSlot_rev_alice_pair {s s2 : BR93State} (role : Role) {idx : ℕ}
    (hlt1 : idx < (s.slots role).length) (hlt2 : idx < (s2.slots role).length) (k : ℕ)
    (hk1 : k < (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).alice.length)
    (hk2 : k < (s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).alice.length) :
    ∃ (h1' : k < s.alice.length) (h2' : k < s2.alice.length),
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).alice[k].ephState =
        s.alice[k].ephState ∧
      (s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).alice[k].ephState =
        s2.alice[k].ephState ∧
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).alice[k].share1 =
        s.alice[k].share1 ∧
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).alice[k].share2 =
        s.alice[k].share2 ∧
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).alice[k].phase =
        s.alice[k].phase ∧
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).alice[k].sessionKey =
        s.alice[k].sessionKey ∧
      (s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).alice[k].sessionKey =
        s2.alice[k].sessionKey := by
  obtain ⟨h1', e1, s1, s2', ph, sk1⟩ := ddhCpl_setSlot_rev_fields s role .left hlt1 k hk1
  obtain ⟨h2', e2, _, _, _, sk2⟩ := ddhCpl_setSlot_rev_fields s2 role .left hlt2 k hk2
  exact ⟨h1', h2', e1, e2, s1, s2', ph, sk1, sk2⟩

private theorem ddhCpl_setSlot_rev_bob_pair {s s2 : BR93State} (role : Role) {idx : ℕ}
    (hlt1 : idx < (s.slots role).length) (hlt2 : idx < (s2.slots role).length) (k : ℕ)
    (hk1 : k < (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).bob.length)
    (hk2 : k < (s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).bob.length) :
    ∃ (h1' : k < s.bob.length) (h2' : k < s2.bob.length),
      (s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).bob[k].ephState =
        s2.bob[k].ephState ∧
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).bob[k].share1 =
        s.bob[k].share1 ∧
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).bob[k].share2 =
        s.bob[k].share2 ∧
      (s.setSlot role idx { (s.slots role)[idx] with revealed := true }).bob[k].sessionKey =
        s.bob[k].sessionKey ∧
      (s2.setSlot role idx { (s2.slots role)[idx] with revealed := true }).bob[k].sessionKey =
        s2.bob[k].sessionKey := by
  obtain ⟨h1', _, s1, s2', _, sk1⟩ := ddhCpl_setSlot_rev_fields s role .right hlt1 k hk1
  obtain ⟨h2', e2, _, _, _, sk2⟩ := ddhCpl_setSlot_rev_fields s2 role .right hlt2 k hk2
  exact ⟨h1', h2', e2, s1, s2', sk1, sk2⟩

private theorem ddhCpl_bad1_setSlot_rev (s : BR93State) (role : Role) {idx : ℕ}
    (hlt : idx < (s.slots role).length) (u v : List Bool) (iStar jStar : ℕ) :
    ddhCplBad1 u v iStar jStar (s.setSlot role idx { (s.slots role)[idx] with revealed := true }) =
      (ddhCplBad1 u v iStar jStar s ||
        (((role == .left && idx == iStar) || (role == .right && idx == jStar)) &&
          (s.slots role)[idx].share1 == u && (s.slots role)[idx].share2 == v)) := by
  let s' := s.setSlot role idx { (s.slots role)[idx] with revealed := true }
  have htp : isTargetPair iStar jStar s' = isTargetPair iStar jStar s :=
    ddhCpl_isTargetPair_eq (by cases role <;> rfl) (by cases role <;> rfl)
      (by cases role <;> rfl) (by cases role <;> simp [s', BR93State.setSlot])
      (by cases role <;> simp [s', BR93State.setSlot])
      (fun k h1 _ => by
        obtain ⟨_, _, s1, s2, _⟩ := ddhCpl_setSlot_rev_fields s role .left hlt k h1
        exact ⟨s1, s2⟩)
      (fun k h1 _ => by
        obtain ⟨_, _, s1, s2, _⟩ := ddhCpl_setSlot_rev_fields s role .right hlt k h1
        exact ⟨s1, s2⟩)
  change ddhCplBad1 u v iStar jStar s' = _
  rw [ddhCplBad1, ddhCplBad1, htp, show s'.tested = s.tested by cases role <;> rfl]
  cases role with
  | left =>
    have hlt' : idx < s.alice.length := hlt
    simp only [s', BR93State.setSlot, BR93State.slots, beq_self_eq_true,
      show (Role.left == .right) = false from rfl, ↓reduceIte, Bool.true_and, Bool.false_and,
      Bool.or_false]
    by_cases h : idx = iStar
    · subst h
      simp only [List.getElem?_set_self hlt', List.getElem?_eq_getElem hlt', beq_self_eq_true,
        Bool.true_and]
      cases s.alice[idx].revealed <;> cases (s.alice[idx].share1 == u) <;>
        cases (s.alice[idx].share2 == v) <;> simp
    · simp [List.getElem?_set_ne h, beq_false_of_ne h]
  | right =>
    have hlt' : idx < s.bob.length := hlt
    simp only [s', BR93State.setSlot, BR93State.slots, beq_self_eq_true,
      show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      Bool.false_and, Bool.false_or]
    by_cases h : idx = jStar
    · subst h
      simp only [List.getElem?_set_self hlt', List.getElem?_eq_getElem hlt', beq_self_eq_true,
        Bool.true_and]
      cases s.bob[idx].revealed <;> cases (s.bob[idx].share1 == u) <;>
        cases (s.bob[idx].share2 == v) <;> simp
    · simp [List.getElem?_set_ne h, beq_false_of_ne h]

private theorem ddhCpl_dead_step {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {q : BR93Op × List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds)
    (h1 : ∀ a' s', (a', s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support →
      ddhCplBad1 (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d)) iStar jStar
        s' = true)
    (h2 : ∀ a' ds', (a', ds') ∈ (ProbComp.eval (ddhSimHandler F S
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds)).support →
      ddhCplBad2 iStar jStar ds' = true) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ q s ds :=
  Or.inr ⟨fun a' s' hm => ⟨br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
      q s hr.inv1 a' s' hm, h1 a' s' hm⟩,
    fun a' ds' hm => ⟨ddhAuthInv_pres F S _ q ds hr.inv2 a' ds' hm, h2 a' ds' hm⟩⟩

private theorem ddhCpl_rel_of_slots_eq {F : PrimeOrderGroupFamily} {d : F.Desc}
    {iStar jStar : ℕ} {ideal : Bool} {α β γ : ZMod (F.order d)} {s s' : BR93State}
    {ds ds' : DDHSimState} (hr : DDHCplRel F d iStar jStar ideal α β γ s ds)
    (hA1 : s'.alice = s.alice) (hB1 : s'.bob = s.bob)
    (hA2 : ds'.st.alice = ds.st.alice) (hB2 : ds'.st.bob = ds.st.bob)
    (hAUW : ds'.aliceUsedW = ds.aliceUsedW) (hBUW : ds'.bobUsedW = ds.bobUsedW)
    (hinv1 : br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s')
    (hinv2 : ddhAuthInv ds'.st) (hab : ds'.aborted = false)
    (hb1 : ddhCplBad1 (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s' = false)
    (hb2 : ddhCplBad2 iStar jStar ds' = false)
    (hcA : s'.corruptedAlice = ds'.st.corruptedAlice)
    (hcB : s'.corruptedBob = ds'.st.corruptedBob)
    (ht : s'.tested = ds'.st.tested) (htr : s'.testRole = ds'.st.testRole)
    (hti : s'.testIdx = ds'.st.testIdx) :
    DDHCplRel F d iStar jStar ideal α β γ s' ds' :=
  ⟨hinv1, hinv2, hab, hb1, hb2, hcA, hcB, ht, htr, hti,
    by simpa only [hA1, hA2] using hr.aliceLen, by simpa only [hB1, hB2] using hr.bobLen,
    fun k h1 h2 => by simpa only [hA1, hA2, hAUW] using hr.aliceAt k (hA1 ▸ h1) (hA2 ▸ h2),
    fun k h1 h2 hne => by simpa only [hA1, hA2] using hr.aliceNe k (hA1 ▸ h1) (hA2 ▸ h2) hne,
    fun k h1 h2 heq => by simpa only [hA1, hA2, hAUW] using hr.aliceEq k (hA1 ▸ h1) (hA2 ▸ h2) heq,
    fun k h1 h2 => by simpa only [hB1, hB2, hBUW] using hr.bobAt k (hB1 ▸ h1) (hB2 ▸ h2),
    fun k h1 h2 hne => by simpa only [hB1, hB2] using hr.bobNe k (hB1 ▸ h1) (hB2 ▸ h2) hne,
    fun k h1 h2 heq => by simpa only [hB1, hB2, hBUW] using hr.bobEq k (hB1 ▸ h1) (hB2 ▸ h2) heq,
    fun h => by simpa only [hA1] using hr.aliceUsedWBound (hAUW ▸ h),
    fun h => by simpa only [hB1] using hr.bobUsedWBound (hBUW ▸ h)⟩

private theorem ddhCpl_step_reveal {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {req : List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.reveal, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  have hna : ds.aborted ≠ true := by simp [hr.notAborted]
  set r := decBR93SessionRef.decode req with hreq
  generalize hrole : r.role = role
  by_cases hlt : r.sessionIdx < (s.slots role).length
  · obtain ⟨hlt2, hget1r, hget2r, hSlot⟩ := ddhCpl_getSlot_rel hr role r.sessionIdx hlt
    set sl1 := (s.slots role)[r.sessionIdx]
    set sl2 := (ds.st.slots role)[r.sessionIdx]
    have htpEq : s.isTestedOrPartner role r.sessionIdx sl1 =
        ds.st.isTestedOrPartner role r.sessionIdx sl2 := by
      simp only [BR93State.isTestedOrPartner, hr.tested, hr.testRole, hr.testIdx]
      split_ifs <;> try rfl
      · rcases ddhCpl_getSlot_opt_rel hr .left ds.st.testIdx with ⟨h1, h2⟩ | ⟨_, _, h1, h2, h⟩ <;>
          simp_all [BR93State.slots, BR93Slot.matchesPartner, hSlot.share1, hSlot.share2,
            hSlot.phase]
      · rcases ddhCpl_getSlot_opt_rel hr .right ds.st.testIdx with ⟨h1, h2⟩ | ⟨_, _, h1, h2, h⟩ <;>
          simp_all [BR93State.slots, BR93Slot.matchesPartner, hSlot.share1, hSlot.share2,
            hSlot.phase]
    by_cases hok : (sl1.phase == .finished && !s.isTestedOrPartner role r.sessionIdx sl1) = true
    · by_cases habTrig : (if role == .left then r.sessionIdx == iStar && ds.aliceUsedW
          else r.sessionIdx == jStar && ds.bobUsedW) = true
      · refine ddhCpl_dead_step hr (fun a' s' hm => ?_) (fun a' ds' hm => ?_)
        · supp_cases hm [simPreChallenger, simBR93Challenger, BR93State.revealStep, ← hreq, hrole,
            hget1r, hok]
          rw [ddhCpl_bad1_setSlot_rev s role hlt]
          cases role
          · obtain ⟨hri, huw⟩ : r.sessionIdx = iStar ∧ ds.aliceUsedW = true := by
              simpa using habTrig
            simp [BR93State.slots, hri, hr.inv1.2.2.1 (hri ▸ hlt), show
              (s.alice[iStar]'(hri ▸ hlt)).share2 = F.encode d (β • F.generator d) by
                simpa only [hri] using ((hr.aliceEq _ hlt hlt2 hri).2.2 huw).2]
          · obtain ⟨hrj, huw⟩ : r.sessionIdx = jStar ∧ ds.bobUsedW = true := by
              simpa using habTrig
            simp [BR93State.slots, hrj, hr.inv1.2.2.2.1 (hrj ▸ hlt), show
              (s.bob[jStar]'(hrj ▸ hlt)).share1 = F.encode d (α • F.generator d) by
                simpa only [hrj] using (hr.bobEq _ hlt hlt2 hrj).2 huw]
        · rw [show (ddhSimHandler F S ctx (.reveal, req) ds).eval = _ from rfl, ddhSimHandler,
            ite_eq_right hna] at hm
          supp_cases hm [br93Op_beq_iff, reduceCtorEq, ← hreq, hrole, hget2r, ← hSlot.phase,
            ← htpEq, hok, ctx, ddhCplCtx, ddhCpl_abortCond_eq, habTrig]
          simp [ddhCplBad2]
      · let s' := s.setSlot role r.sessionIdx { sl1 with revealed := true }
        let ds' := { ds with st := ds.st.setSlot role r.sessionIdx { sl2 with revealed := true } }
        have h1eq : simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal (PMF.pure α)
            (PMF.pure β) (PMF.pure γ) (.reveal, req) s = PMF.pure (sl1.sessionKey, s') := by
          simp only [simPreChallenger, simBR93Challenger, BR93State.revealStep, ← hreq, hrole,
            hget1r, hok, ↓reduceIte, s']
        have h2eq : ProbComp.eval (ddhSimHandler F S ctx (.reveal, req) ds) =
            PMF.pure (sl1.sessionKey, ds') := by
          simp only [ddhSimHandler, ite_eq_right hna, br93Op_beq_iff, reduceCtorEq, ↓reduceIte,
            ← hreq, hrole, hget2r, ← hSlot.phase, ← htpEq, hok, ctx, ddhCplCtx, ddhCpl_abortCond_eq,
            ite_eq_right habTrig, BR93State.revealStep,
            hSlot.sessionKey (Bool.eq_false_iff.mpr habTrig), ProbComp.eval_pure, ds']
        refine ddhCpl_pure_step sl1.sessionKey s' ds' h1eq h2eq
          ⟨br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ (.reveal, req) s
              hr.inv1 _ _ (mem_support_of_eq_pure h1eq), ddhAuthInv_pres F S ctx (.reveal, req) ds
              hr.inv2 _ _ (mem_support_of_eq_pure h2eq), hr.notAborted, ?_,
            ddhCpl_bad2_step hr.inv2 hr.notAborted hr.notBad2 (mem_support_of_eq_pure h2eq)
              hr.notAborted (by cases role <;> rfl),
            by cases role <;> exact hr.corruptedAlice, by cases role <;> exact hr.corruptedBob,
            by cases role <;> exact hr.tested, by cases role <;> exact hr.testRole,
            by cases role <;> exact hr.testIdx,
            by cases role <;> simp [s', ds', BR93State.setSlot, hr.aliceLen],
            by cases role <;> simp [s', ds', BR93State.setSlot, hr.bobLen],
            fun k h1 h2 => ddhCpl_slotRel_of_rev role .left hlt hlt2 k h1 h2 (hr.aliceAt k),
            fun k h1 h2 hne =>
              let ⟨h1', h2', e1, e2, s1, _⟩ := ddhCpl_setSlot_rev_alice_pair role hlt hlt2 k h1 h2
              by simpa only [s', ds', sl1, sl2, e1, e2, s1] using hr.aliceNe k h1' h2' hne,
            fun k h1 h2 he =>
              let ⟨h1', h2', e1, _, _, s2, ph, sk1, sk2⟩ :=
                ddhCpl_setSlot_rev_alice_pair role hlt hlt2 k h1 h2
              by simpa only [s', ds', sl1, sl2, e1, s2, ph, sk1, sk2] using hr.aliceEq _ h1' h2' he,
            fun k h1 h2 => ddhCpl_slotRel_of_rev role .right hlt hlt2 k h1 h2 (hr.bobAt k),
            fun k h1 h2 hne =>
              let ⟨h1', h2', e2, _, s2, _⟩ := ddhCpl_setSlot_rev_bob_pair role hlt hlt2 k h1 h2
              by simpa only [s', ds', sl1, sl2, s2, e2] using hr.bobNe k h1' h2' hne,
            fun k h1 h2 heq =>
              let ⟨h1', h2', _, s1, _, sk1, sk2⟩ :=
                ddhCpl_setSlot_rev_bob_pair role hlt hlt2 k h1 h2
              by simpa only [s', ds', sl1, sl2, s1, sk1, sk2] using hr.bobEq k h1' h2' heq,
            fun h => by cases role <;> simp [s', BR93State.setSlot, hr.aliceUsedWBound h],
            fun h => by cases role <;> simp [s', BR93State.setSlot, hr.bobUsedWBound h]⟩
        rw [ddhCpl_bad1_setSlot_rev s role hlt, hr.notBad1]
        cases role
        · simpa [BR93State.slots] using fun hri _ hV => habTrig (by simp [hri,
            ((hr.aliceEq _ hlt hlt2 hri).2.1 (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1)
              (hri ▸ hV)).1])
        · simpa [BR93State.slots] using fun hrj hU _ => habTrig (by simp [hrj,
            ((hr.bobEq _ hlt hlt2 hrj).1 (hrj ▸ hU)).1])
    · exact ddhCpl_pure_step [] s ds (by simp only [simPreChallenger, simBR93Challenger,
        BR93State.revealStep, ← hreq, hrole, hget1r, ite_eq_right hok]) (by
        simp only [ddhSimHandler, ite_eq_right hna, br93Op_beq_iff, reduceCtorEq, ↓reduceIte,
          ← hreq, hrole, hget2r, ← hSlot.phase, ← htpEq, ite_eq_right hok, ProbComp.eval_pure]) hr
  · exact ddhCpl_pure_step [] s ds (by simp [simPreChallenger, simBR93Challenger,
      BR93State.revealStep, ← hreq, BR93State.getSlot, hrole, Nat.le_of_not_lt hlt]) (by
      simp [ddhSimHandler, reduceCtorEq, ← hreq, BR93State.getSlot, hrole,
        Nat.le_of_not_lt (show ¬ r.sessionIdx < (ds.st.slots role).length by
          cases role <;> simpa [BR93State.slots, hr.aliceLen, hr.bobLen] using hlt)]) hr

private theorem ddhCpl_step_test {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {iStar jStar : ℕ} {ideal : Bool}
    {α β γ : ZMod (F.order d)} {req : List Bool} {s : BR93State} {ds : DDHSimState}
    (hr : DDHCplRel F d iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.test, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  have hna : ds.aborted ≠ true := by simp [hr.notAborted]
  have hReject (h1 : s.testCheck req = none) (h2 : ds.st.testCheck req = none) :
      ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.test, req) s ds :=
    ddhCpl_pure_step [] s ds (by simp only [simPreChallenger, simBR93Challenger, h1]) (by
      rw [ddhSimHandler, ite_eq_right hna]
      simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, h2, ProbComp.eval_pure]) hr
  by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
  · exact hReject (by simp only [BR93State.testCheck, hguard, ↓reduceIte]) (by simp only
      [BR93State.testCheck, ← hr.tested, ← hr.corruptedAlice, ← hr.corruptedBob, hguard,
        ↓reduceIte])
  set r := decBR93SessionRef.decode req with hreq
  generalize hrole : r.role = role
  have hguard2 : ¬ ((ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob) = true) := by
    rwa [← hr.tested, ← hr.corruptedAlice, ← hr.corruptedBob]
  have hLen : (s.slots role).length = (ds.st.slots role).length := by
    cases role <;> simp [BR93State.slots, hr.aliceLen, hr.bobLen]
  by_cases hlt : r.sessionIdx < (s.slots role).length
  · obtain ⟨hlt2, hget1r, hget2r, hSlot⟩ := ddhCpl_getSlot_rel hr role r.sessionIdx hlt
    set sl1 := (s.slots role)[r.sessionIdx]
    set sl2 := (ds.st.slots role)[r.sessionIdx]
    have hprEq : s.hasPartnerRevealed role sl1 = ds.st.hasPartnerRevealed role sl2 := by
      cases role
      · simpa [BR93State.hasPartnerRevealed] using ddhCpl_any_eq hr.bobLen _ _ fun k h1 h2 =>
          by simp [BR93Slot.matchesPartner, hSlot.share1, hSlot.share2, hSlot.phase,
            (hr.bobAt k h1 h2).share1, (hr.bobAt k h1 h2).share2, (hr.bobAt k h1 h2).phase,
            (hr.bobAt k h1 h2).revealed]
      · simpa [BR93State.hasPartnerRevealed] using ddhCpl_any_eq hr.aliceLen _ _ fun k h1 h2 =>
          by simp [BR93Slot.matchesPartner, hSlot.share1, hSlot.share2, hSlot.phase,
            (hr.aliceAt k h1 h2).share1, (hr.aliceAt k h1 h2).share2, (hr.aliceAt k h1 h2).phase,
            (hr.aliceAt k h1 h2).revealed]
    by_cases hfr : (sl1.phase == .finished && !sl1.revealed &&
        !s.hasPartnerRevealed role sl1) = true
    · have hfr2 : (sl2.phase == .finished && !sl2.revealed &&
          !ds.st.hasPartnerRevealed role sl2) = true := by rwa [← hSlot.phase, ← hSlot.revealed,
          ← hprEq]
      let s' : BR93State := { s with tested := true, testRole := role, testIdx := r.sessionIdx }
      let ds' : DDHSimState :=
        { ds with st := { ds.st with tested := true, testRole := role, testIdx := r.sessionIdx } }
      have htc1 : s.testCheck req = some (sl1, s') := by simp only [BR93State.testCheck, ← hreq,
        ite_eq_right hguard, hrole, hget1r, hfr, ↓reduceIte, s']
      have htc2 : ds.st.testCheck req = some (sl2, ds'.st) := by simp only [BR93State.testCheck,
        ← hreq, ite_eq_right hguard2, hrole, hget2r, hfr2, ↓reduceIte, ds']
      have htpEq' := (ddhCpl_isTargetPair_eq_of_rel hr).1 true role r.sessionIdx
      by_cases hTP : isTargetPair iStar jStar s' = true
      · have hfin1 : sl1.phase = .finished := by grind
        have hinv1' : br93AuthInv ctx.uWord ctx.vWord iStar jStar s' := (BR93StateStep.test s role
          r.sessionIdx sl1 (by grind) hget1r hfin1 (by grind) (by grind)).br93AuthInv hr.inv1
        obtain ⟨_, _, _, _, _, hL, hR⟩ := ddhCpl_spec_of_isTargetPair hinv1' hTP (by
          simpa [s', BR93State.getSlot, BR93State.slots] using hget1r)
        have hTgt : sl2.sessionKey = ctx.wWord ∧ sl1.sessionKey =
            F.encode d ((α * β) • F.generator d) ∧ s.isAuthenticated role sl1 = true := by
          cases role with
          | left =>
            obtain ⟨hidx, _, _, _, hsh2V⟩ := hL rfl
            obtain ⟨_, hk2, hk1⟩ := (hr.aliceEq r.sessionIdx hlt hlt2 hidx).2.1 hfin1 hsh2V
            rcases List.any_eq_true.mp ((hr.inv1.2.1 _ (List.getElem_mem hlt)).2.2 hfin1) with
              ⟨b, hbMem, hbM⟩
            simp only [sl1, BR93State.slots, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
              beq_iff_eq] at hfin1 hbM
            exact ⟨hk2, hk1, List.any_eq_true.mpr ⟨b, hbMem, by simp [BR93Slot.matchesPartner, sl1,
              BR93State.slots, hfin1, hr.inv1.2.2.2.2.2 b hbMem, hbM.1, hbM.2]⟩⟩
          | right =>
            obtain ⟨hidx, _, hsh1U, _⟩ := hR rfl
            obtain ⟨_, hk2, hk1⟩ := (hr.bobEq r.sessionIdx hlt hlt2 hidx).1 hsh1U
            exact ⟨hk2, hk1, by
              simpa [BR93State.isAuthenticated] using hr.inv1.1 _ (List.getElem_mem hlt)⟩
        have h2eq : ProbComp.eval (ddhSimHandler F S ctx (.test, req) ds) =
            PMF.pure (encSilentOption encBits (some ctx.wWord), ds') := by
          rw [ddhSimHandler, ite_eq_right hna]
          simp only [br93Op_beq_iff, reduceCtorEq, ↓reduceIte, htc2, hTgt.1, ProbComp.eval_pure,
            ds']
        exact ddhCpl_pure_step (encSilentOption encBits (some ctx.wWord)) s' ds' (by cases ideal <;>
          simp only [simPreChallenger, simBR93Challenger, htc1, s', Bool.false_eq_true, ↓reduceIte,
            hTgt.2.1, hTgt.2.2, PMF.pure_map, ctx, ddhCplCtx]) h2eq (ddhCpl_rel_of_slots_eq hr rfl
          rfl rfl rfl rfl rfl hinv1' (ddhAuthInv_pres F S ctx (.test, req) ds hr.inv2 _ _
            (mem_support_of_eq_pure h2eq)) hr.notAborted (ddhCpl_bad1_false_of_tp ctx.uWord
            ctx.vWord iStar jStar s' hinv1' hTP) (by simp [ddhCplBad2, ds', hr.notAborted,
              htpEq'.symm.trans hTP]) hr.corruptedAlice hr.corruptedBob rfl rfl rfl)
      · have hTPF := Bool.eq_false_iff.mpr hTP
        refine ddhCpl_dead_step hr (fun a' s₁' hm => ?_) (fun a' ds₁' hm => ?_)
        · simp only [simPreChallenger, simBR93Challenger, htc1] at hm
          cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
            supp_cases hm <;> simp [ddhCplBad1, s', hTPF]
        · rw [show (ddhSimHandler F S ctx (.test, req) ds).eval = _ from rfl, ddhSimHandler,
            ite_eq_right hna] at hm
          supp_cases hm [br93Op_beq_iff, reduceCtorEq, htc2]
          simp [ddhCplBad2, ds', htpEq'.symm.trans hTPF]
    · exact hReject (by simp only [BR93State.testCheck, ← hreq, ite_eq_right hguard, hrole, hget1r,
          ite_eq_right hfr]) (by simp only [BR93State.testCheck, ← hreq, ite_eq_right hguard2,
          hrole, hget2r, ite_eq_right (show ¬ ((sl2.phase == .finished && !sl2.revealed &&
            !ds.st.hasPartnerRevealed role sl2) = true) by
              rwa [← hSlot.phase, ← hSlot.revealed, ← hprEq])])
  · exact hReject (by simp only [BR93State.testCheck, ← hreq, ite_eq_right hguard,
        BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]) (by simp only
      [BR93State.testCheck, ← hreq, ite_eq_right hguard2, BR93State.getSlot, hrole,
        List.getElem?_eq_none (Nat.le_of_not_lt (hLen ▸ hlt))])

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
  refine ProbOracleComp.runWith_map_eq_of_rel_dead _ _ (DDHCplRel F d iStar jStar ideal α β γ)
    (ddhCplDead1 ctx.uWord ctx.vWord iStar jStar) (ddhCplDead2 iStar jStar) _ _
    (fun _ s ds hr => by simp only [hr.corruptedAlice, hr.corruptedBob, hr.notAborted,
      Bool.not_false, Bool.and_true, (ddhCpl_isTargetPair_eq_of_rel hr).2])
    (fun _ s ⟨hinv, hbad⟩ => by simp [Bool.eq_false_iff.mpr fun h => absurd (hbad.symm.trans
      (ddhCpl_bad1_false_of_tp ctx.uWord ctx.vWord iStar jStar s hinv h)) (by decide)])
    (fun _ ds ⟨_, hbad⟩ => by
      rcases Bool.or_eq_true _ _ |>.mp hbad with hab | ht <;> simp_all [ddhCplBad2])
    (fun q s ⟨hinv, hbad⟩ a s' hm => by
      have hM := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
      refine ⟨br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ q s hinv a s' hm,
        ?_⟩
      simp only [ddhCplBad1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbad ⊢
      rcases hbad with (ht | hArev) | hBrev
      · exact Or.inl (Or.inl ⟨(hM.2.2.1 ht.1).1, (ddhCpl_h1_tp hinv hm ht.1).trans ht.2⟩)
      · exact Or.inl (Or.inr (ddhCpl_dead1_pres_slot hArev fun hlt hrv =>
          let ⟨hlt', h1, h2, hrv'⟩ := hM.2.2.2.1 iStar hlt
          ⟨hlt', h1, (h2 ((hinv.2.1 _ (List.getElem_mem hlt)).2.1 hrv)).1, hrv' hrv⟩))
      · exact Or.inr (ddhCpl_dead1_pres_slot hBrev fun hlt hrv =>
          let ⟨hlt', h1, h2, hrv'⟩ := hM.2.2.2.2 jStar hlt
          ⟨hlt', h1, h2, hrv' hrv⟩))
    (fun q ds ⟨hinv, hbad⟩ a ds' hm => by
      have hM := ddhSimHandler_step_mono F S ctx q ds a ds' hm
      refine ⟨ddhAuthInv_pres F S ctx q ds hinv a ds' hm, ?_⟩
      simp only [ddhCplBad2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbad ⊢
      exact hbad.imp hM.1 fun ht => ⟨(hM.2.2.2.1 ht.1).1, (ddhCpl_h2_tp hinv hm ht.1).trans ht.2⟩)
    (fun ⟨op, req⟩ s ds hr => ?_) (adversary n []) {} {}
    ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩, rfl,
      by simp [ddhCplBad1], by simp [ddhCplBad2], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hna : ds.aborted ≠ true := by simp [hr.notAborted]
  cases op with
  | getParams => exact ddhCpl_pure_step (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩) s ds rfl (by
      simp [ddhSimHandler, ite_eq_right hna, ddhCplCtx]) hr
  | sendInit => exact ddhCpl_step_sendInit hr
  | sendRespond => exact ddhCpl_step_sendRespond hr
  | sendFinish =>
    set f := decBR93FinishReq.decode req with hf
    by_cases hlt : f.sessionIdx < s.alice.length
    · have hlt2 : f.sessionIdx < ds.st.alice.length := hr.aliceLen ▸ hlt
      set w1 := decSignedShareMsg.decode s.alice[f.sessionIdx].msg1 with hw1
      set w2 := decSignedShareMsg.decode f.message with hw2
      have hAnyB := ddhCpl_any_eq hr.bobLen (fun b => b.share1 == w1.share && b.share2 == w2.share)
        (fun b => b.share1 == w1.share && b.share2 == w2.share) fun k h1 h2 => by
          simp [(hr.bobAt k h1 h2).share1, (hr.bobAt k h1 h2).share2]
      by_cases hok : (s.alice[f.sessionIdx].phase == .running && encSignedShareMsg w2 == f.message
          && S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig &&
          (s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hok
        by_cases hi : f.sessionIdx = iStar
        · obtain ⟨hKM, hEqV, hUW⟩ := ddhCpl_target_key_spec hr false _ w2.share (hAnyB ▸ hok.2)
            fun _ h => beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
          simp only [Bool.false_eq_true, ↓reduceIte] at hKM hEqV hUW
          rw [← Decoder.nat.decode_enc α.val, ← (hr.aliceEq f.sessionIdx hlt hlt2 hi).1] at hKM hEqV
          exact ddhCpl_step_finish_alice hr hlt hok.1.1.1 (fun _ => hi) ⟨hok.1.1.2, hok.1.2, hok.2⟩
            ⟨by simp only [← hf, ← hw1, ← hw2]
                simp only [hi, beq_self_eq_true, ↓reduceIte, ddhCplCtx]
                rfl, by simp only [← hf, ← hw2, hi, beq_self_eq_true, Bool.true_and, ddhCplCtx]⟩
            hKM fun _ => ⟨hEqV, hUW⟩
        · exact ddhCpl_step_finish_alice hr hlt hok.1.1.1 (newW := false) (fun h => by cases h)
            ⟨hok.1.1.2, hok.1.2, hok.2⟩ ⟨by simp [← hf, ← hw2, beq_false_of_ne hi,
              (hr.aliceNe f.sessionIdx hlt hlt2 hi).1], by simp [← hf, beq_false_of_ne hi]⟩
            (fun _ => rfl) fun h => (hi h).elim
      · exact ddhCpl_pure_step (encBool false) s ds (by
            simp only [simPreChallenger, simBR93Challenger, ← hf, List.getElem?_eq_getElem hlt,
              ← hw1, ← hw2]
            split_ifs <;> grind) (by
            simp only [ddhSimHandler, ite_eq_right hna, br93Op_beq_iff, reduceCtorEq, ↓reduceIte,
              ← hf, List.getElem?_eq_getElem hlt2, ← (hr.aliceAt _ hlt hlt2).phase,
              ← (hr.aliceAt _ hlt hlt2).msg1, ← hw1, ← hw2, ← hAnyB, ddhCplCtx]
            split_ifs <;> simp only [ProbComp.eval_pure] <;> grind) hr
    · exact ddhCpl_pure_step (encBool false) s ds (by simp [simPreChallenger, simBR93Challenger,
        ← hf, Nat.le_of_not_lt hlt]) (by simp [ddhSimHandler, ite_eq_right hna, reduceCtorEq, ← hf,
          Nat.le_of_not_lt (hr.aliceLen ▸ hlt)]) hr
  | reveal => exact ddhCpl_step_reveal hr
  | corrupt =>
    by_cases ht : s.tested = true
    · exact ddhCpl_pure_step [] s ds
        (by simp [simPreChallenger, simBR93Challenger, BR93State.corruptStep, ht])
        (by simp [ddhSimHandler, BR93State.corruptStep, hr.tested ▸ ht]) hr
    · let cA := decide (decRole.decode req = .left)
      exact ddhCpl_pure_step []
        { s with corruptedAlice := s.corruptedAlice || cA, corruptedBob := s.corruptedBob || !cA }
        { ds with st := ⟨ds.st.alice, ds.st.bob, ds.st.corruptedAlice || cA,
          ds.st.corruptedBob || !cA, ds.st.tested, ds.st.testRole, ds.st.testIdx⟩ }
        (by cases hb : decRole.decode req <;> simp [cA, simPreChallenger, simBR93Challenger,
          BR93State.corruptStep, ite_eq_right ht, hb, reduceCtorEq])
        (by cases hb : decRole.decode req <;> simp [cA, ddhSimHandler, ite_eq_right hna,
          BR93State.corruptStep, ite_eq_right (hr.tested ▸ ht), hb, reduceCtorEq])
        (ddhCpl_rel_of_slots_eq hr rfl rfl rfl rfl rfl rfl hr.inv1 hr.inv2 hr.notAborted
          hr.notBad1 hr.notBad2 (by simp [hr.corruptedAlice]) (by simp [hr.corruptedBob]) hr.tested
          hr.testRole hr.testIdx)
  | test => exact ddhCpl_step_test hr

end Cslib.Crypto.Protocols.AKE
