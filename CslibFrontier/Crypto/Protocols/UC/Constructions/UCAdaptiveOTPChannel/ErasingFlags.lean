/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: mid-hybrid ghost flags and early corruption

Internal helper module for `UCAdaptiveOTPChannel.ErasingPre` and `UCAdaptiveOTPChannel.ErasingDDH`.
Proves monotonicity of `earlyCorrupt`, `bothHonestAtSend`, and `corrupted` under `bhMidHandle`
(`bhMid_flags_keep`), exact agreement between `bhMidMachine false` and `bhMidMachine true` when
`C₀ ≠ ∅` (`bhMid_nonempty_eq`), and exact agreement on the `(true, true)` early-corruption event
when `C₀ = ∅` (`bhMid_early_true_eq`), via `Machine.closeEval_runFrom_le_intertwine`.

## Main results

* `Cslib.Crypto.Protocols.UC.bhMidFinish_flags_keep`,
  `Cslib.Crypto.Protocols.UC.bhMid_flags_keep`: monotonicity of `earlyCorrupt`,
  `bothHonestAtSend`, and `corrupted`.
* `Cslib.Crypto.Protocols.UC.bhMid_nonempty_eq`: distributional equality of `bhMidMachine false`
  and `bhMidMachine true` when `C₀ ≠ ∅`.
* `Cslib.Crypto.Protocols.UC.bhMid_early_true_eq`: exact agreement on `(true, earlyCorrupt = true)`
  when `C₀ = ∅`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure)

/-- Monotonicity of ghost flags and `corrupted` under `bhMidFinishSender`. -/
theorem bhMidFinish_flags_keep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (s y : BHMidState)
    (hy : y ∈ (closeEval (bhMidFinishSender F desc useRand s)).support) :
    y.earlyCorrupt = s.earlyCorrupt ∧ (s.bothHonestAtSend = true → y.bothHonestAtSend = true) ∧
    y.inner.corrupted = s.inner.corrupted ∧
    (y.bothHonestAtSend = true → s.bothHonestAtSend = true ∨ s.inner.corrupted = ∅) := by
  have hpc := (bhStep_preserves_corrupted F desc).1
  cases h : bhFinishArgs F desc s.inner with
  | none =>
    supp_cases hy [bhMidFinishSender, h, closeEval_pure]
    exact ⟨rfl, id, rfl, Or.inl⟩
  | some p =>
    rcases p with ⟨_, _, _⟩
    by_cases hc : (0 : Fin 2) ∉ s.inner.corrupted ∧ (1 : Fin 2) ∉ s.inner.corrupted
    · have he0 : s.inner.corrupted = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun j => by fin_cases j <;> [exact hc.1; exact hc.2]
      cases useRand <;>
        supp_cases hy [bhMidFinishSender, h, hc, closeEval_bind, closeEval_pure,
          Bool.false_eq_true] <;>
        exact ⟨rfl, fun _ => rfl, rfl, fun _ => Or.inr he0⟩
    · supp_cases hy [bhMidFinishSender, h, hc, closeEval_pure]
      exact ⟨rfl, id, hpc .recv s.inner (none, bhFinishSender F desc s.inner)
        (by simp [bhSenderStep]), Or.inl⟩

private theorem flags_from_finish {s y : BHMidState}
    (h : y.earlyCorrupt = s.earlyCorrupt ∧ (s.bothHonestAtSend = true → y.bothHonestAtSend = true) ∧
      y.inner.corrupted = s.inner.corrupted ∧
      (y.bothHonestAtSend = true → s.bothHonestAtSend = true ∨ s.inner.corrupted = ∅)) :
    (s.earlyCorrupt = true → y.earlyCorrupt = true) ∧
    (s.bothHonestAtSend = true → y.bothHonestAtSend = true) ∧
    (s.inner.corrupted ⊆ y.inner.corrupted) ∧
    ((s.bothHonestAtSend = true → s.earlyCorrupt = false) →
      (s.earlyCorrupt = true → s.inner.corrupted ≠ ∅) →
      (y.bothHonestAtSend = true → y.earlyCorrupt = false) ∧
      (y.earlyCorrupt = true → y.inner.corrupted ≠ ∅)) := by
  obtain ⟨he, hb, hc, hbh⟩ := h
  refine ⟨fun h' => he.trans h', hb, hc ▸ Finset.Subset.rfl, fun h1 h2 => ⟨fun h' => ?_, ?_⟩⟩
  · rcases hbh h' with h'' | h0
    · exact he.trans (h1 h'')
    · cases hs : s.earlyCorrupt <;> [exact he.trans hs; exact absurd h0 (h2 hs)]
  · intro h'; rw [hc]; exact h2 (he ▸ h')

/-- Monotonicity and disjointness invariants of `bhMidHandle`'s ghost flags. -/
theorem bhMid_flags_keep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (st : BHMidState) (x : BHDummySpec q × BHMidState)
    (hx : x ∈ (closeEval (bhMidHandle F desc useRand q st)).support) :
    (st.earlyCorrupt = true → x.2.earlyCorrupt = true) ∧
    (st.bothHonestAtSend = true → x.2.bothHonestAtSend = true) ∧
    (st.inner.corrupted ⊆ x.2.inner.corrupted) ∧
    ((st.bothHonestAtSend = true → st.earlyCorrupt = false) →
      (st.earlyCorrupt = true → st.inner.corrupted ≠ ∅) →
      (x.2.bothHonestAtSend = true → x.2.earlyCorrupt = false) ∧
      (x.2.earlyCorrupt = true → x.2.inner.corrupted ≠ ∅)) := by
  have hpc := bhStep_preserves_corrupted F desc
  have hEq {s' : BHState} (hc : s'.corrupted = st.inner.corrupted) :
      (st.earlyCorrupt = true → st.earlyCorrupt = true) ∧
      (st.bothHonestAtSend = true → st.bothHonestAtSend = true) ∧
      (st.inner.corrupted ⊆ s'.corrupted) ∧
      ((st.bothHonestAtSend = true → st.earlyCorrupt = false) →
        (st.earlyCorrupt = true → st.inner.corrupted ≠ ∅) →
        (st.bothHonestAtSend = true → st.earlyCorrupt = false) ∧
        (st.earlyCorrupt = true → s'.corrupted ≠ ∅)) :=
    ⟨id, id, hc ▸ Finset.Subset.rfl, fun h1 h2 => ⟨h1, fun h => hc ▸ h2 h⟩⟩
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · by_cases hi : i ∈ st.inner.corrupted
    · supp_cases hx [bhMidHandle, hi, closeEval_pure]
      exact hEq rfl
    · by_cases hi0 : i = 0
      · subst hi0
        rcases (mem_support_bhMidHandle_inl_p0 F desc useRand u st hi x hx).2 with hy |
            ⟨_, _, _, _, hy⟩ <;>
          exact flags_from_finish (by
            have hf := bhMidFinish_flags_keep F desc useRand _ x.2 hy
            exact hf)
      · supp_cases hx [bhMidHandle, hi, hi0, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
        exact hEq (hpc.2.1 st.inner p hp)
  · supp_cases hx [bhMidHandle, closeEval_pure]
    exact hEq rfl
  · by_cases hi : i ∈ st.inner.corrupted
    · by_cases hi0 : i = 0
      · subst hi0
        supp_cases hx [bhMidHandle, hi, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
        exact hEq (hpc.1 u st.inner p hp)
      · supp_cases hx [bhMidHandle, hi, hi0, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
        exact hEq (hpc.2.1 st.inner p hp)
    · supp_cases hx [bhMidHandle, hi, closeEval_pure]
      exact hEq rfl
  · supp_cases hx [bhMidHandle, closeEval_pure]
    refine ⟨fun h => by simp [h], id, by split_ifs <;> simp, fun h1 _ => ⟨fun h => by
        rw [h1 h, h]
        rfl, fun _ he => ?_⟩⟩
    split_ifs at he with hi
    · exact Finset.notMem_empty i (he ▸ hi)
    · exact Finset.notMem_empty i (he ▸ Finset.mem_insert_self i _)
  · supp_cases hx [bhMidHandle, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
    exact hEq (hpc.2.2 nq st.inner p hp)

private theorem bhMidFinish_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHMidState) (hs : s.inner.corrupted ≠ ∅) :
    bhMidFinishSender F desc false s = bhMidFinishSender F desc true s := by
  have hnot : ¬((0 : Fin 2) ∉ s.inner.corrupted ∧ (1 : Fin 2) ∉ s.inner.corrupted) :=
    fun ⟨h0, h1⟩ => hs (Finset.eq_empty_iff_forall_notMem.mpr fun j => by
      fin_cases j <;> [exact h0; exact h1])
  cases h : bhFinishArgs F desc s.inner with
  | none => simp only [bhMidFinishSender, h]
  | some p => rcases p with ⟨_, _, _⟩; simp only [bhMidFinishSender, h, hnot, ↓reduceIte]

private theorem bhMidHandle_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (u₁ u₂ : Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (s : BHMidState) (hne : s.inner.corrupted ≠ ∅) :
    bhMidHandle F desc u₁ q s = bhMidHandle F desc u₂ q s := by
  have hfeq (t : BHMidState) (ht : t.inner.corrupted ≠ ∅) :
      bhMidFinishSender F desc u₁ t = bhMidFinishSender F desc u₂ t := by
    cases u₁ <;> cases u₂ <;> first
      | rfl
      | exact bhMidFinish_eq_of_nonempty F desc t ht
      | exact (bhMidFinish_eq_of_nonempty F desc t ht).symm
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq) <;> try rfl
  dsimp only [bhMidHandle]
  split_ifs with hi hi0
  · rfl
  · cases u with
    | recv => exact congrArg (· >>= _) (hfeq s hne)
    | send w =>
      dsimp only
      split_ifs
      · exact bind_congr fun _ => congrArg (· >>= _) (hfeq _ hne)
      · exact congrArg (· >>= _) (hfeq s hne)
  · rfl

private theorem bhMid_nonempty_le (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C₀ : Finset (Fin 2)) (hC : C₀ ≠ ∅) (u₁ u₂ : Bool) (prog : ProbOracleComp BHDummySpec Bool) :
    ((bhMidMachine F desc C₀ u₁).run prog).eval true ≤
      ((bhMidMachine F desc C₀ u₂).run prog).eval true := by
  let M₁ := bhMidMachine F desc C₀ u₁
  let M₂ := bhMidMachine F desc C₀ u₂
  change closeEval (M₁.link prog) true ≤ closeEval (M₂.link prog) true
  have hlink (u : Bool) : closeEval ((bhMidMachine F desc C₀ u).link prog) true =
      closeEval ((bhMidMachine F desc C₀ u).runFrom prog (bhMidInit C₀) >>=
        fun x => pure x.1) true := by
    dsimp only [Machine.link, bhMidMachine]
    rw [ProbOracleComp.sample_pure, pure_bind, map_eq_bind_pure_comp]; rfl
  rw [hlink u₁, hlink u₂]
  refine Machine.closeEval_runFrom_le_intertwine M₁ M₂ (fun _ => True)
    (fun s₁ s₂ => s₁ = s₂ ∧ s₁.inner.corrupted ≠ ∅) (fun _ => False) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (bhMidInit C₀) (bhMidInit C₀) ⟨rfl, hC⟩ (fun x => pure x.1) (fun x => pure x.1) true
    (fun _ _ _ _ => le_rfl) (fun _ _ h => h.elim) (by intros; contradiction) ?_
  intro q s₁ s₂ k₁ k₂ _ ⟨hseq, hne⟩ hcont _
  subst hseq
  dsimp only [M₁, M₂, bhMidMachine] at s₁ k₁ k₂ hcont ⊢
  refine le_trans (congrArg (fun p => closeEval (p >>= k₁) true)
    (bhMidHandle_eq_of_nonempty F desc u₁ u₂ q s₁ hne)).le ?_
  change closeEval (bhMidHandle F desc u₂ q s₁ >>= k₁) true ≤
    closeEval (bhMidHandle F desc u₂ q s₁ >>= k₂) true
  rw [closeEval_bind, closeEval_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ (closeEval (bhMidHandle F desc u₂ q s₁)).support
  · refine mul_le_mul' le_rfl (hcont y.1 y.2 y.2 ⟨rfl, fun he => hne ?_⟩)
    exact Finset.subset_empty.mp ((bhMid_flags_keep F desc u₂ q s₁ y hy).2.2.1.trans
      (he ▸ Finset.Subset.rfl))
  · rw [PMF.mem_support_iff, not_not] at hy; simp [hy]

/-- When `C₀ ≠ ∅`, `bhMidMachine false` and `bhMidMachine true` have identical distributions. -/
theorem bhMid_nonempty_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C₀ : Finset (Fin 2)) (hC : C₀ ≠ ∅) (prog : ProbOracleComp BHDummySpec Bool) :
    ((bhMidMachine F desc C₀ false).run prog).eval =
      ((bhMidMachine F desc C₀ true).run prog).eval :=
  Cslib.Probability.PMF.ext_bool (le_antisymm
    (bhMid_nonempty_le F desc C₀ hC false true prog)
    (bhMid_nonempty_le F desc C₀ hC true false prog))

private theorem bhMidFinish_dead_le (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (u₁ u₂ : Bool) (s : BHMidState) (k₁ k₂ : BHMidState → ProbOracleComp OracleSpec.empty Bool)
    (htrap : ∀ t, t.bothHonestAtSend = true → closeEval (k₁ t) true = 0)
    (hcont : ∀ t, closeEval (k₁ t) true ≤ closeEval (k₂ t) true) :
    closeEval (bhMidFinishSender F desc u₁ s >>= k₁) true ≤
      closeEval (bhMidFinishSender F desc u₂ s >>= k₂) true := by
  have ple (t : BHMidState) :
      closeEval (pure t >>= k₁) true ≤ closeEval (pure t >>= k₂) true := by
    rw [pure_bind, pure_bind]; exact hcont t
  cases h : bhFinishArgs F desc s.inner with
  | none => simp only [bhMidFinishSender, h]; exact ple s
  | some p =>
    rcases p with ⟨_, _, _⟩
    simp only [bhMidFinishSender, h]
    by_cases hc : (0 : Fin 2) ∉ s.inner.corrupted ∧ (1 : Fin 2) ∉ s.inner.corrupted
    · simp only [hc, and_self, not_false_eq_true, ↓reduceIte]
      cases u₁ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact (htrap _ rfl).le.trans zero_le
      | true =>
        simp only [↓reduceIte, bind_assoc, pure_bind, closeEval_bind, PMF.bind_apply]
        exact (tsum_eq_zero_iff.mpr fun _ =>
          mul_eq_zero_of_right _ (htrap _ rfl)).le.trans zero_le
    · simp only [hc, ↓reduceIte]
      exact ple { s with inner := bhFinishSender F desc s.inner }

private theorem bhMid_early_step_p0 (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (u₁ u₂ : Bool) (u : SmtInput) (s : BHMidState) (hi : (0 : Fin 2) ∉ s.inner.corrupted)
    (k₁ k₂ : Option (List Bool) × BHMidState → ProbOracleComp OracleSpec.empty Bool)
    (htrap : ∀ r t, t.bothHonestAtSend = true → closeEval (k₁ (r, t)) true = 0)
    (hcont : ∀ r t₁ t₂, t₁ = t₂ → closeEval (k₁ (r, t₁)) true ≤ closeEval (k₂ (r, t₂)) true) :
    closeEval (bhMidHandle F desc u₁ (.inl (.party 0 u)) s >>= k₁) true ≤
      closeEval (bhMidHandle F desc u₂ (.inl (.party 0 u)) s >>= k₂) true := by
  have hf (t : BHMidState) :
      closeEval ((bhMidFinishSender F desc u₁ t >>= fun y => pure (none, y)) >>= k₁) true ≤
        closeEval ((bhMidFinishSender F desc u₂ t >>= fun y => pure (none, y)) >>= k₂) true := by
    rw [bind_assoc, bind_assoc]
    refine bhMidFinish_dead_le F desc u₁ u₂ t _ _
      (fun y hy => by rw [pure_bind]; exact htrap none y hy)
      (fun y => by rw [pure_bind, pure_bind]; exact hcont none y y rfl)
  rw [bhMidHandle_inl_p0_bind F desc u₁ u s hi, bhMidHandle_inl_p0_bind F desc u₂ u s hi]
  cases u with
  | recv => exact hf s
  | send w =>
    dsimp only
    split_ifs
    · exact Machine.closeEval_bind_le _ _ _ true fun _ => hf _
    · exact hf s

private theorem bhMid_early_step (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (u₁ u₂ : Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) (s : BHMidState)
    (k₁ k₂ : BHDummySpec q × BHMidState → ProbOracleComp OracleSpec.empty Bool)
    (htrap : ∀ r t, t.bothHonestAtSend = true → closeEval (k₁ (r, t)) true = 0)
    (hcont : ∀ r t₁ t₂, t₁ = t₂ → closeEval (k₁ (r, t₁)) true ≤ closeEval (k₂ (r, t₂)) true) :
    closeEval (bhMidHandle F desc u₁ q s >>= k₁) true ≤
      closeEval (bhMidHandle F desc u₂ q s >>= k₂) true := by
  have same (p : ProbOracleComp OracleSpec.empty (BHDummySpec q × BHMidState)) :
      closeEval (p >>= k₁) true ≤ closeEval (p >>= k₂) true :=
    Machine.closeEval_bind_le p k₁ k₂ true fun y => hcont y.1 y.2 y.2 rfl
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  case inl.party =>
    by_cases hi : i ∈ s.inner.corrupted
    · simp only [bhMidHandle, hi, ↓reduceIte]
      exact same _
    · by_cases hi0 : i = 0
      · subst hi0
        exact bhMid_early_step_p0 F desc u₁ u₂ u s hi k₁ k₂ htrap hcont
      · simp only [bhMidHandle, hi, hi0, ↓reduceIte]
        exact same _
  all_goals exact same _

private theorem bhMid_early_true_le (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (u₁ u₂ : Bool) (prog : ProbOracleComp BHDummySpec Bool) :
    let f (x : Bool × BHMidState) : ProbOracleComp OracleSpec.empty Bool :=
      pure (if x.2.bothHonestAtSend then false else x.1 && x.2.earlyCorrupt)
    closeEval ((bhMidMachine F desc ∅ u₁).runFrom prog (bhMidInit ∅) >>= f) true ≤
      closeEval ((bhMidMachine F desc ∅ u₂).runFrom prog (bhMidInit ∅) >>= f) true := by
  intro f
  refine Machine.closeEval_runFrom_le_intertwine (bhMidMachine F desc ∅ u₁)
    (bhMidMachine F desc ∅ u₂) (fun _ => True) Eq (fun s => s.bothHonestAtSend = true) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (bhMidInit ∅) (bhMidInit ∅) rfl f f true
    (fun a s₁ s₂ hs => by subst hs; exact le_rfl)
    (fun a s hs => by simp [f, hs, closeEval_pure])
    (fun q s {y} _ hd hy => (bhMid_flags_keep F desc u₁ q s y hy).2.1 hd) ?_
  intro q s₁ s₂ k₁ k₂ _ hs hcont htrap
  subst hs
  exact bhMid_early_step F desc u₁ u₂ q s₁ k₁ k₂ htrap hcont

/-- On `C₀ = ∅`, `bhMidMachine false` and `bhMidMachine true` agree on
`(true, earlyCorrupt = true)`. -/
theorem bhMid_early_true_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (prog : ProbOracleComp BHDummySpec Bool) :
    let pf := (closeEval ((bhMidMachine F desc ∅ false).runFrom prog (bhMidInit ∅))).map
      fun x => (x.1, x.2.earlyCorrupt)
    let pt := (closeEval ((bhMidMachine F desc ∅ true).runFrom prog (bhMidInit ∅))).map
      fun x => (x.1, x.2.earlyCorrupt)
    pf (true, true) = pt (true, true) := by
  let f (x : Bool × BHMidState) : ProbOracleComp OracleSpec.empty Bool :=
    pure (if x.2.bothHonestAtSend then false else x.1 && x.2.earlyCorrupt)
  have hval (u : Bool) :
      ((closeEval ((bhMidMachine F desc ∅ u).runFrom prog (bhMidInit ∅))).map
        fun x => (x.1, x.2.earlyCorrupt)) (true, true) =
      closeEval ((bhMidMachine F desc ∅ u).runFrom prog (bhMidInit ∅) >>= f) true := by
    have hinv : ∀ x ∈ (closeEval ((bhMidMachine F desc ∅ u).runFrom prog (bhMidInit ∅))).support,
        (x.2.bothHonestAtSend = true → x.2.earlyCorrupt = false) ∧
        (x.2.earlyCorrupt = true → x.2.inner.corrupted ≠ ∅) := fun x hx =>
      (Machine.mem_support_closeEval_runFrom_invariant (bhMidMachine F desc ∅ u) (fun _ => True)
        (fun a b => ((a.bothHonestAtSend = true → a.earlyCorrupt = false) ∧
          (a.earlyCorrupt = true → a.inner.corrupted ≠ ∅)) →
          (b.bothHonestAtSend = true → b.earlyCorrupt = false) ∧
          (b.earlyCorrupt = true → b.inner.corrupted ≠ ∅))
        (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) prog
        (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) (bhMidInit ∅) hx
        fun q s y _ hy ⟨h1, h2⟩ => (bhMid_flags_keep F desc u q s y hy).2.2.2 h1 h2)
        ⟨(fun h => by cases h), (fun h => by simp [bhMidInit] at h)⟩
    dsimp only [bhMidMachine] at hinv ⊢
    rw [closeEval_bind]
    refine (PMF.map_apply _ _ _).trans ((tsum_congr fun x => ?_).trans
      (PMF.bind_apply _ _ _).symm)
    by_cases hmem : x ∈ (closeEval (Machine.runFrom
        ({ State := BHMidState, init := pure (bhMidInit ∅),
           handle := bhMidHandle F desc u } : Machine OracleSpec.empty BHDummySpec)
        prog (bhMidInit ∅))).support
    · have hx := (hinv x hmem).1
      cases hb : x.2.bothHonestAtSend <;> cases x1 : x.1 <;> cases xe : x.2.earlyCorrupt <;>
        simp only [f, hb, x1, xe, closeEval_pure, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
          Bool.and_true, Bool.and_false, Prod.mk.injEq, and_false, and_self,
          and_true, reduceCtorEq, mul_one, mul_zero]
      exact absurd (hx hb) (by rw [xe]; decide)
    · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
  exact (hval false).trans ((le_antisymm
    (bhMid_early_true_le F desc false true prog)
    (bhMid_early_true_le F desc true false prog)).trans (hval true).symm)

end Cslib.Crypto.Protocols.UC
