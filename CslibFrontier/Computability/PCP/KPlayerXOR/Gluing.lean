/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding.OrderedContradiction
public import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing.Operation
import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing.ReadingSequence

/-!
# The Gluing Operation, Reading Sequences, and Tensorized Exponential Decay

This module re-exports `glue`, `mem_support_glue_iff`, `norm_tensorBias_sq_le_glue`, and
`norm_tensorBias_le_of_isEmpty` from
`CslibFrontier/Computability/PCP/KPlayerXOR/Gluing/Operation.lean`, combines them with the
free-group reading-sequence descent in
`CslibFrontier/Computability/PCP/KPlayerXOR/Gluing/ReadingSequence.lean`, and proves via
well-founded induction on `Lex (Fin (N + 1) → Fin (N + 1))` that any ordered contradiction yields
exponential decay of `tensorBias` ([Braverman and Minzer, §3.3 Lemma 3.5][BravermanMinzer2026]).

## Scope

This module supplies the gluing, reading-sequence lexicographic descent, and tensorized
Cauchy–Schwarz exponential-decay step toward parallel repetition for `k`-player XOR games over
`𝔽_p` ([BravermanMinzer2026]). Assembling this step together with `Basic.lean` and
`CommutingEmbedding.lean` into the top-level parallel-repetition decay theorem for
`KPlayerXORGame` is completed in
`CslibFrontier/Computability/PCP/KPlayerXOR/ParallelRepetition.lean`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.exists_tensorBias_decay_of_orderedContradiction`: exponential
  decay of `tensorBias` from any ordered contradiction ([BravermanMinzer2026]).

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP.GeneralizedXORGame

open Finset Real

universe u v

/-! ### Lexicographic descent and iterative tensor-bias decay -/

section GluingDescent

private theorem glued_empty_two_targets {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type u} [Fintype P] [DecidableEq P] {Q : P → Type v} [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) (iStar : P)
    (I : Finset P) (hI_univ : I = Finset.univ)
    (hI_agree : ∀ i ∈ I, ∀ r a : Fin N,
      popPartner (fun k => (R.challenge k).fst iStar) R.sign r = some a →
      (R.challenge a).fst i = (R.challenge r).fst i) :
    IsEmpty ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) ∧
      ∃ q₁ ∈ (Φ.glue I).dist.support, ∃ q₂ ∈ (Φ.glue I).dist.support, q₁.snd ≠ q₂.snd := by
  let wStar : Fin N → Q iStar := fun r => (R.challenge r).fst iStar
  have hstack_end : stackAt wStar R.sign N le_rfl = [] :=
    stackAt_end_eq_nil wStar R.sign (R.word_eq_one iStar)
  have hEmp : IsEmpty ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) :=
    ⟨fun x => by
      cases x with
      | inl j => exact j.property (hI_univ ▸ Finset.mem_univ j.val)
      | inr j => exact j.property (hI_univ ▸ Finset.mem_univ j.val)⟩
  have hex_pop : ∃ r a : Fin N,
      popPartner wStar R.sign r = some a ∧ (R.challenge r).snd - (R.challenge a).snd ≠ 0 := by
    by_contra hno
    push Not at hno
    exact R.target_ne_zero <|
      (sum_glued_targets_eq wStar R.sign (fun r => (R.challenge r).snd) hstack_end).symm.trans <|
        Finset.sum_eq_zero fun r _ => by
          cases hpop : popPartner wStar R.sign r with
          | none => dsimp only; split_ifs <;> simp
          | some a => dsimp only; rw [hno r a hpop]; split_ifs <;> simp
  obtain ⟨r₀, a₀, hpop₀, ht_ne⟩ := hex_pop
  refine ⟨hEmp, (fun x => isEmptyElim x, 0), ?_,
    (fun x => isEmptyElim x, (R.challenge r₀).snd - (R.challenge a₀).snd), ?_, ht_ne.symm⟩
  · rw [mem_support_glue_iff]
    exact ⟨(R.challenge r₀).fst, (R.challenge r₀).snd, (R.challenge r₀).fst, (R.challenge r₀).snd,
      R.mem_support r₀, R.mem_support r₀, fun _ _ => rfl,
      fun j => False.elim (hEmp.false (Sum.inl j)),
      fun j => False.elim (hEmp.false (Sum.inr j)), sub_self _⟩
  · rw [mem_support_glue_iff]
    exact ⟨(R.challenge r₀).fst, (R.challenge r₀).snd, (R.challenge a₀).fst, (R.challenge a₀).snd,
      R.mem_support r₀, R.mem_support a₀, fun i hi => (hI_agree i hi r₀ a₀ hpop₀).symm,
      fun j => False.elim (hEmp.false (Sum.inl j)),
      fun j => False.elim (hEmp.false (Sum.inr j)), rfl⟩

private instance glueAlphDecEq {P : Type u} {Q : P → Type v} [∀ i, DecidableEq (Q i)]
    (I : Finset P) : ∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, DecidableEq (glueAlph Q I q)
  | Sum.inl j => inferInstanceAs (DecidableEq (Q j.val))
  | Sum.inr j => inferInstanceAs (DecidableEq (Q j.val))

private theorem glued_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type u} [Fintype P] [DecidableEq P] {Q : P → Type v} [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) (iStar : P)
    (hiStar_max : ∀ i : P,
      readingSeq (fun r => (R.challenge r).fst i) R.sign ≤
        readingSeq (fun r => (R.challenge r).fst iStar) R.sign)
    (I : Finset P)
    (hI_def : ∀ i : P, i ∈ I ↔
      readingSeq (fun r => (R.challenge r).fst i) R.sign =
        readingSeq (fun r => (R.challenge r).fst iStar) R.sign)
    (hI_agree : ∀ i ∈ I, ∀ r a : Fin N,
      popPartner (fun k => (R.challenge k).fst iStar) R.sign r = some a →
      (R.challenge a).fst i = (R.challenge r).fst i) :
    ∃ R' : OrderedContradiction (Φ.glue I) N,
      ∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I},
        readingSeq (fun r => (R'.challenge r).fst q) R'.sign <
          readingSeq (fun r => (R.challenge r).fst iStar) R.sign := by
  let wStar : Fin N → Q iStar := fun r => (R.challenge r).fst iStar
  have hstack_end : stackAt wStar R.sign N le_rfl = [] :=
    stackAt_end_eq_nil wStar R.sign (R.word_eq_one iStar)
  let challenge' (r : Fin N) :
      (∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I q) × ZMod p :=
    match popPartner wStar R.sign r with
    | some a =>
      (gluePair I (fun j => (R.challenge r).fst j.val) (fun j => (R.challenge a).fst j.val),
        (R.challenge r).snd - (R.challenge a).snd)
    | none =>
      (gluePair I (fun j => (R.challenge r).fst j.val) (fun j => (R.challenge r).fst j.val), 0)
  have hch'_fst_L (r : Fin N) (j : {j : P // j ∉ I}) :
      (challenge' r).fst (Sum.inl j) = (R.challenge r).fst j.val := by
    dsimp only [challenge']
    cases popPartner wStar R.sign r <;> rfl
  have hch'_fst_R (r : Fin N) (j : {j : P // j ∉ I}) :
      (challenge' r).fst (Sum.inr j) = (R.challenge (partnerIdx wStar R.sign r)).fst j.val := by
    dsimp only [challenge', partnerIdx]
    cases popPartner wStar R.sign r <;> rfl
  refine ⟨{
    challenge := challenge'
    sign := R.sign
    mem_support := fun r => by
      rw [mem_support_glue_iff]
      dsimp only [challenge']
      cases hpop : popPartner wStar R.sign r with
      | none =>
        exact ⟨(R.challenge r).fst, (R.challenge r).snd, (R.challenge r).fst, (R.challenge r).snd,
          R.mem_support r, R.mem_support r, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, sub_self _⟩
      | some a =>
        exact ⟨(R.challenge r).fst, (R.challenge r).snd, (R.challenge a).fst, (R.challenge a).snd,
          R.mem_support r, R.mem_support a, fun i hi => (hI_agree i hi r a hpop).symm,
          fun _ => rfl, fun _ => rfl, rfl⟩
    target_ne_zero := by
      have heq : (∑ r : Fin N, if R.sign r then (challenge' r).snd else -(challenge' r).snd) =
          ∑ r : Fin N, if R.sign r then (R.challenge r).snd else -(R.challenge r).snd :=
        (Finset.sum_congr rfl fun r _ => by
          dsimp only [challenge']
          cases popPartner wStar R.sign r <;> rfl).trans
          (sum_glued_targets_eq wStar R.sign (fun r => (R.challenge r).snd) hstack_end)
      rw [heq]
      exact R.target_ne_zero
    word_eq_one := fun q => by
      cases q with
      | inl j =>
        simp_rw [hch'_fst_L]
        exact R.word_eq_one j.val
      | inr j =>
        simp_rw [hch'_fst_R]
        exact freeGroup_partner_eq_one wStar R.sign (fun r => (R.challenge r).fst j.val) hstack_end
  }, fun q => ?_⟩
  cases q with
  | inl j =>
    have hword_eq : (fun r => (challenge' r).fst (Sum.inl j)) =
        fun r => (R.challenge r).fst j.val :=
      funext fun r => hch'_fst_L r j
    rw [hword_eq]
    exact lt_of_le_of_ne (hiStar_max j.val) (fun heq => j.property ((hI_def j.val).mpr heq))
  | inr j =>
    have hword_eq : (fun r => (challenge' r).fst (Sum.inr j)) =
        fun r => (R.challenge (partnerIdx wStar R.sign r)).fst j.val :=
      funext fun r => hch'_fst_R r j
    rw [hword_eq]
    exact readingSeq_partner_lt wStar (fun r => (R.challenge r).fst j.val) R.sign
      (lt_of_le_of_ne (hiStar_max j.val) (fun heq => j.property ((hI_def j.val).mpr heq)))

private theorem exists_tensorBias_decay_of_orderedContradiction_aux.{w} {p : ℕ} [Fact p.Prime]
    {N : ℕ} :
    ∀ (hBound : Lex (Fin (N + 1) → Fin (N + 1)))
      {P : Type u} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type v} [∀ i, Fintype (Q i)]
      [∀ i, DecidableEq (Q i)]
      (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N),
      (∀ i : P, readingSeq (fun r => (R.challenge r).fst i) R.sign ≤ hBound) →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (α : Type w) [Fintype α] [DecidableEq α] (a : α → ZMod p),
          (∀ r : α, a r ≠ 0) →
          ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
            ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α := by
  intro hBound
  induction hBound using WellFoundedLT.induction with
  | ind hBound ih =>
    intro P _ _ _ Q _ _ Φ R hle
    let hPlayer (i : P) := readingSeq (fun r => (R.challenge r).fst i) R.sign
    obtain ⟨iStar, -, hiStar_max⟩ :=
      Finset.exists_max_image Finset.univ hPlayer Finset.univ_nonempty
    let hStar := hPlayer iStar
    let I : Finset P := Finset.univ.filter fun i => hPlayer i = hStar
    let wStar : Fin N → Q iStar := fun r => (R.challenge r).fst iStar
    have hI_agree (i : P) (hi : i ∈ I) (r a : Fin N) (hpop : popPartner wStar R.sign r = some a) :
        (R.challenge a).fst i = (R.challenge r).fst i := by
      have hlen_eq (s : ℕ) (hs : s ≤ N) :
          (stackAt (fun k => (R.challenge k).fst i) R.sign s hs).length =
          (stackAt wStar R.sign s hs).length :=
        congrArg (fun x => (ofLex x ⟨s, Nat.lt_succ_of_le hs⟩).val) (Finset.mem_filter.mp hi).2
      exact word_eq_of_popPartner (fun k => (R.challenge k).fst i) wStar R.sign r a hpop
        (stackAt_eq_of_length_eq _ _ _ _ _ fun s hs => hlen_eq s (hs.trans (Nat.le_of_lt r.isLt)))
        (stackAt_eq_of_length_eq _ _ _ _ _ fun s hs => hlen_eq s (hs.trans r.isLt))
    have hglue_lift (ρ₀ : ℝ) (hρ₀_nn : 0 ≤ ρ₀) (hρ₀_lt : ρ₀ < 1)
        (hdecay : ∀ (α : Type w) [Fintype α] [DecidableEq α] (a : α → ZMod p),
          (∀ r : α, a r ≠ 0) →
          ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
            ‖(Φ.glue I).tensorBias a (glueStrat I F)‖ ≤ ρ₀ ^ Fintype.card α) :
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
          ∀ (α : Type w) [Fintype α] [DecidableEq α] (a : α → ZMod p),
            (∀ r : α, a r ≠ 0) →
            ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
              ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α := by
      refine ⟨√ρ₀, Real.sqrt_nonneg _,
        (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hρ₀_lt),
        fun α _ _ a ha F hF => ?_⟩
      have hsq : ‖Φ.tensorBias a F‖ ^ 2 ≤ (√ρ₀ ^ Fintype.card α) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ₀_nn]
        exact (norm_tensorBias_sq_le_glue Φ I a F hF).trans (hdecay α a ha F hF)
      exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mp hsq
    by_cases hI_univ : I = Finset.univ
    · obtain ⟨hEmp, hsupp⟩ := glued_empty_two_targets Φ R iStar I hI_univ hI_agree
      obtain ⟨ρ₀, hρ₀_nn, hρ₀_lt, hdecay₀⟩ := norm_tensorBias_le_of_isEmpty (Φ.glue I) hsupp
      exact hglue_lift ρ₀ hρ₀_nn hρ₀_lt fun α _ _ a ha F _ => hdecay₀ α a ha (glueStrat I F)
    · obtain ⟨R', hlt_all⟩ := glued_orderedContradiction Φ R iStar
        (fun i => hiStar_max i (Finset.mem_univ _)) I
        (fun i => by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) hI_agree
      have hJ_ne : Nonempty ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) := by
        obtain ⟨j, hj⟩ : ∃ j : P, j ∉ I := by
          by_contra hall; push Not at hall; exact hI_univ (Finset.eq_univ_iff_forall.mpr hall)
        exact ⟨Sum.inl ⟨j, hj⟩⟩
      obtain ⟨qMax, -, hqMax⟩ := Finset.exists_max_image Finset.univ
        (fun q => readingSeq (fun r => (R'.challenge r).fst q) R'.sign) Finset.univ_nonempty
      obtain ⟨ρ₁, hρ₁_nn, hρ₁_lt, hdecay₁⟩ := ih _ ((hlt_all qMax).trans_le (hle iStar))
        (Φ.glue I) R' (fun q => hqMax q (Finset.mem_univ q))
      exact hglue_lift ρ₁ hρ₁_nn hρ₁_lt fun α _ _ a ha F hF =>
        hdecay₁ α a ha (glueStrat I F) fun q x => by
          cases q with
          | inl j => exact hF j.val x
          | inr j => simpa only [glueStrat, Complex.norm_conj] using hF j.val x

/-- Tensorized exponential decay from an ordered contradiction ([BravermanMinzer2026]): if a
generalized XOR game `Φ` over `𝔽_p` on a nonempty player set `P` admits an ordered contradiction of
length `N`, then there exists `ρ ∈ [0, 1)` depending only on `Φ` such that
`‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α` for every finite index set `α`, nonzero character vector
`a : α → ZMod p`, and `1`-bounded `F`. -/
theorem exists_tensorBias_decay_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type u} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type v} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (α : Type*) [Fintype α] [DecidableEq α] (a : α → ZMod p),
        (∀ r : α, a r ≠ 0) →
        ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
          ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α := by
  classical
  obtain ⟨iMax, -, hiMax⟩ := Finset.exists_max_image Finset.univ
    (fun i : P => readingSeq (fun r => (R.challenge r).fst i) R.sign) Finset.univ_nonempty
  exact exists_tensorBias_decay_of_orderedContradiction_aux _ Φ R
    (fun i => hiMax i (Finset.mem_univ i))

end GluingDescent

end Cslib.PCP.GeneralizedXORGame
