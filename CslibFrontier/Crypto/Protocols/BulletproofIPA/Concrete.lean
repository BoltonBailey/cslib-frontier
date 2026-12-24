/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.BulletproofIPA
public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Probability
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Concrete Security and AFK22 Tree Extraction for Bulletproofs IPA

This module lifts the algebraic 4-special-soundness extractor (`IPATree.extract`) of
`CslibFrontier.Crypto.Protocols.BulletproofIPA` into:

1. **AFK22 without-replacement tree extraction (`ipaProtocol`, `ipaExtractFromSeven`,
   `ipa_relaxedSpecialSound`, `ipaTreeExtract`, `ipaTreeExtractBounded`, `ipaTreeExtract_sound`,
   `ipaTreeExtractBounded_sound`, `ipaTreeExtractBounded_cost_le`, `ipaTreeExtract_prob_ge_sum`,
   `ipaTreeExtract_prob_ge_exact`, `ipaTreeExtract_truncated_half_loss`):** instantiates
   `CslibFrontier.Crypto.Protocols.TreeSpecialSound` with `7` distinct challenges per round
   (yielding `4` challenges with pairwise-distinct squares via `card_units_ge_seven_distinct_sq`),
   obtaining noncomputable relaxed special soundness and the linear AFK22 extraction lower bound
   `acceptProb - 6 * k / (|F| - 1) ≤ Pr[extracted]` (and exact multiplicative / Markov-truncated
   bounds under `8 ≤ |F|`) for arbitrary round counts `k` including `k = O(log n)` (word-level
   strict-PPT and `DiscreteLog` reduction integration is tracked in `#12979`).
2. **Interactive IPA provers & relation-free soundness (`IpaProver`,
   `ipaNoWitnessSoundnessGame`, `ipaProverToInteractive`, `acceptProb_ipaProverToInteractive`,
   `succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation`,
   `ipaInteractive_indistinguishable_of_noRelation`):** links `IpaProver` to
   `TreeSpecialSound.InteractiveProver` and proves concrete `6 * k n / (|F n| - 1)` soundness and
   asymptotic indistinguishability for non-surjective, relation-free modules
   (`IsEmpty (DLRelation (gens n))`, which requires module dimension at least `2 * 2 ^ k n + 1`
   and fails in prime-order groups).

## Main definitions

* `Cslib.Crypto.Protocols.BulletproofIPA.IsNontrivialDLRelation`: predicate asserting that an
  `IPABasisDecomp` is a nontrivial discrete-log relation for `gens`.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaRoundSpec`, `ipaRounds`, `ipaVerifyTree`,
  `ipaProtocol`, `ipaExtractFromSeven`, `ipaTreeExtract`, `ipaTreeExtractBounded`:
  `TreeSpecialSound` protocol and unbounded / budget-bounded without-replacement AFK22
  witness-or-relation extractors for `k`-round Bulletproofs IPA.
* `Cslib.Crypto.Protocols.BulletproofIPA.IpaProver`, `HasIpaWitness`, `runIpaRounds`,
  `ipaNoWitnessSoundnessGame`, `ipaProverToInteractive`: adaptive `k`-round interactive IPA prover
  and witnessless soundness game.

## Main results

* `Cslib.Crypto.Protocols.BulletproofIPA.ipa_relaxedSpecialSound`: `7`-tree relaxed special
  soundness for `k`-round Bulletproofs IPA.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaTreeExtract_sound`,
  `ipaTreeExtractBounded_sound`, `ipaTreeExtractBounded_cost_le`,
  `ipaTreeExtract_prob_ge_sum`, `ipaTreeExtract_prob_ge_exact`,
  `ipaTreeExtract_truncated_half_loss`: soundness, hard worst-case leaf-call ceiling, unconditional
  linear AFK22 bound, exact multiplicative bound, and Markov-truncated worst-case extraction bound.
* `Cslib.Crypto.Protocols.BulletproofIPA.acceptProb_ipaProverToInteractive`: exact equality
  between `runIpaRounds` and `TreeSpecialSound.InteractiveProver.acceptProb`.
* `Cslib.Crypto.Protocols.BulletproofIPA.succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation`
  and `ipaInteractive_indistinguishable_of_noRelation`: concrete and asymptotic soundness in
  relation-free modules.
-/

public section

namespace Cslib.Crypto.Protocols.BulletproofIPA

open Cslib.Crypto Cslib.Crypto.Protocols.TreeSpecialSound Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

section ChallengeUnits

private theorem card_subset_sq_eq_le {F : Type} [Field F] [DecidableEq F] (Sfin : Finset Fˣ)
    (u₀ : Fˣ) :
    (Sfin.filter fun u : Fˣ => u.val ^ 2 = u₀.val ^ 2).card ≤ 2 := by
  have hsub :
      Sfin.filter (fun u : Fˣ => u.val ^ 2 = u₀.val ^ 2) ⊆ ({u₀, -u₀} : Finset Fˣ) := by
    intro u hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hu).2 with h | h
    · rw [Finset.mem_insert]; exact Or.inl (Units.ext h)
    · rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Units.ext h)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

open Classical in
private theorem exists_not_mem_sq_filter {F : Type} [Field F] (Sfin bad : Finset Fˣ)
    (hsub : bad ⊆ Sfin) (hbad : bad.card < Sfin.card) :
    ∃ x ∈ Sfin, x ∉ bad ∧
      (bad ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x.val ^ 2) ⊆ Sfin ∧
      (bad ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x.val ^ 2).card ≤ bad.card + 2 := by
  have hne : (Sfin \ bad).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hsub]; omega)
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, hx.1, hx.2, Finset.union_subset hsub (Finset.filter_subset _ _), ?_⟩
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_subset_sq_eq_le Sfin x) _)

open Classical in
private theorem card_units_ge_seven_distinct_sq {F : Type} [Field F]
    (Sfin : Finset Fˣ) (hcard : 7 ≤ Sfin.card) :
    ∃ x : Fin 4 → Fˣ, (∀ j, x j ∈ Sfin) ∧
      Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := by
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < Sfin.card)
  let bad1 := Sfin.filter fun v : Fˣ => v.val ^ 2 = x0.val ^ 2
  have hsub1 : bad1 ⊆ Sfin := Finset.filter_subset _ _
  have hbad1 : bad1.card ≤ 2 := card_subset_sq_eq_le Sfin x0
  obtain ⟨x1, hx1, hnb1, hsub2, hbad2⟩ := exists_not_mem_sq_filter Sfin bad1 hsub1 (by omega)
  let bad2 := bad1 ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x1.val ^ 2
  have hbad2' : bad2.card ≤ 4 := by dsimp only [bad2]; omega
  obtain ⟨x2, hx2, hnb2, hsub3, hbad3⟩ := exists_not_mem_sq_filter Sfin bad2 hsub2 (by omega)
  let bad3 := bad2 ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x2.val ^ 2
  have hbad3' : bad3.card ≤ 6 := by dsimp only [bad3]; omega
  obtain ⟨x3, hx3, hnb3, _, _⟩ := exists_not_mem_sq_filter Sfin bad3 hsub3 (by omega)
  simp only [bad3, bad2, bad1, Finset.mem_union, Finset.mem_filter,
    not_or, not_and] at hnb1 hnb2 hnb3
  have hx10 : x1.val ^ 2 ≠ x0.val ^ 2 := hnb1 hx1
  have hx20 : x2.val ^ 2 ≠ x0.val ^ 2 := hnb2.1 hx2
  have hx21 : x2.val ^ 2 ≠ x1.val ^ 2 := hnb2.2 hx2
  have hx30 : x3.val ^ 2 ≠ x0.val ^ 2 := hnb3.1.1 hx3
  have hx31 : x3.val ^ 2 ≠ x1.val ^ 2 := hnb3.1.2 hx3
  have hx32 : x3.val ^ 2 ≠ x2.val ^ 2 := hnb3.2 hx3
  refine ⟨![x0, x1, x2, x3], fun j => ?_, fun i j hij => ?_⟩
  · fin_cases j <;> simp [hx0, hx1, hx2, hx3]
  · fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] <;>
      first
      | exact absurd rfl hij
      | exact hx10 | exact hx20 | exact hx21 | exact hx30 | exact hx31 | exact hx32
      | exact hx10.symm | exact hx20.symm | exact hx21.symm
      | exact hx30.symm | exact hx31.symm | exact hx32.symm

end ChallengeUnits

section TreeSpecialSoundExtraction

/-- Predicate asserting that `d` is a nontrivial discrete-log relation for `gens`. -/
@[expose] def IsNontrivialDLRelation {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {m : ℕ} (gens : IPAGens F G m) (d : IPABasisDecomp F m) : Prop :=
  ((∃ i, d.a i ≠ 0) ∨ (∃ i, d.b i ≠ 0) ∨ d.z ≠ 0) ∧ ipaBasisCommit gens d = 0

/-- One public-coin IPA round specification: prover sends `IPARound G`, verifier draws `Fˣ`. -/
abbrev ipaRoundSpec (F G : Type) [Field F] [Fintype F] [DecidableEq F] : RoundSpec where
  Msg := IPARound G
  Chal := Fˣ

/-- Round list for a `k`-round Bulletproofs IPA protocol. -/
abbrev ipaRounds (F G : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    List RoundSpec :=
  List.replicate k (ipaRoundSpec F G)

open Classical in
/-- Recursive verification predicate for a `k`-round IPA transcript in `TreeSpecialSound`. -/
@[expose] noncomputable def ipaVerifyTree {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    (k : ℕ) → IPAGens F G (2 ^ k) → G →
      AllMsgs (ipaRounds F G k) → AllChals (ipaRounds F G k) → F × F → Bool
  | 0, gens, P, _, _, (a, b) => decide (ipaCommit gens ⟨fun _ => a, fun _ => b⟩ = P)
  | m + 1, gens, P, (round, ms), (x, cs), resp =>
    ipaVerifyTree m (ipaFoldGenerators gens x) (ipaFoldTarget P round x) ms cs resp

/-- `k`-round Bulletproofs IPA packaged as a `TreeSpecialSound.MultiRoundProtocol`. -/
@[expose] noncomputable def ipaProtocol (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    MultiRoundProtocol (IPAGens F G (2 ^ k) × G) where
  rounds := ipaRounds F G k
  Resp := F × F
  verify inst ms cs resp := ipaVerifyTree k inst.1 inst.2 ms cs resp

open Classical in
private noncomputable def ipaTreeOfSeven {F G : Type} [Field F] [Fintype F] [DecidableEq F] :
    (k : ℕ) → TranscriptTree (F × F) (ipaRounds F G k) (List.replicate k 7) → IPATree F G k
  | 0, .leaf (a, b) => .leaf a b
  | m + 1, .node round chal inj children =>
    let S : Finset Fˣ := Finset.univ.image chal
    have hcard : 7 ≤ S.card := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    let h4 := card_units_ge_seven_distinct_sq S hcard
    let x : Fin 4 → Fˣ := h4.choose
    let hxMem : ∀ j, x j ∈ S := h4.choose_spec.1
    let hxPair : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := h4.choose_spec.2
    let idx (j : Fin 4) : Fin 7 := (Finset.mem_image.mp (hxMem j)).choose
    .node round x hxPair fun j => ipaTreeOfSeven m (children (idx j))

open Classical in
private theorem ipaTreeOfSeven_accepts {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ (k : ℕ) (gens : IPAGens F G (2 ^ k)) (P : G)
      (t : TranscriptTree (F × F) (ipaRounds F G k) (List.replicate k 7)),
      t.AllAccept (ipaVerifyTree k gens P) → (ipaTreeOfSeven k t).Accepts gens P
  | 0, gens, P, .leaf (a, b), hAcc => by
    simpa [ipaTreeOfSeven, IPATree.Accepts, TranscriptTree.AllAccept, ipaVerifyTree] using hAcc
  | m + 1, gens, P, .node round chal inj children, hAcc => by
    intro j
    let S : Finset Fˣ := Finset.univ.image chal
    have hcard : 7 ≤ S.card := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    let h4 := card_units_ge_seven_distinct_sq S hcard
    have hEq : chal (Finset.mem_image.mp (h4.choose_spec.1 j)).choose = h4.choose j :=
      (Finset.mem_image.mp (h4.choose_spec.1 j)).choose_spec.2
    have hchild := hAcc (Finset.mem_image.mp (h4.choose_spec.1 j)).choose
    rw [hEq] at hchild
    exact ipaTreeOfSeven_accepts m _ _ _ hchild

open Classical in
/-- Noncomputable extractor mapping a `7`-branching `k`-round IPA `TranscriptTree` to either an
`IPAWitness` or a nontrivial `IPABasisDecomp` relation via `IPATree.extract` (`Classical.choose`
witness selection; word-level strict-PPT certification is tracked in `#12979`). -/
noncomputable def ipaExtractFromSeven (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) (inst : IPAGens F G (2 ^ k) × G)
    (t : TranscriptTree (F × F) (ipaRounds F G k) (List.replicate k 7)) :
    IPAWitness F (2 ^ k) ⊕ IPABasisDecomp F (2 ^ k) :=
  let tree := ipaTreeOfSeven k t
  if h : tree.Accepts inst.1 inst.2 then
    match tree.extract inst.1 inst.2 h with
    | .witness w _ => .inl w
    | .relation rel => .inr rel.coeffs
  else
    .inl ⟨0, 0⟩

/-- `k`-round Bulletproofs IPA satisfies `7`-tree relaxed special soundness (via
`ipaExtractFromSeven`). -/
theorem ipa_relaxedSpecialSound (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) :
    RelaxedSpecialSound (fun inst w => ipaCommit inst.1 w = inst.2)
      (fun inst d => IsNontrivialDLRelation inst.1 d)
      (ipaProtocol F G k) (List.replicate k 7) (ipaExtractFromSeven F G k) := by
  intro inst t hAcc
  have htree : (ipaTreeOfSeven k t).Accepts inst.1 inst.2 :=
    ipaTreeOfSeven_accepts k inst.1 inst.2 t hAcc
  unfold ipaExtractFromSeven
  simp only [htree, ↓reduceDIte]
  cases hres : (ipaTreeOfSeven k t).extract inst.1 inst.2 htree with
  | witness w hP => exact hP
  | relation rel => exact ⟨rel.nontrivial, rel.sum_eq_zero⟩

/-- Without-replacement AFK22 tree extractor for `k`-round Bulletproofs IPA via
`TreeSpecialSound.treeExtractWith`, returning either a valid `IPAWitness` or a nontrivial
`IPABasisDecomp` relation together with its base-leaf query count. -/
@[expose] noncomputable def ipaTreeExtract (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) (inst : IPAGens F G (2 ^ k) × G)
    (P : InteractiveProver (F × F) (ipaRounds F G k)) :
    PMF (Option (IPAWitness F (2 ^ k) ⊕ IPABasisDecomp F (2 ^ k)) × ℕ) :=
  treeExtractWith (ipaProtocol F G k) (by simp [ipaProtocol, ipaRounds])
    (ipaExtractFromSeven F G k) inst P

private theorem ipaKnowledgeErrorSum_eq (F G : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    knowledgeErrorSum (ipaRounds F G k) (List.replicate k 7) =
      (6 * k : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp [ipaRounds, knowledgeErrorSum]
  | succ m ih =>
    simp only [ipaRounds, List.replicate_succ, knowledgeErrorSum, ipaRoundSpec,
      Fintype.card_units] at ih ⊢
    rw [ih, ← add_div]
    push_cast
    ring

/-- Soundness of `ipaTreeExtract`: every `(some res, cost)` in support yields either a valid
`IPAWitness` (`ipaCommit inst.1 w = inst.2`) or a nontrivial discrete-log relation
(`IsNontrivialDLRelation inst.1 d`). -/
theorem ipaTreeExtract_sound (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) (inst : IPAGens F G (2 ^ k) × G)
    (P : InteractiveProver (F × F) (ipaRounds F G k))
    {res : IPAWitness F (2 ^ k) ⊕ IPABasisDecomp F (2 ^ k)} {cost : ℕ}
    (hw : (some res, cost) ∈ (ipaTreeExtract F G k inst P).support) :
    match res with
    | .inl w => ipaCommit inst.1 w = inst.2
    | .inr d => IsNontrivialDLRelation inst.1 d := by
  have h := treeExtractWith_sound (ipa_relaxedSpecialSound F G k) hw
  cases res <;> exact h

/-- **Unconditional linear AFK22 extraction bound:** for arbitrary `(F, G)` and arbitrary round
count `k` (including `k = O(log n)`), `ipaTreeExtract` extracts a witness or discrete-log relation
with probability at least `P.acceptProb (ipaVerifyTree k inst.1 inst.2) - 6 * k / (|F| - 1)`. -/
theorem ipaTreeExtract_prob_ge_sum (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) (inst : IPAGens F G (2 ^ k) × G)
    (P : InteractiveProver (F × F) (ipaRounds F G k)) :
    P.acceptProb (ipaVerifyTree k inst.1 inst.2) - (6 * k : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) ≤
      ((ipaTreeExtract F G k inst P).map (fun r => r.1.isSome) true).toReal := by
  have hLen : (List.replicate k 7).length = (ipaRounds F G k).length := by simp [ipaRounds]
  have hMap : (ipaTreeExtract F G k inst P).map (fun r => r.1.isSome) =
      (treeExtract hLen P (ipaVerifyTree k inst.1 inst.2)).map (fun r => r.1.isSome) := by
    dsimp only [ipaTreeExtract, treeExtractWith]
    rw [PMF.map_comp]
    refine congrArg (fun f => PMF.map f _) (funext fun ⟨ot, _⟩ => by cases ot <;> rfl)
  rw [hMap, ← ipaKnowledgeErrorSum_eq F G k]
  exact le_treeExtract_prob_sum hLen P (ipaVerifyTree k inst.1 inst.2)

private theorem ipaRounds_zip_bounds (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (hF : 8 ≤ Fintype.card F) :
    ∀ rk ∈ (ipaRounds F G k).zip (List.replicate k 7), rk.2 ≤ Fintype.card rk.1.Chal := by
  intro rk hrk
  have hmem := List.of_mem_zip hrk
  simp only [ipaRounds, List.mem_replicate] at hmem
  rcases hmem with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  rw [h1, h2]
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  dsimp only [ipaRoundSpec]
  omega

/-- **Exact multiplicative AFK22 extraction bound:** whenever `8 ≤ |F|` (so `7 ≤ |Fˣ|`),
`ipaTreeExtract` succeeds with probability at least `(ε - κ_tree) / (1 - κ_tree)`. -/
theorem ipaTreeExtract_prob_ge_exact (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) (hF : 8 ≤ Fintype.card F)
    (inst : IPAGens F G (2 ^ k) × G)
    (P : InteractiveProver (F × F) (ipaRounds F G k)) :
    (P.acceptProb (ipaVerifyTree k inst.1 inst.2) -
        knowledgeErrorProd (ipaRounds F G k) (List.replicate k 7)) /
      (1 - knowledgeErrorProd (ipaRounds F G k) (List.replicate k 7)) ≤
      ((ipaTreeExtract F G k inst P).map (fun r => r.1.isSome) true).toReal :=
  le_treeExtractWith_prob_exact (ipaProtocol F G k) (by simp [ipaProtocol, ipaRounds])
    (ipaRounds_zip_bounds F G k hF) (ipaExtractFromSeven F G k) inst P

/-- Budget-bounded without-replacement AFK22 tree extractor for `k`-round Bulletproofs IPA via
`TreeSpecialSound.treeExtractWithBounded`: aborts with `none` after at most `maxRuns` leaf prover
calls and otherwise returns a valid `IPAWitness` or a nontrivial `IPABasisDecomp` relation. -/
@[expose] noncomputable def ipaTreeExtractBounded (F G : Type) [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (k maxRuns : ℕ)
    (inst : IPAGens F G (2 ^ k) × G) (P : InteractiveProver (F × F) (ipaRounds F G k)) :
    PMF (Option (IPAWitness F (2 ^ k) ⊕ IPABasisDecomp F (2 ^ k)) × ℕ) :=
  treeExtractWithBounded (ipaProtocol F G k) (by simp [ipaProtocol, ipaRounds])
    (ipaExtractFromSeven F G k) maxRuns inst P

/-- Soundness of `ipaTreeExtractBounded`: every `(some res, cost)` in support yields either a valid
`IPAWitness` or a nontrivial discrete-log relation. -/
theorem ipaTreeExtractBounded_sound (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k maxRuns : ℕ) (inst : IPAGens F G (2 ^ k) × G)
    (P : InteractiveProver (F × F) (ipaRounds F G k))
    {res : IPAWitness F (2 ^ k) ⊕ IPABasisDecomp F (2 ^ k)} {cost : ℕ}
    (hw : (some res, cost) ∈ (ipaTreeExtractBounded F G k maxRuns inst P).support) :
    match res with
    | .inl w => ipaCommit inst.1 w = inst.2
    | .inr d => IsNontrivialDLRelation inst.1 d := by
  have h := treeExtractWithBounded_sound (ipa_relaxedSpecialSound F G k) hw
  cases res <;> exact h

/-- Hard worst-case leaf-call ceiling for `ipaTreeExtractBounded`: every outcome in `support`
makes at most `maxRuns` leaf prover calls. -/
theorem ipaTreeExtractBounded_cost_le (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k maxRuns : ℕ) (inst : IPAGens F G (2 ^ k) × G)
    (P : InteractiveProver (F × F) (ipaRounds F G k))
    {o : Option (IPAWitness F (2 ^ k) ⊕ IPABasisDecomp F (2 ^ k))} {cost : ℕ}
    (hm : (o, cost) ∈ (ipaTreeExtractBounded F G k maxRuns inst P).support) :
    cost ≤ maxRuns :=
  treeExtractWithBounded_cost_le hm

/-- **Markov-truncated half-loss extraction bound for `ipaTreeExtractBounded`:** whenever
`8 ≤ |F|` and `ε := acceptProb - κ_tree > 0`, running the budget-bounded extractor with
`maxRuns ≥ 2 * 7 ^ k / ε` achieves extraction probability at least `ε / 2` while halting at
`maxRuns` leaf prover calls. -/
theorem ipaTreeExtract_truncated_half_loss (F G : Type) [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (k : ℕ) (hF : 8 ≤ Fintype.card F)
    (inst : IPAGens F G (2 ^ k) × G)
    (P : InteractiveProver (F × F) (ipaRounds F G k))
    (hε0 : 0 < P.acceptProb (ipaVerifyTree k inst.1 inst.2) -
      knowledgeErrorProd (ipaRounds F G k) (List.replicate k 7))
    {maxRuns : ℕ}
    (hcap : 2 * ((7 ^ k : ℕ) : ℝ) /
      (P.acceptProb (ipaVerifyTree k inst.1 inst.2) -
        knowledgeErrorProd (ipaRounds F G k) (List.replicate k 7)) ≤ maxRuns) :
    (P.acceptProb (ipaVerifyTree k inst.1 inst.2) -
      knowledgeErrorProd (ipaRounds F G k) (List.replicate k 7)) / 2 ≤
      ((ipaTreeExtractBounded F G k maxRuns inst P).map (fun r => r.1.isSome) true).toReal := by
  have hcap' : 2 * (((List.replicate k 7).prod : ℕ) : ℝ) /
      (P.acceptProb ((ipaProtocol F G k).verify inst) -
        knowledgeErrorProd (ipaProtocol F G k).rounds (List.replicate k 7)) ≤ maxRuns := by
    simpa [ipaProtocol, List.prod_replicate] using hcap
  exact treeExtractWith_truncated_half_loss (ipaProtocol F G k) (by simp [ipaProtocol, ipaRounds])
    (ipaRounds_zip_bounds F G k hF) (ipaExtractFromSeven F G k) inst P hε0 hcap'

end TreeSpecialSoundExtraction

section InteractiveSoundness

/-- Adaptive `k`-round interactive Bulletproofs IPA prover over `(F : ℕ → Type, G : ℕ → Type)`. -/
structure IpaProver (F G : ℕ → Type) [∀ n, Monoid (F n)] (k : ℕ → ℕ) where
  /-- Internal prover state indexed by security parameter `n`. -/
  State : ℕ → Type
  /-- Samples initial state and target commitment `P : G n`. -/
  init : (n : ℕ) → PMF (State n × G n)
  /-- Emits round cross-terms `(L, R)` and challenge-dependent state continuation. -/
  roundStep : (n : ℕ) → ℕ → State n → PMF (IPARound (G n) × ((F n)ˣ → State n))
  /-- Emits final length-`1` witness scalars `(a, b)` after `k n` folding rounds. -/
  final : (n : ℕ) → State n → PMF (F n × F n)

/-- Existence of a valid IPA witness `(a, b)` for `(gens, P)`. -/
@[expose] def HasIpaWitness {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (P : G) : Prop :=
  ∃ w : IPAWitness F n, ipaCommit gens w = P

open Classical in
/-- Recursive execution of `rem` remaining IPA folding rounds with uniform `Fˣ` challenges. -/
@[expose] noncomputable def runIpaRounds {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) :
    (rem : ℕ) → S → IPAGens F G (2 ^ rem) → G → PMF Bool
  | 0, s, gens, P => do
    let ⟨a, b⟩ ← final s
    return decide (ipaCommit gens ⟨fun _ => a, fun _ => b⟩ = P)
  | m + 1, s, gens, P => do
    let ⟨round, next⟩ ← roundStep (m + 1) s
    let x ← PMF.uniformOfFintype Fˣ
    runIpaRounds roundStep final m (next x) (ipaFoldGenerators gens x) (ipaFoldTarget P round x)

/-- Embed a stateful `IpaProver` continuation into `TreeSpecialSound.InteractiveProver`. -/
@[expose] noncomputable def ipaProverToInteractive {F G S : Type} [Field F] [Fintype F]
    [DecidableEq F] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S))) (final : S → PMF (F × F)) :
    (rem : ℕ) → S → InteractiveProver (F × F) (ipaRounds F G rem)
  | 0, s => .done (final s)
  | m + 1, s => .step (Fˣ → S) (roundStep (m + 1) s) fun next x =>
      ipaProverToInteractive roundStep final m (next x)

/-- Single-run acceptance probability of `ipaProverToInteractive` matches `runIpaRounds` exactly. -/
theorem acceptProb_ipaProverToInteractive {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) :
    ∀ (rem : ℕ) (s : S) (gens : IPAGens F G (2 ^ rem)) (P : G),
      (ipaProverToInteractive roundStep final rem s).acceptProb (ipaVerifyTree rem gens P) =
        (runIpaRounds roundStep final rem s gens P true).toReal
  | 0, s, gens, P => by
    dsimp only [ipaProverToInteractive, InteractiveProver.acceptProb, ipaRounds,
      List.replicate_zero, InteractiveProver.run, runIpaRounds]
    simp only [monad_bind_eq_bind, monad_pure_eq_pure, PMF.map_comp]
    rfl
  | m + 1, s, gens, P => by
    dsimp only [ipaProverToInteractive, ipaRounds, List.replicate_succ]
    rw [InteractiveProver.acceptProb_step, runIpaRounds]
    simp only [monad_bind_eq_bind]
    rw [bind_apply_toReal_tsum]
    refine tsum_congr fun p => congrArg _ ?_
    rw [toReal_uniformOfFintype_bind_apply]
    refine Finset.expect_congr rfl fun x _ => ?_
    exact acceptProb_ipaProverToInteractive roundStep final m (p.2 x)
      (ipaFoldGenerators gens x) (ipaFoldTarget P p.1 x)

open Classical in
/-- Interactive `k n`-round IPA witnessless-soundness game for non-surjective, relation-free
generator families (`IsEmpty (DLRelation (gens n))`): prover wins iff it opens a commitment `P`
with no valid IPA witness (`¬ HasIpaWitness (gens n) P`). In prime-order cryptographic groups
(`dim_F G = 1` with a nonzero generator), `HasIpaWitness` holds everywhere so this predicate is
unsatisfiable; use `ipaTreeExtract` there instead. -/
@[expose] noncomputable def ipaNoWitnessSoundnessGame (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)]
    (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n)) (prover : IpaProver F G k)
    (n : ℕ) : Game := do
  let ⟨s, P⟩ ← prover.init n
  let ok ← runIpaRounds (prover.roundStep n) (prover.final n) (k n) s (gens n) P
  return ok && decide (¬ HasIpaWitness (gens n) P)

open Classical in
/-- **Information-theoretic soundness in relation-free modules:** whenever `gens n` admits no
nontrivial discrete-log relation (`IsEmpty (DLRelation (gens n))`, possible when module dimension
is at least the generator count; never in prime-order groups with `≥ 2` generators), every adaptive
`k n`-round prover wins `ipaNoWitnessSoundnessGame` with probability at most
`6 * k n / (Fintype.card (F n) - 1)`. -/
theorem succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation (F G : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) (n : ℕ) (hNo : IsEmpty (DLRelation (gens n))) :
    Game.succProbability (ipaNoWitnessSoundnessGame F G k gens prover n) ≤
      ((6 * k n : ℕ) : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  simp only [ipaNoWitnessSoundnessGame, monad_bind_eq_bind, monad_pure_eq_pure]
  rw [bind_apply_toReal_tsum]
  refine tsum_toReal_mul_le_of_support (prover.init n)
    (summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one _ _)) fun x _ => ?_
  rw [bind_apply_toReal, Fintype.sum_bool]
  by_cases hH : HasIpaWitness (gens n) x.2
  · simp only [hH, not_true_eq_false, decide_false, Bool.and_false, PMF.pure_apply_of_ne false true
      (by decide), ENNReal.toReal_zero, mul_zero, add_zero]
    positivity
  · simp only [hH, not_false_eq_true, decide_true, Bool.and_true, PMF.pure_apply_self,
      PMF.pure_apply_of_ne false true (by decide), ENNReal.toReal_one, ENNReal.toReal_zero,
      mul_one, mul_zero, add_zero]
    let P_int := ipaProverToInteractive (prover.roundStep n) (prover.final n) (k n) x.1
    have hacc := acceptProb_ipaProverToInteractive (prover.roundStep n) (prover.final n)
      (k n) x.1 (gens n) x.2
    have hge := ipaTreeExtract_prob_ge_sum (F n) (G n) (k n) (gens n, x.2) P_int
    have hzero : ((ipaTreeExtract (F n) (G n) (k n) (gens n, x.2) P_int).map
        (fun r => r.1.isSome) true).toReal = 0 := by
      have hmap : (ipaTreeExtract (F n) (G n) (k n) (gens n, x.2) P_int).map
          (fun r => r.1.isSome) true = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        rintro ⟨ot, cost⟩
        cases ot with
        | none => simp
        | some res =>
          by_cases hsup : (some res, cost) ∈
              (ipaTreeExtract (F n) (G n) (k n) (gens n, x.2) P_int).support
          · exfalso
            have hsnd := ipaTreeExtract_sound (F n) (G n) (k n) (gens n, x.2) P_int hsup
            cases res with
            | inl w => exact hH ⟨w, hsnd⟩
            | inr d => exact hNo.false ⟨d, hsnd.1, hsnd.2⟩
          · rw [PMF.mem_support_iff, not_not] at hsup
            simp [hsup]
      simp [hmap]
    have hle : (runIpaRounds (prover.roundStep n) (prover.final n) (k n) x.1 (gens n) x.2
        true).toReal ≤ (6 * (k n : ℝ)) / ((Fintype.card (F n) - 1 : ℕ) : ℝ) := by
      linarith
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hle

/-- **Information-theoretic asymptotic soundness in relation-free modules:** whenever `gens n`
admits no nontrivial discrete-log relation (`dim_F G ≥ 2 * 2 ^ k n + 1`; false in prime-order
groups with `≥ 2` generators) and `6 * k n / (Fintype.card (F n) - 1)` is negligible,
`ipaNoWitnessSoundnessGame` is asymptotically indistinguishable from `PMF.pure false` against
arbitrary provers. -/
theorem ipaInteractive_indistinguishable_of_noRelation (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n)))
    (hNegl : Negligible (fun n => ((6 * k n : ℕ) : ℝ≥0) /
      ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0))) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F G k gens) (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  intro prover _
  exact negligible_of_le hNegl fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation F G k gens prover n (hNo n)

end InteractiveSoundness

end Cslib.Crypto.Protocols.BulletproofIPA
