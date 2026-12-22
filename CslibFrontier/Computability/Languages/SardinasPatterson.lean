/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Option
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Logic.Relation

/-!
# Sardinas–Patterson Decision Procedure for Finite Word Codes

A language `S : Set (List α)` over an arbitrary alphabet `α` is a *word code* (uniquely
decodable) when concatenation (`List.flatten`) is injective on lists of codewords, which is
Mathlib's `InformationTheory.IsUniquelyDecodable S`. In particular, a word code cannot contain
the empty word `[]` (`InformationTheory.IsUniquelyDecodable.epsilon_notMem`), whereas `∅` is
vacuously uniquely decodable.

Following Sardinas and Patterson [SardinasPatterson1953] and the finite-language,
unrestricted-concatenation specialization of Theorem 3.2 in Jürgensen and Konstantinidis
[JurgensenKonstantinidis1997, Section 3, p. 527, named in Section 4, p. 533], this module
formalizes:

1. **Semantic Sardinas–Patterson characterization** for an arbitrary language `S : Set (List α)`:
   starting from the non-empty initial dangling suffixes `IsInitialResidual S` (`S⁻¹ S \ {[]}`)
   and closing under one-step residuals `ResidualStep S u v` (`∃ c ∈ S, c ++ v = u ∨ u ++ v = c`),
   `S` is uniquely decodable if and only if `[] ∉ S` and `[]` is not reachable as a residual
   (`isUniquelyDecodable_iff_not_isResidual_nil`), equivalently `[] ∉ S` and no codeword of `S`
   is reachable (`isResidual_nil_iff_exists_mem`).
2. **Executable finite residual search** for any finite code `C : Finset (List α)` over any
   alphabet with `[DecidableEq α]`: every reachable residual lies in the finite suffix universe
   `suffixUniverse C` (all suffixes of codewords in `C`), so iterating `U ↦ U ∪ (C⁻¹ U ∪ U⁻¹ C)`
   from `initialResiduals C` is proved to reach a fixpoint in at most `(suffixUniverse C).card`
   steps (`reachResiduals_fixpoint`), computing the exact reachable residual set
   (`mem_reachResiduals`).
3. **Verified decision procedure and prefix-code specialization**: `sardinasPatterson C = true`
   if and only if `InformationTheory.IsUniquelyDecodable (C : Set (List α))`
   (`sardinasPatterson_eq_true_iff`), providing a computable `Decidable` instance
   (`instDecidableIsUniquelyDecodableFinset`). Prefix-free codes are precisely those with empty
   initial and reachable residual sets (`initialResiduals_eq_empty_iff`,
   `reachResiduals_eq_empty_iff`), giving a computable `Decidable` instance for
   `InformationTheory.IsPrefixFree (C : Set (List α))` as well.

## Main definitions

* `Cslib.Language.IsInitialResidual`: non-empty dangling suffixes `u` with `c₁ ++ u = c₂` for
  `c₁, c₂ ∈ S`.
* `Cslib.Language.ResidualStep`: one-step residual transition `c ++ v = u ∨ u ++ v = c` (`c ∈ S`).
* `Cslib.Language.IsResidual`: words reachable from `IsInitialResidual S` by `ResidualStep S`.
* `Cslib.Language.residualQuotient`, `Cslib.Language.initialResiduals`,
  `Cslib.Language.residualStepSet`, `Cslib.Language.suffixUniverse`,
  `Cslib.Language.reachResidualsFuel`, `Cslib.Language.reachResiduals`: executable finite-set
  residual search.
* `Cslib.Language.sardinasPatterson`: executable Sardinas–Patterson decision procedure on
  `Finset (List α)`.

## Main results

* `Cslib.Language.isUniquelyDecodable_iff_not_isResidual_nil`: semantic Sardinas–Patterson
  theorem for arbitrary languages `S : Set (List α)`.
* `Cslib.Language.isResidual_nil_iff_exists_mem`: equivalence between reaching `[]` and
  intersecting the code `S`.
* `Cslib.Language.reachResiduals_fixpoint`: termination of the finite residual search at a
  fixpoint within `(suffixUniverse C).card` steps.
* `Cslib.Language.mem_reachResiduals`: exact soundness and completeness of `reachResiduals C`
  against `IsResidual (C : Set (List α))`.
* `Cslib.Language.sardinasPatterson_eq_true_iff`: exact correctness of `sardinasPatterson C`
  against `InformationTheory.IsUniquelyDecodable (C : Set (List α))`.
* `Cslib.Language.initialResiduals_eq_empty_iff`, `Cslib.Language.reachResiduals_eq_empty_iff`:
  prefix-code specialization characterizing `InformationTheory.IsPrefixFree (C : Set (List α))`.

## References

* [SardinasPatterson1953] A. A. Sardinas and G. W. Patterson, *A Necessary and Sufficient
  Condition for the Unique Decomposition of Coded Messages*, IRE Convention Record, 1953.
* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in *Handbook of
  Formal Languages, Volume 1: Word, Language, Grammar*, Springer, 1997, pp. 511–607
  (Theorem 3.2, Section 3, p. 527; Section 4, p. 533).
-/

public section

namespace Cslib.Language

section Semantic

variable {α : Type*}

/-- Non-empty initial dangling suffixes `S⁻¹ S \ {[]}` of a language `S : Set (List α)`. -/
@[expose] def IsInitialResidual (S : Set (List α)) (u : List α) : Prop :=
  u ≠ [] ∧ ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁ ++ u = c₂

/-- One-step Sardinas–Patterson residual relation `v ∈ S⁻¹ {u} ∪ {u}⁻¹ S`. -/
@[expose] def ResidualStep (S : Set (List α)) (u v : List α) : Prop :=
  ∃ c ∈ S, c ++ v = u ∨ u ++ v = c

/-- Words reachable from an initial dangling suffix of `S` via `ResidualStep S`. -/
@[expose] def IsResidual (S : Set (List α)) (v : List α) : Prop :=
  ∃ u, IsInitialResidual S u ∧ Relation.ReflTransGen (ResidualStep S) u v

/-- A language is prefix-free if and only if it has no initial dangling suffixes. -/
theorem forall_not_isInitialResidual_iff_isPrefixFree (S : Set (List α)) :
    (∀ u, ¬ IsInitialResidual S u) ↔ InformationTheory.IsPrefixFree S :=
  ⟨fun h x hx y hy ⟨u, hu⟩ => by
      cases u with
      | nil => exact (List.append_nil x ▸ hu)
      | cons a u => exact False.elim (h (a :: u) ⟨List.cons_ne_nil _ _, x, hx, y, hy, hu⟩),
    fun hpf u ⟨hu, c₁, hc₁, c₂, hc₂, hcu⟩ =>
      hu (List.append_right_eq_self.mp (hpf c₁ hc₁ c₂ hc₂ ⟨u, hcu⟩ ▸ hcu))⟩

/-- Every reachable residual `v` witnesses two codeword sequences with distinct leading codewords
whose flattenings differ by the trailing suffix `v`. -/
private theorem exists_witness_of_isResidual {S : Set (List α)} {v : List α}
    (hv : IsResidual S v) :
    ∃ a₁ a₂ : List α, ∃ t₁ t₂ : List (List α),
      (∀ w ∈ a₁ :: t₁, w ∈ S) ∧ (∀ w ∈ a₂ :: t₂, w ∈ S) ∧
      a₁ ≠ a₂ ∧ (a₁ :: t₁).flatten ++ v = (a₂ :: t₂).flatten := by
  rcases hv with ⟨u, ⟨hu_ne, c₁, hc₁, c₂, hc₂, hcu⟩, hreach⟩
  induction hreach with
  | refl =>
    exact ⟨c₁, c₂, [], [], by simpa using hc₁, by simpa using hc₂,
      fun h => hu_ne (by simp_all), by simpa using hcu⟩
  | tail _ hstep ih =>
    rcases ih with ⟨a₁, a₂, t₁, t₂, h₁, h₂, hne, hflat⟩
    rcases hstep with ⟨c, hc, hcx | hxc⟩
    · exact ⟨a₁, a₂, t₁ ++ [c], t₂, by grind, h₂, hne, by simp_all [List.append_assoc]⟩
    · exact ⟨a₂, a₁, t₂, t₁ ++ [c], h₂, by grind, hne.symm, by
        rw [← hflat]
        simp [hxc, List.append_assoc]⟩

/-- Peeling codeword sequences `M₁.flatten = u ++ M₂.flatten` yields a residual path from `u` to
`[]`. -/
private theorem reflTransGen_nil_of_flatten_eq_append {S : Set (List α)}
    {M₁ M₂ : List (List α)} {u : List α}
    (h₁ : ∀ w ∈ M₁, w ∈ S) (h₂ : ∀ w ∈ M₂, w ∈ S) (hflat : M₁.flatten = u ++ M₂.flatten) :
    Relation.ReflTransGen (ResidualStep S) u [] := by
  match M₁ with
  | [] =>
    simp only [List.flatten_nil, List.nil_eq, List.append_eq_nil_iff] at hflat
    rw [hflat.1]
  | c :: M₁' =>
    rw [List.flatten_cons] at hflat
    have hc : c ∈ S := h₁ c List.mem_cons_self
    have h₁' : ∀ w ∈ M₁', w ∈ S := fun w hw => h₁ w (List.mem_cons_of_mem _ hw)
    rcases List.append_eq_append_iff.mp hflat with ⟨v, hcv, htail⟩ | ⟨v, huv, htail⟩
    · exact .head ⟨c, hc, Or.inl hcv.symm⟩ (reflTransGen_nil_of_flatten_eq_append h₁' h₂ htail)
    · exact .head ⟨c, hc, Or.inr huv.symm⟩ (reflTransGen_nil_of_flatten_eq_append h₂ h₁' htail)
termination_by M₁.length + M₂.length

/-- Any distinct pair of codeword lists with equal flattening (when `[] ∉ S`) yields a residual
path to `[]`. -/
private theorem isResidual_nil_of_flatten_eq_ne {S : Set (List α)} (hε : [] ∉ S) :
    ∀ {L₁ L₂ : List (List α)},
      (∀ w ∈ L₁, w ∈ S) → (∀ w ∈ L₂, w ∈ S) →
      L₁.flatten = L₂.flatten → L₁ ≠ L₂ → IsResidual S []
  | [], [], _, _, _, hne => absurd rfl hne
  | [], w :: _, _, h₂, hflat, _ => (hε (by simp_all)).elim
  | w :: _, [], h₁, _, hflat, _ => (hε (by simp_all)).elim
  | a₁ :: t₁, a₂ :: t₂, h₁, h₂, hflat, hne => by
    have ht₁ : ∀ w ∈ t₁, w ∈ S := fun w hw => h₁ w (List.mem_cons_of_mem _ hw)
    have ht₂ : ∀ w ∈ t₂, w ∈ S := fun w hw => h₂ w (List.mem_cons_of_mem _ hw)
    rw [List.flatten_cons, List.flatten_cons] at hflat
    by_cases ha : a₁ = a₂
    · subst ha
      exact isResidual_nil_of_flatten_eq_ne hε ht₁ ht₂ (List.append_cancel_left hflat)
        (fun ht => hne (congrArg _ ht))
    · rcases List.append_eq_append_iff.mp hflat with ⟨u, hau, htu⟩ | ⟨u, hau, htu⟩
      · exact ⟨u, ⟨fun h0 => ha (by simpa [h0] using hau.symm),
          a₁, h₁ _ List.mem_cons_self, a₂, h₂ _ List.mem_cons_self, hau.symm⟩,
          reflTransGen_nil_of_flatten_eq_append ht₁ ht₂ htu⟩
      · exact ⟨u, ⟨fun h0 => ha (by simpa [h0] using hau),
          a₂, h₂ _ List.mem_cons_self, a₁, h₁ _ List.mem_cons_self, hau.symm⟩,
          reflTransGen_nil_of_flatten_eq_append ht₂ ht₁ htu⟩

/-- Reaching the empty word `[]` as a residual is equivalent to reaching some codeword of `S`. -/
theorem isResidual_nil_iff_exists_mem (S : Set (List α)) :
    IsResidual S [] ↔ ∃ c ∈ S, IsResidual S c := by
  constructor
  · rintro ⟨u, hu, hreach⟩
    rcases Relation.ReflTransGen.cases_tail hreach with h0 | ⟨w, huw, ⟨c, hc, hcw | hwc⟩⟩
    · exact absurd h0.symm hu.1
    · exact ⟨c, hc, u, hu, (by simpa using hcw : c = w) ▸ huw⟩
    · exact ⟨c, hc, u, hu, (by simpa using hwc : w = c) ▸ huw⟩
  · rintro ⟨c, hc, u, hu, huc⟩
    exact ⟨u, hu, huc.tail ⟨c, hc, Or.inl (List.append_nil c)⟩⟩

/-- **Sardinas–Patterson Characterization** ([SardinasPatterson1953]; the chapter
[JurgensenKonstantinidis1997], p. 527, credits the finite case of its Theorem 3.2 to that paper
but does not state this characterization): a language `S : Set (List α)` is uniquely decodable
(`List.flatten` is injective on lists of codewords from `S`) if and only if `[] ∉ S` and `[]`
is not reachable from the non-empty initial residuals `S⁻¹ S \ {[]}` under `ResidualStep S`. -/
theorem isUniquelyDecodable_iff_not_isResidual_nil (S : Set (List α)) :
    InformationTheory.IsUniquelyDecodable S ↔ [] ∉ S ∧ ¬ IsResidual S [] := by
  refine ⟨fun hud => ⟨hud.epsilon_notMem, fun hnil => ?_⟩,
    fun ⟨hε, hnil⟩ L₁ L₂ h₁ h₂ hflat => by_contra fun hne =>
      hnil (isResidual_nil_of_flatten_eq_ne hε h₁ h₂ hflat hne)⟩
  rcases exists_witness_of_isResidual hnil with ⟨a₁, a₂, t₁, t₂, h₁, h₂, hne, hflat⟩
  exact hne (List.cons.inj (hud (a₁ :: t₁) (a₂ :: t₂) h₁ h₂ (by simpa using hflat))).1

end Semantic

section FiniteDecisionProcedure

variable {α : Type*} [DecidableEq α]

/-- Computable finite left quotient `A⁻¹ B = {v | ∃ a ∈ A, ∃ b ∈ B, a ++ v = b}`. -/
@[expose] def residualQuotient (A B : Finset (List α)) : Finset (List α) :=
  A.biUnion fun a => B.biUnion fun b => (b.dropPrefix? a).toFinset

/-- Computable initial non-empty residuals `C⁻¹ C \ {[]}` of a finite code `C`. -/
@[expose] def initialResiduals (C : Finset (List α)) : Finset (List α) :=
  (residualQuotient C C).erase []

/-- Computable one-step Sardinas–Patterson residual image `C⁻¹ U ∪ U⁻¹ C`. -/
@[expose] def residualStepSet (C U : Finset (List α)) : Finset (List α) :=
  residualQuotient C U ∪ residualQuotient U C

/-- Finite universe of all suffixes of codewords in `C`, bounding the residual search space. -/
@[expose] def suffixUniverse (C : Finset (List α)) : Finset (List α) :=
  C.biUnion fun w => w.tails.toFinset

/-- Bounded fixpoint iteration for the Sardinas–Patterson residual search, terminating early as
soon as no new residuals are produced. -/
@[expose] def reachResidualsFuel (C : Finset (List α)) :
    ℕ → Finset (List α) → Finset (List α)
  | 0, visited => visited
  | fuel + 1, visited =>
    let next := visited ∪ residualStepSet C visited
    if next ⊆ visited then visited else reachResidualsFuel C fuel next

/-- Executable finite residual search computing the reachable Sardinas–Patterson residual set
starting from `initialResiduals C` with step budget `(suffixUniverse C).card`. -/
@[expose] def reachResiduals (C : Finset (List α)) : Finset (List α) :=
  reachResidualsFuel C (suffixUniverse C).card (initialResiduals C)

/-- **Sardinas–Patterson Decision Procedure** ([SardinasPatterson1953];
[JurgensenKonstantinidis1997], Theorem 3.2, p. 527): decides whether a finite word code
`C : Finset (List α)` is uniquely decodable. -/
@[expose] def sardinasPatterson (C : Finset (List α)) : Bool :=
  decide ([] ∉ C ∧ [] ∉ reachResiduals C)

/-- Membership specification of `residualQuotient`. -/
theorem mem_residualQuotient {A B : Finset (List α)} {v : List α} :
    v ∈ residualQuotient A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ++ v = b := by
  simp only [residualQuotient, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def,
    List.dropPrefix?_eq_some_iff, beq_iff_eq]
  grind

/-- Membership specification of `initialResiduals`. -/
theorem mem_initialResiduals {C : Finset (List α)} {u : List α} :
    u ∈ initialResiduals C ↔ IsInitialResidual (C : Set (List α)) u := by
  simp only [initialResiduals, Finset.mem_erase, mem_residualQuotient, IsInitialResidual,
    Finset.mem_coe]

/-- Membership specification of `residualStepSet`. -/
theorem mem_residualStepSet {C U : Finset (List α)} {v : List α} :
    v ∈ residualStepSet C U ↔ ∃ u ∈ U, ResidualStep (C : Set (List α)) u v := by
  simp only [residualStepSet, Finset.mem_union, mem_residualQuotient, ResidualStep, Finset.mem_coe]
  grind

/-- Membership specification of `suffixUniverse`. -/
theorem mem_suffixUniverse {C : Finset (List α)} {v : List α} :
    v ∈ suffixUniverse C ↔ ∃ w ∈ C, v <:+ w := by
  simp only [suffixUniverse, Finset.mem_biUnion, List.mem_toFinset, List.mem_tails]

private theorem initialResiduals_subset_suffixUniverse (C : Finset (List α)) :
    initialResiduals C ⊆ suffixUniverse C :=
  fun _ hu => by grind [mem_initialResiduals, IsInitialResidual, mem_suffixUniverse, List.IsSuffix]

private theorem residualStepSet_subset_suffixUniverse {C U : Finset (List α)}
    (hU : U ⊆ suffixUniverse C) : residualStepSet C U ⊆ suffixUniverse C := fun _ hv => by
  rcases mem_residualStepSet.mp hv with ⟨u, hu, c, hc, hcv | huv⟩
  · rcases mem_suffixUniverse.mp (hU hu) with ⟨w, hw, huw⟩
    exact mem_suffixUniverse.mpr ⟨w, hw, List.IsSuffix.trans ⟨c, hcv⟩ huw⟩
  · exact mem_suffixUniverse.mpr ⟨c, hc, u, huv⟩

private theorem subset_reachResidualsFuel (C : Finset (List α)) :
    ∀ (fuel : ℕ) (visited : Finset (List α)), visited ⊆ reachResidualsFuel C fuel visited
  | 0, _ => Finset.Subset.refl _
  | fuel + 1, visited => by
    simp only [reachResidualsFuel]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.subset_union_left.trans (subset_reachResidualsFuel C fuel _)

private theorem exists_reflTransGen_of_mem_reachResidualsFuel (C : Finset (List α)) :
    ∀ (fuel : ℕ) {visited : Finset (List α)} {v : List α},
      v ∈ reachResidualsFuel C fuel visited →
      ∃ u ∈ visited, Relation.ReflTransGen (ResidualStep (C : Set (List α))) u v
  | 0, _, v, hv => ⟨v, hv, .refl⟩
  | fuel + 1, visited, v, hv => by
    dsimp only [reachResidualsFuel] at hv
    split_ifs at hv with hsub
    · exact ⟨v, hv, .refl⟩
    · rcases exists_reflTransGen_of_mem_reachResidualsFuel C fuel hv with ⟨w, hw, hwv⟩
      rcases Finset.mem_union.mp hw with hw_vis | hw_step
      · exact ⟨w, hw_vis, hwv⟩
      · rcases mem_residualStepSet.mp hw_step with ⟨u, hu, huw⟩
        exact ⟨u, hu, Relation.ReflTransGen.head huw hwv⟩

/-- Termination of `reachResidualsFuel`: starting from any subset `visited ⊆ suffixUniverse C`,
a budget of at least `(suffixUniverse C).card - visited.card` iterations is guaranteed to reach a
fixpoint closed under `residualStepSet C`. -/
private theorem residualStepSet_reachResidualsFuel_subset (C : Finset (List α)) :
    ∀ (fuel : ℕ) {visited : Finset (List α)},
      visited ⊆ suffixUniverse C →
      (suffixUniverse C).card - visited.card ≤ fuel →
      residualStepSet C (reachResidualsFuel C fuel visited) ⊆
        reachResidualsFuel C fuel visited
  | 0, visited, hsub, hfuel =>
    Finset.eq_of_subset_of_card_le hsub (by omega) ▸
      residualStepSet_subset_suffixUniverse (Finset.Subset.refl _)
  | fuel + 1, visited, hsub, hfuel => by
    dsimp only [reachResidualsFuel]
    split_ifs with hfix
    · exact Finset.subset_union_right.trans hfix
    · refine residualStepSet_reachResidualsFuel_subset C fuel
        (Finset.union_subset hsub (residualStepSet_subset_suffixUniverse hsub)) ?_
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun heq => hfix heq.symm.subset⟩)
      omega

/-- **Termination at fixpoint**: `reachResiduals C` is closed under `residualStepSet C`. -/
theorem reachResiduals_fixpoint (C : Finset (List α)) :
    residualStepSet C (reachResiduals C) ⊆ reachResiduals C :=
  residualStepSet_reachResidualsFuel_subset C (suffixUniverse C).card
    (initialResiduals_subset_suffixUniverse C) (Nat.sub_le _ _)

/-- **Soundness and completeness of the finite residual search**: `v ∈ reachResiduals C` if and
only if `v` is semantically reachable as a Sardinas–Patterson residual of `C`. -/
theorem mem_reachResiduals {C : Finset (List α)} {v : List α} :
    v ∈ reachResiduals C ↔ IsResidual (C : Set (List α)) v := by
  constructor
  · intro hv
    rcases exists_reflTransGen_of_mem_reachResidualsFuel C _ hv with ⟨u, hu, hreach⟩
    exact ⟨u, mem_initialResiduals.mp hu, hreach⟩
  · rintro ⟨u, hu, hreach⟩
    induction hreach with
    | refl => exact subset_reachResidualsFuel C _ _ (mem_initialResiduals.mpr hu)
    | tail _ hstep ih => exact reachResiduals_fixpoint C (mem_residualStepSet.mpr ⟨_, ih, hstep⟩)

/-- **Sardinas–Patterson Decision Procedure Correctness** ([SardinasPatterson1953];
[JurgensenKonstantinidis1997], Theorem 3.2, p. 527, for finite languages and η = ∗, as named
in Section 4, p. 533):
`sardinasPatterson C = true` if and only if `C` is uniquely decodable (`List.flatten` is injective
on lists of codewords from `C`). -/
theorem sardinasPatterson_eq_true_iff (C : Finset (List α)) :
    sardinasPatterson C = true ↔ InformationTheory.IsUniquelyDecodable (C : Set (List α)) := by
  simp only [sardinasPatterson, decide_eq_true_eq, mem_reachResiduals,
    isUniquelyDecodable_iff_not_isResidual_nil, Finset.mem_coe]

/-- Computable decidability of `InformationTheory.IsUniquelyDecodable` for finite word codes via
the Sardinas–Patterson decision procedure. -/
instance instDecidableIsUniquelyDecodableFinset (C : Finset (List α)) :
    Decidable (InformationTheory.IsUniquelyDecodable (C : Set (List α))) :=
  decidable_of_iff (sardinasPatterson C = true) (sardinasPatterson_eq_true_iff C)

/-- **Prefix-code specialization**: a finite code `C` is prefix-free if and only if its initial
residual set `initialResiduals C` is empty. -/
theorem initialResiduals_eq_empty_iff (C : Finset (List α)) :
    initialResiduals C = ∅ ↔ InformationTheory.IsPrefixFree (C : Set (List α)) := by
  rw [Finset.eq_empty_iff_forall_notMem, ← forall_not_isInitialResidual_iff_isPrefixFree]
  simp only [mem_initialResiduals]

/-- A finite code `C` is prefix-free if and only if its full reachable residual set
`reachResiduals C` is empty (so the Sardinas–Patterson search terminates in zero expansion
steps). -/
theorem reachResiduals_eq_empty_iff (C : Finset (List α)) :
    reachResiduals C = ∅ ↔ InformationTheory.IsPrefixFree (C : Set (List α)) := by
  rw [← initialResiduals_eq_empty_iff]
  refine ⟨fun h => Finset.subset_empty.mp (h ▸ subset_reachResidualsFuel C _ _), fun h =>
    Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_⟩
  rcases exists_reflTransGen_of_mem_reachResidualsFuel C _ hv with ⟨u, hu, _⟩
  exact Finset.notMem_empty u (h ▸ hu)

/-- Computable decidability of `InformationTheory.IsPrefixFree` for finite word codes. -/
instance instDecidableIsPrefixFreeFinset (C : Finset (List α)) :
    Decidable (InformationTheory.IsPrefixFree (C : Set (List α))) :=
  decidable_of_iff (initialResiduals C = ∅) (initialResiduals_eq_empty_iff C)

end FiniteDecisionProcedure

/-! ### Checked finite code examples -/

/-- `{0, 01, 11}` is a uniquely decipherable non-prefix code (`[false] <+: [false, true]`). -/
private example :
    InformationTheory.IsUniquelyDecodable
      (({[false], [false, true], [true, true]} : Finset (List Bool)) : Set (List Bool)) ∧
    ¬ InformationTheory.IsPrefixFree
      (({[false], [false, true], [true, true]} : Finset (List Bool)) : Set (List Bool)) := by
  decide

/-- `{0, 01, 12, 21}` over `Fin 3` is uniquely decipherable and non-prefix, with a length-2 cycle
`[1] ↔ [2]` in the residual graph. -/
private example :
    InformationTheory.IsUniquelyDecodable
      (({[(0 : Fin 3)], [0, 1], [1, 2], [2, 1]} : Finset (List (Fin 3))) : Set (List (Fin 3))) ∧
    ¬ InformationTheory.IsPrefixFree
      (({[(0 : Fin 3)], [0, 1], [1, 2], [2, 1]} : Finset (List (Fin 3))) : Set (List (Fin 3))) := by
  decide

/-- `{0, 01, 10}` is ambiguous (`[0, 1] ++ [0] = [0] ++ [1, 0]`). -/
private example :
    ¬ InformationTheory.IsUniquelyDecodable
      (({[false], [false, true], [true, false]} : Finset (List Bool)) : Set (List Bool)) := by
  decide

/-- `{01, 011, 10, 001}` is ambiguous via a 3-step residual chain (`[1] → [0] → [0, 1] → []`,
witnessed by `[0, 1, 1] ++ [0, 0, 1] = [0, 1] ++ [1, 0] ++ [0, 1]`). -/
private example :
    ¬ InformationTheory.IsUniquelyDecodable
      (({[false, true], [false, true, true], [true, false], [false, false, true]} :
        Finset (List Bool)) : Set (List Bool)) := by
  decide

/-- Boundary cases: `∅` is uniquely decodable; `{[]}` is prefix-free yet not uniquely decodable;
`{[], [0]}` is not uniquely decodable. -/
private example :
    InformationTheory.IsUniquelyDecodable ((∅ : Finset (List Bool)) : Set (List Bool)) ∧
    InformationTheory.IsPrefixFree (({[]} : Finset (List Bool)) : Set (List Bool)) ∧
    ¬ InformationTheory.IsUniquelyDecodable (({[]} : Finset (List Bool)) : Set (List Bool)) ∧
    ¬ InformationTheory.IsUniquelyDecodable
      (({[], [false]} : Finset (List Bool)) : Set (List Bool)) := by
  decide

end Cslib.Language
