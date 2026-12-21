/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Languages.Probabilistic.Sharing

/-!
# Conjunctive and Disjunctive Shamir Compartment Secret Sharing (Intermediate Step)

This module formalizes elementary `AND` and `OR` compositions of disjoint Shamir secret-sharing
compartments over a field `F`, reusing `Cslib.Crypto.Protocols.SecretSharing.Shamir`,
`Cslib.ProbComp.completeShares`, and `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` as an
intermediate algebraic and exact-`PMF` step toward `#5684`.

Parties are partitioned into `m` disjoint compartments indexed by `j : Fin m`, where compartment
`j` has `n j` members (`Member n`) and Shamir parameters `comp j : Shamir.Params F (Fin (n j))`
with threshold `t j = (comp j).threshold` (`t j < n j`) and nonzero distinct evaluation points.

1. **Conjunctive compartment sharing (`AND` of thresholds, `[NeZero m]`):**
   Covers the `t₀ = ∑ (t_j + 1)` additive-over-Shamir base case of compartmented access
   structures: the secret `s : F` is additively split across the `m` compartments via
   `Cslib.ProbComp.completeShares m s k.outer`, and compartment `j`'s sub-secret is independently
   shared with Shamir parameters `comp j`. A coalition `S` is authorized iff every compartment `j`
   contributes at least `t j + 1` members (`conjAccess n comp`). Even if an unauthorized coalition
   holds all shares in every other compartment `j ≠ j₀`, having at most `t j₀` shares in a single
   compartment `j₀` leaves its view distribution independent of the secret (`conjView_eq_of_le`).
2. **Disjunctive compartment sharing (`OR` of thresholds):**
   Independent parallel-Shamir `OR` compartments: the same secret `s : F` is Shamir-shared across
   every compartment `j` using parameters `comp j`. A coalition `S` is authorized iff at least one
   compartment `j` contributes `t j + 1` members (`disjAccess n comp`). Any coalition holding at
   most `t j` shares in every compartment simultaneously receives a uniform (hence
   secret-independent) joint view under finite-field uniform keys (`disjUniform_viewDist_eq`).

## Scope

This module models exact reconstruction and exact-`PMF` view indistinguishability / uniformity as
an intermediate step toward `#5684` (no primary-source locators, `references.bib` keys, or
`register_result` entries are claimed). Over finite fields (`[Fintype F]`),
`SourceClass.translationInvariant` equals `{uniformOfFintype}`, so privacy is nontrivial
(`conjUniformAccessScheme`, `disjUniformAccessScheme`, `disjUniform_viewDist_eq`). Over infinite
fields `F`, `SourceClass.translationInvariant` is empty whenever `m ≥ 2` or some
`(comp j).threshold ≥ 1` (for `ConjKey`) or some `(comp j).threshold ≥ 1` (for `DisjKey`), so
privacy in `conjView_eq_of_le`, `conjAccessScheme`, and `disjAccessScheme` holds vacuously there
(while universal correctness holds for every key).

Brickell's (1989) general global threshold `t₀ ≥ ∑ t_j`, general Brickell vector-space and
multilevel compartment schemes, monotone span programs beyond disjoint Shamir compartments,
computational hardness reductions, and verifiable / proactive extensions are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Compartment.Member`: party `(comp, idx)` in one of `m`
  disjoint compartments of sizes `n : Fin m → ℕ`.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.compSlice`: restriction of a coalition to
  compartment `j`.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.ConjKey`: key pair `(outer, inner)` for
  conjunctive compartment sharing.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjAccess`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjUniformAccessScheme`: conjunctive
  compartment secret sharing.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.DisjKey`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjAccess`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjUniformAccessScheme`: disjunctive
  compartment secret sharing.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjReconstruct_conjShare`: conjunctive
  reconstruction for every coalition satisfying all compartment thresholds (`[NeZero m]`).
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjView_eq_of_le`: conjunctive view
  indistinguishability even under full leakage of all other compartments (finite fields nonempty;
  vacuous over infinite `F` with `m ≥ 2` or some `(comp j).threshold ≥ 1`).
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjReconstruct_disjShare`: disjunctive
  reconstruction whenever at least one compartment meets its threshold.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjUniform_viewDist_eq`: exact joint
  marginal uniformity across all compartments for disjunctive unauthorized coalitions over
  `[Fintype F]`.

## References

* G. J. Simmons, *How to (Really) Share a Secret*, *Advances in Cryptology — CRYPTO '88*,
  LNCS vol. 403, Springer, pp. 390–448, 1990.
* E. F. Brickell, *Some Ideal Secret Sharing Schemes*, EUROCRYPT '89 / *J. Combin. Math. Combin.
  Comput.* 6, 1989.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Compartment

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

/-! ### 1. Parties and compartment slices -/

section Parties

/-- A party belonging to one of `m` disjoint compartments, with compartment `comp : Fin m` and
within-compartment index `idx : Fin (n comp)`. -/
@[ext]
structure Member {m : ℕ} (n : Fin m → ℕ) where
  /-- Compartment index. -/
  comp : Fin m
  /-- Member index within compartment `comp`. -/
  idx : Fin (n comp)

instance {m : ℕ} (n : Fin m → ℕ) : DecidableEq (Member n)
  | ⟨j₁, i₁⟩, ⟨j₂, i₂⟩ =>
    if hj : j₁ = j₂ then
      if hi : (hj ▸ i₁) = i₂ then
        isTrue (by subst hj; subst hi; rfl)
      else
        isFalse (by rintro ⟨⟩; exact hi rfl)
    else
      isFalse (by rintro ⟨⟩; exact hj rfl)

instance {m : ℕ} (n : Fin m → ℕ) : Fintype (Member n) :=
  Fintype.ofEquiv (Σ j : Fin m, Fin (n j))
    { toFun := fun ⟨j, i⟩ => ⟨j, i⟩
      invFun := fun p => ⟨p.comp, p.idx⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- The subset of members of compartment `j` present in coalition `s`. -/
@[expose] def compSlice {m : ℕ} {n : Fin m → ℕ} (s : Finset (Member n)) (j : Fin m) :
    Finset (Fin (n j)) :=
  Finset.univ.filter fun i => (⟨j, i⟩ : Member n) ∈ s

@[simp]
theorem mem_compSlice {m : ℕ} {n : Fin m → ℕ} (s : Finset (Member n)) (j : Fin m)
    (i : Fin (n j)) :
    i ∈ compSlice s j ↔ (⟨j, i⟩ : Member n) ∈ s := by
  simp [compSlice]

theorem compSlice_mono {m : ℕ} {n : Fin m → ℕ} {s t : Finset (Member n)} (hst : s ⊆ t)
    (j : Fin m) :
    compSlice s j ⊆ compSlice t j :=
  fun i hi => (mem_compSlice t j i).mpr (hst ((mem_compSlice s j i).mp hi))

@[simp]
theorem compSlice_empty {m : ℕ} {n : Fin m → ℕ} (j : Fin m) :
    compSlice (∅ : Finset (Member n)) j = ∅ := by
  simp [compSlice]

@[simp]
theorem compSlice_univ {m : ℕ} {n : Fin m → ℕ} (j : Fin m) :
    compSlice (Finset.univ : Finset (Member n)) j = Finset.univ := by
  simp [compSlice]

end Parties

/-! ### 2. Conjunctive compartment secret sharing (`AND`) -/

section Conjunctive

/-- Key material for conjunctive compartment sharing: outer additive pads across the first `m - 1`
compartments, paired with inner Shamir tail coefficients for each compartment. -/
@[ext]
structure ConjKey (F : Type*) {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) where
  /-- Outer additive pads across the first `m - 1` compartments. -/
  outer : Fin (m - 1) → F
  /-- Inner Shamir tail coefficients for each compartment. -/
  inner : ∀ j : Fin m, Shamir.Randomness (comp j)

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Fintype (ConjKey F n comp) :=
  Fintype.ofEquiv ((Fin (m - 1) → F) × (∀ j : Fin m, Shamir.Randomness (comp j)))
    { toFun := fun ⟨o, i⟩ => ⟨o, i⟩
      invFun := fun k => (k.outer, k.inner)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Nonempty (ConjKey F n comp) :=
  ⟨⟨0, 0⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Zero (ConjKey F n comp) :=
  ⟨⟨0, 0⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Add (ConjKey F n comp) :=
  ⟨fun a b => ⟨a.outer + b.outer, a.inner + b.inner⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Neg (ConjKey F n comp) :=
  ⟨fun a => ⟨-a.outer, -a.inner⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Sub (ConjKey F n comp) :=
  ⟨fun a b => ⟨a.outer - b.outer, a.inner - b.inner⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AddCommGroup (ConjKey F n comp) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

@[simp]
theorem conjKey_add_outer {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k₁ k₂ : ConjKey F n comp) :
    (k₁ + k₂).outer = k₁.outer + k₂.outer :=
  rfl

@[simp]
theorem conjKey_add_inner {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k₁ k₂ : ConjKey F n comp) :
    (k₁ + k₂).inner = k₁.inner + k₂.inner :=
  rfl

/-- Conjunctive compartment access structure: a coalition is authorized iff every compartment `j`
contributes at least `(comp j).threshold + 1` members. -/
@[expose] def conjAccess {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : AccessStructure (Member n) where
  authorized s := ∀ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card
  mono _ _ hst hs j := le_trans (hs j) (Finset.card_le_card (compSlice_mono hst j))

instance {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    Decidable ((conjAccess n comp).authorized s) :=
  Fintype.decidableForallFintype

@[simp]
theorem conjAccess_authorized_iff {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    (conjAccess n comp).authorized s ↔
      ∀ j : Fin m, Shamir.authorized (comp j) (compSlice s j) :=
  Iff.rfl

/-- When there is at least one compartment (`[NeZero m]`), `conjAccess` is nontrivial: `∅` is
unauthorized and `Finset.univ` is authorized. -/
theorem conjAccess_isNontrivial {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (conjAccess n comp).IsNontrivial :=
  ⟨fun h => by simpa using h 0,
   fun j => by simpa [compSlice_univ] using (comp j).threshold_lt_card⟩

/-- Conjunctive compartment sharing: split `secret` additively across the `m` compartments via
`Cslib.ProbComp.completeShares m secret k.outer` and Shamir-share each compartment's sub-secret. -/
@[expose] noncomputable def conjShare {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (k : ConjKey F n comp) (secret : F) (p : Member n) : F :=
  Shamir.share (comp p.comp) (k.inner p.comp)
    (Cslib.ProbComp.completeShares m secret k.outer p.comp) p.idx

/-- Conjunctive compartment reconstruction: reconstruct each compartment's additive sub-secret
from its coalition slice and sum across all compartments. -/
@[expose] noncomputable def conjReconstruct {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (s : Finset (Member n)) (v : (p : s) → F) : F :=
  ∑ j : Fin m,
    Shamir.reconstruct (comp j) (compSlice s j)
      (fun i => v ⟨⟨j, i.val⟩, (mem_compSlice s j i.val).mp i.property⟩)

/-- Every coalition authorized under `conjAccess` recovers `secret` when `[NeZero m]`. -/
theorem conjReconstruct_conjShare {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k : ConjKey F n comp) (secret : F)
    {s : Finset (Member n)} (hs : (conjAccess n comp).authorized s) :
    conjReconstruct comp s (fun p => conjShare comp k secret p.val) = secret :=
  (Finset.sum_congr rfl fun j _ =>
    Shamir.reconstruct_share_eq_secret (comp j) (k.inner j) _ (hs j)).trans
    (Cslib.ProbComp.sum_completeShares m secret k.outer)

/-- Under any translation-invariant key distribution on `ConjKey`, if at least one compartment `j₀`
satisfies `(compSlice s j₀).card ≤ (comp j₀).threshold`, then coalition `s`'s view distribution is
identical for any two secrets `m₀` and `m₁` (even if `s` contains all shares of every `j ≠ j₀`).
For infinite `F`, `SourceClass.translationInvariant (ConjKey F n comp)` is empty whenever `m ≥ 2`
or some `(comp j).threshold ≥ 1`, so privacy holds vacuously there; use `[Fintype F]` with
`uniformOfFintype` (`conjUniformAccessScheme`) for a nonempty source class. -/
theorem conjView_eq_of_le {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) {P : PMF (ConjKey F n comp)}
    (hP : P ∈ SourceClass.translationInvariant (ConjKey F n comp))
    {s : Finset (Member n)} {j₀ : Fin m} (hle : (compSlice s j₀).card ≤ (comp j₀).threshold)
    (m₀ m₁ : F) :
    AccessStructure.viewDistOf P (conjShare comp) s m₀ =
      AccessStructure.viewDistOf P (conjShare comp) s m₁ := by
  let δ : ConjKey F n comp :=
    ⟨Cslib.ProbComp.initOfShares m (Pi.single j₀ (m₁ - m₀)),
      Pi.single j₀ (Shamir.interpCoeffs (comp j₀) (compSlice s j₀) hle (m₁ - m₀) 0)⟩
  have hδ : Cslib.ProbComp.completeShares m (m₁ - m₀) δ.outer = Pi.single j₀ (m₁ - m₀) :=
    Cslib.ProbComp.completeShares_initOfShares m (s := Pi.single j₀ (m₁ - m₀)) (by simp)
  refine AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) fun k => funext fun ⟨⟨j, i⟩, hi⟩ => ?_
  simp only [conjShare, conjKey_add_outer, conjKey_add_inner]
  rw [← add_sub_cancel m₀ m₁, Cslib.ProbComp.completeShares_add, hδ]
  rcases eq_or_ne j j₀ with rfl | hj
  · simp only [δ, Pi.add_apply, Pi.single_eq_same, Shamir.share_add,
      Shamir.share_interpCoeffs (comp j) (compSlice s j) hle (m₁ - m₀) 0
        ⟨i, (mem_compSlice s j i).mpr hi⟩, Pi.zero_apply, add_zero]
  · simp [δ, hj]

/-- Conjunctive compartment secret sharing over `SourceClass.translationInvariant` keys. Over
finite `F`, this equals `{uniformOfFintype}`; over infinite `F`, the source class is empty whenever
`m ≥ 2` or some `(comp j).threshold ≥ 1`, so privacy holds vacuously there while correctness holds
for all keys. Use `conjUniformAccessScheme` for finite fields. -/
@[expose] noncomputable def conjAccessScheme {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (ConjKey F n comp) (Member n) (fun _ => F) where
  access := conjAccess n comp
  sources := SourceClass.translationInvariant (ConjKey F n comp)
  share := conjShare comp
  reconstruct := conjReconstruct comp
  correct k secret _ hs := conjReconstruct_conjShare comp k secret hs
  view_indist _ hP s hs := by
    have hex : ∃ j₀ : Fin m, (compSlice s j₀).card ≤ (comp j₀).threshold := by
      rw [conjAccess_authorized_iff] at hs
      push Not at hs
      obtain ⟨j₀, hj₀⟩ := hs
      exact ⟨j₀, Nat.lt_succ_iff.mp (Nat.not_le.mp hj₀)⟩
    obtain ⟨j₀, hle⟩ := hex
    exact conjView_eq_of_le comp hP hle

@[simp]
theorem conjAccessScheme_access {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (conjAccessScheme comp).access = conjAccess n comp :=
  rfl

/-- Canonical finite-field conjunctive compartment secret sharing over uniform keys. -/
@[expose] noncomputable def conjUniformAccessScheme {F : Type*} {m : ℕ} [NeZero m]
    {n : Fin m → ℕ} [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (ConjKey F n comp) (Member n) (fun _ => F) :=
  (conjAccessScheme comp).monoSources
    (Set.singleton_subset_iff.mpr (SourceClass.uniformOfFintype_mem_translationInvariant _))

@[simp]
theorem conjUniformAccessScheme_access {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (conjUniformAccessScheme comp).access = conjAccess n comp :=
  rfl

end Conjunctive

/-! ### 3. Disjunctive compartment secret sharing (`OR`) -/

section Disjunctive

/-- Key material for disjunctive compartment sharing: an independent vector of Shamir tail
coefficients for each compartment `j : Fin m`. -/
abbrev DisjKey (F : Type*) {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : Type _ :=
  ∀ j : Fin m, Shamir.Randomness (comp j)

/-- Disjunctive compartment access structure: a coalition is authorized iff at least one
compartment `j` contributes at least `(comp j).threshold + 1` members. -/
@[expose] def disjAccess {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : AccessStructure (Member n) where
  authorized s := ∃ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card
  mono _ _ hst := fun ⟨j, hj⟩ => ⟨j, le_trans hj (Finset.card_le_card (compSlice_mono hst j))⟩

instance {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    Decidable ((disjAccess n comp).authorized s) :=
  Fintype.decidableExistsFintype

@[simp]
theorem disjAccess_authorized_iff {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    (disjAccess n comp).authorized s ↔
      ∃ j : Fin m, Shamir.authorized (comp j) (compSlice s j) :=
  Iff.rfl

/-- When there is at least one compartment (`[NeZero m]`), `disjAccess` is nontrivial. -/
theorem disjAccess_isNontrivial {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (disjAccess n comp).IsNontrivial :=
  ⟨fun ⟨_, hj⟩ => by simp at hj,
   ⟨0, by simpa [compSlice_univ] using (comp 0).threshold_lt_card⟩⟩

/-- Disjunctive compartment sharing: independently Shamir-share the same `secret : F` across every
compartment `j` using parameters `comp j`. -/
@[expose] noncomputable def disjShare {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (k : DisjKey F n comp) (secret : F) (p : Member n) : F :=
  Shamir.share (comp p.comp) (k p.comp) secret p.idx

/-- Disjunctive compartment reconstruction: pick an authorized compartment and run Shamir
reconstruction on its slice (returning `0` if none exists). -/
@[expose] noncomputable def disjReconstruct {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (s : Finset (Member n)) (v : (p : s) → F) : F :=
  open scoped Classical in
  if h : ∃ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card then
    Shamir.reconstruct (comp (Classical.choose h)) (compSlice s (Classical.choose h))
      (fun i => v ⟨⟨Classical.choose h, i.val⟩,
        (mem_compSlice s (Classical.choose h) i.val).mp i.property⟩)
  else 0

/-- Every coalition authorized under `disjAccess` recovers `secret`. -/
theorem disjReconstruct_disjShare {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k : DisjKey F n comp) (secret : F)
    {s : Finset (Member n)} (hs : (disjAccess n comp).authorized s) :
    disjReconstruct comp s (fun p => disjShare comp k secret p.val) = secret := by
  classical
  have h : ∃ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card := hs
  simp only [disjReconstruct, h, ↓reduceDIte]
  exact Shamir.reconstruct_share_eq_secret (comp h.choose) (k h.choose) secret h.choose_spec

/-- Disjunctive compartment secret sharing over `SourceClass.translationInvariant` keys. Over
finite `F`, this equals `{uniformOfFintype}`; over infinite `F`, the source class is empty whenever
some `(comp j).threshold ≥ 1`, so privacy holds vacuously there while correctness holds for all
keys. Use `disjUniformAccessScheme` for finite fields. -/
@[expose] noncomputable def disjAccessScheme {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (DisjKey F n comp) (Member n) (fun _ => F) where
  access := disjAccess n comp
  sources := SourceClass.translationInvariant (DisjKey F n comp)
  share := disjShare comp
  reconstruct := disjReconstruct comp
  correct k secret _ hs := disjReconstruct_disjShare comp k secret hs
  view_indist P hP s hs m₀ m₁ := by
    have hle : ∀ j : Fin m, (compSlice s j).card ≤ (comp j).threshold := by
      rw [disjAccess_authorized_iff] at hs
      push Not at hs
      exact fun j => Nat.lt_succ_iff.mp (Nat.not_le.mp (hs j))
    let δ : DisjKey F n comp := fun j =>
      Shamir.interpCoeffs (comp j) (compSlice s j) (hle j) (m₁ - m₀) 0
    refine AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) fun k => ?_
    ext ⟨⟨j, i⟩, hi⟩
    have hm₁ : m₁ = m₀ + (m₁ - m₀) := (add_sub_cancel m₀ m₁).symm
    simp only [disjShare, Pi.add_apply]
    conv_rhs => rw [hm₁]
    rw [Shamir.share_add,
      Shamir.share_interpCoeffs (comp j) (compSlice s j) (hle j) (m₁ - m₀) 0
        ⟨i, (mem_compSlice s j i).mpr hi⟩,
      Pi.zero_apply, add_zero]

@[simp]
theorem disjAccessScheme_access {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (disjAccessScheme comp).access = disjAccess n comp :=
  rfl

/-- Canonical finite-field disjunctive compartment secret sharing over uniform keys. -/
@[expose] noncomputable def disjUniformAccessScheme {F : Type*} {m : ℕ} {n : Fin m → ℕ}
    [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (DisjKey F n comp) (Member n) (fun _ => F) :=
  (disjAccessScheme comp).monoSources
    (Set.singleton_subset_iff.mpr (SourceClass.uniformOfFintype_mem_translationInvariant _))

@[simp]
theorem disjUniformAccessScheme_access {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (disjUniformAccessScheme comp).access = disjAccess n comp :=
  rfl

/-- Under uniform disjunctive randomness, any coalition `U` with `(compSlice U j).card ≤ t j` in
every compartment `j` has a uniformly distributed joint view on `U → F`. -/
theorem disjUniform_viewDist_eq {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) {U : Finset (Member n)}
    (hU : ¬ (disjAccess n comp).authorized U) (secret : F) :
    (disjUniformAccessScheme comp).viewDist (uniformOfFintype (DisjKey F n comp)) U secret =
      uniformOfFintype (U → F) := by
  have hle (j : Fin m) : (compSlice U j).card ≤ (comp j).threshold :=
    Nat.le_of_not_lt fun h => hU ⟨j, h⟩
  refine uniformOfFintype_map_of_shift fun c => ?_
  let δ : DisjKey F n comp := fun j => Shamir.interpCoeffs (comp j) (compSlice U j) (hle j) 0
    fun i => c ⟨⟨j, i.val⟩, (mem_compSlice U j i.val).mp i.property⟩
  refine ⟨Equiv.addRight δ, fun k => funext fun ⟨⟨j, i⟩, hi⟩ => ?_⟩
  simpa [disjUniformAccessScheme, disjAccessScheme, AccessScheme.monoSources, disjShare, δ,
    Shamir.share_interpCoeffs (comp j) (compSlice U j) (hle j) 0 _
      ⟨i, (mem_compSlice U j i).mpr hi⟩] using
    Shamir.share_add (comp j) (k j) (δ j) secret 0 i

end Disjunctive

end Cslib.Crypto.Protocols.SecretSharing.Compartment
