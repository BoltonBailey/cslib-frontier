/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.RegularSyndrome
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Density
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
# Exact core of the syndrome-to-regular-syndrome reduction

The SD-in-the-Head v3 reduction first permutes the columns of a parity-check matrix, restricts
the resulting instance to fewer rows, invokes a regular-syndrome solver, validates the returned
word against the full permuted matrix, and finally applies the inverse coordinate permutation.
This module formalizes that deterministic core and the exact probability that a uniformly
permuted fixed-weight support becomes regular [SDitH2026, Section 5.1, pp. 42--43].

The source next estimates the probability that the truncated instance has a unique regular
solution heuristically. No such estimate, and in particular no `exp (-1 / theta)` factor, is a
result of this module.

## Main definitions

* `Cslib.Code.permuteWord`, `Cslib.Code.permuteColumns`, `Cslib.Code.unpermuteWord`: coordinated
  reindexing of a word and parity-check matrix and its inverse.
* `Cslib.Code.restrictRows`, `Cslib.Code.restrictSyndrome`,
  `Cslib.Code.restrictedPermutedMatrix`: restriction to the retained checks.
* `Cslib.Code.sdToRsdPermutationCore`: the source reduction's deterministic solver wrapper.
* `Cslib.Code.regularCombinations`: the fixed-cardinality supports with one position per chunk.
* `Cslib.Code.supportCombination`: the support of a weight-`chunks` binary word as a combination.

## Main results

* `Cslib.Code.syndrome_permuteColumns_permuteWord`: column permutation preserves the syndrome.
* `Cslib.Code.hammingNorm_permuteWord`: coordinate permutation preserves Hamming weight.
* `Cslib.Code.IsRegularSyndromeSolution.restrictRows`: a full regular-syndrome solution remains a
  solution after retaining fewer checks.
* `Cslib.Code.sdToRsdPermutationCore_sound`: every accepted wrapper output has the requested
  syndrome and Hamming weight.
* `Cslib.Code.sdToRsdPermutationCore_eq_some_of_unique`: uniqueness of the truncated regular
  solution makes a successful solver output pass the full validation.
* `Cslib.Code.dens_permute_mem_regularCombinations`, `Cslib.Code.dens_permuteWord_isRegular`: the
  exact regularization probability is `chunkSize ^ chunks / Nat.choose (chunks * chunkSize) chunks`.

## References

* [*The Syndrome Decoding in the Head Signature Scheme*, v3.0, Section 2.2 pp. 7--8 and
  Section 5.1 pp. 42--43][SDitH2026]
-/

public section

open scoped Pointwise

namespace Cslib.Code

open Finset Matrix

/-- Reindex a word so that its old coordinate `i` moves to the new coordinate `sigma i`. -/
@[expose]
def permuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) : ι → R :=
  x ∘ sigma.symm

/-- Apply the same coordinate permutation to the columns of a matrix. -/
@[expose]
def permuteColumns {κ ι R : Type*} (sigma : Equiv.Perm ι) (H : Matrix κ ι R) :
    Matrix κ ι R :=
  H.submatrix id sigma.symm

/-- Undo the coordinate permutation on a returned word. -/
@[expose]
def unpermuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) : ι → R :=
  x ∘ sigma

/-- Unpermuting a permuted word recovers the original word. -/
@[simp]
theorem unpermuteWord_permuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) :
    unpermuteWord sigma (permuteWord sigma x) = x :=
  funext fun i => congrArg x (sigma.symm_apply_apply i)

/-- Permuting an unpermuted word recovers the input word. -/
@[simp]
theorem permuteWord_unpermuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) :
    permuteWord sigma (unpermuteWord sigma x) = x :=
  funext fun i => congrArg x (sigma.apply_symm_apply i)

/-- Permuting columns by `sigma.symm` undoes permuting them by `sigma`. -/
@[simp]
theorem permuteColumns_symm_permuteColumns {κ ι R : Type*}
    (sigma : Equiv.Perm ι) (H : Matrix κ ι R) :
    permuteColumns sigma.symm (permuteColumns sigma H) = H := by
  simp [permuteColumns, Matrix.submatrix_submatrix]

/-- Permuting columns by `sigma` undoes permuting them by `sigma.symm`. -/
@[simp]
theorem permuteColumns_permuteColumns_symm {κ ι R : Type*}
    (sigma : Equiv.Perm ι) (H : Matrix κ ι R) :
    permuteColumns sigma (permuteColumns sigma.symm H) = H := by
  simp [permuteColumns, Matrix.submatrix_submatrix]

/-- Permuting both a word and the columns of its parity-check matrix preserves its syndrome. -/
theorem syndrome_permuteColumns_permuteWord {κ ι R : Type*} [Fintype ι] [CommRing R]
    (sigma : Equiv.Perm ι) (H : Matrix κ ι R) (x : ι → R) :
    syndrome (permuteColumns sigma H) (permuteWord sigma x) = syndrome H x := by
  simpa [permuteColumns, permuteWord, Function.comp_def] using
    submatrix_mulVec_equiv H (permuteWord sigma x) id sigma.symm

/-- A coordinate permutation preserves Hamming weight. -/
theorem hammingNorm_permuteWord {ι R : Type*} [Fintype ι] [DecidableEq R] [Zero R]
    (sigma : Equiv.Perm ι) (x : ι → R) :
    hammingNorm (permuteWord sigma x) = hammingNorm x := by
  rw [permuteWord]
  exact Finset.card_equiv sigma.symm fun _ => by simp

/-- Keep only the checks selected by `rows`. -/
@[expose]
def restrictRows {κ' κ ι R : Type*} (rows : κ' ↪ κ) (H : Matrix κ ι R) :
    Matrix κ' ι R :=
  H.submatrix rows id

/-- Keep the syndrome coordinates selected by `rows`. -/
@[expose]
def restrictSyndrome {κ' κ R : Type*} (rows : κ' ↪ κ) (y : κ → R) : κ' → R :=
  y ∘ rows

/-- Restricting matrix rows and syndrome coordinates commutes with syndrome evaluation. -/
theorem syndrome_restrictRows {κ' κ ι R : Type*} [Fintype ι] [CommRing R]
    (rows : κ' ↪ κ) (H : Matrix κ ι R) (x : ι → R) :
    syndrome (restrictRows rows H) x = restrictSyndrome rows (syndrome H x) := by
  simpa [restrictRows, restrictSyndrome, Function.comp_def] using
    submatrix_mulVec_equiv H x rows (Equiv.refl ι)

/-- A regular-syndrome solution remains a solution after retaining fewer parity checks. -/
theorem IsRegularSyndromeSolution.restrictRows
    {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    {H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool}
    {y : Fin fullChecks → Bool} {x : Fin chunks × Fin chunkSize → Bool}
    (hx : IsRegularSyndromeSolution H y x) :
    IsRegularSyndromeSolution (restrictRows rows H) (restrictSyndrome rows y) x :=
  ⟨hx.1, by rw [syndrome_restrictRows, hx.2]⟩

/-- The retained instance given to the regular-syndrome solver. -/
@[expose]
def restrictedPermutedMatrix {retainedChecks fullChecks : ℕ} {ι : Type*}
    (rows : Fin retainedChecks ↪ Fin fullChecks) (sigma : Equiv.Perm ι)
    (H : Matrix (Fin fullChecks) ι Bool) : Matrix (Fin retainedChecks) ι Bool :=
  restrictRows rows (permuteColumns sigma H)

/-- The source reduction's deterministic wrapper around one regular-syndrome solver call.

The solver is intentionally an explicit argument. Because candidate words are represented on the
unrestricted type `Fin chunks × Fin chunkSize → Bool`, the wrapper validates both regularity and
the full permuted syndrome (`IsRegularSyndromeSolution (permuteColumns sigma H) y xHat`) before
inverting `sigma`. This finite relation-level definition does not assign the solver a distribution,
success probability, running time, or program-description size. -/
@[expose]
def sdToRsdPermutationCore {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (solver : Matrix (Fin retainedChecks) (Fin chunks × Fin chunkSize) Bool →
      (Fin retainedChecks → Bool) →
      Option (Fin chunks × Fin chunkSize → Bool))
    (H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool)
    (y : Fin fullChecks → Bool) :
    Option (Fin chunks × Fin chunkSize → Bool) :=
  match solver (restrictedPermutedMatrix rows sigma H) (restrictSyndrome rows y) with
  | none => none
  | some xHat =>
      if IsRegularSyndromeSolution (permuteColumns sigma H) y xHat then
        some (unpermuteWord sigma xHat)
      else
        none

/-- Every output accepted by `sdToRsdPermutationCore` is a standard syndrome solution of Hamming
weight `chunks` for the original instance `(H, y)`. -/
theorem sdToRsdPermutationCore_sound {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (solver : Matrix (Fin retainedChecks) (Fin chunks × Fin chunkSize) Bool →
      (Fin retainedChecks → Bool) →
      Option (Fin chunks × Fin chunkSize → Bool))
    (H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool)
    (y : Fin fullChecks → Bool)
    (x : Fin chunks × Fin chunkSize → Bool)
    (hcore : sdToRsdPermutationCore rows sigma solver H y = some x) :
    hammingNorm x = chunks ∧ syndrome H x = y := by
  unfold sdToRsdPermutationCore at hcore
  split at hcore
  · cases hcore
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hcore
    rcases hcore with ⟨hfull, rfl⟩
    rw [← hammingNorm_permuteWord sigma, ← syndrome_permuteColumns_permuteWord sigma,
      permuteWord_unpermuteWord]
    exact ⟨hfull.1.hammingNorm_eq, hfull.2⟩

/-- If the retained regular instance has a unique solution, a successful sound solver call
returns the permuted original solution, which passes the full validation. This is the exact step
immediately preceding the heuristic uniqueness estimate in the source. -/
theorem sdToRsdPermutationCore_eq_some_of_unique
    {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (solver : Matrix (Fin retainedChecks) (Fin chunks × Fin chunkSize) Bool →
      (Fin retainedChecks → Bool) →
      Option (Fin chunks × Fin chunkSize → Bool))
    (H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool)
    (y : Fin fullChecks → Bool)
    (x xHat : Fin chunks × Fin chunkSize → Bool)
    (hxSyndrome : syndrome H x = y)
    (hxRegular : IsRegularWord (permuteWord sigma x))
    (hsolver : solver (restrictedPermutedMatrix rows sigma H) (restrictSyndrome rows y) =
      some xHat)
    (hxHat : IsRegularSyndromeSolution (restrictedPermutedMatrix rows sigma H)
      (restrictSyndrome rows y) xHat)
    (hunique : ∃! z, IsRegularSyndromeSolution (restrictedPermutedMatrix rows sigma H)
      (restrictSyndrome rows y) z) :
    sdToRsdPermutationCore rows sigma solver H y = some x := by
  have hxP : IsRegularSyndromeSolution (permuteColumns sigma H) y (permuteWord sigma x) :=
    ⟨hxRegular, by rw [syndrome_permuteColumns_permuteWord, hxSyndrome]⟩
  simp [sdToRsdPermutationCore, hsolver, hunique.unique hxHat (hxP.restrictRows rows), hxP]

/-- The support of a Boolean word. -/
private def boolSupport {ι : Type*} [Fintype ι] (x : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => x i = true

private theorem card_boolSupport {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (boolSupport x).card = hammingNorm x := by
  simp [boolSupport, hammingNorm, Bool.zero_eq_false]

private theorem boolSupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (boolSupport : (ι → Bool) → Finset ι) :=
  fun _ _ h => funext fun i =>
    Bool.eq_iff_iff.2 <| by simpa [boolSupport] using Finset.ext_iff.mp h i

/-- The support containing the selected position in every regular chunk. -/
private def regularSupport {chunks chunkSize : ℕ} (positions : Fin chunks → Fin chunkSize) :
    Finset (Fin chunks × Fin chunkSize) :=
  boolSupport (regularWord positions)

private theorem card_regularSupport {chunks chunkSize : ℕ}
    (positions : Fin chunks → Fin chunkSize) :
    (regularSupport positions).card = chunks := by
  rw [regularSupport, card_boolSupport, hammingNorm_regularWord]

/-- A regular support as a fixed-cardinality combination. -/
private def regularCombination {chunks chunkSize : ℕ} (positions : Fin chunks → Fin chunkSize) :
    Set.powersetCard (Fin chunks × Fin chunkSize) chunks :=
  ⟨regularSupport positions, card_regularSupport positions⟩

private theorem regularCombination_injective {chunks chunkSize : ℕ} :
    Function.Injective (regularCombination :
      (Fin chunks → Fin chunkSize) → Set.powersetCard (Fin chunks × Fin chunkSize) chunks) :=
  fun _ _ h => regularWord_injective (boolSupport_injective (congrArg Subtype.val h))

/-- All fixed-cardinality supports containing exactly one coordinate from every chunk. -/
def regularCombinations (chunks chunkSize : ℕ) :
    Finset (Set.powersetCard (Fin chunks × Fin chunkSize) chunks) :=
  Finset.univ.map ⟨regularCombination, regularCombination_injective⟩

/-- There are exactly `chunkSize ^ chunks` regular combinations. -/
@[simp]
theorem card_regularCombinations (chunks chunkSize : ℕ) :
    (regularCombinations chunks chunkSize).card = chunkSize ^ chunks := by
  simp [regularCombinations]

/-- A combination is regular iff its underlying finset is the support of a regular word. -/
theorem mem_regularCombinations_iff {chunks chunkSize : ℕ}
    (s : Set.powersetCard (Fin chunks × Fin chunkSize) chunks) :
    s ∈ regularCombinations chunks chunkSize ↔
      ∃ positions : Fin chunks → Fin chunkSize,
        ∀ p : Fin chunks × Fin chunkSize, p ∈ (s : Finset _) ↔ p.2 = positions p.1 := by
  simp only [regularCombinations, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact exists_congr fun _ => by
    rw [Subtype.ext_iff, eq_comm, Finset.ext_iff]
    simp [regularCombination, regularSupport, boolSupport]

/-- Regard the support of a word of weight `chunks` as a fixed-cardinality combination. -/
def supportCombination {chunks chunkSize : ℕ} (x : Fin chunks × Fin chunkSize → Bool)
    (hx : hammingNorm x = chunks) :
    Set.powersetCard (Fin chunks × Fin chunkSize) chunks :=
  ⟨boolSupport x, by change (boolSupport x).card = chunks; rw [card_boolSupport, hx]⟩

/-- A coordinate lies in `supportCombination x hx` iff `x` is `true` there. -/
@[simp]
theorem mem_supportCombination_iff {chunks chunkSize : ℕ}
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks)
    (p : Fin chunks × Fin chunkSize) :
    p ∈ (supportCombination x hx : Finset _) ↔ x p = true := by
  simp [supportCombination, boolSupport]

/-- Membership among regular combinations is exactly the existing regular-word predicate. -/
theorem supportCombination_mem_regularCombinations_iff {chunks chunkSize : ℕ}
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks) :
    supportCombination x hx ∈ regularCombinations chunks chunkSize ↔ IsRegularWord x := by
  simp only [regularCombinations, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, isRegularWord_iff_exists_positions]
  exact exists_congr fun _ => by
    rw [Subtype.ext_iff, eq_comm]
    simp [supportCombination, regularCombination, regularSupport, boolSupport_injective.eq_iff]

private theorem dens_filter_smul_mem {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (x : X) (T : Finset X) :
    Finset.dens (Finset.univ.filter fun g : G => g • x ∈ T) = Finset.dens T := by
  classical
  have hcount (S : Finset X) :
      (Finset.univ.filter fun g : G => g • x ∈ S).card =
        S.card * (Finset.univ.filter fun g : G => g • x = x).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    have hfiber (y : X) : (Finset.univ.filter fun g : G => g • x = y).card =
        (Finset.univ.filter fun g : G => g • x = x).card := by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
      exact Finset.card_equiv (Equiv.mulLeft g⁻¹) fun _ => by simp [mul_smul, inv_smul_eq_iff]
    simp [hfiber]
  have hc : ((Finset.univ.filter fun g : G => g • x = x).card : ℚ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, by simp⟩).ne'
  rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, hcount T,
    show Fintype.card G = Fintype.card X * (Finset.univ.filter fun g : G => g • x = x).card by
      simpa using hcount Finset.univ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hc]

/-- A uniform coordinate permutation sends any fixed `chunks`-element support to a regular
support with exact probability `chunkSize ^ chunks / choose (chunks * chunkSize) chunks`. -/
theorem dens_permute_mem_regularCombinations {chunks chunkSize : ℕ}
    (support : Set.powersetCard (Fin chunks × Fin chunkSize) chunks) :
    Finset.dens {sigma : Equiv.Perm (Fin chunks × Fin chunkSize) |
      sigma • support ∈ regularCombinations chunks chunkSize} =
      (chunkSize ^ chunks : ℚ≥0) / Nat.choose (chunks * chunkSize) chunks := by
  have := Set.powersetCard.isPretransitive (α := Fin chunks × Fin chunkSize) (n := chunks)
  rw [dens_filter_smul_mem support, Finset.dens_eq_card_div_card, card_regularCombinations,
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_prod]
  simp

/-- Permuting a word permutes its support by the same action. -/
theorem supportCombination_permuteWord {chunks chunkSize : ℕ}
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks) :
    supportCombination (permuteWord sigma x) ((hammingNorm_permuteWord sigma x).trans hx) =
      sigma • supportCombination x hx := by
  apply Subtype.ext
  ext p
  simp [Set.powersetCard.coe_smul, Finset.mem_smul_finset, permuteWord, ← Equiv.eq_symm_apply]

/-- Exact source regularization factor for a fixed binary word of weight `chunks` under a
uniform coordinate permutation. -/
theorem dens_permuteWord_isRegular {chunks chunkSize : ℕ}
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks) :
    Finset.dens {sigma : Equiv.Perm (Fin chunks × Fin chunkSize) |
      IsRegularWord (permuteWord sigma x)} =
      (chunkSize ^ chunks : ℚ≥0) / Nat.choose (chunks * chunkSize) chunks := by
  rw [← dens_permute_mem_regularCombinations (supportCombination x hx)]
  congr 1
  ext sigma
  simp [← supportCombination_permuteWord sigma x hx, supportCombination_mem_regularCombinations_iff]

end Cslib.Code
