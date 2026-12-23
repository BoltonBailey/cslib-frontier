/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim

/-!
# Tests for `BicliqueCoverAndProjectiveDim`

Concrete finite non-vacuity witnesses for
`CslibFrontier/Computability/Circuit/Boolean/BicliqueCoverAndProjectiveDim.lean`:

1. `7 × 7` Fano plane cyclic difference-set incidence matrix (`fanoMatrix`): verified
   `IsRectangleFreeMatrix fanoMatrix 2`, `boolMatrixWeight = 21`, `maxRowWeight = maxColWeight = 3`,
   exact sharpness `bicliqueCoverNumber fanoMatrix = 7` in
   `Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg`, direct `2 ^ d` co-biclique bound
   `3 ≤ bicliqueCoverNumber (fanoMatrix.map (!·))` paired with a non-zero row-star submatrix
   `fanoRowStar0 ≤ fanoMatrix` having `bicliqueCoverNumber (fanoRowStar0.map (!·)) ≤ 2`, a
   non-vacuous `d = 2` two-level co-biclique cover (`IsBipartiteStarCover`) with lower bound
   `2 ≤ terms.length`, and an explicit DNF witness alongside `7 ≤ F.length` and
   `8 ≤ AltFormula.size F` for every non-monotone DNF computing the `8 × 8` zero-padded Fano
   function `paddedFanoFn`.
2. Explicit `projectiveNormMatrix 3 1` witnesses on `3 + 3` bits (`6 ≤ 8`): non-vacuous DNF lower
   bound `6 ≤ F₂.length` on `ofSplitMatrix (zeroPadMatrix eV eB (projectiveNormMatrix 3 1))`,
   non-vacuous `d = 2` two-level co-biclique cover lower bound `2 ≤ terms.length` on
   `projectiveNormMatrix 3 1`, and end-to-end downstream `module`-system entry evaluation to
   concrete `true` and `false` values via `zeroPadMatrix_apply` and `projectiveNormMatrix_apply`
   without `import all`.
3. Explicit `8`-node deterministic branching program `ip2BP` computing `IP₂` on `2 + 2` bits:
   verified `Cslib.Circuits.Boolean.bipartiteProjDim_le_branchingProgram_size_add_one` over
   `ZMod 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BranchingPrograms Finset

/-! ### 1. Exact sharpness witness: `7 × 7` Fano plane incidence matrix -/

/-- Cyclic `(7, 3, 1)` difference-set incidence matrix of the Fano plane `PG(2, 2)`. -/
private def fanoMatrix : Matrix (Fin 7) (Fin 7) Bool :=
  Matrix.of fun u v =>
    let d := (v.val + 7 - u.val) % 7
    decide (d = 1 ∨ d = 2 ∨ d = 4)

example : boolMatrixWeight fanoMatrix = 21 := by decide

example : maxRowWeight fanoMatrix = 3 ∧ maxColWeight fanoMatrix = 3 := by decide

private theorem fanoMatrix_no_fourCycle_bool :
    (List.finRange 7).all (fun u₁ =>
      (List.finRange 7).all (fun u₂ =>
        (List.finRange 7).all (fun v₁ =>
          (List.finRange 7).all (fun v₂ =>
            u₁ == u₂ || v₁ == v₂ ||
              !(fanoMatrix u₁ v₁ && fanoMatrix u₁ v₂ &&
                fanoMatrix u₂ v₁ && fanoMatrix u₂ v₂))))) = true := by
  decide

private theorem isRectangleFreeMatrix_fanoMatrix : IsRectangleFreeMatrix fanoMatrix 2 := by
  intro I J hI hJ hall
  obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hI
  obtain ⟨v₁, v₂, hv, rfl⟩ := Finset.card_eq_two.mp hJ
  have hcheck := fanoMatrix_no_fourCycle_bool
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff] at hcheck
  rcases hcheck u₁ u₂ v₁ v₂ with ((h | h) | (((h | h) | h) | h))
  · exact hu h
  · exact hv h
  · rw [hall u₁ (mem_insert_self _ _) v₁ (mem_insert_self _ _)] at h; cases h
  · rw [hall u₁ (mem_insert_self _ _) v₂ (mem_insert_of_mem (mem_singleton_self _))] at h
    cases h
  · rw [hall u₂ (mem_insert_of_mem (mem_singleton_self _)) v₁ (mem_insert_self _ _)] at h
    cases h
  · rw [hall u₂ (mem_insert_of_mem (mem_singleton_self _))
      v₂ (mem_insert_of_mem (mem_singleton_self _))] at h
    cases h

/-- Exact equality `bicliqueCoverNumber fanoMatrix = 7` via
`boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg` and the star-cover ceiling. -/
example : bicliqueCoverNumber fanoMatrix = 7 := by
  apply le_antisymm
  · exact (bicliqueCoverNumber_le_min_card fanoMatrix).trans (by decide)
  · have h := boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg fanoMatrix
      isRectangleFreeMatrix_fanoMatrix
    have hw : boolMatrixWeight fanoMatrix = 21 := by decide
    have hr : maxRowWeight fanoMatrix = 3 := by decide
    have hc : maxColWeight fanoMatrix = 3 := by decide
    rw [hw, hr, hc] at h
    norm_num at h
    omega

/-- `3`-bit binary value in `0..7`. -/
private def bits3Val (u : BitString 3) : ℕ :=
  (if u 0 then 1 else 0) + 2 * (if u 1 then 1 else 0) + 4 * (if u 2 then 1 else 0)

private def bits3OfFin7 (k : Fin 7) : BitString 3 :=
  fun i =>
    match i with
    | 0 => decide (k.val % 2 = 1)
    | 1 => decide ((k.val / 2) % 2 = 1)
    | 2 => decide ((k.val / 4) % 2 = 1)

private theorem bits3OfFin7_bits3Val_bits (b₀ b₁ b₂ : Bool) :
    let u : BitString 3 := ![b₀, b₁, b₂]
    ∀ h : bits3Val u < 7,
      bits3OfFin7 ⟨bits3Val u, h⟩ 0 = b₀ ∧
      bits3OfFin7 ⟨bits3Val u, h⟩ 1 = b₁ ∧
      bits3OfFin7 ⟨bits3Val u, h⟩ 2 = b₂ := by
  revert b₀ b₁ b₂
  decide

private theorem bits3OfFin7_bits3Val (u : BitString 3) (h : bits3Val u < 7) :
    bits3OfFin7 ⟨bits3Val u, h⟩ = u := by
  have hu : u = ![u 0, u 1, u 2] := by
    ext i
    fin_cases i <;> rfl
  have hbits := bits3OfFin7_bits3Val_bits (u 0) (u 1) (u 2)
  rw [← hu] at hbits
  obtain ⟨h0, h1, h2⟩ := hbits h
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- `8 × 8` zero-padded Fano Boolean function on `3 + 3` bits. -/
private def paddedFanoFn (x : BitString (3 + 3)) : Bool :=
  let a := bits3Val fun i => x (Fin.castAdd 3 i)
  let b := bits3Val fun j => x (Fin.natAdd 3 j)
  if ha : a < 7 then
    if hb : b < 7 then fanoMatrix ⟨a, ha⟩ ⟨b, hb⟩ else false
  else false

private theorem splitMatrix_paddedFanoFn_free :
    IsRectangleFreeMatrix (splitMatrix paddedFanoFn) 2 := by
  intro I J hI hJ hall
  have hIsub : ∀ u ∈ I, bits3Val u < 7 := by
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < #J)
    intro u hu
    have ht := hall u hu v₀ hv₀
    simp only [splitMatrix, Matrix.of_apply, paddedFanoFn, Fin.append_left, Fin.append_right] at ht
    by_contra hge
    simp only [hge, ↓reduceDIte, Bool.false_eq_true] at ht
  have hJsub : ∀ v ∈ J, bits3Val v < 7 := by
    obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < #I)
    intro v hv
    have ht := hall u₀ hu₀ v hv
    simp only [splitMatrix, Matrix.of_apply, paddedFanoFn, Fin.append_left, Fin.append_right] at ht
    by_contra hge
    split_ifs at ht
  let fI : BitString 3 → Fin 7 := fun u =>
    if h : bits3Val u < 7 then ⟨bits3Val u, h⟩ else 0
  have hfI_inj : Set.InjOn fI (I : Set (BitString 3)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := hIsub u₁ hu₁
    have h2 := hIsub u₂ hu₂
    simp only [fI, h1, h2, ↓reduceDIte] at heq
    rw [← bits3OfFin7_bits3Val u₁ h1, ← bits3OfFin7_bits3Val u₂ h2, heq]
  have hfJ_inj : Set.InjOn fI (J : Set (BitString 3)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 := hJsub v₁ hv₁
    have h2 := hJsub v₂ hv₂
    simp only [fI, h1, h2, ↓reduceDIte] at heq
    rw [← bits3OfFin7_bits3Val v₁ h1, ← bits3OfFin7_bits3Val v₂ h2, heq]
  refine isRectangleFreeMatrix_fanoMatrix (I.image fI) (J.image fI)
    ((card_image_of_injOn hfI_inj).trans hI) ((card_image_of_injOn hfJ_inj).trans hJ) ?_
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'
  have ht := hall u hu v hv
  have h1 := hIsub u hu
  have h2 := hJsub v hv
  simpa only [splitMatrix, Matrix.of_apply, paddedFanoFn, Fin.append_left, Fin.append_right,
    fI, h1, h2, ↓reduceDIte] using ht

private theorem length_add_one_le_altFormula_two_size {n : ℕ} (F : AltFormula n 2) :
    F.length + 1 ≤ AltFormula.size F := by
  have hsum : F.length ≤ (F.map AltFormula.size).sum := by
    induction F with
    | nil => simp
    | cons t ts ih =>
      have ht : 1 ≤ AltFormula.size t := by simp only [AltFormula.size]; omega
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  change F.length + 1 ≤ 1 + (F.map AltFormula.size).sum
  omega

/-- Every non-monotone DNF computing `paddedFanoFn` has `≥ 7` terms and `AltFormula.size ≥ 8`,
and such a DNF exists via `AltFormula.exists_depth_two`. -/
example :
    (∃ F : AltFormula (3 + 3) 2, ∀ x, AltFormula.eval .or F x = paddedFanoFn x) ∧
    (∀ F : AltFormula (3 + 3) 2, (∀ x, AltFormula.eval .or F x = paddedFanoFn x) →
      7 ≤ F.length ∧ 8 ≤ AltFormula.size F) := by
  refine ⟨let ⟨F, _, hF⟩ := AltFormula.exists_depth_two paddedFanoFn .or; ⟨F, hF⟩, fun F hF => ?_⟩
  have heq : splitMatrix (AltFormula.eval .or F) = splitMatrix paddedFanoFn :=
    Matrix.ext fun u v => hF (Fin.append u v)
  have hbc : bicliqueCoverNumber (splitMatrix paddedFanoFn) ≤ F.length :=
    heq ▸ bicliqueCoverNumber_le_altFormula_two_length F
  have hwt : boolMatrixWeight (splitMatrix paddedFanoFn) = 21 := by decide
  have hr : maxRowWeight (splitMatrix paddedFanoFn) = 3 := by decide
  have hc : maxColWeight (splitMatrix paddedFanoFn) = 3 := by decide
  have hlb := boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg (splitMatrix paddedFanoFn)
    splitMatrix_paddedFanoFn_free
  rw [hwt, hr, hc] at hlb
  have hmul : 21 ≤ F.length * 3 := hlb.trans (Nat.mul_le_mul_right _ hbc)
  have hsz := length_add_one_le_altFormula_two_size F
  exact ⟨by omega, by omega⟩

/-- Single row star `{0} × N(0)` inside `fanoMatrix`. -/
private def fanoRowStar0 : Matrix (Fin 7) (Fin 7) Bool :=
  Matrix.of fun u v => decide (u = 0) && fanoMatrix 0 v

/-- Direct `2 ^ d` co-biclique bound on `fanoMatrix`:
`boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree` forces
`3 ≤ bicliqueCoverNumber (fanoMatrix.map (!·))` (ruling out `d = 2` since `2 ^ 2 * 3 = 12 < 21`),
paired with the explicit non-zero submatrix `fanoRowStar0 ≤ fanoMatrix` witnessing
`bicliqueCoverNumber (fanoRowStar0.map (!·)) ≤ 2`. -/
example :
    3 ≤ bicliqueCoverNumber (fanoMatrix.map (!·)) ∧
    boolMatrixWeight fanoRowStar0 = 3 ∧
    (∀ u v, fanoRowStar0 u v = true → fanoMatrix u v = true) ∧
    bicliqueCoverNumber (fanoRowStar0.map (!·)) ≤ 2 := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · by_contra hlt
    have hbc : bicliqueCoverNumber (fanoMatrix.map (!·)) ≤ 2 := by omega
    have hlb := boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree
      fanoMatrix fanoMatrix (fun _ _ h => h) hbc isRectangleFreeMatrix_fanoMatrix
    have hw : boolMatrixWeight fanoMatrix = 21 := by decide
    have hr : maxRowWeight fanoMatrix = 3 := by decide
    have hc : maxColWeight fanoMatrix = 3 := by decide
    rw [hw, hr, hc] at hlb
    norm_num at hlb
  · intro u v huv
    simp only [fanoRowStar0, Matrix.of_apply, Bool.and_eq_true, decide_eq_true_eq] at huv
    exact huv.1 ▸ huv.2
  · let X : Fin 2 → Set (Fin 7) := ![{u | u ≠ 0}, Set.univ]
    let Y : Fin 2 → Set (Fin 7) := ![Set.univ, {v | fanoMatrix 0 v = false}]
    refine bicliqueCoverNumber_le_of_isBicliqueCover (X := X) (Y := Y) ⟨fun i u v hu hv => ?_, ?_⟩
    · fin_cases i
      · simp only [Matrix.map_apply, fanoRowStar0, Matrix.of_apply, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inl hu
      · simp only [Matrix.map_apply, fanoRowStar0, Matrix.of_apply, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr hv
    · intro u v huv
      simp only [Matrix.map_apply, fanoRowStar0, Matrix.of_apply, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at huv
      rcases huv with hu | hv
      · exact ⟨0, hu, trivial⟩
      · exact ⟨1, trivial, hv⟩

/-- Non-vacuous `d = 2` two-level co-biclique cover witness on `fanoMatrix`: an explicit `7`-term
row-star cover satisfies `IsBipartiteStarCover fanoMatrix terms` with clause fan-in `≤ 2`, while
`boolMatrixWeight_le_bipartiteStarCover_of_bipartiteFree` forces `2 ≤ terms.length` for every
`d = 2` two-level co-biclique cover of `fanoMatrix`. -/
example :
    (∃ terms : List (List (CoBicliqueClause (Fin 7) (Fin 7))),
      IsBipartiteStarCover fanoMatrix terms ∧
      (∀ term ∈ terms, term.length ≤ 2) ∧ terms.length = 7) ∧
    (∀ terms : List (List (CoBicliqueClause (Fin 7) (Fin 7))),
      IsBipartiteStarCover fanoMatrix terms →
      (∀ term ∈ terms, term.length ≤ 2) → 2 ≤ terms.length) := by
  refine ⟨⟨(List.finRange 7).map fun u => [⟨{u}, ∅⟩, ⟨∅, {v | fanoMatrix u v = true}⟩],
    fun u v => by simp, ?_, by simp⟩, fun terms hcov hmid => ?_⟩
  · intro term hterm
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hterm
    simp
  · have hlb := boolMatrixWeight_le_bipartiteStarCover_of_bipartiteFree fanoMatrix terms hcov hmid
      isRectangleFreeMatrix_fanoMatrix
    have hw : boolMatrixWeight fanoMatrix = 21 := by decide
    have hr : maxRowWeight fanoMatrix = 3 := by decide
    have hc : maxColWeight fanoMatrix = 3 := by decide
    rw [hw, hr, hc] at hlb
    norm_num at hlb
    omega

/-! ### 2. Explicit `projectiveNormMatrix 3 1` witnesses on `3 + 3` bits -/

/-- Explicit `projectiveNormMatrix 3 1` DNF witness on `3 + 3` bits (`3 ^ 1 * (3 - 1) = 6 ≤ 2 ^ 3`):
instantiates `projectiveNormMatrix_dnf_lb` directly on
`ofSplitMatrix (zeroPadMatrix eV eB (projectiveNormMatrix 3 1))`, proving both existence of a DNF
and the lower bound `6 ≤ F₂.length` for every DNF computing it. -/
example (eV : NormVertex 3 1 ≃ Fin (Fintype.card (NormVertex 3 1)))
    (eB : BitString 3 ≃ Fin (2 ^ 3)) :
    let f := ofSplitMatrix (zeroPadMatrix eV eB (projectiveNormMatrix 3 1))
    (∃ F₂ : AltFormula (3 + 3) 2, ∀ x, AltFormula.eval .or F₂ x = f x) ∧
    (∀ F₂ : AltFormula (3 + 3) 2, (∀ x, AltFormula.eval .or F₂ x = f x) → 6 ≤ F₂.length) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro f
  refine ⟨let ⟨F₂, _, hF₂⟩ := AltFormula.exists_depth_two f .or; ⟨F₂, hF₂⟩, fun F₂ hF₂ => ?_⟩
  simpa using projectiveNormMatrix_dnf_lb 3 (s := 1) (m := 3) (by decide) (by decide) eV eB F₂ hF₂

/-- Non-vacuous `d = 2` two-level co-biclique cover witness on `projectiveNormMatrix 3 1`:
a `6`-term row-star cover exists with clause fan-in `≤ 2`, while
`bipartiteStarCover_length_projectiveNormMatrix_ge` forces `2 ≤ terms.length` for every `d = 2`
two-level co-biclique cover of `projectiveNormMatrix 3 1`. -/
example :
    (∃ terms : List (List (CoBicliqueClause (NormVertex 3 1) (NormVertex 3 1))),
      IsBipartiteStarCover (projectiveNormMatrix 3 1) terms ∧
      (∀ term ∈ terms, term.length ≤ 2) ∧ terms.length = 6) ∧
    (∀ terms : List (List (CoBicliqueClause (NormVertex 3 1) (NormVertex 3 1))),
      IsBipartiteStarCover (projectiveNormMatrix 3 1) terms →
      (∀ term ∈ terms, term.length ≤ 2) → 2 ≤ terms.length) := by
  refine ⟨⟨(univ : Finset (NormVertex 3 1)).toList.map fun u =>
      [⟨{u}, ∅⟩, ⟨∅, {v | projectiveNormMatrix 3 1 u v = true}⟩],
    fun u v => by simp, ?_, ?_⟩, fun terms hcov hmid => ?_⟩
  · intro term hterm
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hterm
    simp
  · simpa [Finset.length_toList] using card_normVertex 3 (s := 1) (by decide)
  · have h := bipartiteStarCover_length_projectiveNormMatrix_ge 3 (s := 1) (d := 2)
      (by decide) terms hcov hmid
    norm_num at h
    omega

/-- Downstream `module`-system entry evaluation of `zeroPadMatrix` via `@[simp] zeroPadMatrix_apply`
(without `import all`): in-range entries recover the source matrix and out-of-range entries evaluate
to `false`. -/
example :
    zeroPadMatrix (Equiv.refl (Fin 7)) (Equiv.refl (Fin 8)) fanoMatrix 0 1 = true ∧
    zeroPadMatrix (Equiv.refl (Fin 7)) (Equiv.refl (Fin 8)) fanoMatrix 7 0 = false ∧
    zeroPadMatrix (Equiv.refl (Fin 7)) (Equiv.refl (Fin 8)) fanoMatrix 0 7 = false := by
  simp [fanoMatrix]

/-- End-to-end downstream `module`-system evaluation of
`ofSplitMatrix (zeroPadMatrix eV eB (projectiveNormMatrix 3 1))` (without `import all`): concrete
in-range vertex pairs evaluate to `true` (`(⟨0, 1⟩, ⟨1, 1⟩)`) and `false` (`(⟨0, 1⟩, ⟨0, 1⟩)`),
and out-of-range padded indices evaluate to `false`. -/
example (eV : NormVertex 3 1 ≃ Fin (Fintype.card (NormVertex 3 1)))
    (eB : BitString 3 ≃ Fin (2 ^ 3)) :
    let f := ofSplitMatrix (zeroPadMatrix eV eB (projectiveNormMatrix 3 1))
    let u0 : BitString 3 :=
      eB.symm ⟨(eV ⟨0, 1⟩).val, (eV ⟨0, 1⟩).isLt.trans_le (by
        have h : Fintype.card (NormVertex 3 1) = 6 := by
          simpa using card_normVertex 3 (s := 1) (by decide)
        omega)⟩
    let u1 : BitString 3 :=
      eB.symm ⟨(eV ⟨1, 1⟩).val, (eV ⟨1, 1⟩).isLt.trans_le (by
        have h : Fintype.card (NormVertex 3 1) = 6 := by
          simpa using card_normVertex 3 (s := 1) (by decide)
        omega)⟩
    let w : BitString 3 := eB.symm ⟨6, by decide⟩
    f (Fin.append u0 u1) = true ∧ f (Fin.append u0 u0) = false ∧ f (Fin.append w u1) = false := by
  intro f u0 u1 w
  have hcard : Fintype.card (NormVertex 3 1) = 6 := by
    simpa using card_normVertex 3 (s := 1) (by decide)
  have hu0 : (eB u0).val < Fintype.card (NormVertex 3 1) := by
    simp [u0]
  have hu1 : (eB u1).val < Fintype.card (NormVertex 3 1) := by
    simp [u1]
  have hw : ¬ (eB w).val < Fintype.card (NormVertex 3 1) := by
    simp [w, hcard]
  have hfalse : projectiveNormMatrix 3 1 ⟨0, 1⟩ ⟨0, 1⟩ = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [projectiveNormMatrix_apply] at h
    simp at h
  refine ⟨?_, ?_, ?_⟩
  · simp only [f, ofSplitMatrix, Fin.append_left, Fin.append_right, zeroPadMatrix_apply,
      hu0, hu1, ↓reduceDIte]
    simp [u0, u1]
  · simp only [f, ofSplitMatrix, Fin.append_left, Fin.append_right, zeroPadMatrix_apply,
      hu0, ↓reduceDIte]
    simpa [u0] using hfalse
  · simp only [f, ofSplitMatrix, Fin.append_left, Fin.append_right, zeroPadMatrix_apply,
      hw, ↓reduceDIte]

/-! ### 3. Explicit branching program witness for `IP₂` on `2 + 2` bits -/

/-- Explicit `8`-node deterministic branching program for `IP₂(u, v) = (u₀ ∧ v₀) ⊕ (u₁ ∧ v₁)`. -/
private def ip2BP : BranchingProgram (Fin (2 + 2)) Bool where
  nodes :=
    ((((((((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)).node
      (.branch 3 fun b => if b then 1 else 0)).node
      (.branch 3 fun b => if b then 0 else 1)).node
      (.branch 1 fun b => if b then 2 else 0)).node
      (.branch 1 fun b => if b then 3 else 1)).node
      (.branch 2 fun b => if b then 5 else 4)).node
      (.branch 0 fun b => if b then 6 else 4))
  start := 7

example : ip2BP.size = 8 := rfl

private theorem ip2BP_eval_bits :
    ∀ b₀ b₁ b₂ b₃ : Bool, ip2BP.eval ![b₀, b₁, b₂, b₃] = ((b₀ && b₂) != (b₁ && b₃)) := by
  decide

example (x : BitString (2 + 2)) : ip2BP.eval x = ((x 0 && x 2) != (x 1 && x 3)) := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact ip2BP_eval_bits (x 0) (x 1) (x 2) (x 3)

example : bipartiteProjDim (ZMod 2) (splitMatrix ip2BP.eval) ≤ 9 :=
  bipartiteProjDim_le_branchingProgram_size_add_one (ZMod 2) ip2BP

end CslibFrontierTests.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim
