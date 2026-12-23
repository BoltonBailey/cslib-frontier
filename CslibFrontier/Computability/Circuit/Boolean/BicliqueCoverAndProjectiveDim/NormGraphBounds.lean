/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.Invariants
public import CslibFrontier.Computability.Circuit.Rectifier.NormGraph

/-!
# Zero-Padding and Projective Norm-Graph Degree Bounds

This module provides the matrix zero-padding construction (`zeroPadMatrix`) and degree bounds for
the bipartite projective norm-equation matrix `projectiveNormMatrix p s` (a prime-field `q = p`
bipartite variant of Alon–Rónyai–Szabó's simple projective norm graph `H(q, t)`
[AlonRonyaiSzabo1999], Section 4, Theorem 5, building on [KollarRonyaiSzabo1996]). Whereas
[AlonRonyaiSzabo1999] §4 studies a simple graph on distinct vertices for `t > 2`,
`projectiveNormMatrix p s` puts the norm equation on two copies of `NormVertex p s`, allows
same-label entries (for instance at `p = 3, s = 2`, the label with base-field coordinate `1/2` and
unit coordinate `1` satisfies the norm criterion against itself), and includes the extra boundary
case `s = 1` (`t = 2`) alongside `s ≥ 2` (`t > 2`). These bounds instantiate the Zarankiewicz
biclique-cover, two-level co-biclique cover, and explicit DNF (`AltFormula _ 2`) lower bounds in
`CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim`.

## Main definitions

* `Cslib.Circuits.Boolean.zeroPadMatrix`: zero-padding a square Boolean matrix `Matrix U₀ U₀ Bool`
  into `Matrix U U Bool` along equivalences `eV : U₀ ≃ Fin N` and `eB : U ≃ Fin M`.

## Main results

* `Cslib.Circuits.Boolean.maxRowWeight_projectiveNormMatrix_le`,
  `Cslib.Circuits.Boolean.maxColWeight_projectiveNormMatrix_le`: row and column weights of the
  bipartite projective norm-equation matrix `projectiveNormMatrix p s` (`s ≠ 0`, allowing
  same-label entries and including the extra `s = 1` / `t = 2` boundary case) are at most
  `p ^ s - 1`.
* `Cslib.Circuits.Boolean.zeroPadMatrix_apply`,
  `Cslib.Circuits.Boolean.zeroPadMatrix_boolMatrixWeight`,
  `Cslib.Circuits.Boolean.zeroPadMatrix_maxRowWeight_le`,
  `Cslib.Circuits.Boolean.zeroPadMatrix_maxColWeight_le`,
  `Cslib.Circuits.Boolean.zeroPadMatrix_bipartiteFree`: entry characterization of `zeroPadMatrix`
  and proof that zero-padding preserves total matrix weight (for `N ≤ M`), bounds row/column
  weights above, and preserves `K_{s,t}`-freeness.

## Implementation notes

* The shared support lemma `lt_of_zeroPadMatrix_eq_true` factors out the repeated index-range
  deduction across the weight, row-degree, and `K_{s,t}`-freeness proofs.
* Column-weight monotonicity `zeroPadMatrix_maxColWeight_le` reduces directly to
  `zeroPadMatrix_maxRowWeight_le` via transposition, and `maxColWeight_projectiveNormMatrix_le`
  reduces to `card_row_projectiveNormMatrix` via symmetry of `projectiveNormMatrix`.

## References

* [N. Alon, L. Rónyai, T. Szabó, *Norm-Graphs: Variations and Applications*][AlonRonyaiSzabo1999],
  Section 4, Theorem 5
* [J. Kollár, L. Rónyai, T. Szabó, *Norm-Graphs and Bipartite Turán
  Numbers*][KollarRonyaiSzabo1996]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.Circuits

section ProjectiveNormDegree

/-- Every row of the bipartite projective norm-equation matrix `projectiveNormMatrix p s`
(`s ≠ 0`, allowing same-label entries on two copies of `NormVertex p s` and including the extra
`s = 1` / `t = 2` boundary case alongside [AlonRonyaiSzabo1999] §4's `t > 2` simple graph
`H(q, t)`) has at most `p ^ s - 1` `true` entries. -/
theorem maxRowWeight_projectiveNormMatrix_le (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    Cslib.maxRowWeight (projectiveNormMatrix p s) ≤ p ^ s - 1 :=
  Finset.sup_le fun u _ => (card_row_projectiveNormMatrix p hs u).le

private theorem projectiveNormMatrix_symm (p : ℕ) [Fact p.Prime] (s : ℕ) (u v : NormVertex p s) :
    projectiveNormMatrix p s u v = projectiveNormMatrix p s v u := by
  rw [Bool.eq_iff_iff, projectiveNormMatrix_apply, projectiveNormMatrix_apply,
    add_comm u.coord v.coord, mul_comm u.unit v.unit]

/-- Every column of the bipartite projective norm-equation matrix `projectiveNormMatrix p s`
(`s ≠ 0`, allowing same-label entries on two copies of `NormVertex p s` and including the extra
`s = 1` / `t = 2` boundary case alongside [AlonRonyaiSzabo1999] §4's `t > 2` simple graph
`H(q, t)`) has at most `p ^ s - 1` `true` entries. -/
theorem maxColWeight_projectiveNormMatrix_le (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    Cslib.maxColWeight (projectiveNormMatrix p s) ≤ p ^ s - 1 := by
  refine Finset.sup_le fun v _ => ?_
  have heq : (univ.filter fun u : NormVertex p s => projectiveNormMatrix p s u v = true) =
      univ.filter fun u : NormVertex p s => projectiveNormMatrix p s v u = true := by
    ext u
    simp only [mem_filter, projectiveNormMatrix_symm p s u v]
  rw [heq]
  exact (card_row_projectiveNormMatrix p hs v).le

end ProjectiveNormDegree

section ZeroPad

variable {U₀ U : Type*} {N M : ℕ}

/-- Zero-padding a matrix `A : Matrix U₀ U₀ Bool` into `Matrix U U Bool` via index bijections
`eV : U₀ ≃ Fin N` and `eB : U ≃ Fin M` (`N ≤ M`). -/
@[expose] def zeroPadMatrix (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M)
    (A : Matrix U₀ U₀ Bool) : Matrix U U Bool :=
  Matrix.of fun u v =>
    if ha : (eB u).val < N then
      if hb : (eB v).val < N then A (eV.symm ⟨(eB u).val, ha⟩) (eV.symm ⟨(eB v).val, hb⟩)
      else false
    else false

/-- Entry characterization of `zeroPadMatrix`. -/
@[simp] theorem zeroPadMatrix_apply (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M)
    (A : Matrix U₀ U₀ Bool) (u v : U) :
    zeroPadMatrix eV eB A u v =
      if ha : (eB u).val < N then
        if hb : (eB v).val < N then A (eV.symm ⟨(eB u).val, ha⟩) (eV.symm ⟨(eB v).val, hb⟩)
        else false
      else false :=
  rfl

private theorem lt_of_zeroPadMatrix_eq_true (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M)
    (A : Matrix U₀ U₀ Bool) {u v : U} (ht : zeroPadMatrix eV eB A u v = true) :
    (eB u).val < N ∧ (eB v).val < N := by
  rw [zeroPadMatrix_apply] at ht
  split_ifs at ht with ha hb
  exact ⟨ha, hb⟩

/-- Zero-padding preserves `boolMatrixWeight` whenever `N ≤ M`. -/
theorem zeroPadMatrix_boolMatrixWeight [Fintype U₀] [Fintype U]
    (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (hNM : N ≤ M) (A : Matrix U₀ U₀ Bool) :
    Cslib.boolMatrixWeight (zeroPadMatrix eV eB A) = Cslib.boolMatrixWeight A := by
  unfold Cslib.boolMatrixWeight
  refine card_bij
    (fun q hq =>
      have hlt := lt_of_zeroPadMatrix_eq_true eV eB A (mem_filter.mp hq).2
      (eV.symm ⟨(eB q.1).val, hlt.1⟩, eV.symm ⟨(eB q.2).val, hlt.2⟩))
    (fun q hq => by
      have ht : zeroPadMatrix eV eB A q.1 q.2 = true := (mem_filter.mp hq).2
      rw [zeroPadMatrix_apply] at ht
      split_ifs at ht with ha hb
      exact mem_filter.mpr ⟨mem_univ _, ht⟩)
    (fun q₁ _ q₂ _ heq => by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
      exact Prod.ext (eB.injective (Fin.ext heq.1)) (eB.injective (Fin.ext heq.2)))
    (fun w hw => by
      let u := eB.symm ⟨(eV w.1).val, (eV w.1).isLt.trans_le hNM⟩
      let v := eB.symm ⟨(eV w.2).val, (eV w.2).isLt.trans_le hNM⟩
      refine ⟨(u, v), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp only [zeroPadMatrix_apply, u, v, Equiv.apply_symm_apply]
        simp only [(eV w.1).isLt, (eV w.2).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        exact (mem_filter.mp hw).2
      · simp [u, v])

/-- Zero-padding does not increase `maxRowWeight`. -/
theorem zeroPadMatrix_maxRowWeight_le [Fintype U₀] [Fintype U]
    (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (A : Matrix U₀ U₀ Bool) :
    Cslib.maxRowWeight (zeroPadMatrix eV eB A) ≤ Cslib.maxRowWeight A := by
  refine Finset.sup_le fun u _ => ?_
  by_cases ha : (eB u).val < N
  · have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) ha
    have hle : #(univ.filter fun v : U => zeroPadMatrix eV eB A u v = true) ≤
        #(univ.filter fun v : U₀ => A (eV.symm ⟨(eB u).val, ha⟩) v = true) := by
      refine card_le_card_of_injOn
        (fun v => if hb : (eB v).val < N then eV.symm ⟨(eB v).val, hb⟩ else eV.symm ⟨0, hNpos⟩)
        (fun v hv => by
          have ht := (mem_filter.mp hv).2
          have hb := (lt_of_zeroPadMatrix_eq_true eV eB A ht).2
          simp only [zeroPadMatrix_apply, ha, hb, ↓reduceDIte] at ht
          simp only [mem_coe, mem_filter, mem_univ, true_and, hb, ↓reduceDIte, ht])
        (fun v₁ hv₁ v₂ hv₂ heq => by
          have hb₁ := (lt_of_zeroPadMatrix_eq_true eV eB A (mem_filter.mp hv₁).2).2
          have hb₂ := (lt_of_zeroPadMatrix_eq_true eV eB A (mem_filter.mp hv₂).2).2
          simp only [hb₁, hb₂, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
          exact eB.injective (Fin.ext heq))
    exact hle.trans (le_sup (f := fun w : U₀ => #(univ.filter fun v => A w v = true)) (mem_univ _))
  · have hempty : (univ.filter fun v : U => zeroPadMatrix eV eB A u v = true) = ∅ := by
      ext v
      simp [ha]
    rw [hempty]
    exact Nat.zero_le _

/-- Zero-padding does not increase `maxColWeight`. -/
theorem zeroPadMatrix_maxColWeight_le [Fintype U₀] [Fintype U]
    (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (A : Matrix U₀ U₀ Bool) :
    Cslib.maxColWeight (zeroPadMatrix eV eB A) ≤ Cslib.maxColWeight A := by
  have htr : (zeroPadMatrix eV eB A).transpose = zeroPadMatrix eV eB A.transpose := by
    ext u v
    simp only [Matrix.transpose_apply, zeroPadMatrix_apply]
    split_ifs <;> rfl
  change Cslib.maxRowWeight (zeroPadMatrix eV eB A).transpose ≤ Cslib.maxRowWeight A.transpose
  rw [htr]
  exact zeroPadMatrix_maxRowWeight_le eV eB A.transpose

/-- Zero-padding preserves `K_{s,t}`-freeness for positive `s` and `t`. -/
theorem zeroPadMatrix_bipartiteFree {s t : ℕ}
    (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (A : Matrix U₀ U₀ Bool)
    (hs : 0 < s) (ht : 0 < t)
    (hfree : ∀ (I J : Finset U₀), #I = s → #J = t → ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    ∀ (I J : Finset U), #I = s → #J = t →
      ¬ (∀ u ∈ I, ∀ v ∈ J, zeroPadMatrix eV eB A u v = true) := by
  classical
  intro I J hI hJ hall
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (hJ.symm ▸ ht)
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (hI.symm ▸ hs)
  have hIlt : ∀ u ∈ I, (eB u).val < N := fun u hu =>
    (lt_of_zeroPadMatrix_eq_true eV eB A (hall u hu v₀ hv₀)).1
  have hJlt : ∀ v ∈ J, (eB v).val < N := fun v hv =>
    (lt_of_zeroPadMatrix_eq_true eV eB A (hall u₀ hu₀ v hv)).2
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hIlt u₀ hu₀)
  let gMap : U → U₀ := fun z =>
    if hz : (eB z).val < N then eV.symm ⟨(eB z).val, hz⟩ else eV.symm ⟨0, hNpos⟩
  have hg_inj : ∀ {S : Finset U}, (∀ z ∈ S, (eB z).val < N) → Set.InjOn gMap (S : Set U) :=
    fun hS z₁ hz₁ z₂ hz₂ heq => by
      simp only [gMap, hS z₁ hz₁, hS z₂ hz₂, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq,
        Fin.mk.injEq] at heq
      exact eB.injective (Fin.ext heq)
  refine hfree (I.image gMap) (J.image gMap)
    ((card_image_of_injOn (hg_inj hIlt)).trans hI)
    ((card_image_of_injOn (hg_inj hJlt)).trans hJ) ?_
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'
  have ht' := hall u hu v hv
  simpa only [zeroPadMatrix_apply, gMap, hIlt u hu, hJlt v hv, ↓reduceDIte] using ht'

end ZeroPad

end Cslib.Circuits.Boolean
