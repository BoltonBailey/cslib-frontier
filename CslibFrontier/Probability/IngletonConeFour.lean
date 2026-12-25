/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Probability.EntropicConeNonClosure
import CslibFrontier.Probability.IngletonConeFour.Stage2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Four-Variable Ingleton Characterization (`SubspaceRankCone 4 = IngletonCone 4`)

This module extends `CslibFrontier/Probability/SubspaceRankEntropy.lean` and
`CslibFrontier/Probability/EntropicConeNonClosure.lean` in namespace `Cslib.Probability.PMF` with:

1. **Constructive four-variable Ingleton characterization**
   ([HammerRomashchenkoShenVereshchagin2000], consulted via [Kinser2011], `arXiv:0905.1519v3`, §1.2,
   p. 2):
   - `mem_subspaceRankCone_four_iff`: a four-variable vector `h : Finset (Fin 4) → ℝ` lies in
     `SubspaceRankCone 4` ($L_4$) if and only if `IsPolymatroid h` and `h` satisfies all six
     singleton Ingleton inequalities `0 ≤ ingletonExpr h {i} {j} {k} {l}`.
   - `subspaceRankCone_four_eq_ingletonCone`: `SubspaceRankCone 4 = IngletonCone 4`, showing that
     for four variables the finite-field subspace-rank cone coincides with the polyhedral cone cut
     out by the Shannon and Ingleton inequalities (in sharp contrast to `n ≥ 5`, where
     `subspaceRankCone_ssubset_ingletonCone` in `KinserSubspaceInequality.lean` shows strict
     containment).
   - `ingletonCone_four_subset_almostEntropic`: every four-variable polymatroid satisfying the
     Ingleton inequalities lies in `AlmostEntropicCone 4` ($\overline{\Gamma^*_4}$).

2. **Strict entropic cone hierarchy (`n ≥ 4`)**:
   - `almostEntropicCone_subset_polymatroids` and `almostEntropicCone_ssubset_polymatroids`:
     $\overline{\Gamma^*_n} \subsetneq \Gamma_n$ for all $n \ge 4$.
   - `entropic_cone_strict_hierarchy`: combines the strict inclusions across `SubspaceRankEntropy`,
     `EntropicConeNonClosure`, and `NonShannon`:
     $$L_n^{\mathrm{lin}} \subsetneq \Upsilon_n \subseteq \Gamma^*_n \subsetneq
       \overline{\Gamma^*_n} \subsetneq \Gamma_n \quad\text{and}\quad
       L_n \subsetneq \overline{\Gamma^*_n}$$
     for all $n \ge 4$.

## Proof Overview

The reverse inclusion `IngletonCone 4 ⊆ SubspaceRankCone 4` works directly in four-variable
$I$-measure (Möbius-inversion) coordinates `IMeas4` (15 nonempty atoms: 4 singletons, 6 pairs,
4 triples, and the quadruple atom `q`):
1. Every vector with all 15 atoms nonnegative is a nonnegative combination of the 15 rank-1
   subspace-rank rays over $\mathbb{F}_2$.
2. We realize the 6 canonical non-rank-1 extreme-ray orbits of $\mathrm{Ingleton}_4$ over
   $\mathbb{F}_2$ and $\mathbb{F}_3$ ($U_{3,4}$, $U_{2,4}$, $U_{2,3}$, spanned $U_{2,3}$, the
   3-dimensional plane, and the duplicated-element ray; 20 rays under $S_4$, plus 15 rank-1 = 35
   total extreme rays), obtain the 2 composite `Stage2Valid` subcone generator orbits (the
   4-dimensional star `rayU23B + rayU24B` and the 5-dimensional pairwise-4 ray
   `rayU34B + rayU24B`) via cone addition, and close them under `Equiv.Perm (Fin 4)` via
   `subspaceRankCone_pullback_map` to certify `SubspaceRankCone 4` membership (not extremality) for
   the explicit non-rank-1 rays used in Stages 1 and 2.
3. **Stage 1** permutes a minimum pair atom to `{0, 1}` via `subspaceRankCone_pullback_map`, then
   peels $U_{3,4}$ and at most two $U_{2,3}$ rays to reduce any Ingleton polymatroid to one with all
   four triple atoms nonnegative (`Stage1Reduced` → `Stage2Valid`).
4. **Stage 2** greedily peels the remaining 20 rays (one $U_{2,4}$, four stars, four planes, one
   quad-5, six duplicated rays, and four spanned $U_{2,3}$ rays) in sequence while maintaining
   `Stage2Valid`; an exhaustive sign analysis on the four triple atoms forces the quadruple atom
   `q = 0`, landing in the nonnegative-atom cone.

## Implementation notes

The proof infrastructure is split across three focused sub-modules under
`CslibFrontier/Probability/IngletonConeFour/`, imported privately here so this entry module keeps
its minimal six-theorem public surface:
- `CslibFrontier.Probability.IngletonConeFour.ExtremeRays`: explicit $\mathbb{F}_2$/$\mathbb{F}_3$
  subspace realizations of the rank-1 rays and 6 canonical non-rank-1 extreme-ray orbits of
  `IngletonCone 4`, plus cone-sum membership for the 2 composite `Stage2Valid` subcone generators
  (`SubspaceRankCone 4` membership only; extremality is not proved).
- `CslibFrontier.Probability.IngletonConeFour.IMeasure`: four-variable $I$-measure coordinates
  `IMeas4`, the `Quad4` distinctness structure, translation of polymatroid/Ingleton axioms to
  `IMeas4.IsIng4`, and certification of all 23 integer Stage 1/2 rays.
- `CslibFrontier.Probability.IngletonConeFour.Stage2`: the Stage 2 greedy ray-peeling engine and
  triple-atom sign-pattern contradiction.

## References

- [HammerRomashchenkoShenVereshchagin2000] D. Hammer, A. Romashchenko, A. Shen, and
  N. Vereshchagin, *Inequalities for Shannon entropy and Kolmogorov complexity*, J. Comput. System
  Sci. 60(2):442–464, 2000 (not inspected directly; consulted via [Kinser2011], §1.2, p. 2).
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-! ### Stage 1 Peeling and the Four-Variable Ingleton Characterization -/

section Stage1AndMain

open IngletonConeFour

/-- Output invariant of Stage 1 peeling: all singleton, pair, and triple atoms and all six pairwise
mutual informations are nonnegative, leaving only the sign of `q` to dispatch to either the
all-nonnegative cone (`q ≥ 0`) or Stage 2 (`q < 0`). -/
private structure Stage1Reduced (y : IMeas4) : Prop where
  s0 : 0 ≤ y.s0
  s1 : 0 ≤ y.s1
  s2 : 0 ≤ y.s2
  s3 : 0 ≤ y.s3
  p01 : 0 ≤ y.p01
  p02 : 0 ≤ y.p02
  p03 : 0 ≤ y.p03
  p12 : 0 ≤ y.p12
  p13 : 0 ≤ y.p13
  p23 : 0 ≤ y.p23
  t0 : 0 ≤ y.t0
  t1 : 0 ≤ y.t1
  t2 : 0 ≤ y.t2
  t3 : 0 ≤ y.t3
  i01 : 0 ≤ y.p01 + y.t2 + y.t3 + y.q
  i02 : 0 ≤ y.p02 + y.t1 + y.t3 + y.q
  i03 : 0 ≤ y.p03 + y.t1 + y.t2 + y.q
  i12 : 0 ≤ y.p12 + y.t0 + y.t3 + y.q
  i13 : 0 ≤ y.p13 + y.t0 + y.t2 + y.q
  i23 : 0 ≤ y.p23 + y.t0 + y.t1 + y.q

private lemma stage1_finish {y : IMeas4} (hy : Stage1Reduced y) :
    y.toVec ∈ SubspaceRankCone 4 := by
  rcases le_or_gt 0 y.q with hq | hq
  · exact IMeas4.toVec_mem_of_allNonneg
      ⟨hy.s0, hy.s1, hy.s2, hy.s3, hy.p01, hy.p02, hy.p03, hy.p12, hy.p13, hy.p23,
        hy.t0, hy.t1, hy.t2, hy.t3, hq⟩
  · refine stage2_peel_complete ⟨hy.s0, hy.s1, hy.s2, hy.s3, fun k => ?_⟩
    cases hy
    fin_cases k <;> simp [stage2Coords] <;> linarith

private lemma stage1_peel_p01 {x : IMeas4} (hx : x.IsIng4) (hp : x.p01 = 0) :
    x.toVec ∈ SubspaceRankCone 4 := by
  have ht2 : 0 ≤ x.t2 := by linarith [hx.a01_2]
  have ht3 : 0 ≤ x.t3 := by linarith [hx.a01_3]
  have hc01 : max 0 (-x.t0) + max 0 (-x.t1) ≤ x.p23 := by
    rcases max_cases 0 (-x.t0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases max_cases 0 (-x.t1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rw [h0, h1] <;>
      linarith [hx.g01, hx.a23_0, hx.a23_1, hx.p23]
  -- Peel `iuU23Omit0` and `iuU23Omit1` to lift `t0` and `t1` to nonnegative values.
  refine peelStep_mem (le_max_left 0 (-x.t0)) iuU23Omit0_mem
    (peelStep_mem (le_max_left 0 (-x.t1)) iuU23Omit1_mem ?_)
  dsimp [peelStep, IMeas4Int.toR, iuU23Omit0, iuU23Omit1]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  refine stage1_finish
    { s0 := hx.s0, s1 := hx.s1, s2 := hx.s2, s3 := hx.s3
      p01 := hx.p01
      p02 := sub_nonneg.mpr (max_le hx.p02 (by linarith [hx.a02_1]))
      p03 := sub_nonneg.mpr (max_le hx.p03 (by linarith [hx.a03_1]))
      p12 := sub_nonneg.mpr (max_le hx.p12 (by linarith [hx.a12_0]))
      p13 := sub_nonneg.mpr (max_le hx.p13 (by linarith [hx.a13_0]))
      p23 := by linarith
      t0 := by linarith [le_max_right 0 (-x.t0)]
      t1 := by linarith [le_max_right 0 (-x.t1)]
      t2 := ht2, t3 := ht3
      i01 := hx.i01, i02 := by linarith [hx.i02], i03 := by linarith [hx.i03]
      i12 := by linarith [hx.i12], i13 := by linarith [hx.i13], i23 := by linarith [hx.i23] }

private lemma stage1_u34_valid {m : IMeas4} (hi : m.IsIng4) {cU : ℝ}
    (h01 : cU ≤ m.p01) (h02 : cU ≤ m.p02) (h03 : cU ≤ m.p03)
    (h12 : cU ≤ m.p12) (h13 : cU ≤ m.p13) (h23 : cU ≤ m.p23) :
    (peelStep m iuU34.toR cU).IsIng4 := by
  dsimp [peelStep, IMeas4Int.toR, iuU34]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact
    { s0 := hi.s0, s1 := hi.s1, s2 := hi.s2, s3 := hi.s3
      p01 := by linarith, p02 := by linarith, p03 := by linarith
      p12 := by linarith, p13 := by linarith, p23 := by linarith
      a01_2 := by linarith [hi.a01_2], a01_3 := by linarith [hi.a01_3]
      a02_1 := by linarith [hi.a02_1], a02_3 := by linarith [hi.a02_3]
      a03_1 := by linarith [hi.a03_1], a03_2 := by linarith [hi.a03_2]
      a12_0 := by linarith [hi.a12_0], a12_3 := by linarith [hi.a12_3]
      a13_0 := by linarith [hi.a13_0], a13_2 := by linarith [hi.a13_2]
      a23_0 := by linarith [hi.a23_0], a23_1 := by linarith [hi.a23_1]
      i01 := by linarith [hi.i01], i02 := by linarith [hi.i02], i03 := by linarith [hi.i03]
      i12 := by linarith [hi.i12], i13 := by linarith [hi.i13], i23 := by linarith [hi.i23]
      g01 := by linarith [hi.g01], g01b := by linarith [hi.g01b], g02 := by linarith [hi.g02]
      g02b := by linarith [hi.g02b], g03 := by linarith [hi.g03], g03b := by linarith [hi.g03b] }

private lemma stage1_peel_min_p01 {m : IMeas4} (hi : m.IsIng4)
    (hp_le : ∀ i j : Fin 4, i ≠ j → m.p01 ≤ m.pAt i j) : m.toVec ∈ SubspaceRankCone 4 := by
  have h02 : m.p01 ≤ m.p02 := hp_le 0 2 (by decide)
  have h03 : m.p01 ≤ m.p03 := hp_le 0 3 (by decide)
  have h12 : m.p01 ≤ m.p12 := hp_le 1 2 (by decide)
  have h13 : m.p01 ≤ m.p13 := hp_le 1 3 (by decide)
  have h23 : m.p01 ≤ m.p23 := hp_le 2 3 (by decide)
  let cT : ℝ := max 0 (-(min (min m.t0 m.t1) (min m.t2 m.t3)))
  -- Either `cT ≤ m.p01` (peeling `iuU34` by `cT` makes all triples nonnegative at once),
  -- or `m.p01 < cT` (peeling `iuU34` by `m.p01` zeroes `p01` and delegates to `stage1_peel_p01`).
  rcases le_total cT m.p01 with hle | _
  · refine peelStep_mem (c := cT) (le_max_left _ _) iuU34_mem ?_
    have hi1 := stage1_u34_valid hi hle (hle.trans h02) (hle.trans h03)
      (hle.trans h12) (hle.trans h13) (hle.trans h23)
    have hgeT : -(min (min m.t0 m.t1) (min m.t2 m.t3)) ≤ cT := le_max_right _ _
    refine stage1_finish
      ⟨hi1.s0, hi1.s1, hi1.s2, hi1.s3, hi1.p01, hi1.p02, hi1.p03, hi1.p12, hi1.p13, hi1.p23,
        ?_, ?_, ?_, ?_, hi1.i01, hi1.i02, hi1.i03, hi1.i12, hi1.i13, hi1.i23⟩
    all_goals
      dsimp [peelStep, IMeas4Int.toR, iuU34]
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add]
      linarith [min_le_left (min m.t0 m.t1) (min m.t2 m.t3),
        min_le_right (min m.t0 m.t1) (min m.t2 m.t3),
        min_le_left m.t0 m.t1, min_le_right m.t0 m.t1,
        min_le_left m.t2 m.t3, min_le_right m.t2 m.t3]
  · refine peelStep_mem hi.p01 iuU34_mem ?_
    exact stage1_peel_p01 (stage1_u34_valid hi le_rfl h02 h03 h12 h13 h23)
      (by simp [peelStep, IMeas4Int.toR, iuU34])

private lemma stage1_from_poly {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) : h ∈ SubspaceRankCone 4 := by
  -- Select a distinct pair `(a, b)` minimizing the pair `I`-measure atom.
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hne : pairs.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hmin⟩ :=
    Finset.exists_min_image pairs (fun p => (IMeas4.ofVec h).pAt p.1 p.2) hne
  have hab : a ≠ b := (Finset.mem_filter.mp hab_mem).2
  have hminP (i j : Fin 4) (hij : i ≠ j) :
      (IMeas4.ofVec h).pAt a b ≤ (IMeas4.ofVec h).pAt i j :=
    hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  -- Build a permutation `σ` sending `0 ↦ a` and `1 ↦ b`, and pull `h` back along `σ`.
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
  let b' : Fin 4 := σ₁.symm b
  have hb' : b' ≠ 0 := fun hb0 => hab (by simpa [b', σ₁] using (congrArg σ₁ hb0).symm)
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 b').trans σ₁
  have hσ0 : σ 0 = a := by
    simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hb'.symm]
  have hσ1 : σ 1 = b := by simp [σ, b']
  let h' : Finset (Fin 4) → ℝ := fun S => h (S.image σ)
  have hpm' : IsPolymatroid h' :=
    { empty_eq := by simpa [h'] using hpm.empty_eq
      mono := fun hST => hpm.mono (Finset.image_subset_image hST)
      submod := fun S T => by
        simp only [h', Finset.image_union, Finset.image_inter _ _ σ.injective]
        exact hpm.submod (S.image σ) (T.image σ) }
  have hing' : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h' {i} {j} {k} {l} := fun i j k l h1 h2 h3 h4 h5 h6 => by
    simpa only [h', ingletonExpr, vecCondMutualInfo, vecMutualInfo, Finset.image_union,
      Finset.image_singleton] using
      hing (σ i) (σ j) (σ k) (σ l) (σ.injective.ne h1) (σ.injective.ne h2)
        (σ.injective.ne h3) (σ.injective.ne h4) (σ.injective.ne h5) (σ.injective.ne h6)
  -- Reduce membership of `h` to membership of `h'`, where `p01` is minimal.
  suffices hmem' : h' ∈ SubspaceRankCone 4 by
    have heq : h = fun S => h' (S.image σ.symm) := funext fun S => by
      simp [h', Finset.image_image]
    rw [heq]
    exact subspaceRankCone_pullback_map σ.symm hmem'
  rw [← IMeas4.ofVec_toVec h' hpm'.empty_eq]
  refine stage1_peel_min_p01 (ofVec_isIng4 hpm' hing') fun i j hij => ?_
  change (IMeas4.ofVec h').pAt 0 1 ≤ (IMeas4.ofVec h').pAt i j
  rw [IMeas4.ofVec_pAt_perm h σ (by decide), hσ0, hσ1, IMeas4.ofVec_pAt_perm h σ hij]
  exact hminP (σ i) (σ j) (σ.injective.ne hij)

/-- **Four-variable Ingleton characterization (`L_4 = Ingleton_4`)**
([HammerRomashchenkoShenVereshchagin2000], consulted via [Kinser2011], `arXiv:0905.1519v3`, §1.2,
p. 2): a four-variable vector `h : Finset (Fin 4) → ℝ` lies in `SubspaceRankCone 4` if and only if
`IsPolymatroid h` and `h` satisfies all six singleton Ingleton inequalities. -/
theorem mem_subspaceRankCone_four_iff (h : Finset (Fin 4) → ℝ) :
    h ∈ SubspaceRankCone 4 ↔
      IsPolymatroid h ∧
        ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          0 ≤ ingletonExpr h {i} {j} {k} {l} := by
  constructor
  · intro hL
    have hing := subspaceRankCone_subset_ingletonCone 4 hL
    exact ⟨hing.1, fun i j k l _ _ _ _ _ _ => hing.2 {k} {l} {i} {j}⟩
  · rintro ⟨hpm, hing⟩
    exact stage1_from_poly hpm hing

/-- **Exact cone equality `SubspaceRankCone 4 = IngletonCone 4`**
([HammerRomashchenkoShenVereshchagin2000], consulted via [Kinser2011], `arXiv:0905.1519v3`, §1.2,
p. 2). Contrasts with `subspaceRankCone_ssubset_ingletonCone` in `KinserSubspaceInequality.lean`,
which proves strict inclusion `SubspaceRankCone n ⊂ IngletonCone n` for all `n ≥ 5`. -/
theorem subspaceRankCone_four_eq_ingletonCone :
    SubspaceRankCone 4 = IngletonCone 4 := by
  refine Set.Subset.antisymm (subspaceRankCone_subset_ingletonCone 4) ?_
  rintro h ⟨hpm, hing⟩
  exact (mem_subspaceRankCone_four_iff h).mpr
    ⟨hpm, fun i j k l _ _ _ _ _ _ => hing {k} {l} {i} {j}⟩

/-- Every vector in `IngletonCone 4` lies in `AlmostEntropicCone 4` ($\overline{\Gamma^*_4}$). -/
theorem ingletonCone_four_subset_almostEntropic :
    IngletonCone 4 ⊆ AlmostEntropicCone 4 := by
  rw [← subspaceRankCone_four_eq_ingletonCone]
  exact subspaceRankCone_subset_almostEntropic

end Stage1AndMain

/-! ### Master Strict Entropic Cone Hierarchy (`n ≥ 4`) -/

section StrictHierarchy

/-- Every vector in `AlmostEntropicCone n` ($\overline{\Gamma^*_n}$) is a Shannon polymatroid. -/
theorem almostEntropicCone_subset_polymatroids (n : ℕ) :
    AlmostEntropicCone n ⊆ {h | IsPolymatroid h} := by
  refine closure_minimal ?_ (isClosed_isPolymatroid n)
  rintro h ⟨α, _, P, rfl⟩
  exact entVec_isPolymatroid P

/-- For every `n ≥ 4`, `AlmostEntropicCone n` is a strict subset of the Shannon polymatroid cone
`{h | IsPolymatroid h}` ([ZhangYeung1998], Section II, Theorem 4, eq. (26), p. 1443). -/
theorem almostEntropicCone_ssubset_polymatroids {n : ℕ} (hn : 4 ≤ n) :
    AlmostEntropicCone n ⊂ {h | IsPolymatroid h} :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨almostEntropicCone_subset_polymatroids n, almostEntropicCone_ne_polymatroids hn⟩

/-- **Strict entropic cone hierarchy for all `n ≥ 4`**, combining the separations across
`SubspaceRankEntropy`, `EntropicConeNonClosure`, and `NonShannon`:
$$L_n^{\mathrm{lin}} \subsetneq \Upsilon_n \subseteq \Gamma^*_n \subsetneq
  \overline{\Gamma^*_n} \subsetneq \Gamma_n \quad\text{and}\quad
  L_n \subsetneq \overline{\Gamma^*_n}.$$ -/
theorem entropic_cone_strict_hierarchy {n : ℕ} (hn : 4 ≤ n) :
    LinearEntropicRegion n ⊂ GroupCharacterizableRegion n ∧
      GroupCharacterizableRegion n ⊆ EntropicRegion n ∧
      EntropicRegion n ⊂ AlmostEntropicCone n ∧
      AlmostEntropicCone n ⊂ {h | IsPolymatroid h} ∧
      SubspaceRankCone n ⊂ AlmostEntropicCone n :=
  ⟨linearEntropic_ssubset_groupCharacterizable hn,
    groupCharacterizable_subset_entropic,
    entropicRegion_ssubset_almostEntropic (by omega),
    almostEntropicCone_ssubset_polymatroids hn,
    subspaceRankCone_ssubset_almostEntropic hn⟩

end StrictHierarchy

end Cslib.Probability.PMF
