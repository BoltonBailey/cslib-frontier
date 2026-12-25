/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Probability.IngletonConeFour.ExtremeRays
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Variable $I$-Measure Coordinates and Peeling Rays

This module defines four-variable $I$-measure (Möbius-inversion) coordinates `IMeas4` for vectors
`h : Finset (Fin 4) → ℝ`, translates the Shannon polymatroid and singleton Ingleton inequalities
into linear inequalities on those 15 coordinates (`IMeas4.IsIng4`), and certifies the 23 non-rank-1
integer rays used in Stages 1 and 2 (`iuU34`, `iuU23Omit0`, `iuU23Omit1`, `stage2Rays`; 18 from the
6 extreme-ray orbits of `IngletonCone 4` plus 5 composite `Stage2Valid` subcone generators) inside
`SubspaceRankCone 4`.

## Main definitions

- `Cslib.Probability.PMF.IngletonConeFour.Quad4`: `Prop`-valued structure packaging four pairwise
  distinct indices in `Fin 4`.
- `Cslib.Probability.PMF.IngletonConeFour.IMeas4`: 15 real $I$-measure coordinates (4 singletons,
  6 pairs, 4 triples, and the quadruple atom `q`).
- `Cslib.Probability.PMF.IngletonConeFour.IMeas4.AllNonneg`: all 15 $I$-measure atoms nonnegative.
- `Cslib.Probability.PMF.IngletonConeFour.IMeas4.IsIng4`: the 34 linear inequalities characterizing
  four-variable Ingleton polymatroids in $I$-measure coordinates.
- `Cslib.Probability.PMF.IngletonConeFour.IMeas4Int`: integer-valued $I$-measure ray coordinates
  with decidable Boolean evaluation, together with `iuU34`, `iuU23Omit0`, `iuU23Omit1`, and
  `stage2Rays`.
- `Cslib.Probability.PMF.IngletonConeFour.peelStep`: subtracting a scalar multiple of a ray in
  $I$-measure coordinates.

## Main results

- `Cslib.Probability.PMF.IngletonConeFour.IMeas4.ofVec_toVec`: Möbius round-trip recovering any
  normalized `h` (`h ∅ = 0`) from `IMeas4.ofVec h`.
- `Cslib.Probability.PMF.IngletonConeFour.IMeas4.toVec_mem_of_allNonneg`: any `IMeas4` with all
  atoms nonnegative lies in `SubspaceRankCone 4`.
- `Cslib.Probability.PMF.IngletonConeFour.ofVec_isIng4`: every Shannon polymatroid satisfying all
  six singleton Ingleton inequalities satisfies `IMeas4.IsIng4`.
- `Cslib.Probability.PMF.IngletonConeFour.iuU34_mem`, `iuU23Omit0_mem`, `iuU23Omit1_mem`,
  `stage2Rays_mem`: all 23 Stage 1/2 integer rays lie in `SubspaceRankCone 4` (membership only;
  extremality is not proved).
- `Cslib.Probability.PMF.IngletonConeFour.peelStep_mem`: backward closure of `SubspaceRankCone 4`
  under peeling a ray with a nonnegative coefficient.

## Implementation notes

The 15 nonempty subsets of `Fin 4` are indexed by their 4-bit mask `fin4Mask`. Triple atom `t_i`
corresponds to the 3-element subset omitting `i` (e.g., `t0` is `{1, 2, 3}` with mask 14). Each
integer ray in `stage2Rays` is matched against a permutation of one of the 8 canonical rays from
`CslibFrontier.Probability.IngletonConeFour.ExtremeRays` via `decide` on `IMeas4Int.evalB`, and
transported into `SubspaceRankCone 4` using `subspaceRankCone_pullback_map`.

## References

- [HammerRomashchenkoShenVereshchagin2000] D. Hammer, A. Romashchenko, A. Shen, and
  N. Vereshchagin, *Inequalities for Shannon entropy and Kolmogorov complexity*, J. Comput. System
  Sci. 60(2):442–464, 2000 (not inspected directly; consulted via [Kinser2011], §1.2, p. 2).
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF.IngletonConeFour

open scoped BigOperators

/-! ### Pairwise-Distinct Quadruples in `Fin 4` -/

/-- Four pairwise distinct indices in `Fin 4`. -/
structure Quad4 (a b c d : Fin 4) : Prop where
  /-- `a` and `b` are distinct. -/
  ab : a ≠ b
  /-- `a` and `c` are distinct. -/
  ac : a ≠ c
  /-- `a` and `d` are distinct. -/
  ad : a ≠ d
  /-- `b` and `c` are distinct. -/
  bc : b ≠ c
  /-- `b` and `d` are distinct. -/
  bd : b ≠ d
  /-- `c` and `d` are distinct. -/
  cd : c ≠ d

instance instDecidableQuad4 (a b c d : Fin 4) : Decidable (Quad4 a b c d) :=
  decidable_of_iff (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    ⟨fun ⟨hab, hac, had, hbc, hbd, hcd⟩ => ⟨hab, hac, had, hbc, hbd, hcd⟩,
     fun h => ⟨h.ab, h.ac, h.ad, h.bc, h.bd, h.cd⟩⟩

section Quad4Symmetry

variable {a b c d : Fin 4}

/-- Swapping the first pair preserves distinctness. -/
theorem Quad4.swapAB (h : Quad4 a b c d) : Quad4 b a c d :=
  ⟨h.ab.symm, h.bc, h.bd, h.ac, h.ad, h.cd⟩

/-- Swapping the second pair preserves distinctness. -/
theorem Quad4.swapCD (h : Quad4 a b c d) : Quad4 a b d c :=
  ⟨h.ab, h.ad, h.ac, h.bd, h.bc, h.cd.symm⟩

/-- Swapping the middle two indices preserves distinctness. -/
theorem Quad4.swapBC (h : Quad4 a b c d) : Quad4 a c b d :=
  ⟨h.ac, h.ab, h.ad, h.bc.symm, h.cd, h.bd⟩

/-- Swapping the two pairs `(a, b)` and `(c, d)` preserves distinctness. -/
theorem Quad4.swapPairs (h : Quad4 a b c d) : Quad4 c d a b :=
  ⟨h.cd, h.ac.symm, h.bc.symm, h.ad.symm, h.bd.symm, h.ab⟩

/-- Any distinct pair `(a, b)` in `Fin 4` extends to a `Quad4 a b c d`. -/
theorem Quad4.exists_of_ne (hab : a ≠ b) : ∃ c d : Fin 4, Quad4 a b c d :=
  (by decide : ∀ x y : Fin 4, x ≠ y → ∃ z w : Fin 4, Quad4 x y z w) a b hab

/-- Any three pairwise distinct indices in `Fin 4` extend to a `Quad4`. -/
theorem Quad4.exists_fourth (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, Quad4 a b c d :=
  (by decide : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → ∃ w : Fin 4, Quad4 x y z w)
    a b c hab hac hbc

/-- Any index in `Fin 4` different from `a` must be one of `b`, `c`, or `d`. -/
theorem Quad4.mem_of_ne {x : Fin 4} (h : Quad4 a b c d) (hx : x ≠ a) :
    x = b ∨ x = c ∨ x = d :=
  (by decide : ∀ x y z w t : Fin 4, Quad4 x y z w → t ≠ x → t = y ∨ t = z ∨ t = w)
    a b c d x h hx

end Quad4Symmetry

/-! ### Möbius-Inversion Atoms and Four-Variable $I$-Measure Coordinates -/

private def iAtom (h : Finset (Fin 4) → ℝ) (A : Finset (Fin 4)) : ℝ :=
  Cslib.BitString.subsetMobius (fun T => h Finset.univ - h (Finset.univ \ T)) A

private lemma muToVec_iAtom (h : Finset (Fin 4) → ℝ) (h0 : h ∅ = 0) : muToVec (iAtom h) = h := by
  funext S
  let g : Finset (Fin 4) → ℝ := fun T => h Finset.univ - h (Finset.univ \ T)
  -- Partition the full powerset sum into atoms meeting `S` and atoms inside `univ \ S`.
  have hsplit :
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 4) => (A ∩ S).Nonempty), iAtom h A) +
      (∑ A ∈ (Finset.univ \ S).powerset, iAtom h A) =
      ∑ A ∈ (Finset.univ : Finset (Fin 4)).powerset, iAtom h A := by
    rw [← Finset.sum_union]
    · congr 1
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
      simp only [Finset.mem_univ, true_and, Finset.subset_univ, iff_true]
      by_cases hne : (A ∩ S).Nonempty
      · exact Or.inl hne
      · right
        intro x hx
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ x, fun hxS => hne ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩⟩
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rw [Finset.mem_filter] at hA1
      rw [Finset.mem_powerset] at hA2
      obtain ⟨x, hx⟩ := hA1.2
      exact (Finset.mem_sdiff.mp (hA2 (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
  -- Evaluate both powerset sums via Möbius inversion on `g`.
  have hfull : ∑ A ∈ (Finset.univ : Finset (Fin 4)).powerset, iAtom h A = g Finset.univ :=
    Cslib.BitString.sum_powerset_subsetMobius g Finset.univ
  have hrest : ∑ A ∈ (Finset.univ \ S).powerset, iAtom h A = g (Finset.univ \ S) :=
    Cslib.BitString.sum_powerset_subsetMobius g (Finset.univ \ S)
  rw [hfull, hrest] at hsplit
  have hss : Finset.univ \ (Finset.univ \ S) = S := by
    ext x
    simp
  have huf : Finset.univ \ (Finset.univ : Finset (Fin 4)) = ∅ := by simp
  simp only [g, hss, huf, h0, sub_zero] at hsplit
  unfold muToVec
  linarith

private lemma iAtom_perm (h : Finset (Fin 4) → ℝ) (σ : Equiv.Perm (Fin 4)) (A : Finset (Fin 4)) :
    iAtom (fun S => h (S.image σ)) A = iAtom h (A.image σ) := by
  unfold iAtom Cslib.BitString.subsetMobius
  have himg_univ : (Finset.univ : Finset (Fin 4)).image σ = Finset.univ := by
    ext x
    simp
  have himg_sdiff (T : Finset (Fin 4)) :
      (Finset.univ \ T).image σ = Finset.univ \ T.image σ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, hxy⟩ => fun ⟨z, hz, hxz⟩ => hy (σ.injective (hxy.trans hxz.symm) ▸ hz),
      fun hx => ⟨σ.symm x, fun hy => hx ⟨σ.symm x, hy, by simp⟩, by simp⟩⟩
  -- Reindex the Möbius sum along the bijection `B ↦ B.image σ`.
  refine Finset.sum_nbij' (fun B => B.image σ) (fun B => B.image σ.symm)
    (fun B hB => Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hB)))
    (fun B hB => Finset.mem_powerset.mpr fun x hx => ?_)
    (fun B _ => by simp [Finset.image_image])
    (fun B _ => by simp [Finset.image_image])
    (fun B _ => by
      dsimp only
      rw [Finset.card_image_of_injective _ σ.injective,
        Finset.card_image_of_injective _ σ.injective, himg_univ, himg_sdiff])
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hB hy)
  simpa [← hyz] using hz

/-- Real $I$-measure coordinates for a four-variable set function: 4 singleton atoms `s0..s3`,
6 pair atoms `p01..p23`, 4 triple atoms `t0..t3` (where `t_i` omits `i`), and the quadruple atom
`q`. -/
structure IMeas4 where
  /-- Singleton atom `{0}`. -/
  s0 : ℝ
  /-- Singleton atom `{1}`. -/
  s1 : ℝ
  /-- Singleton atom `{2}`. -/
  s2 : ℝ
  /-- Singleton atom `{3}`. -/
  s3 : ℝ
  /-- Pair atom `{0, 1}`. -/
  p01 : ℝ
  /-- Pair atom `{0, 2}`. -/
  p02 : ℝ
  /-- Pair atom `{0, 3}`. -/
  p03 : ℝ
  /-- Pair atom `{1, 2}`. -/
  p12 : ℝ
  /-- Pair atom `{1, 3}`. -/
  p13 : ℝ
  /-- Pair atom `{2, 3}`. -/
  p23 : ℝ
  /-- Triple atom `{1, 2, 3}` (omitting `0`). -/
  t0 : ℝ
  /-- Triple atom `{0, 2, 3}` (omitting `1`). -/
  t1 : ℝ
  /-- Triple atom `{0, 1, 3}` (omitting `2`). -/
  t2 : ℝ
  /-- Triple atom `{0, 1, 2}` (omitting `3`). -/
  t3 : ℝ
  /-- Quadruple atom `{0, 1, 2, 3}`. -/
  q : ℝ

/-- Four-bit mask encoding a subset `A : Finset (Fin 4)` as a natural number in `0..15`. -/
@[expose] def fin4Mask (A : Finset (Fin 4)) : ℕ :=
  (if (0 : Fin 4) ∈ A then 1 else 0) + (if (1 : Fin 4) ∈ A then 2 else 0) +
  (if (2 : Fin 4) ∈ A then 4 else 0) + (if (3 : Fin 4) ∈ A then 8 else 0)

/-- Reads the $I$-measure atom of `m` at subset `A : Finset (Fin 4)` (returning `0` on `∅`). -/
@[expose] def IMeas4.toAtom (m : IMeas4) (A : Finset (Fin 4)) : ℝ :=
  match fin4Mask A with
  | 1 => m.s0
  | 2 => m.s1
  | 4 => m.s2
  | 8 => m.s3
  | 3 => m.p01
  | 5 => m.p02
  | 9 => m.p03
  | 6 => m.p12
  | 10 => m.p13
  | 12 => m.p23
  | 14 => m.t0
  | 13 => m.t1
  | 11 => m.t2
  | 7 => m.t3
  | 15 => m.q
  | _ => 0

/-- Four-variable set function reconstructed from the $I$-measure coordinates `m`. -/
def IMeas4.toVec (m : IMeas4) : Finset (Fin 4) → ℝ := muToVec m.toAtom

/-- Extracts the 15 $I$-measure coordinates of a four-variable set function `h`. -/
def IMeas4.ofVec (h : Finset (Fin 4) → ℝ) : IMeas4 where
  s0 := iAtom h {0}
  s1 := iAtom h {1}
  s2 := iAtom h {2}
  s3 := iAtom h {3}
  p01 := iAtom h {0, 1}
  p02 := iAtom h {0, 2}
  p03 := iAtom h {0, 3}
  p12 := iAtom h {1, 2}
  p13 := iAtom h {1, 3}
  p23 := iAtom h {2, 3}
  t0 := iAtom h {1, 2, 3}
  t1 := iAtom h {0, 2, 3}
  t2 := iAtom h {0, 1, 3}
  t3 := iAtom h {0, 1, 2}
  q := iAtom h Finset.univ

/-- Reconstructing a normalized set function (`h ∅ = 0`) from its $I$-measure coordinates recovers
`h`. -/
theorem IMeas4.ofVec_toVec (h : Finset (Fin 4) → ℝ) (h0 : h ∅ = 0) :
    (IMeas4.ofVec h).toVec = h := by
  conv_rhs => rw [← muToVec_iAtom h h0]
  unfold IMeas4.toVec muToVec
  funext S
  refine Finset.sum_congr rfl fun A _ => ?_
  rcases finset_fin4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · simp [IMeas4.toAtom, fin4Mask, iAtom, Cslib.BitString.subsetMobius]
  all_goals simp [IMeas4.toAtom, IMeas4.ofVec, fin4Mask]

/-- Triple atom indexed by the omitted variable `i : Fin 4`. -/
@[expose] def IMeas4.tAt (m : IMeas4) : Fin 4 → ℝ
  | 0 => m.t0 | 1 => m.t1 | 2 => m.t2 | 3 => m.t3

/-- Pair atom indexed by two variables `i j : Fin 4`. -/
@[expose] def IMeas4.pAt (m : IMeas4) (i j : Fin 4) : ℝ := m.toAtom {i, j}

/-- Pair atoms are symmetric in their two indices. -/
theorem IMeas4.pAt_symm (m : IMeas4) (i j : Fin 4) : m.pAt i j = m.pAt j i := by
  simp only [IMeas4.pAt, Finset.pair_comm]

private lemma IMeas4.ofVec_pAt (h : Finset (Fin 4) → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    (IMeas4.ofVec h).pAt i j = iAtom h {i, j} := by
  wlog hlt : i < j generalizing i j
  · rw [IMeas4.pAt_symm, Finset.pair_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  fin_cases i <;> fin_cases j <;> simp_all [IMeas4.pAt, IMeas4.toAtom, IMeas4.ofVec, fin4Mask]

/-- Permuting variables of `h` permutes its pair $I$-measure atoms accordingly. -/
theorem IMeas4.ofVec_pAt_perm (h : Finset (Fin 4) → ℝ) (σ : Equiv.Perm (Fin 4))
    {i j : Fin 4} (hij : i ≠ j) :
    (IMeas4.ofVec fun S => h (S.image σ)).pAt i j = (IMeas4.ofVec h).pAt (σ i) (σ j) := by
  rw [IMeas4.ofVec_pAt _ hij, iAtom_perm, Finset.image_insert, Finset.image_singleton,
    IMeas4.ofVec_pAt h (σ.injective.ne hij)]

private lemma imeas_toVec_expand (m : IMeas4) (S : Finset (Fin 4)) :
    m.toVec S =
      (if (0 : Fin 4) ∈ S then m.s0 else 0) + (if (1 : Fin 4) ∈ S then m.s1 else 0) +
      (if (2 : Fin 4) ∈ S then m.s2 else 0) + (if (3 : Fin 4) ∈ S then m.s3 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then m.p01 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then m.p02 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.p03 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then m.p12 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.p13 else 0) +
      (if (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.p23 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.t0 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.t1 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.t2 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then m.t3 else 0) +
      (if S.Nonempty then m.q else 0) := by
  have hall : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} := by decide
  have h1 : ∀ a : Fin 4, (({a} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S := fun a => by
    simp [Finset.Nonempty]
  have h2 : ∀ a b : Fin 4, (({a, b} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S ∨ b ∈ S := fun a b => by
    simp [Finset.Nonempty, or_and_right, exists_or]
  have h3 : ∀ a b c : Fin 4,
      (({a, b, c} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S ∨ b ∈ S ∨ c ∈ S := fun a b c => by
    simp [Finset.Nonempty, or_and_right, exists_or]
  unfold IMeas4.toVec muToVec
  rw [Finset.sum_filter, hall]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [h1, h2, h3, IMeas4.toAtom, fin4Mask, add_assoc]

private def IMeas4.evalB (m : IMeas4) (b0 b1 b2 b3 : Bool) : ℝ :=
  (if b0 then m.s0 else 0) + (if b1 then m.s1 else 0) +
  (if b2 then m.s2 else 0) + (if b3 then m.s3 else 0) +
  (if b0 || b1 then m.p01 else 0) + (if b0 || b2 then m.p02 else 0) +
  (if b0 || b3 then m.p03 else 0) + (if b1 || b2 then m.p12 else 0) +
  (if b1 || b3 then m.p13 else 0) + (if b2 || b3 then m.p23 else 0) +
  (if b1 || b2 || b3 then m.t0 else 0) + (if b0 || b2 || b3 then m.t1 else 0) +
  (if b0 || b1 || b3 then m.t2 else 0) + (if b0 || b1 || b2 then m.t3 else 0) +
  (if b0 || b1 || b2 || b3 then m.q else 0)

private lemma imeas_toVec_bools (m : IMeas4) (S : Finset (Fin 4)) :
    m.toVec S = m.evalB (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
      (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) := by
  have hne : S.Nonempty ↔ (decide ((0 : Fin 4) ∈ S) || decide ((1 : Fin 4) ∈ S) ||
      decide ((2 : Fin 4) ∈ S) || decide ((3 : Fin 4) ∈ S)) = true := by
    rcases finset_fin4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [imeas_toVec_expand, IMeas4.evalB]
  simp only [hne, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- Predicate asserting that all 15 $I$-measure atoms of `m` are nonnegative. -/
structure IMeas4.AllNonneg (m : IMeas4) : Prop where
  /-- Nonnegativity of singleton atom `s0`. -/
  s0 : 0 ≤ m.s0
  /-- Nonnegativity of singleton atom `s1`. -/
  s1 : 0 ≤ m.s1
  /-- Nonnegativity of singleton atom `s2`. -/
  s2 : 0 ≤ m.s2
  /-- Nonnegativity of singleton atom `s3`. -/
  s3 : 0 ≤ m.s3
  /-- Nonnegativity of pair atom `p01`. -/
  p01 : 0 ≤ m.p01
  /-- Nonnegativity of pair atom `p02`. -/
  p02 : 0 ≤ m.p02
  /-- Nonnegativity of pair atom `p03`. -/
  p03 : 0 ≤ m.p03
  /-- Nonnegativity of pair atom `p12`. -/
  p12 : 0 ≤ m.p12
  /-- Nonnegativity of pair atom `p13`. -/
  p13 : 0 ≤ m.p13
  /-- Nonnegativity of pair atom `p23`. -/
  p23 : 0 ≤ m.p23
  /-- Nonnegativity of triple atom `t0`. -/
  t0 : 0 ≤ m.t0
  /-- Nonnegativity of triple atom `t1`. -/
  t1 : 0 ≤ m.t1
  /-- Nonnegativity of triple atom `t2`. -/
  t2 : 0 ≤ m.t2
  /-- Nonnegativity of triple atom `t3`. -/
  t3 : 0 ≤ m.t3
  /-- Nonnegativity of quadruple atom `q`. -/
  q : 0 ≤ m.q

/-- If all 15 $I$-measure atoms of `m` are nonnegative, then `m.toVec ∈ SubspaceRankCone 4`. -/
theorem IMeas4.toVec_mem_of_allNonneg {m : IMeas4} (h : m.AllNonneg) :
    m.toVec ∈ SubspaceRankCone 4 := by
  cases h
  refine muToVec_mem_of_nonneg fun A => ?_
  unfold IMeas4.toAtom
  split <;> first | assumption | exact le_rfl

/-- The 34 linear inequalities in $I$-measure coordinates expressing the Shannon polymatroid
inequalities (4 monotonicity, 6 doubly conditioned mutual informations, 12 singly conditioned
mutual informations, 6 pairwise mutual informations) together with the 6 singleton Ingleton
inequalities. -/
structure IMeas4.IsIng4 (m : IMeas4) : Prop where
  /-- `0 ≤ s0` (`h {1, 2, 3} ≤ h univ`). -/
  s0 : 0 ≤ m.s0
  /-- `0 ≤ s1` (`h {0, 2, 3} ≤ h univ`). -/
  s1 : 0 ≤ m.s1
  /-- `0 ≤ s2` (`h {0, 1, 3} ≤ h univ`). -/
  s2 : 0 ≤ m.s2
  /-- `0 ≤ s3` (`h {0, 1, 2} ≤ h univ`). -/
  s3 : 0 ≤ m.s3
  /-- `0 ≤ p01` (`I(0; 1 | 2, 3) ≥ 0`). -/
  p01 : 0 ≤ m.p01
  /-- `0 ≤ p02` (`I(0; 2 | 1, 3) ≥ 0`). -/
  p02 : 0 ≤ m.p02
  /-- `0 ≤ p03` (`I(0; 3 | 1, 2) ≥ 0`). -/
  p03 : 0 ≤ m.p03
  /-- `0 ≤ p12` (`I(1; 2 | 0, 3) ≥ 0`). -/
  p12 : 0 ≤ m.p12
  /-- `0 ≤ p13` (`I(1; 3 | 0, 2) ≥ 0`). -/
  p13 : 0 ≤ m.p13
  /-- `0 ≤ p23` (`I(2; 3 | 0, 1) ≥ 0`). -/
  p23 : 0 ≤ m.p23
  /-- `0 ≤ p01 + t2` (`I(0; 1 | 2) ≥ 0`). -/
  a01_2 : 0 ≤ m.p01 + m.t2
  /-- `0 ≤ p01 + t3` (`I(0; 1 | 3) ≥ 0`). -/
  a01_3 : 0 ≤ m.p01 + m.t3
  /-- `0 ≤ p02 + t1` (`I(0; 2 | 1) ≥ 0`). -/
  a02_1 : 0 ≤ m.p02 + m.t1
  /-- `0 ≤ p02 + t3` (`I(0; 2 | 3) ≥ 0`). -/
  a02_3 : 0 ≤ m.p02 + m.t3
  /-- `0 ≤ p03 + t1` (`I(0; 3 | 1) ≥ 0`). -/
  a03_1 : 0 ≤ m.p03 + m.t1
  /-- `0 ≤ p03 + t2` (`I(0; 3 | 2) ≥ 0`). -/
  a03_2 : 0 ≤ m.p03 + m.t2
  /-- `0 ≤ p12 + t0` (`I(1; 2 | 0) ≥ 0`). -/
  a12_0 : 0 ≤ m.p12 + m.t0
  /-- `0 ≤ p12 + t3` (`I(1; 2 | 3) ≥ 0`). -/
  a12_3 : 0 ≤ m.p12 + m.t3
  /-- `0 ≤ p13 + t0` (`I(1; 3 | 0) ≥ 0`). -/
  a13_0 : 0 ≤ m.p13 + m.t0
  /-- `0 ≤ p13 + t2` (`I(1; 3 | 2) ≥ 0`). -/
  a13_2 : 0 ≤ m.p13 + m.t2
  /-- `0 ≤ p23 + t0` (`I(2; 3 | 0) ≥ 0`). -/
  a23_0 : 0 ≤ m.p23 + m.t0
  /-- `0 ≤ p23 + t1` (`I(2; 3 | 1) ≥ 0`). -/
  a23_1 : 0 ≤ m.p23 + m.t1
  /-- `0 ≤ p01 + t2 + t3 + q` (`I(0; 1) ≥ 0`). -/
  i01 : 0 ≤ m.p01 + m.t2 + m.t3 + m.q
  /-- `0 ≤ p02 + t1 + t3 + q` (`I(0; 2) ≥ 0`). -/
  i02 : 0 ≤ m.p02 + m.t1 + m.t3 + m.q
  /-- `0 ≤ p03 + t1 + t2 + q` (`I(0; 3) ≥ 0`). -/
  i03 : 0 ≤ m.p03 + m.t1 + m.t2 + m.q
  /-- `0 ≤ p12 + t0 + t3 + q` (`I(1; 2) ≥ 0`). -/
  i12 : 0 ≤ m.p12 + m.t0 + m.t3 + m.q
  /-- `0 ≤ p13 + t0 + t2 + q` (`I(1; 3) ≥ 0`). -/
  i13 : 0 ≤ m.p13 + m.t0 + m.t2 + m.q
  /-- `0 ≤ p23 + t0 + t1 + q` (`I(2; 3) ≥ 0`). -/
  i23 : 0 ≤ m.p23 + m.t0 + m.t1 + m.q
  /-- Ingleton inequality for `(0, 1; 2, 3)`. -/
  g01 : 0 ≤ m.p01 + m.p23 + m.t0 + m.t1
  /-- Ingleton inequality for `(2, 3; 0, 1)`. -/
  g01b : 0 ≤ m.p01 + m.p23 + m.t2 + m.t3
  /-- Ingleton inequality for `(0, 2; 1, 3)`. -/
  g02 : 0 ≤ m.p02 + m.p13 + m.t0 + m.t2
  /-- Ingleton inequality for `(1, 3; 0, 2)`. -/
  g02b : 0 ≤ m.p02 + m.p13 + m.t1 + m.t3
  /-- Ingleton inequality for `(0, 3; 1, 2)`. -/
  g03 : 0 ≤ m.p03 + m.p12 + m.t0 + m.t3
  /-- Ingleton inequality for `(1, 2; 0, 3)`. -/
  g03b : 0 ≤ m.p03 + m.p12 + m.t1 + m.t2

/-! ### Translating Polymatroid and Ingleton Hypotheses to `IMeas4.IsIng4` -/

private lemma imeas_ev {h : Finset (Fin 4) → ℝ} {m : IMeas4} (hv : ∀ S, h S = m.toVec S)
    {S : Finset (Fin 4)} (b0 b1 b2 b3 : Bool) {r : ℝ}
    (hr : m.evalB b0 b1 b2 b3 = r := by simp [IMeas4.evalB])
    (h0 : decide ((0 : Fin 4) ∈ S) = b0 := by decide)
    (h1 : decide ((1 : Fin 4) ∈ S) = b1 := by decide)
    (h2 : decide ((2 : Fin 4) ∈ S) = b2 := by decide)
    (h3 : decide ((3 : Fin 4) ∈ S) = b3 := by decide) :
    h S = r := by
  rw [hv S, imeas_toVec_bools, h0, h1, h2, h3, hr]

private lemma mono4_r {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h) {S : Finset (Fin 4)}
    {a b : ℝ} (ha : h S = a) (hb : h Finset.univ = b) : a ≤ b := by
  subst ha hb
  exact hpm.mono (Finset.subset_univ S)

private lemma cmi4_r {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (A B C : Finset (Fin 4)) {AC BC ABC : Finset (Fin 4)} {a b c d : ℝ}
    (ha : h AC = a) (hb : h BC = b) (hc : h C = c) (hd : h ABC = d)
    (h1 : A ∪ C = AC := by decide) (h2 : B ∪ C = BC := by decide)
    (h3 : A ∪ B ∪ C = ABC := by decide) : 0 ≤ a + b - c - d := by
  subst ha hb hc hd
  rw [← h1, ← h2, ← h3]
  exact hpm.vecCondMutualInfo_nonneg A B C

private lemma mi4_r {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (A B : Finset (Fin 4)) {AB : Finset (Fin 4)} {a b c : ℝ}
    (ha : h A = a) (hb : h B = b) (hc : h AB = c)
    (h1 : A ∪ B = AB := by decide) : 0 ≤ a + b - c := by
  subst ha hb hc
  rw [← h1]
  have h0 := hpm.vecCondMutualInfo_nonneg A B ∅
  simp only [vecCondMutualInfo, Finset.union_empty, hpm.empty_eq, sub_zero] at h0
  exact h0

private lemma ing4_r {h : Finset (Fin 4) → ℝ}
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) (i j k l : Fin 4)
    {IK JK IL JL IJ KL IJK IJL : Finset (Fin 4)} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ}
    (h1 : h IK = a1) (h2 : h JK = a2) (h3 : h {k} = a3) (h4 : h IJK = a4)
    (h5 : h IL = a5) (h6 : h JL = a6) (h7 : h {l} = a7) (h8 : h IJL = a8)
    (h9 : h KL = a9) (h10 : h {i} = a10) (h11 : h {j} = a11) (h12 : h IJ = a12)
    (hn : Quad4 i j k l := by decide)
    (e1 : ({i} ∪ {k} : Finset (Fin 4)) = IK := by decide)
    (e2 : ({j} ∪ {k} : Finset (Fin 4)) = JK := by decide)
    (e3 : ({i} ∪ {l} : Finset (Fin 4)) = IL := by decide)
    (e4 : ({j} ∪ {l} : Finset (Fin 4)) = JL := by decide)
    (e5 : ({i} ∪ {j} : Finset (Fin 4)) = IJ := by decide)
    (e6 : ({k} ∪ {l} : Finset (Fin 4)) = KL := by decide)
    (e7 : ({i} ∪ {j} ∪ {k} : Finset (Fin 4)) = IJK := by decide)
    (e8 : ({i} ∪ {j} ∪ {l} : Finset (Fin 4)) = IJL := by decide) :
    0 ≤ (a1 + a2 - a3 - a4) + (a5 + a6 - a7 - a8) + (a3 + a7 - a9) - (a10 + a11 - a12) := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have t := hing i j k l hn.ab hn.ac hn.ad hn.bc hn.bd hn.cd
  dsimp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo] at t
  rwa [e7, e8, e1, e2, e3, e4, e5, e6] at t

private structure IMeas4Evals (h : Finset (Fin 4) → ℝ) (m : IMeas4) : Prop where
  v0 : h {0} = m.s0 + m.p01 + m.p02 + m.p03 + m.t1 + m.t2 + m.t3 + m.q
  v1 : h {1} = m.s1 + m.p01 + m.p12 + m.p13 + m.t0 + m.t2 + m.t3 + m.q
  v2 : h {2} = m.s2 + m.p02 + m.p12 + m.p23 + m.t0 + m.t1 + m.t3 + m.q
  v3 : h {3} = m.s3 + m.p03 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.q
  v01 : h {0, 1} =
    m.s0 + m.s1 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v02 : h {0, 2} =
    m.s0 + m.s2 + m.p01 + m.p02 + m.p03 + m.p12 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v03 : h {0, 3} =
    m.s0 + m.s3 + m.p01 + m.p02 + m.p03 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v12 : h {1, 2} =
    m.s1 + m.s2 + m.p01 + m.p02 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v13 : h {1, 3} =
    m.s1 + m.s3 + m.p01 + m.p03 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v23 : h {2, 3} =
    m.s2 + m.s3 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v123 : h {1, 2, 3} =
    m.s1 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v023 : h {0, 2, 3} =
    m.s0 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v013 : h {0, 1, 3} =
    m.s0 + m.s1 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v012 : h {0, 1, 2} =
    m.s0 + m.s1 + m.s2 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  vU : h Finset.univ =
    m.s0 + m.s1 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q

private lemma ofVec_evals {h : Finset (Fin 4) → ℝ} (h0 : h ∅ = 0) :
    IMeas4Evals h (IMeas4.ofVec h) := by
  have hv : ∀ S : Finset (Fin 4), h S = (IMeas4.ofVec h).toVec S := fun S =>
    (congrFun (IMeas4.ofVec_toVec h h0) S).symm
  exact
    { v0 := imeas_ev hv true false false false
      v1 := imeas_ev hv false true false false
      v2 := imeas_ev hv false false true false
      v3 := imeas_ev hv false false false true
      v01 := imeas_ev hv true true false false
      v02 := imeas_ev hv true false true false
      v03 := imeas_ev hv true false false true
      v12 := imeas_ev hv false true true false
      v13 := imeas_ev hv false true false true
      v23 := imeas_ev hv false false true true
      v123 := imeas_ev hv false true true true
      v023 := imeas_ev hv true false true true
      v013 := imeas_ev hv true true false true
      v012 := imeas_ev hv true true true false
      vU := imeas_ev hv true true true true }

/-- Every four-variable Shannon polymatroid satisfying all six singleton Ingleton inequalities
satisfies `IMeas4.IsIng4` in $I$-measure coordinates. -/
theorem ofVec_isIng4 {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) :
    (IMeas4.ofVec h).IsIng4 := by
  have e := ofVec_evals hpm.empty_eq
  refine
    { -- Monotonicity gives nonnegativity of the four singleton atoms.
      s0 := by linarith [mono4_r hpm e.v123 e.vU]
      s1 := by linarith [mono4_r hpm e.v023 e.vU]
      s2 := by linarith [mono4_r hpm e.v013 e.vU]
      s3 := by linarith [mono4_r hpm e.v012 e.vU]
      -- Doubly conditioned mutual informations give nonnegativity of the six pair atoms.
      p01 := by linarith [cmi4_r hpm {0} {1} {2, 3} e.v023 e.v123 e.v23 e.vU]
      p02 := by linarith [cmi4_r hpm {0} {2} {1, 3} e.v013 e.v123 e.v13 e.vU]
      p03 := by linarith [cmi4_r hpm {0} {3} {1, 2} e.v012 e.v123 e.v12 e.vU]
      p12 := by linarith [cmi4_r hpm {1} {2} {0, 3} e.v013 e.v023 e.v03 e.vU]
      p13 := by linarith [cmi4_r hpm {1} {3} {0, 2} e.v012 e.v023 e.v02 e.vU]
      p23 := by linarith [cmi4_r hpm {2} {3} {0, 1} e.v012 e.v013 e.v01 e.vU]
      -- Singly conditioned mutual informations bound pair-plus-triple sums.
      a01_2 := by linarith [cmi4_r hpm {0} {1} {2} e.v02 e.v12 e.v2 e.v012]
      a01_3 := by linarith [cmi4_r hpm {0} {1} {3} e.v03 e.v13 e.v3 e.v013]
      a02_1 := by linarith [cmi4_r hpm {0} {2} {1} e.v01 e.v12 e.v1 e.v012]
      a02_3 := by linarith [cmi4_r hpm {0} {2} {3} e.v03 e.v23 e.v3 e.v023]
      a03_1 := by linarith [cmi4_r hpm {0} {3} {1} e.v01 e.v13 e.v1 e.v013]
      a03_2 := by linarith [cmi4_r hpm {0} {3} {2} e.v02 e.v23 e.v2 e.v023]
      a12_0 := by linarith [cmi4_r hpm {1} {2} {0} e.v01 e.v02 e.v0 e.v012]
      a12_3 := by linarith [cmi4_r hpm {1} {2} {3} e.v13 e.v23 e.v3 e.v123]
      a13_0 := by linarith [cmi4_r hpm {1} {3} {0} e.v01 e.v03 e.v0 e.v013]
      a13_2 := by linarith [cmi4_r hpm {1} {3} {2} e.v12 e.v23 e.v2 e.v123]
      a23_0 := by linarith [cmi4_r hpm {2} {3} {0} e.v02 e.v03 e.v0 e.v023]
      a23_1 := by linarith [cmi4_r hpm {2} {3} {1} e.v12 e.v13 e.v1 e.v123]
      -- Unconditioned pairwise mutual informations.
      i01 := by linarith [mi4_r hpm {0} {1} e.v0 e.v1 e.v01]
      i02 := by linarith [mi4_r hpm {0} {2} e.v0 e.v2 e.v02]
      i03 := by linarith [mi4_r hpm {0} {3} e.v0 e.v3 e.v03]
      i12 := by linarith [mi4_r hpm {1} {2} e.v1 e.v2 e.v12]
      i13 := by linarith [mi4_r hpm {1} {3} e.v1 e.v3 e.v13]
      i23 := by linarith [mi4_r hpm {2} {3} e.v2 e.v3 e.v23]
      -- Six singleton Ingleton inequalities.
      g01 := by
        linarith [ing4_r hing 0 1 2 3 e.v02 e.v12 e.v2 e.v012 e.v03 e.v13 e.v3 e.v013
          e.v23 e.v0 e.v1 e.v01]
      g01b := by
        linarith [ing4_r hing 2 3 0 1 e.v02 e.v03 e.v0 e.v023 e.v12 e.v13 e.v1 e.v123
          e.v01 e.v2 e.v3 e.v23]
      g02 := by
        linarith [ing4_r hing 0 2 1 3 e.v01 e.v12 e.v1 e.v012 e.v03 e.v23 e.v3 e.v023
          e.v13 e.v0 e.v2 e.v02]
      g02b := by
        linarith [ing4_r hing 1 3 0 2 e.v01 e.v03 e.v0 e.v013 e.v12 e.v23 e.v2 e.v123
          e.v02 e.v1 e.v3 e.v13]
      g03 := by
        linarith [ing4_r hing 0 3 1 2 e.v01 e.v13 e.v1 e.v013 e.v02 e.v23 e.v2 e.v023
          e.v12 e.v0 e.v3 e.v03]
      g03b := by
        linarith [ing4_r hing 1 2 0 3 e.v01 e.v02 e.v0 e.v012 e.v13 e.v23 e.v3 e.v123
          e.v03 e.v1 e.v2 e.v12] }

/-! ### Integer $I$-Measure Rays and Peeling Steps -/

/-- Integer-valued $I$-measure coordinates used to specify and certify the 23 non-rank-1 peeling
rays used in Stages 1 and 2 (18 from the 6 extreme-ray orbits of `IngletonCone 4` and 5 composite
`Stage2Valid` subcone generators). -/
structure IMeas4Int where
  /-- Singleton atom `{0}`. -/
  s0 : ℤ
  /-- Singleton atom `{1}`. -/
  s1 : ℤ
  /-- Singleton atom `{2}`. -/
  s2 : ℤ
  /-- Singleton atom `{3}`. -/
  s3 : ℤ
  /-- Pair atom `{0, 1}`. -/
  p01 : ℤ
  /-- Pair atom `{0, 2}`. -/
  p02 : ℤ
  /-- Pair atom `{0, 3}`. -/
  p03 : ℤ
  /-- Pair atom `{1, 2}`. -/
  p12 : ℤ
  /-- Pair atom `{1, 3}`. -/
  p13 : ℤ
  /-- Pair atom `{2, 3}`. -/
  p23 : ℤ
  /-- Triple atom `{1, 2, 3}`. -/
  t0 : ℤ
  /-- Triple atom `{0, 2, 3}`. -/
  t1 : ℤ
  /-- Triple atom `{0, 1, 3}`. -/
  t2 : ℤ
  /-- Triple atom `{0, 1, 2}`. -/
  t3 : ℤ
  /-- Quadruple atom `{0, 1, 2, 3}`. -/
  q : ℤ
  deriving DecidableEq

/-- Coerces an integer $I$-measure ray to real `IMeas4` coordinates. -/
@[expose] def IMeas4Int.toR (a : IMeas4Int) : IMeas4 :=
  ⟨a.s0, a.s1, a.s2, a.s3, a.p01, a.p02, a.p03, a.p12, a.p13, a.p23, a.t0, a.t1, a.t2, a.t3, a.q⟩

private def IMeas4Int.evalB (a : IMeas4Int) (b0 b1 b2 b3 : Bool) : ℤ :=
  (if b0 then a.s0 else 0) + (if b1 then a.s1 else 0) +
  (if b2 then a.s2 else 0) + (if b3 then a.s3 else 0) +
  (if b0 || b1 then a.p01 else 0) + (if b0 || b2 then a.p02 else 0) +
  (if b0 || b3 then a.p03 else 0) + (if b1 || b2 then a.p12 else 0) +
  (if b1 || b3 then a.p13 else 0) + (if b2 || b3 then a.p23 else 0) +
  (if b1 || b2 || b3 then a.t0 else 0) + (if b0 || b2 || b3 then a.t1 else 0) +
  (if b0 || b1 || b3 then a.t2 else 0) + (if b0 || b1 || b2 then a.t3 else 0) +
  (if b0 || b1 || b2 || b3 then a.q else 0)

private def pickBool4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | _ => b3

private lemma imeas_toVec_eq_int (a : IMeas4Int) (S : Finset (Fin 4)) :
    a.toR.toVec S = ((a.evalB (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
      (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : ℤ) : ℝ) := by
  rw [imeas_toVec_bools]
  simp only [IMeas4.evalB, IMeas4Int.toR, IMeas4Int.evalB]
  push_cast
  simp

private lemma rayIMeas_mem_bool (a : IMeas4Int) (f : Bool → Bool → Bool → Bool → ℕ)
    (hf : evalBool4 f ∈ SubspaceRankCone 4)
    (hchk : ∀ b0 b1 b2 b3 : Bool, a.evalB b0 b1 b2 b3 = (f b0 b1 b2 b3 : ℤ) := by decide) :
    a.toR.toVec ∈ SubspaceRankCone 4 := by
  have heq : a.toR.toVec = evalBool4 f := funext fun S => by
    rw [imeas_toVec_eq_int, hchk]
    rfl
  rwa [heq]

private lemma rayIMeas_perm_bool (a : IMeas4Int) (σ : Equiv.Perm (Fin 4)) (i0 i1 i2 i3 : Fin 4)
    (f : Bool → Bool → Bool → Bool → ℕ) (hf : evalBool4 f ∈ SubspaceRankCone 4)
    (hi0 : σ.symm 0 = i0 := by rfl) (hi1 : σ.symm 1 = i1 := by rfl)
    (hi2 : σ.symm 2 = i2 := by rfl) (hi3 : σ.symm 3 = i3 := by rfl)
    (hchk : ∀ b0 b1 b2 b3 : Bool,
      a.evalB b0 b1 b2 b3 =
        (f (pickBool4 b0 b1 b2 b3 i0) (pickBool4 b0 b1 b2 b3 i1)
           (pickBool4 b0 b1 b2 b3 i2) (pickBool4 b0 b1 b2 b3 i3) : ℤ) := by decide) :
    a.toR.toVec ∈ SubspaceRankCone 4 := by
  have hpull : (fun S => evalBool4 f (S.image σ)) ∈ SubspaceRankCone 4 :=
    subspaceRankCone_pullback_map σ hf
  -- Match the Boolean evaluation of `a` with the `σ`-pullback of `evalBool4 f`.
  have heq : a.toR.toVec = fun S => evalBool4 f (S.image σ) := funext fun S => by
    rw [imeas_toVec_eq_int, hchk]
    simp only [evalBool4]
    have mem_im : ∀ k : Fin 4, k ∈ S.image σ ↔ σ.symm k ∈ S := fun k =>
      ⟨fun h => by
        rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩
        simpa using hx,
       fun h => Finset.mem_image.mpr ⟨σ.symm k, h, by simp⟩⟩
    have p0 := hi0 ▸ mem_im 0
    have p1 := hi1 ▸ mem_im 1
    have p2 := hi2 ▸ mem_im 2
    have p3 := hi3 ▸ mem_im 3
    have hp : ∀ k : Fin 4,
        pickBool4 (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
          (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) k = decide (k ∈ S) := by
      intro k
      fin_cases k <;> rfl
    simp only [hp, p0, p1, p2, p3]
    norm_cast
  rwa [heq]

/-- Integer $I$-measure coordinates of $U_{3,4}$. -/
@[expose] def iuU34 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1⟩
/-- Integer $I$-measure coordinates of $U_{2,4}$. -/
@[expose] def iuU24 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, -2⟩
/-- Integer $I$-measure coordinates of the 5-dimensional pairwise-4 ray. -/
@[expose] def iuQuad5 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1⟩
/-- Integer $I$-measure coordinates of $U_{2,3}$ omitting variable `0`. -/
@[expose] def iuU23Omit0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0⟩
/-- Integer $I$-measure coordinates of $U_{2,3}$ omitting variable `1`. -/
@[expose] def iuU23Omit1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, -1, 0, 0, 0⟩
/-- Integer $I$-measure coordinates of the 4-dimensional star ray centered at `0`. -/
@[expose] def iuStar0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, -2⟩
/-- Integer $I$-measure coordinates of the 4-dimensional star ray centered at `1`. -/
@[expose] def iuStar1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, -2⟩
/-- Integer $I$-measure coordinates of the 4-dimensional star ray centered at `2`. -/
@[expose] def iuStar2 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, -2⟩
/-- Integer $I$-measure coordinates of the 4-dimensional star ray centered at `3`. -/
@[expose] def iuStar3 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, -2⟩
/-- Integer $I$-measure coordinates of the 3-dimensional plane ray centered at `0`. -/
@[expose] def iuPlane0 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, -1⟩
/-- Integer $I$-measure coordinates of the 3-dimensional plane ray centered at `1`. -/
@[expose] def iuPlane1 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, -1⟩
/-- Integer $I$-measure coordinates of the 3-dimensional plane ray centered at `2`. -/
@[expose] def iuPlane2 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, -1⟩
/-- Integer $I$-measure coordinates of the 3-dimensional plane ray centered at `3`. -/
@[expose] def iuPlane3 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, -1⟩
/-- Integer $I$-measure coordinates of spanned $U_{2,3}$ with full span at `0`. -/
@[expose] def iuSpan0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1⟩
/-- Integer $I$-measure coordinates of spanned $U_{2,3}$ with full span at `1`. -/
@[expose] def iuSpan1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, -1⟩
/-- Integer $I$-measure coordinates of spanned $U_{2,3}$ with full span at `2`. -/
@[expose] def iuSpan2 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1⟩
/-- Integer $I$-measure coordinates of spanned $U_{2,3}$ with full span at `3`. -/
@[expose] def iuSpan3 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1⟩
/-- Integer $I$-measure coordinates of the duplicated-element ray duplicating `(0, 1)`. -/
@[expose] def iuDup01 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, -1⟩
/-- Integer $I$-measure coordinates of the duplicated-element ray duplicating `(0, 2)`. -/
@[expose] def iuDup02 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, -1⟩
/-- Integer $I$-measure coordinates of the duplicated-element ray duplicating `(0, 3)`. -/
@[expose] def iuDup03 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -1⟩
/-- Integer $I$-measure coordinates of the duplicated-element ray duplicating `(1, 2)`. -/
@[expose] def iuDup12 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, -1⟩
/-- Integer $I$-measure coordinates of the duplicated-element ray duplicating `(1, 3)`. -/
@[expose] def iuDup13 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, -1⟩
/-- Integer $I$-measure coordinates of the duplicated-element ray duplicating `(2, 3)`. -/
@[expose] def iuDup23 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1⟩

/-- The 20 integer rays greedily peeled during Stage 2 (15 from the extreme-ray orbits of
`IngletonCone 4` and 5 composite `Stage2Valid` subcone generators: `iuStar0`..`iuStar3` and
`iuQuad5`). -/
@[expose] def stage2Rays : List IMeas4Int :=
  [iuU24, iuStar0, iuStar1, iuStar2, iuStar3,
   iuPlane0, iuPlane1, iuPlane2, iuPlane3, iuQuad5,
   iuDup01, iuDup02, iuDup03, iuDup12, iuDup13, iuDup23,
   iuSpan0, iuSpan1, iuSpan2, iuSpan3]

/-- The $U_{3,4}$ ray lies in `SubspaceRankCone 4`. -/
theorem iuU34_mem : iuU34.toR.toVec ∈ SubspaceRankCone 4 :=
  rayIMeas_mem_bool iuU34 rayU34B rayU34_mem

/-- The $U_{2,3}$ ray omitting `0` lies in `SubspaceRankCone 4`. -/
theorem iuU23Omit0_mem : iuU23Omit0.toR.toVec ∈ SubspaceRankCone 4 :=
  rayIMeas_mem_bool iuU23Omit0 rayU23B rayU23_mem

/-- The $U_{2,3}$ ray omitting `1` lies in `SubspaceRankCone 4`. -/
theorem iuU23Omit1_mem : iuU23Omit1.toR.toVec ∈ SubspaceRankCone 4 :=
  rayIMeas_perm_bool iuU23Omit1 (Equiv.swap 0 1) 1 0 2 3 rayU23B rayU23_mem

/-- Every ray in `stage2Rays` lies in `SubspaceRankCone 4`. -/
theorem stage2Rays_mem : ∀ a ∈ stage2Rays, a.toR.toVec ∈ SubspaceRankCone 4 := by
  intro a ha
  simp only [stage2Rays, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rayIMeas_mem_bool iuU24 rayU24B rayU24_mem
  · exact rayIMeas_mem_bool iuStar0 rayStar4B rayStar4_mem
  · exact rayIMeas_perm_bool iuStar1 (Equiv.swap 0 1) 1 0 2 3 rayStar4B rayStar4_mem
  · exact rayIMeas_perm_bool iuStar2 (Equiv.swap 0 2) 2 1 0 3 rayStar4B rayStar4_mem
  · exact rayIMeas_perm_bool iuStar3 (Equiv.swap 0 3) 3 1 2 0 rayStar4B rayStar4_mem
  · exact rayIMeas_mem_bool iuPlane0 rayPlaneB rayPlane_mem
  · exact rayIMeas_perm_bool iuPlane1 (Equiv.swap 0 1) 1 0 2 3 rayPlaneB rayPlane_mem
  · exact rayIMeas_perm_bool iuPlane2 (Equiv.swap 0 2) 2 1 0 3 rayPlaneB rayPlane_mem
  · exact rayIMeas_perm_bool iuPlane3 (Equiv.swap 0 3) 3 1 2 0 rayPlaneB rayPlane_mem
  · exact rayIMeas_mem_bool iuQuad5 rayQuad5B rayQuad5_mem
  · exact rayIMeas_mem_bool iuDup01 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup02 (Equiv.swap 1 2) 0 2 1 3 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup03 (Equiv.swap 1 3) 0 3 2 1 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup12 (Equiv.swap 0 2) 2 1 0 3 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup13 (Equiv.swap 0 3) 3 1 2 0 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup23 ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) 2 3 0 1
      rayDupB rayDup_mem
  · exact rayIMeas_mem_bool iuSpan0 rayU23SpanB rayU23Span_mem
  · exact rayIMeas_perm_bool iuSpan1 (Equiv.swap 0 1) 1 0 2 3 rayU23SpanB rayU23Span_mem
  · exact rayIMeas_perm_bool iuSpan2 (Equiv.swap 0 2) 2 1 0 3 rayU23SpanB rayU23Span_mem
  · exact rayIMeas_perm_bool iuSpan3 (Equiv.swap 0 3) 3 1 2 0 rayU23SpanB rayU23Span_mem

/-- Subtracts `c • r` coordinatewise from `m` in $I$-measure coordinates. -/
@[expose] def peelStep (m r : IMeas4) (c : ℝ) : IMeas4 where
  s0 := m.s0 - c * r.s0
  s1 := m.s1 - c * r.s1
  s2 := m.s2 - c * r.s2
  s3 := m.s3 - c * r.s3
  p01 := m.p01 - c * r.p01
  p02 := m.p02 - c * r.p02
  p03 := m.p03 - c * r.p03
  p12 := m.p12 - c * r.p12
  p13 := m.p13 - c * r.p13
  p23 := m.p23 - c * r.p23
  t0 := m.t0 - c * r.t0
  t1 := m.t1 - c * r.t1
  t2 := m.t2 - c * r.t2
  t3 := m.t3 - c * r.t3
  q := m.q - c * r.q

private lemma peelStep_toVec (m r : IMeas4) (c : ℝ) :
    (peelStep m r c).toVec = fun S => m.toVec S - c * r.toVec S := by
  funext S
  unfold IMeas4.toVec muToVec
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold IMeas4.toAtom peelStep
  split <;> ring

/-- If `c ≥ 0`, `r.toVec ∈ SubspaceRankCone 4`, and the remainder `(peelStep m r c).toVec` lies in
`SubspaceRankCone 4`, then so does `m.toVec`. -/
theorem peelStep_mem {m r : IMeas4} {c : ℝ} (hc : 0 ≤ c) (hr : r.toVec ∈ SubspaceRankCone 4)
    (hrem : (peelStep m r c).toVec ∈ SubspaceRankCone 4) : m.toVec ∈ SubspaceRankCone 4 := by
  have heq : m.toVec = c • r.toVec + (peelStep m r c).toVec := by
    funext S
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, peelStep_toVec]
    ring
  rw [heq]
  exact IsSubspaceRankCone.add (IsSubspaceRankCone.smul hc hr) hrem

end Cslib.Probability.PMF.IngletonConeFour
