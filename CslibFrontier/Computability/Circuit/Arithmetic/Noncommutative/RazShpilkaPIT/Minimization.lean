/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan

/-!
# Constructive Nisan-optimal layered non-commutative ABP minimization

This file constructs **Nisan-optimal minimization** ([Nisan1991NonCommutative]) for layered
homogeneous non-commutative algebraic branching programs (`NoncommABP K (Fin n) d`) over an
arbitrary field `[Field K] [DecidableEq K]`:

* **Reversal (`Cslib.ForMathlib.FreeAlgebra.rev`, `NoncommABP.reverse`)**: reverses monomial words
  and ABP layers so suffix-basis compression reduces to forward prefix-basis compression.
* **Forward spanning-basis compression (`forwardCompress`)**: compresses layer by layer using
  `razShpilkaLayerAt`, preserving `A.polynomial` and making all prefix polynomials at every
  layer `k < d` linearly independent.
* **Two-pass minimization (`minimizeNoncommABP`)**: runs `forwardCompress`, reverses, runs
  `forwardCompress` again (eliminating suffix dependencies while preserving prefix independence),
  and reverses back, achieving exact [Nisan1991NonCommutative] Hankel-matrix widths and least total
  size (`minimizeNoncommABP_isLeast_size`). Correctness and minimality only; no Turing-machine
  complexity bound is proved for minimization.

## Main definitions

* `Cslib.ForMathlib.FreeAlgebra.rev`: word-reversal anti-automorphism on `FreeAlgebra R X`.
* `Cslib.Circuits.Arithmetic.NoncommABP.reverse`: layer-reversed layered ABP computing
  `Cslib.ForMathlib.FreeAlgebra.rev A.polynomial`.
* `Cslib.Circuits.Arithmetic.forwardCompress`: single-pass forward spanning-basis compression.
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP`: constructive Nisan-optimal minimization of a
  layered `NoncommABP K (Fin n) d`.

## Main results

* `Cslib.Circuits.Arithmetic.polynomial_reverse`:
  `A.reverse.polynomial = Cslib.ForMathlib.FreeAlgebra.rev A.polynomial`.
* `Cslib.Circuits.Arithmetic.forwardCompress_polynomial`:
  `(forwardCompress A).polynomial = A.polynomial`.
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP_polynomial`:
  `(minimizeNoncommABP A).polynomial = A.polynomial`.
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP_width_eq_rank`:
  for nonzero `A.polynomial`,
  `(minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank`.
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP_isLeast_size`:
  `minimizeNoncommABP A` attains the minimum total vertex count among all equivalent layered ABPs
  of degree `d`.

## Implementation notes

* `forwardCompress` relies on the `LayerInv` invariant proved in `RazShpilkaPIT.Layered` for
  `razShpilkaLayerAt`. The unit pivot-coordinate field `LayerInv.pivot_coords` is essential in
  `forwardCompress_linearIndependent_suf` to show that the second compression pass preserves linear
  independence of suffixes already established by the first pass.
* `Nisan` is imported proof-only for the boundary rank lemmas `rank_nisanMatrix_zero_left` and
  `rank_nisanMatrix_zero_right`.

## References

* [N. Nisan, *Lower Bounds for Non-Commutative Computation*][Nisan1991NonCommutative]
* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.ForMathlib.FreeAlgebra

open _root_.FreeAlgebra

/-- The reversal anti-automorphism on `FreeAlgebra R X`, reversing every monomial word. -/
@[expose] noncomputable def rev {R : Type*} [CommSemiring R] {X : Type*} (p : FreeAlgebra R X) :
    FreeAlgebra R X :=
  MulOpposite.unop (_root_.FreeAlgebra.lift R (fun x : X => MulOpposite.op (ι R x)) p)

/-- Reversal fixes generators `ι R x`. -/
theorem rev_ι {R : Type*} [CommSemiring R] {X : Type*} (x : X) :
    rev (ι R x) = ι R x := by
  simp [rev, lift_ι_apply]

/-- Reversal fixes `1`. -/
theorem rev_one {R : Type*} [CommSemiring R] {X : Type*} :
    rev (1 : FreeAlgebra R X) = 1 := by
  simp [rev]

/-- Reversal distributes over addition. -/
theorem rev_add {R : Type*} [CommSemiring R] {X : Type*} (a b : FreeAlgebra R X) :
    rev (a + b) = rev a + rev b := by
  simp [rev]

/-- Reversal commutes with scalar multiplication. -/
theorem rev_smul {R : Type*} [CommSemiring R] {X : Type*} (r : R) (a : FreeAlgebra R X) :
    rev (r • a) = r • rev a := by
  simp [rev]

/-- Reversal distributes over finite sums. -/
theorem rev_sum {R : Type*} [CommSemiring R] {X ι : Type*} (s : Finset ι)
    (f : ι → FreeAlgebra R X) :
    rev (∑ i ∈ s, f i) = ∑ i ∈ s, rev (f i) := by
  simp [rev, map_sum]

/-- Reversal reverses multiplication order: `rev (a * b) = rev b * rev a`. -/
theorem rev_mul {R : Type*} [CommSemiring R] {X : Type*} (a b : FreeAlgebra R X) :
    rev (a * b) = rev b * rev a := by
  simp [rev, map_mul]

/-- Reversal is an involution: `rev (rev a) = a`. -/
theorem rev_rev {R : Type*} [CommSemiring R] {X : Type*} (a : FreeAlgebra R X) :
    rev (rev a) = a := by
  induction a using _root_.FreeAlgebra.induction with
  | grade0 r => simp [rev, AlgHom.commutes]
  | grade1 x => simp [rev_ι]
  | mul a b iha ihb => rw [rev_mul, rev_mul, iha, ihb]
  | add a b iha ihb => rw [rev_add, rev_add, iha, ihb]

private noncomputable def revEquiv (R X : Type*) [CommSemiring R] :
    FreeAlgebra R X ≃ₗ[R] FreeAlgebra R X where
  toFun := rev
  map_add' := rev_add
  map_smul' := rev_smul
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev

end Cslib.ForMathlib.FreeAlgebra

namespace Cslib.Circuits.Arithmetic

open _root_.FreeAlgebra
open Cslib.ForMathlib.FreeAlgebra
open scoped Matrix

section Minimization

variable {K : Type*} [Field K]

private theorem linearIndependent_rev_iff {R X ι : Type*} [CommRing R]
    (v : ι → FreeAlgebra R X) :
    LinearIndependent R (fun i => rev (v i)) ↔ LinearIndependent R v :=
  (revEquiv R X).toLinearMap.linearIndependent_iff (revEquiv R X).ker

/-- Reversed layered `NoncommABP` computing `Cslib.ForMathlib.FreeAlgebra.rev A.polynomial`:
reverses layer order `k ↦ d - k` and transposes each edge-weight matrix. -/
@[expose] def NoncommABP.reverse {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A : NoncommABP R X d) : NoncommABP R X d where
  width k := A.width (d - k)
  width_zero := by simpa using A.width_deg
  width_deg := by simpa using A.width_zero
  weight k x := Matrix.of fun i j =>
    if hk : k < d then
      A.weight (d - 1 - k) x
        (Fin.cast (congrArg A.width (by omega)) j)
        (Fin.cast (congrArg A.width (by omega)) i)
    else 0

private theorem suf_cast {R X : Type*} [CommSemiring R] [Fintype X] {d m₁ m₂ r : ℕ}
    (A : NoncommABP R X d) (hm : m₁ = m₂) (i : Fin (A.width m₁)) :
    A.suf m₁ r i = A.suf m₂ r (Fin.cast (congrArg A.width hm) i) := by
  subst hm
  rfl

private theorem reverse_edge {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d k m : ℕ}
    (A : NoncommABP R X d) (hk : k < d) (hm : d - 1 - k = m)
    (i : Fin (A.reverse.width k)) (j : Fin (A.reverse.width (k + 1)))
    (i' : Fin (A.width (m + 1))) (j' : Fin (A.width m))
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    A.reverse.edge k i j = A.edge m j' i' := by
  subst hm
  refine Finset.sum_congr rfl fun x _ => congrArg (· • ι R x) ?_
  simp only [NoncommABP.reverse, hk, ↓reduceDIte]
  exact congrArg₂ (A.weight (d - 1 - k) x) (Fin.ext hj) (Fin.ext hi)

private theorem rev_edge {R : Type*} [CommSemiring R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    rev (A.edge k i j) = A.edge k i j := by
  simp only [NoncommABP.edge, rev_sum, rev_smul, rev_ι]

private theorem reverse_pre_eq_rev_suf {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    ∀ (k : ℕ), k ≤ d → ∀ (i : Fin (A.reverse.width k)) (i' : Fin (A.width (d - k))),
      i.val = i'.val → A.reverse.pre k i = rev (A.suf (d - k) k i')
  | 0, _, _, _, _ => by rw [NoncommABP.pre_zero, A.suf_zero, rev_one]
  | k + 1, hk, j, j', hj => by
    have hidx : d - (k + 1) + 1 = d - k := by omega
    let e : Fin (A.width (d - (k + 1) + 1)) ≃ Fin (A.reverse.width k) :=
      (Fin.castOrderIso (congrArg A.width hidx)).toEquiv
    rw [NoncommABP.pre_succ, A.suf_succ, rev_sum]
    refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
    rw [rev_mul, rev_edge,
      reverse_pre_eq_rev_suf A k (by omega) (e i) (Fin.cast (congrArg A.width hidx) i) rfl,
      ← suf_cast A hidx i, reverse_edge A (by omega) (by omega) (e i) j i j' rfl hj]

private theorem reverse_suf_eq_rev_pre {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    ∀ (m : ℕ), m ≤ d → ∀ (i : Fin (A.reverse.width (d - m))) (i' : Fin (A.width m)),
      i.val = i'.val → A.reverse.suf (d - m) m i = rev (A.pre m i')
  | 0, _, _, _, _ => by rw [NoncommABP.suf_zero, A.pre_zero, rev_one]
  | m + 1, hm, i, i', hi => by
    have hstep : d - (m + 1) + 1 = d - m := by omega
    have hw : A.reverse.width (d - (m + 1) + 1) = A.width m := congrArg A.width (by omega)
    rw [NoncommABP.suf_succ, A.pre_succ, rev_sum]
    refine Fintype.sum_equiv (Fin.castOrderIso hw).toEquiv _ _ fun j => ?_
    rw [rev_mul, rev_edge, suf_cast A.reverse hstep j,
      reverse_suf_eq_rev_pre A m (by omega) _ (Fin.cast hw j) rfl,
      reverse_edge A (by omega) (by omega) i j i' (Fin.cast hw j) hi rfl]
    rfl

/-- Reversing a layered `NoncommABP` reverses its computed polynomial. -/
theorem polynomial_reverse {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    A.reverse.polynomial = rev A.polynomial := by
  rw [A.reverse.polynomial_eq_pre_deg, A.polynomial_eq_suf_zero]
  exact (reverse_pre_eq_rev_suf A d le_rfl _
    ⟨0, by rw [Nat.sub_self, A.width_zero]; exact Nat.zero_lt_one⟩ rfl).trans
    (congrArg rev (suf_cast A (Nat.sub_self d) _))

/-- Layer width schedule for forward spanning-basis compression `forwardCompress`. -/
private def forwardWidth [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = d then 1 else (razShpilkaLayerAt A k).1.length

/-- Target vertex index in `A` for layer `m` of `forwardCompress`. -/
private def forwardTarget [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (m : ℕ) (j : ℕ) : ℕ :=
  if m = 0 ∨ m = d then 0 else (razShpilkaLayerAt A m).1.getD j 0

/-- Edge weight helper for `forwardCompress`. -/
private def forwardWeight [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (x : Fin n) (i : Fin (forwardWidth A k)) (j : Fin (forwardWidth A (k + 1))) : K :=
  if _hk : k < d then
    let tgt := forwardTarget A (k + 1) j.val
    if htgt : tgt < A.width (k + 1) then
      if hk0 : k = 0 then
        if hw0 : 0 < A.width 0 then
          A.weight 0 x ⟨0, hw0⟩ ⟨tgt, hk0 ▸ htgt⟩
        else 0
      else
        ∑ l : Fin (A.width k),
          ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
            A.weight k x l ⟨tgt, htgt⟩
    else 0
  else 0

/-- Forward spanning-basis compression of `A`: eliminates redundant prefix states layer by layer
using `razShpilkaLayerAt`, preserving `polynomial` while making every layer `k < d` linearly
independent. -/
def forwardCompress [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    NoncommABP K (Fin n) d where
  width := forwardWidth A
  width_zero := by simp [forwardWidth]
  width_deg := by
    by_cases hd : d = 0 <;> simp [forwardWidth, hd]
  weight k x := Matrix.of (forwardWeight A k x)

private theorem forwardTarget_lt [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {m : ℕ} (hm : m ≤ d) (j : Fin ((forwardCompress A).width m)) :
    forwardTarget A m j.val < A.width m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [forwardTarget, A.width_zero]
  rcases eq_or_ne m d with rfl | hmd
  · simp [forwardTarget, hm0, A.width_deg]
  have hj : j.val < (razShpilkaLayerAt A m).1.length := by
    simpa [forwardCompress, forwardWidth, hm0, hmd] using j.isLt
  simpa [forwardTarget, hm0, hmd, List.getD_eq_getElem?_getD, hj] using
    (razShpilka_inv A m).pivots_lt _ (List.getElem_mem hj)

private theorem forwardTarget_mid [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hkd : k ≠ d) {j : ℕ}
    (hj : j < (razShpilkaLayerAt A k).1.length) :
    forwardTarget A k j = (razShpilkaLayerAt A k).1[j] := by
  simp [forwardTarget, hk0, hkd, List.getD_eq_getElem?_getD, hj]

private theorem forwardCompress_width_mid [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hkd : k ≠ d) :
    (forwardCompress A).width k = (razShpilkaLayerAt A k).1.length := by
  simp [forwardCompress, forwardWidth, hk0, hkd]

private theorem forwardCompress_pre_eq [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    ∀ (k : ℕ) (hk : k ≤ d) (i : Fin ((forwardCompress A).width k)),
      (forwardCompress A).pre k i =
        A.pre k ⟨forwardTarget A k i.val, forwardTarget_lt A hk i⟩
  | 0, _, _ => by rw [NoncommABP.pre_zero, A.pre_zero]
  | k + 1, hk, j => by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [(forwardCompress A).pre_one, A.pre_one]
      refine Finset.sum_congr rfl fun x _ => congrArg (· • ι K x) ?_
      change forwardWeight A 0 x _ j = _
      simp [forwardWeight, Nat.lt_of_succ_le hk, forwardTarget_lt A hk j, A.width_zero]
    have hinv := razShpilka_inv A k
    have hwk := forwardCompress_width_mid A hk0 (by omega)
    rw [NoncommABP.pre_succ, A.pre_succ, ← (Fin.castOrderIso hwk).toEquiv.symm.sum_comp]
    have hedge : ∀ i : Fin (razShpilkaLayerAt A k).1.length,
        (forwardCompress A).edge k ((Fin.castOrderIso hwk).toEquiv.symm i) j =
          ∑ l : Fin (A.width k),
            ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 •
              A.edge k l ⟨forwardTarget A (k + 1) j.val, forwardTarget_lt A hk j⟩ := fun i => by
      simp only [NoncommABP.edge, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      change forwardWeight A k x _ j = _
      simp only [forwardWeight, Nat.lt_of_succ_le hk, forwardTarget_lt A hk j, hk0, ↓reduceDIte]
      rfl
    simp_rw [forwardCompress_pre_eq A k (by omega), hedge, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hinv.span hinv.pivots_bound l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc,
      show (⟨forwardTarget A k ((Fin.castOrderIso hwk).toEquiv.symm i).val,
            forwardTarget_lt A (by omega) ((Fin.castOrderIso hwk).toEquiv.symm i)⟩ :
          Fin (A.width k)) =
          ⟨(razShpilkaLayerAt A k).1[i.val], hinv.pivots_bound i⟩ from
        Fin.ext (forwardTarget_mid A hk0 (by omega) i.isLt)]

/-- Forward spanning-basis compression preserves the computed polynomial. -/
theorem forwardCompress_polynomial [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    (forwardCompress A).polynomial = A.polynomial := by
  rw [(forwardCompress A).polynomial_eq_pre_deg, A.polynomial_eq_pre_deg,
    forwardCompress_pre_eq A d le_rfl]
  exact congrArg (A.pre d) (Fin.ext (by simp [forwardTarget]))

private theorem forwardCompress_linearIndependent_pre [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) {k : ℕ} (hk : k < d) :
    LinearIndependent K ((forwardCompress A).pre k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · convert linearIndependent_const_one (K := K) (X := Fin n) (forwardCompress A).width_zero using 1
    exact funext (forwardCompress A).pre_zero
  have hinv := razShpilka_inv A k
  have hwk := forwardCompress_width_mid A hk0 (Nat.ne_of_lt hk)
  convert (hinv.linearIndependent hinv.pivots_bound).comp _
    (Fin.castOrderIso hwk).toEquiv.injective using 1
  funext i
  rw [forwardCompress_pre_eq A k (Nat.le_of_lt hk) i]
  exact congrArg (A.pre k) (Fin.ext (forwardTarget_mid A hk0 (Nat.ne_of_lt hk) (hwk ▸ i.isLt)))

/-- Constructive Nisan-optimal minimization of a layered homogeneous `NoncommABP K (Fin n) d`:
runs forward spanning-basis compression, reverses, compresses prefixes (which are original
suffixes), and reverses back. -/
def minimizeNoncommABP [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    NoncommABP K (Fin n) d :=
  if _ : 1 ≤ d then (forwardCompress (forwardCompress A).reverse).reverse else A

/-- `minimizeNoncommABP` preserves the computed non-commutative polynomial. -/
theorem minimizeNoncommABP_polynomial [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    (minimizeNoncommABP A).polynomial = A.polynomial := by
  dsimp only [minimizeNoncommABP]
  split_ifs
  · rw [polynomial_reverse, forwardCompress_polynomial, polynomial_reverse, rev_rev,
      forwardCompress_polynomial]
  · rfl

/-- `minimizeNoncommABP` never increases any layer width `k ≤ d`. -/
theorem minimizeNoncommABP_width_le [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk : k ≤ d) : (minimizeNoncommABP A).width k ≤ A.width k := by
  have hfwd : ∀ {C : NoncommABP K (Fin n) d} {m : ℕ}, m ≤ d →
      (forwardCompress C).width m ≤ C.width m := fun {C m} _ => by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [forwardCompress, forwardWidth, C.width_zero]
    rcases eq_or_ne m d with rfl | hmd
    · simp [forwardCompress, forwardWidth, hm0, C.width_deg]
    simpa [forwardCompress, forwardWidth, hm0, hmd] using (razShpilka_inv C m).pivots_length_le
  dsimp only [minimizeNoncommABP]
  split_ifs
  · refine (hfwd (C := (forwardCompress A).reverse) (m := d - k) (by omega)).trans ?_
    simpa [NoncommABP.reverse, Nat.sub_sub_self hk] using hfwd hk
  · exact le_rfl

private theorem injective_mulVecLin_coeff_of_li {n k w : ℕ}
    {f : Fin w → FreeAlgebra K (Fin n)} (hli : LinearIndependent K f)
    (hhom : ∀ l, (f l).IsHomogeneous k) :
    Function.Injective (Matrix.of fun (u : Fin k → Fin n) (l : Fin w) =>
      coeff (FreeMonoid.ofFn u) (f l)).mulVecLin := fun c₁ c₂ hc => funext fun l =>
  sub_eq_zero.mp <| Fintype.linearIndependent_iff.mp hli (c₁ - c₂)
    (eq_zero_of_coeff_ofFn
      (FreeAlgebra.IsHomogeneous.sum _ _ fun _ _ => FreeAlgebra.IsHomogeneous.smul _ (hhom _))
      fun u => by
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum, map_smul,
          smul_eq_mul, mul_comm] using
          congrFun (show (Matrix.of fun (u : Fin k → Fin n) (l : Fin w) =>
            coeff (FreeMonoid.ofFn u) (f l)).mulVecLin (c₁ - c₂) = 0 by
              rw [map_sub, hc, sub_self]) u)
    l

private theorem forwardCompress_suf_eq [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) (a : Fin ((forwardCompress A).width k)) :
    (forwardCompress A).suf k (d - k) a =
      ∑ l : Fin (A.width k),
        ((razShpilkaLayerAt A k).2.getD l.val []).getD a.val 0 • A.suf k (d - k) l := by
  let rhs : Fin ((forwardCompress A).width k) → FreeAlgebra K (Fin n) := fun i =>
    ∑ l : Fin (A.width k),
      ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 • A.suf k (d - k) l
  have hcoeff : ∀ (v : Fin (d - k) → Fin n) (i : Fin ((forwardCompress A).width k)),
      coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i) =
        coeff (FreeMonoid.ofFn v) (rhs i) := fun v => congrFun <|
    injective_mulVecLin_coeff_of_li (forwardCompress_linearIndependent_pre A hkd)
      ((forwardCompress A).isHomogeneous_pre k) <| funext fun u => by
      have hinv := razShpilka_inv A k
      have hwk := forwardCompress_width_mid A (Nat.ne_of_gt hk0) (Nat.ne_of_lt hkd)
      have hL : (Matrix.of fun (u : Fin k → Fin n) (i : Fin ((forwardCompress A).width k)) =>
            coeff (FreeMonoid.ofFn u) ((forwardCompress A).pre k i)).mulVecLin
            (fun i => coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i)) u =
          nisanMatrix k (d - k) A.polynomial u v := by
        rw [← forwardCompress_polynomial A,
          (forwardCompress A).nisanMatrix_eq_mul k (d - k) (by omega)]
        rfl
      rw [hL, A.nisanMatrix_eq_mul k (d - k) (by omega), Matrix.mul_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct]
      simp only [rhs, Matrix.of_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      let e := (Fin.castOrderIso hwk).toEquiv
      rw [hinv.span hinv.pivots_bound l, map_sum, Finset.sum_mul, ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, forwardCompress_pre_eq A k (Nat.le_of_lt hkd)]
      have hidx : (⟨forwardTarget A k (e.symm i).val,
          forwardTarget_lt A (Nat.le_of_lt hkd) (e.symm i)⟩ : Fin (A.width k)) =
          ⟨(razShpilkaLayerAt A k).1[i.val], hinv.pivots_bound i⟩ :=
        Fin.ext (forwardTarget_mid A (Nat.ne_of_gt hk0) (Nat.ne_of_lt hkd) i.isLt)
      rw [hidx, show (e.symm i).val = i.val from rfl]
      ring
  refine sub_eq_zero.mp (eq_zero_of_coeff_ofFn (k := d - k) ?_ fun v => by
    rw [map_sub, hcoeff v a, sub_self])
  rw [sub_eq_add_neg, ← neg_one_smul K]
  exact ((forwardCompress A).isHomogeneous_suf k (d - k) a).add
    (FreeAlgebra.IsHomogeneous.smul _ (FreeAlgebra.IsHomogeneous.sum _ _ fun l _ =>
      FreeAlgebra.IsHomogeneous.smul _ (A.isHomogeneous_suf k (d - k) l)))

private theorem nisanMatrix_rank_eq_of_li {n d k : ℕ} {M : NoncommABP K (Fin n) d}
    (hkd : k + (d - k) = d) (hpre : LinearIndependent K (M.pre k))
    (hsuf : LinearIndependent K (M.suf k (d - k))) :
    (nisanMatrix k (d - k) M.polynomial).rank = M.width k := by
  rw [M.nisanMatrix_eq_mul k (d - k) hkd]
  set P := Matrix.of fun (u : Fin k → Fin n) (l : Fin (M.width k)) =>
    coeff (FreeMonoid.ofFn u) (M.pre k l)
  set S := Matrix.of fun (l : Fin (M.width k)) (v : Fin (d - k) → Fin n) =>
    coeff (FreeMonoid.ofFn v) (M.suf k (d - k) l)
  have hP := injective_mulVecLin_coeff_of_li hpre (M.isHomogeneous_pre k)
  have hST : Function.Injective Sᵀ.mulVecLin :=
    injective_mulVecLin_coeff_of_li hsuf (M.isHomogeneous_suf k (d - k))
  have hS_top : LinearMap.range S.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj hST])
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul, LinearMap.range_comp, hS_top,
    Submodule.map_top, LinearMap.finrank_range_of_inj hP, Module.finrank_fin_fun]

private theorem forwardCompress_linearIndependent_suf [DecidableEq K] {n d : ℕ}
    (B : NoncommABP K (Fin n) d) {m : ℕ} (hm0 : 0 < m) (hmd : m < d)
    (hB_suf : LinearIndependent K (B.suf m (d - m))) :
    LinearIndependent K ((forwardCompress B).suf m (d - m)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hs a
  simp_rw [forwardCompress_suf_eq B hm0 hmd, Finset.smul_sum, smul_smul] at hs
  rw [Finset.sum_comm] at hs
  simp_rw [← Finset.sum_smul] at hs
  have hinv := razShpilka_inv B m
  let e :=
    (Fin.castOrderIso (forwardCompress_width_mid B (Nat.ne_of_gt hm0) (Nat.ne_of_lt hmd))).toEquiv
  have hzero := Fintype.linearIndependent_iff.mp hB_suf _ hs
    ⟨(razShpilkaLayerAt B m).1[(e a).val], hinv.pivots_bound (e a)⟩
  rw [Finset.sum_eq_single a] at hzero
  · have hd := hinv.pivot_coords (e a) (e a)
    simp only [↓reduceIte] at hd
    exact (mul_one (c a)).symm.trans (hd ▸ hzero)
  · intro a' _ hne
    have hp := hinv.pivot_coords (e a') (e a)
    simp only [show (e a').val ≠ (e a).val from fun h => hne (Fin.ext h), ↓reduceIte] at hp
    exact mul_eq_zero_of_right _ hp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- At every internal layer `0 < k < d`, `minimizeNoncommABP A` has width equal to Nisan's
Hankel-matrix rank `rank (nisanMatrix k (d - k) A.polynomial)`. -/
theorem minimizeNoncommABP_width_eq_rank_mid [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank := by
  let A1 := forwardCompress A
  let B := A1.reverse
  let B1 := forwardCompress B
  let M := B1.reverse
  have hM : minimizeNoncommABP A = M := by
    simp [minimizeNoncommABP, show 1 ≤ d by omega, A1, B, B1, M]
  rw [hM, ← minimizeNoncommABP_polynomial A, hM]
  have hB_suf : LinearIndependent K (B.suf (d - k) (d - (d - k))) := by
    rw [show B.suf (d - k) (d - (d - k)) = fun l : Fin (B.width (d - k)) =>
          rev (A1.pre k (Fin.cast (congrArg A1.width (by omega)) l)) from
        funext fun l => (congrFun (congrArg (B.suf (d - k)) (by omega : d - (d - k) = k)) l).trans
          (reverse_suf_eq_rev_pre A1 k (Nat.le_of_lt hkd) l _ rfl),
      linearIndependent_rev_iff]
    exact (forwardCompress_linearIndependent_pre A hkd).comp _ (Fin.cast_injective _)
  have hM_pre : LinearIndependent K (M.pre k) := by
    rw [show M.pre k = fun a : Fin (M.width k) =>
          rev (B1.suf (d - k) (d - (d - k)) (Fin.cast rfl a)) from
        funext fun a =>
          (reverse_pre_eq_rev_suf B1 k (Nat.le_of_lt hkd) a (Fin.cast rfl a) rfl).trans
            (congrArg rev
              (congrFun (congrArg (B1.suf (d - k)) (by omega)) (Fin.cast rfl a))),
      linearIndependent_rev_iff]
    exact (forwardCompress_linearIndependent_suf B (by omega) (by omega) hB_suf).comp _
      (Fin.cast_injective _)
  have hM_suf : LinearIndependent K (M.suf k (d - k)) := by
    rw [show M.suf k (d - k) = fun a : Fin (M.width k) =>
          rev (B1.pre (d - k) (Fin.cast rfl a)) from
        funext fun a => (suf_cast M (by omega : k = d - (d - k)) a).trans
          (reverse_suf_eq_rev_pre B1 (d - k) (by omega) _ (Fin.cast rfl a) rfl),
      linearIndependent_rev_iff]
    exact (forwardCompress_linearIndependent_pre B (by omega)).comp _ (Fin.cast_injective _)
  exact (nisanMatrix_rank_eq_of_li (by omega) hM_pre hM_suf).symm

/-- For nonzero `A.polynomial`, `minimizeNoncommABP A` matches Nisan's rank at every layer
`k ≤ d`. -/
theorem minimizeNoncommABP_width_eq_rank [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) (hne : A.polynomial ≠ 0) {k : ℕ} (hk : k ≤ d) :
    (minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [(minimizeNoncommABP A).width_zero, Nat.sub_zero,
      rank_nisanMatrix_zero_left A.isHomogeneous_polynomial hne]
  rcases eq_or_ne k d with rfl | hkd
  · rw [(minimizeNoncommABP A).width_deg, Nat.sub_self,
      rank_nisanMatrix_zero_right A.isHomogeneous_polynomial hne]
  exact minimizeNoncommABP_width_eq_rank_mid A (Nat.pos_of_ne_zero hk0) (by omega)

/-- `minimizeNoncommABP A` has total size at most that of any equivalent layered ABP `B`. -/
theorem minimizeNoncommABP_size_le [DecidableEq K] {n d : ℕ}
    (A B : NoncommABP K (Fin n) d) (hpoly : B.polynomial = A.polynomial) :
    (minimizeNoncommABP A).size ≤ B.size := by
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [(minimizeNoncommABP A).width_zero, B.width_zero]
  rcases eq_or_ne k d with rfl | hk_d
  · rw [(minimizeNoncommABP A).width_deg, B.width_deg]
  rw [minimizeNoncommABP_width_eq_rank_mid A (Nat.pos_of_ne_zero hk0) (by omega), ← hpoly]
  exact B.rank_nisanMatrix_le_width k (d - k) (by omega)

/-- **Constructive Nisan optimality**: for every `A : NoncommABP K (Fin n) d` (whether nonzero or
identically zero), `(minimizeNoncommABP A).size` attains the exact minimum size among all
layered `NoncommABP K (Fin n) d` computing `A.polynomial`. -/
theorem minimizeNoncommABP_isLeast_size [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    IsLeast {s : ℕ | ∃ B : NoncommABP K (Fin n) d, B.polynomial = A.polynomial ∧ B.size = s}
      (minimizeNoncommABP A).size :=
  ⟨⟨minimizeNoncommABP A, minimizeNoncommABP_polynomial A, rfl⟩,
    fun _ ⟨B, hB, hs⟩ => hs ▸ minimizeNoncommABP_size_le A B hB⟩

end Minimization

end Cslib.Circuits.Arithmetic
