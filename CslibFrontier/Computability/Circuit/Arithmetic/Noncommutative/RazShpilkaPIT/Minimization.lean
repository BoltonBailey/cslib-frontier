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

* **Reversal (`FreeAlgebra.rev`, `NoncommABP.reverse`)**: reverses monomial words and ABP layers
  so suffix-basis compression reduces to forward prefix-basis compression.
* **Forward spanning-basis compression (`forwardCompress`)**: compresses layer by layer using
  `razShpilkaLayerAt`, preserving `A.polynomial` and making all prefix polynomials at every
  layer `k < d` linearly independent.
* **Two-pass minimization (`minimizeNoncommABP`)**: runs `forwardCompress`, reverses, runs
  `forwardCompress` again (eliminating suffix dependencies while preserving prefix independence),
  and reverses back, achieving exact [Nisan1991NonCommutative] Hankel-matrix widths and least total
  size (`minimizeNoncommABP_isLeast_size`). Correctness and minimality only; no Turing-machine
  complexity bound is proved for minimization.

## Main definitions

* `FreeAlgebra.rev`: word-reversal anti-automorphism on `FreeAlgebra R X`.
* `Cslib.Circuits.Arithmetic.NoncommABP.reverse`: layer-reversed layered ABP computing
  `A.polynomial.rev`.
* `Cslib.Circuits.Arithmetic.forwardCompress`: single-pass forward spanning-basis compression.
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP`: constructive Nisan-optimal minimization of a
  layered `NoncommABP K (Fin n) d`.

## Main results

* `Cslib.Circuits.Arithmetic.polynomial_reverse`: `A.reverse.polynomial = A.polynomial.rev`.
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

namespace FreeAlgebra

/-- The reversal anti-automorphism on `FreeAlgebra R X`, reversing every monomial word. -/
@[expose] noncomputable def rev {R : Type*} [CommSemiring R] {X : Type*} (p : FreeAlgebra R X) :
    FreeAlgebra R X :=
  MulOpposite.unop (FreeAlgebra.lift R (fun x : X => MulOpposite.op (ι R x)) p)

/-- Reversal fixes generators `ι R x`. -/
theorem rev_ι {R : Type*} [CommSemiring R] {X : Type*} (x : X) :
    (ι R x).rev = ι R x := by
  simp [rev, lift_ι_apply]

/-- Reversal fixes `1`. -/
theorem rev_one {R : Type*} [CommSemiring R] {X : Type*} :
    (1 : FreeAlgebra R X).rev = 1 := by
  simp [rev]

/-- Reversal distributes over addition. -/
theorem rev_add {R : Type*} [CommSemiring R] {X : Type*} (a b : FreeAlgebra R X) :
    (a + b).rev = a.rev + b.rev := by
  simp [rev]

/-- Reversal commutes with scalar multiplication. -/
theorem rev_smul {R : Type*} [CommSemiring R] {X : Type*} (r : R) (a : FreeAlgebra R X) :
    (r • a).rev = r • a.rev := by
  simp [rev]

/-- Reversal distributes over finite sums. -/
theorem rev_sum {R : Type*} [CommSemiring R] {X ι : Type*} (s : Finset ι)
    (f : ι → FreeAlgebra R X) :
    (∑ i ∈ s, f i).rev = ∑ i ∈ s, (f i).rev := by
  simp [rev, map_sum]

/-- Reversal reverses multiplication order: `(a * b).rev = b.rev * a.rev`. -/
theorem rev_mul {R : Type*} [CommSemiring R] {X : Type*} (a b : FreeAlgebra R X) :
    (a * b).rev = b.rev * a.rev := by
  simp [rev, map_mul]

/-- Reversal is an involution: `a.rev.rev = a`. -/
theorem rev_rev {R : Type*} [CommSemiring R] {X : Type*} (a : FreeAlgebra R X) :
    a.rev.rev = a := by
  induction a using FreeAlgebra.induction with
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

end FreeAlgebra

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra
open scoped Matrix

section Minimization

variable {K : Type*} [Field K]

private theorem linearIndependent_rev_iff {R X ι : Type*} [CommRing R]
    (v : ι → FreeAlgebra R X) :
    LinearIndependent R (fun i => (v i).rev) ↔ LinearIndependent R v :=
  (FreeAlgebra.revEquiv R X).toLinearMap.linearIndependent_iff (FreeAlgebra.revEquiv R X).ker

/-- Reversed layered `NoncommABP` computing `A.polynomial.rev`: reverses layer
order `k ↦ d - k` and transposes each edge-weight matrix. -/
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

private theorem suf_cast_len {R X : Type*} [CommSemiring R] [Fintype X] {d m r₁ r₂ : ℕ}
    (A : NoncommABP R X d) (hr : r₁ = r₂) (i : Fin (A.width m)) :
    A.suf m r₁ i = A.suf m r₂ i := by
  subst hr
  rfl

private theorem edge_cast {R X : Type*} [CommSemiring R] [Fintype X] {d k₁ k₂ : ℕ}
    (A : NoncommABP R X d) (hk : k₁ = k₂)
    (i : Fin (A.width k₁)) (j : Fin (A.width (k₁ + 1))) :
    A.edge k₁ i j = A.edge k₂ (Fin.cast (congrArg A.width hk) i)
      (Fin.cast (congrArg A.width (congrArg (· + 1) hk)) j) := by
  subst hk
  rfl

private theorem reverse_edge {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d k m : ℕ}
    (A : NoncommABP R X d) (hk : k < d) (hm : d - (k + 1) = m)
    (i : Fin (A.reverse.width k)) (j : Fin (A.reverse.width (k + 1)))
    (i' : Fin (A.width (m + 1))) (j' : Fin (A.width m))
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    A.reverse.edge k i j = A.edge m j' i' := by
  subst hm
  have hsub : d - 1 - k = d - (k + 1) := by omega
  have hw_eq : A.reverse.edge k i j =
      A.edge (d - 1 - k)
        (Fin.cast (congrArg A.width (by omega : d - (k + 1) = d - 1 - k)) j)
        (Fin.cast (congrArg A.width (by omega : d - k = d - 1 - k + 1)) i) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : A.reverse.weight k x i j =
        A.weight (d - 1 - k) x
          (Fin.cast (congrArg A.width (by omega : d - (k + 1) = d - 1 - k)) j)
          (Fin.cast (congrArg A.width (by omega : d - k = d - 1 - k + 1)) i) := by
      change (if h : k < d then A.weight (d - 1 - k) x _ _ else 0) = _
      simp only [hk, ↓reduceDIte]
    rw [hw]
  rw [hw_eq, edge_cast A hsub]
  congr 1
  · exact Fin.ext hj
  · exact Fin.ext hi

private theorem rev_edge {R : Type*} [CommSemiring R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    (A.edge k i j).rev = A.edge k i j := by
  simp only [NoncommABP.edge, FreeAlgebra.rev_sum, FreeAlgebra.rev_smul, FreeAlgebra.rev_ι]

private theorem reverse_pre_eq_rev_suf {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    ∀ (k : ℕ), k ≤ d → ∀ (i : Fin (A.reverse.width k)) (i' : Fin (A.width (d - k))),
      i.val = i'.val → A.reverse.pre k i = (A.suf (d - k) k i').rev := by
  intro k
  induction k with
  | zero =>
    intro _ i i' _
    rw [NoncommABP.pre_zero, A.suf_zero, FreeAlgebra.rev_one]
  | succ k ih =>
    intro hk j j' hj
    have hk_lt : k < d := Nat.lt_of_succ_le hk
    have hidx : d - (k + 1) + 1 = d - k := by omega
    rw [NoncommABP.pre_succ, A.suf_succ, FreeAlgebra.rev_sum]
    let e : Fin (A.width (d - (k + 1) + 1)) ≃ Fin (A.reverse.width k) :=
      (Fin.castOrderIso (congrArg A.width hidx)).toEquiv
    rw [← Fintype.sum_equiv e
      (fun i => (A.edge (d - (k + 1)) j' i * A.suf (d - (k + 1) + 1) k i).rev)
      (fun i => A.reverse.pre k i * A.reverse.edge k i j)
      (fun i => ?_)]
    rw [FreeAlgebra.rev_mul, rev_edge]
    have hpre_i : A.reverse.pre k (e i) = (A.suf (d - (k + 1) + 1) k i).rev := by
      rw [suf_cast A hidx i]
      exact ih (Nat.le_of_lt hk_lt) (e i) _ rfl
    have hedge_i : A.reverse.edge k (e i) j = A.edge (d - (k + 1)) j' i :=
      reverse_edge A hk_lt rfl (e i) j i j' rfl hj
    rw [hpre_i, hedge_i]

private theorem reverse_suf_eq_rev_pre {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    ∀ (m : ℕ), m ≤ d → ∀ (i : Fin (A.reverse.width (d - m))) (i' : Fin (A.width m)),
      i.val = i'.val → A.reverse.suf (d - m) m i = (A.pre m i').rev := by
  intro m
  induction m with
  | zero =>
    intro _ i i' _
    rw [NoncommABP.suf_zero, A.pre_zero, FreeAlgebra.rev_one]
  | succ m ih =>
    intro hm i i' hi
    have hm_lt : m < d := Nat.lt_of_succ_le hm
    have hstep : d - (m + 1) + 1 = d - m := by omega
    rw [NoncommABP.suf_succ, A.pre_succ, FreeAlgebra.rev_sum]
    let e : Fin (A.width m) ≃ Fin (A.reverse.width (d - (m + 1) + 1)) :=
      (Fin.castOrderIso (show A.width m = A.reverse.width (d - (m + 1) + 1) by
        dsimp [NoncommABP.reverse]
        exact congrArg A.width (by omega))).toEquiv
    rw [← Fintype.sum_equiv e.symm
      (fun j => A.reverse.edge (d - (m + 1)) i j * A.reverse.suf (d - (m + 1) + 1) m j)
      (fun j => (A.pre m j * A.edge m j i').rev)
      (fun j => ?_)]
    rw [FreeAlgebra.rev_mul, rev_edge]
    have ihj : A.reverse.suf (d - (m + 1) + 1) m j = (A.pre m (e.symm j)).rev := by
      rw [suf_cast A.reverse hstep j]
      exact ih (Nat.le_of_lt hm_lt) _ (e.symm j) (by simp [e])
    have hedg : A.reverse.edge (d - (m + 1)) i j = A.edge m (e.symm j) i' :=
      reverse_edge A (by omega : d - (m + 1) < d) (by omega) i j i' (e.symm j) hi
        (by simp [e])
    rw [ihj, hedg]

/-- Reversing a layered `NoncommABP` reverses its computed polynomial. -/
theorem polynomial_reverse {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    A.reverse.polynomial = A.polynomial.rev := by
  let sinkR : Fin (A.reverse.width d) := ⟨0, A.reverse.width_deg.symm ▸ Nat.zero_lt_one⟩
  let srcA : Fin (A.width 0) := ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩
  rw [A.reverse.polynomial_eq_pre_deg, A.polynomial_eq_suf_zero]
  have hpre := reverse_pre_eq_rev_suf A d le_rfl sinkR
    (Fin.cast (congrArg A.width (Nat.sub_self d).symm) srcA) rfl
  have hsuf_eq : A.suf (d - d) d (Fin.cast (congrArg A.width (Nat.sub_self d).symm) srcA) =
      A.suf 0 d srcA := by
    rw [suf_cast A (Nat.sub_self d)]
    congr 1
  rwa [hsuf_eq] at hpre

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
    {m : ℕ} (hm : m ≤ d) (j : Fin (forwardWidth A m)) :
    forwardTarget A m j.val < A.width m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [forwardTarget, A.width_zero]
  · by_cases hmd : m = d
    · subst hmd
      simp [forwardTarget, hm0, A.width_deg]
    · have hinv := razShpilka_inv A m
      have hj_lt : j.val < (razShpilkaLayerAt A m).1.length := by
        simpa [forwardWidth, hm0, hmd] using j.isLt
      have htgt : forwardTarget A m j.val = (razShpilkaLayerAt A m).1[j.val] := by
        simp [forwardTarget, hm0, hmd, List.getD_eq_getElem?_getD, hj_lt]
      rw [htgt]
      exact hinv.pivots_lt _ (List.getElem_mem hj_lt)

private theorem forwardTarget_mid [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hkd : k ≠ d) {j : ℕ}
    (hj : j < (razShpilkaLayerAt A k).1.length) :
    forwardTarget A k j = (razShpilkaLayerAt A k).1[j] := by
  simp [forwardTarget, hk0, hkd, List.getD_eq_getElem?_getD, hj]

private theorem forwardCompress_width_mid [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hkd : k ≠ d) :
    (forwardCompress A).width k = (razShpilkaLayerAt A k).1.length := by
  change forwardWidth A k = _
  simp [forwardWidth, hk0, hkd]

private theorem forwardCompress_pre_succ_pos [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hk : k + 1 ≤ d)
    (hpre_k : ∀ i : Fin ((forwardCompress A).width k),
      (forwardCompress A).pre k i =
        A.pre k ⟨forwardTarget A k i.val, forwardTarget_lt A (by omega) i⟩)
    (j : Fin ((forwardCompress A).width (k + 1))) :
    (forwardCompress A).pre (k + 1) j =
      A.pre (k + 1) ⟨forwardTarget A (k + 1) j.val, forwardTarget_lt A hk j⟩ := by
  have hk_lt : k < d := Nat.lt_of_succ_le hk
  have hinv := razShpilka_inv A k
  have hbound_k := hinv.pivots_bound
  have hspan_k := hinv.span hbound_k
  have htgt := forwardTarget_lt A hk j
  -- Re-index layer `k` of `forwardCompress A` to the pivot list at layer `k`
  let e : Fin ((forwardCompress A).width k) ≃ Fin (razShpilkaLayerAt A k).1.length :=
    (Fin.castOrderIso (forwardCompress_width_mid A hk0 (Nat.ne_of_lt hk_lt))).toEquiv
  rw [NoncommABP.pre_succ, A.pre_succ, ← Fintype.sum_equiv e.symm
    (fun i => A.pre k ⟨(razShpilkaLayerAt A k).1[i.val], hbound_k i⟩ *
      (forwardCompress A).edge k (e.symm i) j) _
    (fun i => by
      rw [hpre_k (e.symm i)]
      exact congrArg (fun u => A.pre k u * _)
        (Fin.ext (forwardTarget_mid A hk0 (Nat.ne_of_lt hk_lt) i.isLt)).symm)]
  -- Expand the compressed edge weights and swap the triple sum to collapse via `hspan_k`
  have hstep1 :
      ∑ i : Fin (razShpilkaLayerAt A k).1.length,
          A.pre k ⟨(razShpilkaLayerAt A k).1[i.val], hbound_k i⟩ *
            (forwardCompress A).edge k (e.symm i) j =
        ∑ i : Fin (razShpilkaLayerAt A k).1.length, ∑ x : Fin n, ∑ l : Fin (A.width k),
          A.pre k ⟨(razShpilkaLayerAt A k).1[i.val], hbound_k i⟩ *
            (((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
              A.weight k x l ⟨forwardTarget A (k + 1) j.val, htgt⟩) • ι K x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [NoncommABP.edge]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : (forwardCompress A).weight k x (e.symm i) j =
        ∑ l : Fin (A.width k), ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
          A.weight k x l ⟨forwardTarget A (k + 1) j.val, htgt⟩ := by
      change forwardWeight A k x (e.symm i) j = _
      simp only [forwardWeight, hk_lt, htgt, hk0, ↓reduceDIte]
      rfl
    rw [hw, Finset.sum_smul, Finset.mul_sum]
  rw [hstep1, Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hspan_k l, NoncommABP.edge, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_smul, ← mul_smul_comm]

private theorem forwardCompress_pre_eq [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    ∀ (k : ℕ) (hk : k ≤ d) (i : Fin ((forwardCompress A).width k)),
      (forwardCompress A).pre k i =
        A.pre k ⟨forwardTarget A k i.val, forwardTarget_lt A hk i⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ i
    rw [NoncommABP.pre_zero, A.pre_zero]
  | succ k ih =>
    intro hk j
    by_cases hk0 : k = 0
    · subst hk0
      have htgt := forwardTarget_lt A hk j
      rw [(forwardCompress A).pre_one, A.pre_one]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hw : (forwardCompress A).weight 0 x
            ⟨0, (forwardCompress A).width_zero.symm ▸ Nat.zero_lt_one⟩ j =
          A.weight 0 x ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩
            ⟨forwardTarget A 1 j.val, htgt⟩ := by
        change forwardWeight A 0 x _ j = _
        simp [forwardWeight, Nat.lt_of_succ_le hk, htgt, A.width_zero]
      rw [hw]
    · exact forwardCompress_pre_succ_pos A hk0 hk (ih (by omega)) j

/-- Forward spanning-basis compression preserves the computed polynomial. -/
theorem forwardCompress_polynomial [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    (forwardCompress A).polynomial = A.polynomial := by
  rw [(forwardCompress A).polynomial_eq_pre_deg, A.polynomial_eq_pre_deg,
    forwardCompress_pre_eq A d le_rfl]
  congr 1
  ext
  simp [forwardTarget]

private theorem forwardCompress_linearIndependent_pre [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) {k : ℕ} (hk : k < d) :
    LinearIndependent K ((forwardCompress A).pre k) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hpre0 : (forwardCompress A).pre 0 = fun _ => 1 :=
      funext (forwardCompress A).pre_zero
    rw [hpre0]
    exact linearIndependent_const_one (forwardCompress A).width_zero
  · have hinv := razShpilka_inv A k
    have hbound := hinv.pivots_bound
    have hlin := hinv.linearIndependent hbound
    have hwk := forwardCompress_width_mid A hk0 (Nat.ne_of_lt hk)
    let e : Fin ((forwardCompress A).width k) ≃ Fin (razShpilkaLayerAt A k).1.length :=
      (Fin.castOrderIso hwk).toEquiv
    have hpre : (forwardCompress A).pre k =
        (fun a : Fin (razShpilkaLayerAt A k).1.length =>
          A.pre k ⟨(razShpilkaLayerAt A k).1[a.val], hbound a⟩) ∘ e := funext fun i => by
      rw [forwardCompress_pre_eq A k (Nat.le_of_lt hk) i]
      exact congrArg (A.pre k)
        (Fin.ext (forwardTarget_mid A hk0 (Nat.ne_of_lt hk) (hwk ▸ i.isLt)))
    rw [hpre]
    exact hlin.comp e e.injective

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
  · rw [polynomial_reverse, forwardCompress_polynomial, polynomial_reverse, FreeAlgebra.rev_rev,
      forwardCompress_polynomial]
  · rfl

/-- `minimizeNoncommABP` never increases any layer width `k ≤ d`. -/
theorem minimizeNoncommABP_width_le [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk : k ≤ d) : (minimizeNoncommABP A).width k ≤ A.width k := by
  have hfwd_le : ∀ {C : NoncommABP K (Fin n) d} {m : ℕ}, m ≤ d →
      (forwardCompress C).width m ≤ C.width m := by
    intro C m hm
    change forwardWidth C m ≤ C.width m
    by_cases hm0 : m = 0
    · subst hm0
      simp [forwardWidth, C.width_zero]
    · by_cases hmd : m = d
      · subst hmd
        simp [forwardWidth, hm0, C.width_deg]
      · have hinv := razShpilka_inv C m
        simpa [forwardWidth, hm0, hmd] using hinv.pivots_length_le
  dsimp only [minimizeNoncommABP]
  split_ifs
  · change (forwardCompress (forwardCompress A).reverse).width (d - k) ≤ A.width k
    have h1 := hfwd_le (C := (forwardCompress A).reverse) (m := d - k) (by omega)
    have h2 : (forwardCompress A).reverse.width (d - k) = (forwardCompress A).width k := by
      simp [NoncommABP.reverse, Nat.sub_sub_self hk]
    exact h1.trans (h2 ▸ hfwd_le hk)
  · exact le_rfl

private theorem nisanMatrix_forwardCompress_rhs_eq [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (u : Fin k → Fin n) (v : Fin (d - k) → Fin n) :
    ∑ i : Fin ((forwardCompress A).width k),
        coeff (FreeMonoid.ofFn u) ((forwardCompress A).pre k i) *
          coeff (FreeMonoid.ofFn v) (∑ l : Fin (A.width k),
            ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 • A.suf k (d - k) l) =
      nisanMatrix k (d - k) A.polynomial u v := by
  have hinv := razShpilka_inv A k
  have hbound := hinv.pivots_bound
  have hspan := hinv.span hbound
  have hwk := forwardCompress_width_mid A (Nat.ne_of_gt hk0) (Nat.ne_of_lt hkd)
  rw [A.nisanMatrix_eq_mul k (d - k) (by omega), Matrix.mul_apply]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpre_l : coeff (FreeMonoid.ofFn u) (A.pre k l) =
      ∑ i : Fin ((forwardCompress A).width k),
        ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
          coeff (FreeMonoid.ofFn u) ((forwardCompress A).pre k i) := by
    let e : Fin ((forwardCompress A).width k) ≃ Fin (razShpilkaLayerAt A k).1.length :=
      (Fin.castOrderIso hwk).toEquiv
    rw [hspan l, map_sum, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, forwardCompress_pre_eq A k (Nat.le_of_lt hkd) (e.symm i)]
    have hidx_eq : (⟨forwardTarget A k (e.symm i).val,
        forwardTarget_lt A (Nat.le_of_lt hkd) (e.symm i)⟩ : Fin (A.width k)) =
        ⟨(razShpilkaLayerAt A k).1[i.val], hbound i⟩ :=
      Fin.ext (forwardTarget_mid A (Nat.ne_of_gt hk0) (Nat.ne_of_lt hkd) i.isLt)
    rw [hidx_eq]
    rfl
  change _ = coeff (FreeMonoid.ofFn u) (A.pre k l) * coeff (FreeMonoid.ofFn v) (A.suf k (d - k) l)
  rw [hpre_l, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem forwardCompress_suf_eq [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) (a : Fin ((forwardCompress A).width k)) :
    (forwardCompress A).suf k (d - k) a =
      ∑ l : Fin (A.width k),
        ((razShpilkaLayerAt A k).2.getD l.val []).getD a.val 0 • A.suf k (d - k) l := by
  have hlin := forwardCompress_linearIndependent_pre A hkd
  let rhsVec : Fin ((forwardCompress A).width k) → FreeAlgebra K (Fin n) := fun i =>
    ∑ l : Fin (A.width k),
      ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 • A.suf k (d - k) l
  have hrhs_hom : ∀ i, (rhsVec i).IsHomogeneous (d - k) := fun i =>
    FreeAlgebra.IsHomogeneous.sum _ _ fun l _ =>
      FreeAlgebra.IsHomogeneous.smul _ (A.isHomogeneous_suf k (d - k) l)
  -- For each suffix word `v`, prefix linear independence forces matching coefficients
  have hcoeff_eq : ∀ (v : Fin (d - k) → Fin n) (i : Fin ((forwardCompress A).width k)),
      coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i) =
        coeff (FreeMonoid.ofFn v) (rhsVec i) := by
    intro v
    let δ : Fin ((forwardCompress A).width k) → K := fun i =>
      coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i) -
        coeff (FreeMonoid.ofFn v) (rhsVec i)
    have hdiff_hom : (∑ i : Fin ((forwardCompress A).width k),
        δ i • (forwardCompress A).pre k i).IsHomogeneous k :=
      FreeAlgebra.IsHomogeneous.sum _ _ fun i _ =>
        FreeAlgebra.IsHomogeneous.smul _ ((forwardCompress A).isHomogeneous_pre k i)
    have hdiff_coeff : ∀ u : Fin k → Fin n,
        coeff (FreeMonoid.ofFn u)
          (∑ i : Fin ((forwardCompress A).width k), δ i • (forwardCompress A).pre k i) = 0 := by
      intro u
      have h1 : ∑ i : Fin ((forwardCompress A).width k),
            coeff (FreeMonoid.ofFn u) ((forwardCompress A).pre k i) *
              coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i) =
          nisanMatrix k (d - k) (forwardCompress A).polynomial u v := by
        rw [(forwardCompress A).nisanMatrix_eq_mul k (d - k) (by omega), Matrix.mul_apply]
        rfl
      have h2 := nisanMatrix_forwardCompress_rhs_eq A hk0 hkd u v
      simp only [δ, map_sum, map_smul, smul_eq_mul]
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm _ (coeff (FreeMonoid.ofFn u) _)]
      rw [h1, h2, forwardCompress_polynomial, sub_self]
    have hzero := eq_zero_of_coeff_ofFn hdiff_hom hdiff_coeff
    intro i
    exact sub_eq_zero.mp
      ((linearIndependent_iff'.mp hlin) Finset.univ δ hzero i (Finset.mem_univ _))
  -- Conclude equality of homogeneous degree `(d - k)` polynomials from coefficient equality
  suffices hdiff : (forwardCompress A).suf k (d - k) a + (-1 : K) • rhsVec a = 0 by
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hdiff
    exact hdiff
  exact eq_zero_of_coeff_ofFn (k := d - k)
    (FreeAlgebra.IsHomogeneous.add ((forwardCompress A).isHomogeneous_suf k (d - k) a)
      (FreeAlgebra.IsHomogeneous.smul _ (hrhs_hom a)))
    fun v => by
      rw [map_add, map_smul, smul_eq_mul, hcoeff_eq v a]
      ring

private theorem rank_mul_eq_width_of_linearIndependent {R C : Type*}
    [Finite C] {r : ℕ}
    (P : Matrix R (Fin r) K) (S : Matrix (Fin r) C K)
    (hP : Function.Injective P.mulVecLin) (hST : Function.Injective Sᵀ.mulVecLin) :
    (P * S).rank = r := by
  have := Fintype.ofFinite C
  have hrP : P.rank = r := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hP,
      Module.finrank_fin_fun]
  have hrST : Sᵀ.rank = r := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hST,
      Module.finrank_fin_fun]
  have hrS : Module.finrank K (LinearMap.range S.mulVecLin) =
      Module.finrank K (Fin r → K) := by
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose, hrST, Module.finrank_fin_fun]
  have hS_top : LinearMap.range S.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrS
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul, LinearMap.range_comp, hS_top,
    Submodule.map_top, Matrix.finrank_range_mulVecLin]
  exact hrP

private theorem injective_mulVecLin_coeff_of_li {n k w : ℕ}
    {f : Fin w → FreeAlgebra K (Fin n)} (hli : LinearIndependent K f)
    (hhom : ∀ l, (f l).IsHomogeneous k) :
    Function.Injective (Matrix.of fun (u : Fin k → Fin n) (l : Fin w) =>
      coeff (FreeMonoid.ofFn u) (f l)).mulVecLin := fun c₁ c₂ hc => by
  have hc0 : (Matrix.of fun (u : Fin k → Fin n) (l : Fin w) =>
      coeff (FreeMonoid.ofFn u) (f l)).mulVecLin (c₁ - c₂) = 0 := by
    rw [map_sub, hc, sub_self]
  have hzero := eq_zero_of_coeff_ofFn
    (FreeAlgebra.IsHomogeneous.sum _ _ fun l _ => FreeAlgebra.IsHomogeneous.smul _ (hhom l))
    fun u => by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum, map_smul,
        smul_eq_mul, mul_comm] using congrFun hc0 u
  funext l
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (c₁ - c₂) hzero l)

private theorem nisanMatrix_rank_eq_of_li {n d k : ℕ} {M : NoncommABP K (Fin n) d}
    (hkd : k + (d - k) = d) (hpre : LinearIndependent K (M.pre k))
    (hsuf : LinearIndependent K (M.suf k (d - k))) :
    (nisanMatrix k (d - k) M.polynomial).rank = M.width k := by
  rw [M.nisanMatrix_eq_mul k (d - k) hkd]
  exact rank_mul_eq_width_of_linearIndependent _ _
    (injective_mulVecLin_coeff_of_li hpre (M.isHomogeneous_pre k))
    (injective_mulVecLin_coeff_of_li hsuf (M.isHomogeneous_suf k (d - k)))

private theorem reverse_pre_rev {R X : Type*} [CommRing R] [Fintype X] {d k m : ℕ}
    (A : NoncommABP R X d) (hk : k ≤ d) (hdk : d - k = m)
    (i : Fin (A.reverse.width k)) (i' : Fin (A.width m)) (hi : i.val = i'.val) :
    A.reverse.pre k i = (A.suf m k i').rev := by
  subst hdk
  exact reverse_pre_eq_rev_suf A k hk i i' hi

private theorem reverse_suf_rev {R X : Type*} [CommRing R] [Fintype X] {d m k₂ : ℕ}
    (A : NoncommABP R X d) (hm : m ≤ d) (hk : d - m = k₂)
    (i : Fin (A.reverse.width k₂)) (i' : Fin (A.width m)) (hi : i.val = i'.val) :
    A.reverse.suf k₂ m i = (A.pre m i').rev := by
  subst hk
  exact reverse_suf_eq_rev_pre A m hm i i' hi

private theorem forwardCompress_linearIndependent_suf [DecidableEq K] {n d : ℕ}
    (B : NoncommABP K (Fin n) d) {m : ℕ} (hm0 : 0 < m) (hmd : m < d)
    (hB_suf : LinearIndependent K (B.suf m (d - m))) :
    LinearIndependent K ((forwardCompress B).suf m (d - m)) := by
  let B1 := forwardCompress B
  rw [Fintype.linearIndependent_iff]
  intro c hs a
  -- Express the linear combination of compressed suffixes in terms of `B`'s original suffixes
  have hsum_eq : ∑ a' : Fin (B1.width m), c a' • B1.suf m (d - m) a' =
      ∑ l : Fin (B.width m),
        (∑ a' : Fin (B1.width m), c a' * ((razShpilkaLayerAt B m).2.getD l.val []).getD a'.val 0) •
          B.suf m (d - m) l := by
    dsimp only [B1]
    simp_rw [forwardCompress_suf_eq B hm0 hmd, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_smul ..).symm
  rw [hsum_eq] at hs
  have hl0 := Fintype.linearIndependent_iff.mp hB_suf _ hs
  -- Evaluate the vanishing coefficient at pivot row `l = pivots[e a]` using unit pivot coordinates
  have hinv := razShpilka_inv B m
  have hbound := hinv.pivots_bound
  have hpiv := hinv.pivot_coords
  let e : Fin (B1.width m) ≃ Fin (razShpilkaLayerAt B m).1.length :=
    (Fin.castOrderIso (forwardCompress_width_mid B (Nat.ne_of_gt hm0) (Nat.ne_of_lt hmd))).toEquiv
  have hzero := hl0 ⟨(razShpilkaLayerAt B m).1[(e a).val], hbound (e a)⟩
  rw [Finset.sum_eq_single a] at hzero
  · have hdiag := hpiv (e a) (e a)
    simp only [↓reduceIte] at hdiag
    exact (mul_one (c a)).symm.trans (hdiag ▸ hzero)
  · intro a' _ hne
    have hp := hpiv (e a') (e a)
    have hval_ne : (e a').val ≠ (e a).val := fun h => hne (Fin.ext h)
    simp only [hval_ne, ↓reduceIte] at hp
    change c a' * ((razShpilkaLayerAt B m).2.getD _ []).getD (e a').val 0 = 0
    rw [hp, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- At every internal layer `0 < k < d`, `minimizeNoncommABP A` has width equal to Nisan's
Hankel-matrix rank `rank (nisanMatrix k (d - k) A.polynomial)`. -/
theorem minimizeNoncommABP_width_eq_rank_mid [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank := by
  have hd : 1 ≤ d := by omega
  let A1 := forwardCompress A
  let B := A1.reverse
  let B1 := forwardCompress B
  let M := B1.reverse
  have hM : minimizeNoncommABP A = M := by simp [minimizeNoncommABP, hd, A1, B, B1, M]
  rw [hM, ← minimizeNoncommABP_polynomial A, hM]
  set m := d - k
  have hm0 : 0 < m := by omega
  have hmd : m < d := by omega
  -- Pass 2 produces linearly independent prefixes in `B1` while preserving suffix independence
  have hB1_pre : LinearIndependent K (B1.pre m) := forwardCompress_linearIndependent_pre B hmd
  have hB_suf : LinearIndependent K (B.suf m (d - m)) := by
    have hdm : d - m = k := by omega
    have heq : B.suf m (d - m) = fun l : Fin (B.width m) =>
        (A1.pre k (Fin.cast (congrArg A1.width hdm) l)).rev := funext fun l =>
      (suf_cast_len B hdm l).trans
        (reverse_suf_rev A1 (Nat.le_of_lt hkd) rfl l (Fin.cast (congrArg A1.width hdm) l) rfl)
    rw [heq, linearIndependent_rev_iff]
    exact (forwardCompress_linearIndependent_pre A hkd).comp _ (Fin.cast_injective _)
  have hB1_suf : LinearIndependent K (B1.suf m (d - m)) :=
    forwardCompress_linearIndependent_suf B hm0 hmd hB_suf
  -- Reversing back yields linear independence of both prefixes and suffixes of `M` at layer `k`
  have hM_pre : LinearIndependent K (M.pre k) := by
    have heq : M.pre k = fun a : Fin (M.width k) => (B1.suf m (d - m) (Fin.cast rfl a)).rev :=
      funext fun a => by
        have h := reverse_pre_rev B1 (Nat.le_of_lt hkd) rfl a (Fin.cast rfl a) rfl
        rwa [suf_cast_len B1 (by omega : k = d - m)] at h
    rw [heq, linearIndependent_rev_iff]
    exact hB1_suf.comp _ (Fin.cast_injective _)
  have hM_suf : LinearIndependent K (M.suf k (d - k)) := by
    have heq : M.suf k (d - k) = fun a : Fin (M.width k) => (B1.pre m (Fin.cast rfl a)).rev :=
      funext fun a =>
        reverse_suf_rev B1 (Nat.le_of_lt hmd) (by omega : d - m = k) (Fin.cast rfl a)
          (Fin.cast rfl a) rfl
    rw [heq, linearIndependent_rev_iff]
    exact hB1_pre.comp _ (Fin.cast_injective _)
  exact (nisanMatrix_rank_eq_of_li (by omega) hM_pre hM_suf).symm

/-- For nonzero `A.polynomial`, `minimizeNoncommABP A` matches Nisan's rank at every layer
`k ≤ d`. -/
theorem minimizeNoncommABP_width_eq_rank [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) (hne : A.polynomial ≠ 0) {k : ℕ} (hk : k ≤ d) :
    (minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [(minimizeNoncommABP A).width_zero, Nat.sub_zero,
      rank_nisanMatrix_zero_left A.isHomogeneous_polynomial hne]
  · by_cases hkd : k = d
    · subst hkd
      rw [(minimizeNoncommABP A).width_deg, Nat.sub_self,
        rank_nisanMatrix_zero_right A.isHomogeneous_polynomial hne]
    · exact minimizeNoncommABP_width_eq_rank_mid A (Nat.pos_of_ne_zero hk0) (by omega)

/-- `minimizeNoncommABP A` has total size at most that of any equivalent layered ABP `B`. -/
theorem minimizeNoncommABP_size_le [DecidableEq K] {n d : ℕ}
    (A B : NoncommABP K (Fin n) d) (hpoly : B.polynomial = A.polynomial) :
    (minimizeNoncommABP A).size ≤ B.size := by
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hk0 : k = 0
  · subst hk0
    rw [(minimizeNoncommABP A).width_zero, B.width_zero]
  · by_cases hk_d : k = d
    · subst hk_d
      rw [(minimizeNoncommABP A).width_deg, B.width_deg]
    · rw [minimizeNoncommABP_width_eq_rank_mid A (Nat.pos_of_ne_zero hk0) (by omega),
        ← hpoly]
      exact B.rank_nisanMatrix_le_width k (d - k) (by omega)

/-- **Constructive Nisan optimality**: for every `A : NoncommABP K (Fin n) d` (whether nonzero or
identically zero), `(minimizeNoncommABP A).size` attains the exact minimum size among all
layered `NoncommABP K (Fin n) d` computing `A.polynomial`. -/
theorem minimizeNoncommABP_isLeast_size [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    IsLeast {s : ℕ | ∃ B : NoncommABP K (Fin n) d, B.polynomial = A.polynomial ∧ B.size = s}
      (minimizeNoncommABP A).size := by
  refine ⟨⟨minimizeNoncommABP A, minimizeNoncommABP_polynomial A, rfl⟩, ?_⟩
  rintro s ⟨B, hB, rfl⟩
  exact minimizeNoncommABP_size_le A B hB

end Minimization

end Cslib.Circuits.Arithmetic
