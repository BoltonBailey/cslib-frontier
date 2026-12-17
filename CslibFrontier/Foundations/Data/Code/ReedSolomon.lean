/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import CslibFrontier.Tactic.NatDegree

/-!
# Reed–Solomon codes

The *Reed–Solomon code* with degree bound `k` and evaluation points `α : ι → F` in a field `F`
consists of the words `i ↦ p (α i)` of values of the polynomials `p` of degree less than `k`
(`Cslib.Code.reedSolomon`) [ReedSolomon1960], [GuruswamiRudraSudan2019],
[MacWilliams and Sloane, Chapter 10][MacWilliamsSloane1977]. It is a linear code of length
`n = |ι|`. When the points are distinct, a nonzero polynomial of degree less than `k` vanishes at
fewer than `k` of them, so a nonzero codeword has weight at least `n - k + 1`
(`Cslib.Code.le_hammingNorm_of_mem_reedSolomon`); the product of `X - α i` over `k - 1` of the
points shows that this is attained, so for `1 ≤ k ≤ n` the minimum distance is exactly
`n - k + 1` (`Cslib.Code.minDist_reedSolomon`). For `k ≤ n` the polynomials of degree less
than `k` are determined by their values, so the code has dimension `k`
(`Cslib.Code.finrank_reedSolomon`), and `Cslib.Code.reedSolomonErasureDecode` recovers the
coefficient vector from any `k` evaluations on distinct points ([Rabin1989], Section 2, pp. 337–339)
of the linear encoder `Cslib.Code.reedSolomonEncode`. Dimension plus minimum distance is `n + 1`:
Reed–Solomon codes meet the Singleton bound `Cslib.Code.finrank_add_le_card_add_one` with equality.

## Main definitions

* `Cslib.Code.reedSolomon`: the Reed–Solomon code.
* `Cslib.Code.reedSolomonEncode`: the linear polynomial-evaluation encoder from `Fin k → F`.
* `Cslib.Code.reedSolomonErasureDecode`: Lagrange erasure decoder from evaluations on `S`.

## Main results

* `Cslib.Code.mem_reedSolomon`: the codewords are the evaluations of polynomials of degree less
  than `k`.
* `Cslib.Code.reedSolomon_mono`, `Cslib.Code.mul_mem_reedSolomon`,
  `Cslib.Code.eq_of_eqOn_reedSolomon`: cutoff monotonicity, coordinatewise product degree closure,
  and uniqueness from agreement on at least `k` distinct evaluation points.
* `Cslib.Code.reedSolomonEncode_eval_eq_sum`, `Cslib.Code.range_reedSolomonEncode`,
  `Cslib.Code.reedSolomonEncode_mem`: Vandermonde expansion and range of `reedSolomonEncode`.
* `Cslib.Code.reedSolomonErasureDecode_apply`,
  `Cslib.Code.reedSolomonErasureDecode_reedSolomonEncode_eq`: Lagrange-interpolation formula on
  supplied observations and exact erasure recovery from any `S` of size `k ≤ S.card` on which `α`
  is injective.
* `Cslib.Code.card_filter_eval_eq_zero_le`, `Cslib.Code.card_filter_eval_eq_eval_le`: a nonzero
  polynomial vanishes at no more of the distinct points `α i` than its degree, and two distinct
  polynomials of `natDegree ≤ d` agree at no more than `d` of them.
* `Cslib.Code.le_hammingNorm_of_mem_reedSolomon`, `Cslib.Code.le_minDist_reedSolomon`: nonzero
  codewords have weight at least `n - k + 1`.
* `Cslib.Code.minDist_reedSolomon`: the minimum distance is `n - k + 1`.
* `Cslib.Code.eq_of_hammingDist_le_reedSolomon`: unique decoding within radius `2 * e + k ≤ n`.
* `Cslib.Code.mem_reedSolomon_of_close_mul_eval`: a nearby codeword satisfies a lower degree
  cutoff when the received word and its coordinatewise polynomial multiple are both close to
  the larger code.
* `Cslib.Code.finrank_reedSolomon`: with distinct points and `k ≤ n`, the dimension is `k`.

## References

* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*]
  [GuruswamiRudraSudan2019]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [M. O. Rabin, *Efficient Dispersal of Information for Security, Load Balancing, and Fault
  Tolerance*][Rabin1989]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F]

/-- The *Reed–Solomon code* with degree bound `k` and evaluation points `α`: the words `i ↦ p (α i)`
for the polynomials `p` of degree less than `k`. The points are usually distinct. -/
@[expose] noncomputable def reedSolomon (α : ι → F) (k : ℕ) : Submodule F (ι → F) :=
  (degreeLT F k).map (LinearMap.pi fun i => leval (α i))

variable {α : ι → F} {k : ℕ}

/-- A word is a codeword of `reedSolomon α k` exactly when it is `i ↦ p (α i)` for a polynomial `p`
of degree less than `k`. -/
theorem mem_reedSolomon {w : ι → F} :
    w ∈ reedSolomon α k ↔ ∃ p : F[X], p.degree < k ∧ (fun i => p.eval (α i)) = w := by
  simp only [reedSolomon, Submodule.mem_map, mem_degreeLT]; rfl

/-- The values `i ↦ p (α i)` of a polynomial `p` of degree less than `k` form a codeword of
`reedSolomon α k`. -/
theorem eval_mem_reedSolomon (α : ι → F) {p : F[X]} (hp : p.degree < k) :
    (fun i => p.eval (α i)) ∈ reedSolomon α k :=
  mem_reedSolomon.2 ⟨p, hp, rfl⟩

/-- Multiplying a codeword at the reduced cutoff `k - g.natDegree` by the evaluations of
`g` gives a codeword at cutoff `k`. -/
theorem mul_eval_mem_reedSolomon {g : F[X]} {word : ι → F}
    (hword : word ∈ reedSolomon α (k - g.natDegree)) :
    (fun i => g.eval (α i) * word i) ∈ reedSolomon α k := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hword
  by_cases hp0 : p = 0
  · simpa only [hp0, eval_zero, mul_zero, Pi.zero_def] using zero_mem (reedSolomon α k)
  have hpn := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hdeg : (g * p).degree < k := by nat_degree
  simpa only [eval_mul] using eval_mem_reedSolomon α hdeg

/-- Monotonicity of Reed–Solomon codes in the degree cutoff: `d₁ ≤ d₂` implies
`reedSolomon α d₁ ≤ reedSolomon α d₂`. -/
theorem reedSolomon_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    reedSolomon α d₁ ≤ reedSolomon α d₂ := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hw
  exact eval_mem_reedSolomon α (lt_of_lt_of_le hp (by exact_mod_cast h))

/-- Coordinatewise product of codewords in `reedSolomon α k₁` and `reedSolomon α k₂` lies in
`reedSolomon α (k₁ + k₂ - 1)`. -/
theorem mul_mem_reedSolomon {k₁ k₂ : ℕ} {u v : ι → F}
    (hu : u ∈ reedSolomon α k₁) (hv : v ∈ reedSolomon α k₂) :
    (fun i => u i * v i) ∈ reedSolomon α (k₁ + k₂ - 1) := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_reedSolomon.mp hv
  by_cases hp0 : p = 0
  · simpa only [hp0, eval_zero, zero_mul, Pi.zero_def] using
      zero_mem (reedSolomon α (k₁ + k₂ - 1))
  by_cases hq0 : q = 0
  · simpa only [hq0, eval_zero, mul_zero, Pi.zero_def] using
      zero_mem (reedSolomon α (k₁ + k₂ - 1))
  have hpn := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hqn := (natDegree_lt_iff_degree_lt hq0).mpr hq
  have hdeg : (p * q).degree < (k₁ + k₂ - 1 : ℕ) := by
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hp0 hq0)]
    exact (natDegree_mul_le (p := p) (q := q)).trans_lt (by omega)
  simpa only [eval_mul] using eval_mem_reedSolomon α hdeg

/-- Two codewords of `reedSolomon α k` that agree on a set `S` of at least `k` distinct
evaluation points are equal everywhere. -/
theorem eq_of_eqOn_reedSolomon {S : Finset ι} (hα : Set.InjOn α S) (hS : k ≤ S.card)
    {w₁ w₂ : ι → F} (hw₁ : w₁ ∈ reedSolomon α k) (hw₂ : w₂ ∈ reedSolomon α k)
    (heq : ∀ i ∈ S, w₁ i = w₂ i) : w₁ = w₂ := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hw₁
  obtain ⟨q, hq, rfl⟩ := mem_reedSolomon.mp hw₂
  by_contra hne
  have hpq : p - q ≠ 0 := fun h => hne (by rw [sub_eq_zero.mp h])
  have hdeg : (p - q).natDegree < k :=
    (natDegree_lt_iff_degree_lt hpq).mpr (lt_of_le_of_lt (degree_sub_le p q) (max_lt hp hq))
  have hcard : S.card ≤ (p - q).natDegree :=
    Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hpq hα fun i hi => by
      rw [eval_sub]
      exact sub_eq_zero.mpr (heq i hi)
  omega

/-- The linear **Reed–Solomon evaluation encoder** mapping a coefficient vector `msg : Fin k → F`
to the codeword `i ↦ (∑ j : Fin k, msg j * (α i) ^ (j : ℕ))` in `reedSolomon α k`, formed by
composing `(LinearMap.pi fun i => leval (α i)).domRestrict (degreeLT F k)` with
`Polynomial.degreeLTEquiv.symm`. No distinctness hypothesis on `α` is needed for encoding. -/
noncomputable def reedSolomonEncode (α : ι → F) (k : ℕ) : (Fin k → F) →ₗ[F] (ι → F) :=
  ((LinearMap.pi fun i => leval (α i)).domRestrict (degreeLT F k)).comp
    (degreeLTEquiv F k).symm.toLinearMap

@[simp]
theorem reedSolomonEncode_apply (α : ι → F) (k : ℕ) (msg : Fin k → F) (i : ι) :
    reedSolomonEncode α k msg i = (((degreeLTEquiv F k).symm msg : F[X])).eval (α i) := by
  rfl

/-- Vandermonde expansion ([Rabin1989], Section 2, p. 339): each coordinate of
`reedSolomonEncode α k msg` is the inner product of `msg` with `(1, α i, …, (α i)^(k - 1))`. -/
theorem reedSolomonEncode_eval_eq_sum (α : ι → F) (k : ℕ) (msg : Fin k → F) (i : ι) :
    reedSolomonEncode α k msg i = ∑ j : Fin k, msg j * (α i) ^ (j : ℕ) := by
  rw [reedSolomonEncode_apply,
    eval_eq_sum_degreeLTEquiv ((degreeLTEquiv F k).symm msg).property, Subtype.coe_eta,
    LinearEquiv.apply_symm_apply]

/-- The range of `reedSolomonEncode α k` is `reedSolomon α k`. -/
theorem range_reedSolomonEncode (α : ι → F) (k : ℕ) :
    LinearMap.range (reedSolomonEncode α k) = reedSolomon α k := by
  rw [reedSolomonEncode, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_domRestrict, reedSolomon]

/-- Every encoded message `reedSolomonEncode α k msg` belongs to `reedSolomon α k`. -/
@[simp]
theorem reedSolomonEncode_mem (α : ι → F) (k : ℕ) (msg : Fin k → F) :
    reedSolomonEncode α k msg ∈ reedSolomon α k :=
  range_reedSolomonEncode α k ▸ LinearMap.mem_range_self _ msg

/-- **Lagrange erasure decoder** for `reedSolomon α k` ([Rabin1989], Section 2, pp. 337–339):
given observations `shares : S → F` on `S : Finset ι`, interpolates the polynomial at
`fun i : S => α i` and extracts coefficients `0, …, k - 1` via `Polynomial.toFn k`. -/
noncomputable def reedSolomonErasureDecode (α : ι → F) (k : ℕ) (S : Finset ι)
    (shares : S → F) : Fin k → F :=
  open scoped Classical in
  toFn k (Lagrange.interpolate Finset.univ (fun i : S => α i) shares)

/-- Equation for `reedSolomonErasureDecode` on supplied observations `shares : S → F`:
it extracts the first `k` coefficients (`Polynomial.toFn k`) of the Lagrange interpolant at
`fun i : S => α i`. -/
theorem reedSolomonErasureDecode_apply (α : ι → F) (k : ℕ) (S : Finset ι) [DecidableEq S]
    (shares : S → F) :
    reedSolomonErasureDecode α k S shares =
      toFn k (Lagrange.interpolate Finset.univ (fun i : S => α i) shares) := by
  have hdec : ∀ d₁ d₂ : DecidableEq S,
      @Lagrange.interpolate F _ S d₁ Finset.univ (fun i : S => α i) shares =
        @Lagrange.interpolate F _ S d₂ Finset.univ (fun i : S => α i) shares := by
    intro d₁ d₂
    obtain rfl : d₁ = d₂ := funext fun _ => funext fun _ => Subsingleton.elim _ _
    rfl
  exact congrArg (toFn k) (hdec _ _)

/-- **Exact erasure recovery** ([Rabin1989], Section 2, pp. 337–339): whenever `α` is injective
on `S : Finset ι` and `k ≤ S.card`, `reedSolomonErasureDecode α k S` recovers `msg : Fin k → F`
from its `reedSolomonEncode α k msg` values on `S`. -/
theorem reedSolomonErasureDecode_reedSolomonEncode_eq {α : ι → F} {k : ℕ} {S : Finset ι}
    (hInj : Set.InjOn α S) (hS : k ≤ S.card) (msg : Fin k → F) :
    reedSolomonErasureDecode α k S (fun i => reedSolomonEncode α k msg i) = msg := by
  classical
  set p : F[X] := ((degreeLTEquiv F k).symm msg : F[X])
  have hdeg : p.degree < (Finset.univ : Finset S).card := by
    rw [card_univ, Fintype.card_coe]
    exact lt_of_lt_of_le (mem_degreeLT.1 ((degreeLTEquiv F k).symm msg).property)
      (by exact_mod_cast hS)
  have hinterp :
      Lagrange.interpolate Finset.univ (fun i : S => α i) (fun i => p.eval (α i)) = p :=
    (Lagrange.eq_interpolate hInj.injective.injOn hdeg).symm
  rw [reedSolomonErasureDecode_apply]
  simp_rw [reedSolomonEncode_apply]
  rw [hinterp]
  exact (degreeLTEquiv F k).apply_symm_apply msg

variable [Fintype ι] [DecidableEq F]

/-- A nonzero polynomial vanishes at no more of the distinct points `α i` than its degree. -/
theorem card_filter_eval_eq_zero_le (hα : Function.Injective α) {p : F[X]} (hp : p ≠ 0) :
    #{i | p.eval (α i) = 0} ≤ p.natDegree :=
  Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hp hα.injOn fun _ hi => (mem_filter.1 hi).2

/-- Two distinct polynomials of `natDegree` at most `d` agree at no more than `d` of the distinct
points `α i`. -/
theorem card_filter_eval_eq_eval_le (hα : Function.Injective α) {d : ℕ} {P Q : F[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hne : P ≠ Q) :
    #{i | P.eval (α i) = Q.eval (α i)} ≤ d := by
  have hsub : #{i | P.eval (α i) = Q.eval (α i)} = #{i | (P - Q).eval (α i) = 0} := by
    congr 1
    ext
    simp [sub_eq_zero]
  exact hsub ▸ (card_filter_eval_eq_zero_le hα (sub_ne_zero.2 hne)).trans (by nat_degree)

/-- With distinct points, a nonzero codeword of the Reed–Solomon code with degree bound `k` has
weight at least `n - k + 1`. -/
theorem le_hammingNorm_of_mem_reedSolomon (hα : Function.Injective α) {w : ι → F}
    (hw : w ∈ reedSolomon α k) (hw0 : w ≠ 0) : Fintype.card ι - k + 1 ≤ hammingNorm w := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hw
  have hp0 : p ≠ 0 := fun hp0 => hw0 (hp0 ▸ funext fun _ => eval_zero)
  have := (natDegree_lt_iff_degree_lt hp0).2 hp
  have := card_filter_eval_eq_zero_le hα hp0
  have : #{i | p.eval (α i) = 0} + hammingNorm (fun i => p.eval (α i)) = Fintype.card ι := by
    rw [hammingNorm, ← card_univ]
    exact card_filter_add_card_filter_not _
  have := hammingNorm_pos_iff.2 hw0
  omega

/-- With distinct points, the Reed–Solomon code with degree bound `k` has minimum distance at
least `n - k + 1`. -/
theorem le_minDist_reedSolomon (hα : Function.Injective α) (k : ℕ) :
    ((Fintype.card ι - k + 1 : ℕ) : ℕ∞) ≤ minDist (reedSolomon α k : Set (ι → F)) :=
  (le_minDist_iff_hammingNorm _).2 fun _ hw hw0 =>
    Nat.cast_le.2 (le_hammingNorm_of_mem_reedSolomon hα hw hw0)

/-- **The distance of Reed–Solomon codes.** With distinct points, the Reed–Solomon code with
degree bound `1 ≤ k ≤ n` has minimum distance exactly `n - k + 1`. -/
theorem minDist_reedSolomon (hα : Function.Injective α) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card ι) :
    minDist (reedSolomon α k : Set (ι → F)) = (Fintype.card ι - k + 1 : ℕ) := by
  classical
  refine le_antisymm ?_ (le_minDist_reedSolomon hα k)
  -- the polynomial vanishing exactly at `k - 1` of the points
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := k - 1)
    (by rw [card_univ]; omega)
  have hw : (fun i => (Lagrange.nodal S α).eval (α i)) ∈ reedSolomon α k :=
    eval_mem_reedSolomon α <| (Lagrange.degree_nodal.trans (congrArg Nat.cast hS)).trans_lt
      (by exact_mod_cast (by omega : k - 1 < k))
  have hnorm : hammingNorm (fun i => (Lagrange.nodal S α).eval (α i)) = Fintype.card ι - k + 1 := by
    have hne : ({i | (Lagrange.nodal S α).eval (α i) ≠ 0} : Finset ι) = univ \ S := by
      ext i
      simp [Lagrange.eval_nodal_eq_zero_iff, hα.eq_iff]
    rw [hammingNorm, hne, card_univ_sdiff, hS]
    omega
  calc minDist (reedSolomon α k : Set (ι → F))
      ≤ hammingDist (fun i => (Lagrange.nodal S α).eval (α i)) 0 :=
        minDist_le_hammingDist hw (Submodule.zero_mem _) (hammingNorm_pos_iff.1 (by omega))
    _ = (Fintype.card ι - k + 1 : ℕ) := by rw [hammingDist_zero_right, hnorm]

/-- **Unique decoding for Reed–Solomon codes.** With distinct points, inside the unique-decoding
radius `2 * e + k ≤ n`, a word is within Hamming distance `e` of at most one codeword. -/
theorem eq_of_hammingDist_le_reedSolomon (hα : Function.Injective α) {e : ℕ}
    (huniq : 2 * e + k ≤ Fintype.card ι) {f c₁ c₂ : ι → F}
    (hc₁ : c₁ ∈ reedSolomon α k) (hc₂ : c₂ ∈ reedSolomon α k)
    (hd₁ : hammingDist f c₁ ≤ e) (hd₂ : hammingDist f c₂ ≤ e) :
    c₁ = c₂ :=
  eq_of_hammingDist_le_of_two_mul_lt_minDist
    (lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * e < Fintype.card ι - k + 1))
      (le_minDist_reedSolomon hα k))
    hc₁ hc₂ (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm])

/-- Let `w` and its coordinatewise multiple by a polynomial `g` be close to codewords
`u` and `v` below cutoff `k`. If their combined Hamming error is at most the block length
minus `k + g.natDegree`, then `u` is already below cutoff `k - g.natDegree`. The multiplier
may vanish at evaluation points.

This is the algebraic step from the proof of Proposition 6.14 of [BenSassonSudan2008], §6.5,
pp. 594–595. For the paper's inclusive bounds `d' < d`, take `k = d + 1` and `g = X ^ (d - d')`.
The bound here counts absolute symbol errors and admits any polynomial multiplier. -/
theorem mem_reedSolomon_of_close_mul_eval (hα : Function.Injective α) {g : F[X]}
    {w u v : ι → F} (hu : u ∈ reedSolomon α k) (hv : v ∈ reedSolomon α k)
    (hsize : hammingDist w u + hammingDist (fun i => g.eval (α i) * w i) v +
      (k + g.natDegree) ≤ Fintype.card ι) :
    u ∈ reedSolomon α (k - g.natDegree) := by
  by_cases hg : g = 0
  · simpa only [hg, natDegree_zero, Nat.sub_zero] using hu
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_reedSolomon.mp hv
  by_cases hp0 : p = 0
  · exact eval_mem_reedSolomon α (by simp [hp0])
  let agree := Finset.univ.filter fun i => (g * p).eval (α i) = q.eval (α i)
  have hdist : hammingDist (fun i => (g * p).eval (α i)) (fun i => q.eval (α i)) ≤
      hammingDist w (fun i => p.eval (α i)) +
        hammingDist (fun i => g.eval (α i) * w i) (fun i => q.eval (α i)) := by
    simp only [eval_mul]
    exact (hammingDist_triangle_left _ _ (fun i => g.eval (α i) * w i)).trans
      (Nat.add_le_add_right (hammingDist_comp_le_hammingDist fun i z => g.eval (α i) * z) _)
  have hcard := card_filter_eq_add_hammingDist
    (fun i => (g * p).eval (α i)) (fun i => q.eval (α i))
  change agree.card + _ = _ at hcard
  have hagree : k + g.natDegree ≤ agree.card := by omega
  have hpn := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have heq : g * p = q := eq_of_degrees_lt_of_eval_index_eq agree hα.injOn (by nat_degree)
    (by nat_degree) (fun i hi => (Finset.mem_filter.mp hi).2)
  have hqNat := (natDegree_lt_iff_degree_lt (heq ▸ mul_ne_zero hg hp0)).mpr hq
  have hdeg := natDegree_mul hg hp0
  rw [heq] at hdeg
  exact eval_mem_reedSolomon α ((natDegree_lt_iff_degree_lt hp0).mp (by omega))

omit [DecidableEq F] in
/-- With distinct points, the Reed–Solomon code with degree bound `k ≤ n` has dimension `k`. -/
theorem finrank_reedSolomon (hα : Function.Injective α) (hkn : k ≤ Fintype.card ι) :
    Module.finrank F (reedSolomon α k) = k := by
  have hinj : Function.Injective (reedSolomonEncode α k) :=
    Function.HasLeftInverse.injective
      ⟨fun w => reedSolomonErasureDecode α k univ fun i => w i,
        reedSolomonErasureDecode_reedSolomonEncode_eq hα.injOn ((card_univ (α := ι)).symm ▸ hkn)⟩
  rw [← range_reedSolomonEncode α k, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end Cslib.Code
