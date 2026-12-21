/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Selector
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
import CslibFrontier.Computability.Circuit.Arithmetic.BalancedCuts
import CslibFrontier.Computability.Circuit.Arithmetic.Dictionary
import Mathlib.Algebra.Polynomial.Roots
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Vandermonde minor tables from the incidence-graph 2-CNF

Every Vandermonde minor table on `d` bits, at distinct parameters, is a scalar specialization of
the multilinear representative of the incidence-graph 2-CNF on `2 d + 1` vertices, up to a nonzero
scalar [Anonymous, Corollary 8][Anonymous2026MonotoneCNF].

The specialization is a spin sum (`Cslib.Circuits.IncidenceCNF.spinSum`) on `d` *column* vertices
and `d` *selector* vertices, one for each level `l ∈ {0, …, d}` other than `d / 2`
(`Cslib.Circuits.IncidenceCNF.selLevel`). The edge between columns `i < j` has weight `v j - v i`,
so the columns marked by `x` contribute the product of `v j - v i` over the marked pairs, which is
the Vandermonde minor on the columns of `x` (`Matrix.minorTable_rectVandermonde`). The selector of
level `l` is joined to every column with weight `ρ` and has weights `γ` and `-γ ρ ^ l`; summing it
out gives `γ (ρ ^ |x| - ρ ^ l)`, which vanishes exactly on the layer `|x| = l` when the powers of
`ρ` are distinct (Lemma 7 of the manuscript, the exact selector, for the form `|x|`). So the spin
sum is a multiple of the minor table (`Cslib.Circuits.IncidenceCNF.vdmSpinSum_eq`), and with a pin
it is a specialization of `P` on `d + d + 1` vertices
(`Cslib.Circuits.IncidenceCNF.eval_P_vdmPoint`). Over an infinite field the scalars can be chosen
so that the multiple is nonzero (`Cslib.Circuits.IncidenceCNF.exists_eval_P_vdmPoint`).

## Main results

* `Matrix.minorTable_rectVandermonde`: a Vandermonde minor table is a product over the marked
  pairs.
* `Cslib.Circuits.IncidenceCNF.vdmSpinSum_eq`: the spin sum is a multiple of the minor table.
* `Cslib.Circuits.IncidenceCNF.exists_eval_P_vdmPoint`: Corollary 8, every Vandermonde minor table
  is a nonzero multiple of a scalar specialization of `P` on `2 d + 1` vertices.
* `Cslib.Circuits.IncidenceCNF.exists_vandermondeCutRepresentable`: Corollary 8 with Lemma 10, one
  list of cuts for every Vandermonde minor table.
* `Cslib.Circuits.IncidenceCNF.exists_vandermondeDictionaryRepresentable`: Corollary 8 with the
  dictionary lemma, one dictionary for every Vandermonde minor table.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Lemma 7, Corollary 8, Lemma 10 and Section 7.1][Anonymous2026MonotoneCNF]
-/

public section

open MvPolynomial Finset
open Cslib.ForMathlib.MvPolynomial (C_mem_restrictDegree X_mem_restrictDegree)

namespace Matrix

variable {K : Type*} [CommRing K] {d : ℕ}

/-- **A Vandermonde minor table is a product over the marked pairs.** On the middle layer the minor
of `(rectVandermonde v 1 (d / 2))ᵀ` on the columns of `x` is the product of `v j - v i` over the
marked pairs `i < j`. -/
theorem minorTable_rectVandermonde (v : Fin d → K) (x : Fin d → Bool)
    (hx : (univ.filter fun i => x i = true).card = d / 2) :
    (rectVandermonde v 1 (d / 2)).transpose.minorTable x =
      ∏ q : {q : Fin d × Fin d // q.1 < q.2},
        if x q.val.1 = true ∧ x q.val.2 = true then v q.val.2 - v q.val.1 else 1 := by
  set s := univ.filter fun i => x i = true
  set f := s.orderEmbOfFin hx
  have hsub : (rectVandermonde v 1 (d / 2)).transpose.submatrix id f =
      (vandermonde (v ∘ f)).transpose := by
    ext r c
    simp [rectVandermonde, vandermonde]
  have hmem (c : Fin (d / 2)) : x (f c) = true := by
    have := s.orderEmbOfFin_mem hx c
    simp only [s, mem_filter, mem_univ, true_and] at this
    exact this
  rw [minorTable_eq_det _ f hmem hx, hsub, det_transpose, det_vandermonde, prod_sigma', prod_ite,
    prod_const_one, mul_one]
  refine prod_bij (fun p hp => ⟨(f p.1, f p.2), f.strictMono (mem_Ioi.mp (mem_sigma.mp hp).2)⟩)
    (fun p _ => ?_) (fun p _ p' _ h => ?_) (fun q hq => ?_) fun p _ => rfl
  · simp [hmem]
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Sigma.ext (f.injective h.1) (heq_of_eq (f.injective h.2))
  · simp only [mem_filter, mem_univ, true_and] at hq
    have hr (a : Fin d) (ha : x a = true) : ∃ i, f i = a := by
      have : a ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin]; simpa [s] using ha
      exact this
    obtain ⟨i, hi⟩ := hr _ hq.1
    obtain ⟨j, hj⟩ := hr _ hq.2
    have hij : i < j := f.lt_iff_lt.mp (hi ▸ hj ▸ q.property)
    exact ⟨⟨i, j⟩, by simp [hij], Subtype.ext (Prod.ext hi hj)⟩

end Matrix

namespace Cslib.Circuits.IncidenceCNF

variable {K : Type*} [Field K] {d : ℕ}

/-- The pairs of columns `i < j`. -/
abbrev ColPair (d : ℕ) := {q : Fin d × Fin d // q.1 < q.2}

/-- The edge between the columns of a pair. -/
@[expose] def colEdge (q : ColPair d) : Edge (Fin d) :=
  ⟨s(q.val.1, q.val.2), by simpa using q.property.ne⟩

theorem colEdge_injective : Function.Injective (colEdge (d := d)) := by
  intro q q' h
  have h' := congrArg Subtype.val h
  simp only [colEdge, Sym2.eq_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exact absurd (h1 ▸ h2 ▸ q'.property) (lt_asymm q.property)

theorem inside_colEdge_iff (x : Fin d → Bool) (q : ColPair d) :
    Inside x (colEdge q) ↔ x q.val.1 = true ∧ x q.val.2 = true := by
  simp only [colEdge, Inside, Sym2.mem_iff]
  exact ⟨fun h => ⟨h _ (.inl rfl), h _ (.inr rfl)⟩,
    fun h c hc => by rcases hc with rfl | rfl; exacts [h.1, h.2]⟩

/-- The level of selector `j`: the levels `0, …, d` other than `d / 2`, in order. -/
@[expose] def selLevel (d : ℕ) (j : Fin d) : ℕ :=
  ((⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ : Fin (d + 1)).succAbove j : ℕ)

theorem selLevel_le (j : Fin d) : selLevel d j ≤ d :=
  Nat.le_of_lt_succ (Fin.is_lt _)

theorem selLevel_ne (j : Fin d) : selLevel d j ≠ d / 2 :=
  fun h => Fin.succAbove_ne _ j (Fin.ext h)

/-- Every level other than `d / 2` has a selector. -/
theorem exists_selLevel_eq {m : ℕ} (hm : m ≤ d) (h : m ≠ d / 2) : ∃ j, selLevel d j = m := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (d + 1)))
    (y := ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩) fun h' => h (congrArg Fin.val h')
  exact ⟨j, congrArg Fin.val hj⟩

/-- The unmarked weight of selector `j`: `-γ ρ ^ l` at its level `l`. -/
@[expose] def selOut (d : ℕ) (γ ρ : K) (j : Fin d) : K := -γ * ρ ^ selLevel d j

/-- The constant of the realization: the product of `γ (ρ ^ (d / 2) - ρ ^ l)` over the levels
`l ≠ d / 2`. -/
@[expose] noncomputable def selConst (d : ℕ) (γ ρ : K) : K :=
  ∏ j : Fin d, (selOut d γ ρ j + γ * ρ ^ (d / 2))

/-- The constant of the realization is nonzero when `γ ≠ 0` and the powers `ρ ^ 0, …, ρ ^ d` are
distinct. -/
theorem selConst_ne_zero {γ ρ : K} (hγ : γ ≠ 0)
    (hρ : ∀ i j : ℕ, i ≤ d → j ≤ d → ρ ^ i = ρ ^ j → i = j) : selConst d γ ρ ≠ 0 :=
  prod_offTarget_ne_zero univ (fun j => ρ ^ selLevel d j) hγ fun j _ h =>
    selLevel_ne j (hρ _ _ (selLevel_le j) (Nat.div_le_self d 2) h)

/-- **The Vandermonde spin sum.** With column weights `x i` and `1 - x i` at a Boolean point,
column edges `v j - v i`, selector weights `γ` and `selOut d γ ρ`, and the selectors joined to every
column with weight `ρ`, the spin sum is `selConst d γ ρ` times the minor table of
`(rectVandermonde v 1 (d / 2))ᵀ`. -/
theorem vdmSpinSum_eq (v : Fin d → K) (γ ρ : K) (x : Fin d → Bool) :
    spinSum (Sum.elim (fun i => BitString.bitVal K (x i)) fun _ => γ)
        (Sum.elim (fun i => 1 - BitString.bitVal K (x i)) (selOut d γ ρ)) (splitEdge colEdge)
        (Sum.elim (fun q => v q.val.2 - v q.val.1) fun _ => ρ) =
      selConst d γ ρ * (Matrix.rectVandermonde v 1 (d / 2)).transpose.minorTable x := by
  classical
  refine (spinSum_sum _ _ _ _ colEdge _ fun _ _ => ρ).trans ?_
  rw [Fintype.sum_eq_single x fun y hy => ?_]
  · -- the column point is `x`
    have hcol : (∏ a, if x a = true then BitString.bitVal K (x a)
        else 1 - BitString.bitVal K (x a)) = 1 :=
      prod_eq_one fun a _ => by cases x a <;> simp
    have hpow : (∏ a, if x a = true then ρ else 1) = ρ ^ (univ.filter fun i => x i = true).card :=
      by rw [prod_ite, prod_const, prod_const_one, mul_one]
    simp only [hcol, one_mul, hpow]
    set m := (univ.filter fun i => x i = true).card
    by_cases hm : m = d / 2
    · rw [Matrix.minorTable_rectVandermonde v x hm, selConst, hm, mul_comm]
      congr 1
      exact prod_congr rfl fun q _ => by
        congr 1
        exact propext (inside_colEdge_iff x q)
    · rw [Matrix.minorTable_of_card_ne _ hm, mul_zero]
      have hmd : m ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin d)
      obtain ⟨j, hj⟩ := exists_selLevel_eq hmd hm
      exact mul_eq_zero_of_right _ (prod_offTarget_eq_zero univ γ (ρ ^ m)
        (fun j => ρ ^ selLevel d j) (mem_univ j) (by rw [hj]))
  · -- every other column point vanishes
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hy
    refine mul_eq_zero_of_left (mul_eq_zero_of_left (prod_eq_zero (mem_univ a) ?_) _) _
    cases hya : y a <;> cases hxa : x a <;> simp_all

/-! ### The point of `P` -/

/-- The vertices of the realization: a pin, `d` columns and `d` selectors. -/
abbrev VdmV (d : ℕ) := Option (Fin d ⊕ Fin d)

/-- The realization has `2 d + 1` vertices, as in Corollary 8. -/
theorem card_vdmV (d : ℕ) : Fintype.card (VdmV d) = 2 * d + 1 := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; ring

/-- The pin-edge value of selector `j`: `-γ ρ ^ l / (1 - γ)` at its level `l`. -/
@[expose] noncomputable def selPin (d : ℕ) (γ ρ : K) (j : Fin d) : K :=
  -γ * ρ ^ selLevel d j / (1 - γ)

/-- The values of the edges of the realization: `(v j - v i)⁻¹` on column edges and `ρ⁻¹` on the
edges from selectors to columns. -/
@[expose] noncomputable def vdmEdgeVal (v : Fin d → K) (ρ : K) :
    ColPair d ⊕ (Fin d × Fin d) → K :=
  Sum.elim (fun q => (v q.val.2 - v q.val.1)⁻¹) fun _ => ρ⁻¹

/-- The constant of the realization. -/
@[expose] noncomputable def vdmConst (v : Fin d → K) (γ ρ : K) : K :=
  (∏ p, vdmEdgeVal v ρ p) * selConst d γ ρ

/-- The point of `P` on `VdmV d` with column values `xs`, over a `K`-algebra `S`. -/
@[expose] noncomputable def vdmPoint (S : Type*) [CommRing S] [Algebra K S] (v : Fin d → K)
    (γ ρ : K) (xs : Fin d → S) : Var (VdmV d) → S :=
  spinPoint (Sum.elim xs fun _ => algebraMap K S γ)
    (Sum.elim (fun _ => 1) fun j => algebraMap K S (selPin d γ ρ j)) (splitEdge colEdge)
    fun p => algebraMap K S (vdmEdgeVal v ρ p)

/-- The point commutes with algebra homomorphisms applied to the column values. -/
theorem vdmPoint_map {S S' : Type*} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') (v : Fin d → K) (γ ρ : K) (xs : Fin d → S) (y : Var (VdmV d)) :
    φ (vdmPoint S v γ ρ xs y) = vdmPoint S' v γ ρ (fun i => φ (xs i)) y := by
  rcases y with (_ | (i | j)) | f
  · simp [vdmPoint, spinPoint]
  · simp [vdmPoint, spinPoint]
  · simp [vdmPoint, spinPoint]
  · simp only [vdmPoint, spinPoint]
    rw [Function.apply_extend φ]
    congr 1
    · funext q
      rcases q with p | (i | j) <;> simp
    · funext; simp

/-- At a column point of `K`, every value of the point that is not a column value is a
constant. -/
theorem vdmPoint_cases {S : Type*} [CommRing S] [Algebra K S] (v : Fin d → K) (γ ρ : K)
    (xs : Fin d → S) (y : Var (VdmV d)) :
    (∃ i, y = .inl (some (.inl i)) ∧ vdmPoint S v γ ρ xs y = xs i) ∨
      ∃ c : K, vdmPoint S v γ ρ xs y = algebraMap K S c := by
  rcases y with (_ | (i | j)) | f
  · exact .inr ⟨1, by simp [vdmPoint, spinPoint]⟩
  · exact .inl ⟨i, rfl, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · right
    by_cases h : ∃ q, spinEdge (splitEdge colEdge) q = f
    · obtain ⟨q, rfl⟩ := h
      simp only [vdmPoint, spinPoint, (spinEdge_injective (splitEdge_injective
        colEdge_injective)).extend_apply]
      rcases q with p | (i | j)
      · exact ⟨_, rfl⟩
      · exact ⟨1, by simp⟩
      · exact ⟨_, rfl⟩
    · exact ⟨1, by simp [vdmPoint, spinPoint, Function.extend_apply' _ _ _ h]⟩

/-- **The realization of a Vandermonde minor table.** At the point with Boolean column values `x`,
`P` on `VdmV d` is `vdmConst v γ ρ` times the minor table of `(rectVandermonde v 1 (d / 2))ᵀ`, for
distinct parameters `v`, `γ ≠ 1` and `ρ ≠ 0`. The multiple is nonzero for suitable scalars
(`vdmConst_ne_zero`, `exists_eval_P_vdmPoint`). -/
theorem eval_P_vdmPoint {v : Fin d → K} (hv : Function.Injective v) {γ ρ : K} (hγ : γ ≠ 1)
    (hρ : ρ ≠ 0) (x : Fin d → Bool) :
    eval (vdmPoint K v γ ρ (BitString.bitPoint x)) (P (VdmV d) K) =
      vdmConst v γ ρ * (Matrix.rectVandermonde v 1 (d / 2)).transpose.minorTable x := by
  have hu : ∀ p, vdmEdgeVal v ρ p * Sum.elim (fun q => v q.val.2 - v q.val.1) (fun _ => ρ) p = 1 :=
    by
    rintro (q | q)
    · exact inv_mul_cancel₀ (sub_ne_zero.mpr (hv.ne q.property.ne'))
    · exact inv_mul_cancel₀ hρ
  simp only [vdmPoint, Algebra.algebraMap_self_apply]
  rw [eval_P_spinPoint _ _ (splitEdge_injective colEdge_injective) _ _ hu, vdmConst, mul_assoc,
    ← vdmSpinSum_eq v γ ρ x]
  congr 2
  ext (i | j)
  · simp [BitString.bitPoint]
  · have h1 : (1 : K) - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
    simp only [Sum.elim_inr, selPin, selOut]
    field_simp

/-- The constant of the realization is nonzero. -/
theorem vdmConst_ne_zero {v : Fin d → K} (hv : Function.Injective v) {γ ρ : K} (hγ : γ ≠ 0)
    (hρ0 : ρ ≠ 0) (hρ : ∀ i j : ℕ, i ≤ d → j ≤ d → ρ ^ i = ρ ^ j → i = j) :
    vdmConst v γ ρ ≠ 0 := by
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun p _ => ?_) (selConst_ne_zero hγ hρ)
  rcases p with q | q
  · exact inv_ne_zero (sub_ne_zero.mpr (hv.ne q.property.ne'))
  · exact inv_ne_zero hρ0

/-- An infinite field has scalars for the selectors: `γ ∉ {0, 1}` and `ρ` with distinct powers
`ρ ^ 0, …, ρ ^ d`. -/
theorem exists_selector_scalars (K : Type*) [Field K] [Infinite K] (d : ℕ) :
    ∃ γ ρ : K, γ ≠ 0 ∧ γ ≠ 1 ∧ ρ ≠ 0 ∧ ∀ i j : ℕ, i ≤ d → j ≤ d → ρ ^ i = ρ ^ j → i = j := by
  classical
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  obtain ⟨ρ, hρ⟩ := Infinite.exists_notMem_finset
    (insert 0 ((Finset.Icc 1 d).biUnion fun m => (Polynomial.nthRoots m (1 : K)).toFinset))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Multiset.mem_toFinset,
    not_or, not_exists, not_and] at hρ
  refine ⟨γ, ρ, hγ.1, hγ.2, hρ.1, ?_⟩
  have key (i j : ℕ) (hij : i < j) (hj : j ≤ d) (h : ρ ^ i = ρ ^ j) : False := by
    have hpow : ρ ^ (j - i) = 1 := by
      have : ρ ^ i * ρ ^ (j - i) = ρ ^ i * 1 := by rw [← pow_add, Nat.add_sub_cancel' hij.le, h,
        mul_one]
      exact mul_left_cancel₀ (pow_ne_zero _ hρ.1) this
    exact hρ.2 (j - i) ⟨by omega, by omega⟩ ((Polynomial.mem_nthRoots (by omega)).mpr hpow)
  intro i j hi hj h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (key i j hij hj h).elim
  · rfl
  · exact (key j i hij hi h.symm).elim

/-- **Every Vandermonde minor table from the incidence-graph 2-CNF**
[Anonymous, Corollary 8][Anonymous2026MonotoneCNF]. Over an infinite field, for distinct parameters
`v`, the minor table of `(rectVandermonde v 1 (d / 2))ᵀ` is, at every Boolean point, a fixed nonzero
multiple of a scalar specialization of `P` on the `2 d + 1` vertices `VdmV d`. -/
theorem exists_eval_P_vdmPoint [Infinite K] {v : Fin d → K} (hv : Function.Injective v) :
    ∃ γ ρ : K, vdmConst v γ ρ ≠ 0 ∧ ∀ x : Fin d → Bool,
      eval (vdmPoint K v γ ρ (BitString.bitPoint x)) (P (VdmV d) K) =
        vdmConst v γ ρ * (Matrix.rectVandermonde v 1 (d / 2)).transpose.minorTable x := by
  obtain ⟨γ, ρ, hγ0, hγ1, hρ0, hρ⟩ := exists_selector_scalars K d
  exact ⟨γ, ρ, vdmConst_ne_zero hv hγ0 hρ0 hρ, eval_P_vdmPoint hv hγ1 hρ0⟩

/-! ### Cuts and dictionaries from a syntactically multilinear circuit -/

/-- At the Boolean points, a polynomial depends only on its variables. -/
private theorem dependsOn_eval_bitPoint {τ : Type*} {p : MvPolynomial τ K} {U : Set τ}
    (h : ↑p.vars ⊆ U) : DependsOn (fun x : τ → Bool => eval (BitString.bitPoint x) p) U := by
  intro x y hxy
  exact eval₂Hom_congr' rfl (fun i hi _ => by simp [BitString.bitPoint, hxy i (h hi)]) rfl

/-- A circuit over `F` computing the multilinear representative of the incidence-graph 2-CNF, read
through `e`, evaluates at every point of an `F`-algebra to `P` at that point. -/
theorem eval_of_computesMultilinear {F : Type*} [Field F] {W : Type*} [Fintype W]
    [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W) {c : Circuit (arithSignature F) N 1}
    (hc : c.ComputesMultilinear fun z => H W (z ∘ e.symm)) {S : Type*} [CommRing S] [Algebra F S]
    (z : Fin N → S) :
    c.eval (arithInterpretationWith F (algebraMap F S)) z 0 = aeval (z ∘ e.symm) (P W F) := by
  have h1 := Circuit.map_eval_arith (aeval z : MvPolynomial (Fin N) F →ₐ[F] S).toRingHom c C X 0
  have hC : ((aeval z : MvPolynomial (Fin N) F →ₐ[F] S).toRingHom ∘ C) = algebraMap F S := by
    funext a; simp
  have hX : ((aeval z : MvPolynomial (Fin N) F →ₐ[F] S).toRingHom ∘ X) = z := by
    funext i; simp
  rw [hC, hX] at h1
  rw [← h1]
  change aeval z (c.eval (arithInterpretationWith F C) X 0) = _
  rw [hc, P, ← BitString.rename_multilinearExtension e.symm (fun y => BitString.bitVal F (H W y)),
    aeval_rename]

/-- The column variables of the inputs: input `j` carries column `i` when it reads the vertex bit
of column `i` through `e` and `g`. -/
private def colVars {W : Type*} [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W) (g : VdmV d ↪ W)
    (j : Fin N) : Finset (Fin d) :=
  univ.filter fun i => e j = .inl (g (some (.inl i)))

private theorem mem_colVars {W : Type*} [DecidableEq W] {N : ℕ} {e : Fin N ≃ Var W}
    {g : VdmV d ↪ W} {j : Fin N} {i : Fin d} :
    i ∈ colVars e g j ↔ e j = .inl (g (some (.inl i))) := by
  simp [colVars]

private theorem colVars_disjoint {W : Type*} [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W)
    (g : VdmV d ↪ W) :
    Pairwise fun j j' => Disjoint (colVars e g j) (colVars e g j') :=
  fun j j' hjj' => Finset.disjoint_left.mpr fun i hi hi' => hjj' (e.injective (by
    rw [mem_colVars.mp hi, mem_colVars.mp hi']))

private theorem card_colVars_le_one {W : Type*} [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W)
    (g : VdmV d ↪ W) (j : Fin N) : (colVars e g j).card ≤ 1 :=
  Finset.card_le_one.mpr fun i hi i' hi' => by
    have h := (mem_colVars.mp hi).symm.trans (mem_colVars.mp hi')
    simpa using g.injective (Sum.inl_injective h)

/-- **The specialization realizing a Vandermonde minor table.** The inputs of a circuit computing
the multilinear representative of the incidence-graph 2-CNF specialize to column variables or
constants, so that at every Boolean point the circuit computes `vdmConst v γ ρ` times the minor
table. -/
private theorem exists_vdmInputs {F : Type*} [Field F] [Algebra F K] {W : Type*} [Fintype W]
    [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W) {c : Circuit (arithSignature F) N 1}
    (hf : c.ComputesMultilinear fun z => H W (z ∘ e.symm)) (g : VdmV d ↪ W) {v : Fin d → K}
    (hv : Function.Injective v) {γ ρ : K} (hγ1 : γ ≠ 1) (hρ0 : ρ ≠ 0) :
    ∃ ρp : Fin N → MvPolynomial (Fin d) K, (∀ j, (ρp j).vars ⊆ colVars e g j) ∧
      (∀ j, ρp j ∈ restrictDegree (Fin d) K 1) ∧ ∀ x : Fin d → Bool,
        eval (BitString.bitPoint x) (c.eval (arithInterpretationWith F (C ∘ algebraMap F K)) ρp 0) =
          vdmConst v γ ρ * (Matrix.rectVandermonde v 1 (d / 2)).transpose.minorTable x := by
  classical
  set ρp : Fin N → MvPolynomial (Fin d) K :=
    fun j => aeval (vdmPoint (MvPolynomial (Fin d) K) v γ ρ X) (restrict F g (e j))
  -- The specialized inputs are column variables or constants.
  have hcases (j : Fin N) : (∃ i, i ∈ colVars e g j ∧ ρp j = X i) ∨ ∃ c : K, ρp j = C c := by
    rcases hej : e j with w | f
    · by_cases h : ∃ u, g u = w
      · obtain ⟨u, rfl⟩ := h
        have : ρp j = vdmPoint (MvPolynomial (Fin d) K) v γ ρ X (.inl u) := by
          simp only [ρp, hej, restrict_inl, aeval_X]
        rcases vdmPoint_cases v γ ρ (X : Fin d → MvPolynomial (Fin d) K) (.inl u) with
          ⟨i, hi, hx⟩ | ⟨c', hc'⟩
        · left
          refine ⟨i, mem_colVars.mpr ?_, this.trans hx⟩
          simp only [Sum.inl.injEq] at hi
          rw [hej, hi]
        · exact .inr ⟨c', this.trans hc'⟩
      · exact .inr ⟨1, by simp [ρp, hej, restrict_inl_of_notMem g h]⟩
    · by_cases h : ∃ f', Edge.map g f' = f
      · obtain ⟨f', rfl⟩ := h
        have : ρp j = vdmPoint (MvPolynomial (Fin d) K) v γ ρ X (.inr f') := by
          simp only [ρp, hej, restrict_inr, aeval_X]
        rcases vdmPoint_cases v γ ρ (X : Fin d → MvPolynomial (Fin d) K) (.inr f') with
          ⟨i, hi, -⟩ | ⟨c', hc'⟩
        · exact absurd hi (by simp)
        · exact .inr ⟨c', this.trans hc'⟩
      · exact .inr ⟨1, by simp [ρp, hej, restrict_inr_of_notMem g h]⟩
  refine ⟨ρp, fun j => ?_, fun j => ?_, fun x => ?_⟩
  · rcases hcases j with ⟨i, hi, hx⟩ | ⟨c', hc'⟩
    · rw [hx, vars_X, Finset.singleton_subset_iff]; exact hi
    · rw [hc', vars_C]; exact Finset.empty_subset _
  · rcases hcases j with ⟨i, -, hx⟩ | ⟨c', hc'⟩
    · rw [hx]; exact X_mem_restrictDegree le_rfl i
    · rw [hc']; exact C_mem_restrictDegree 1 c'
  -- Evaluate at the Boolean point.
  have hpt : ((fun j => eval (BitString.bitPoint x) (ρp j)) ∘ e.symm) =
      fun y => aeval (vdmPoint K v γ ρ (BitString.bitPoint x)) (restrict F g y) := by
    funext y
    simp only [Function.comp_apply, ρp, Equiv.apply_symm_apply]
    have hcomp := congrArg (fun φ => φ (restrict F g y))
      (MvPolynomial.comp_aeval (f := vdmPoint (MvPolynomial (Fin d) K) v γ ρ X)
        ((aeval (BitString.bitPoint x : Fin d → K)).restrictScalars F))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hcomp
    rw [← coe_aeval_eq_eval]
    refine hcomp.trans ?_
    congr 2
    funext y'
    rw [vdmPoint_map]
    simp
  rw [Circuit.eval_eval, eval_of_computesMultilinear e hf, hpt,
    ← MvPolynomial.comp_aeval_apply (restrict F g)
      (aeval (vdmPoint K v γ ρ (BitString.bitPoint x))), aeval_restrict_P, aeval_def,
    eval₂_eq_eval_map, map_P, eval_P_vdmPoint hv hγ1 hρ0 x]

/-- Over an infinite field, every Vandermonde minor table is a multiple of the circuit at a
specialization of its inputs to column variables or constants. -/
private theorem exists_vdmInputs_minorTable {F : Type*} [Field F] [Algebra F K] [Infinite K]
    {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W)
    {c : Circuit (arithSignature F) N 1} (hf : c.ComputesMultilinear fun z => H W (z ∘ e.symm))
    (g : VdmV d ↪ W) {v : Fin d → K} (hv : Function.Injective v) :
    ∃ ρp : Fin N → MvPolynomial (Fin d) K, (∀ j, (ρp j).vars ⊆ colVars e g j) ∧
      (∀ j, ρp j ∈ restrictDegree (Fin d) K 1) ∧ ∃ a : K, ∀ x : Fin d → Bool,
        (Matrix.rectVandermonde v 1 (d / 2)).transpose.minorTable x =
          a * eval (BitString.bitPoint x)
            (c.eval (arithInterpretationWith F (C ∘ algebraMap F K)) ρp 0) := by
  obtain ⟨γ, ρ, hγ0, hγ1, hρ0, hρ⟩ := exists_selector_scalars K d
  obtain ⟨ρp, hvars, hdeg, hev⟩ := exists_vdmInputs e hf g hv hγ1 hρ0
  refine ⟨ρp, hvars, hdeg, (vdmConst v γ ρ)⁻¹, fun x => ?_⟩
  rw [hev x, ← mul_assoc, inv_mul_cancel₀ (vdmConst_ne_zero hv hγ0 hρ0 hρ), one_mul]

/-- **Cuts for every Vandermonde minor table.** A syntactically multilinear circuit over `F` with
`s` gates computing the multilinear representative of the incidence-graph 2-CNF on a vertex set
containing `VdmV d` has one list of at most `2 s + 1` sets of between `a` and `b` of `d`
coordinates writing every Vandermonde minor table over an infinite `F`-algebra field `K` as a sum
of products across them, for `a ≤ b`, `2 a ≤ b + 2`, `a ≤ d` and `1 ≤ b`. The list is chosen before
the Vandermonde parameters. This is the cut lemma of the manuscript
[Anonymous, Lemma 10][Anonymous2026MonotoneCNF] with Corollary 8, in other conventions. Lemma 10
counts the `s` wires of a binary circuit and gives `L ≤ s + 1`, while `c.size` counts gates, each
with at most two inputs, so `2 c.size + 1` is at least the wire count plus one. Lemma 10's balanced
cuts have between `d / 3` and `2 d / 3` coordinates, which is `a = ⌈d / 3⌉` and
`b = d - ⌈d / 3⌉` here, as in `Cslib.Circuits.NoPortsCutBound`. -/
theorem exists_vandermondeCutRepresentable {F : Type*} [Field F] [Algebra F K] [Infinite K]
    {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W)
    (c : Circuit (arithSignature F) N 1) (hc : c.IsSyntacticallyMultilinear)
    (hf : c.ComputesMultilinear fun z => H W (z ∘ e.symm)) (g : VdmV d ↪ W) {a b : ℕ}
    (hab : a ≤ b) (ha : a ≤ (b + 2) / 2) (had : a ≤ d) (hb : 1 ≤ b) :
    ∃ L ≤ 2 * c.size + 1, VandermondeCutRepresentable K d a b L := by
  obtain ⟨L, cut, hL, hcut, hrep⟩ := c.exists_balanced_cuts (K := K) hc (colVars e g)
    (colVars_disjoint e g) (fun j => (card_colVars_le_one e g j).trans hb) hab ha
    (by simpa using had)
  refine ⟨L, hL, cut, hcut, fun v hv => ?_⟩
  obtain ⟨ρp, hvars, hdeg, a, hev⟩ := exists_vdmInputs_minorTable e hf g hv
  obtain ⟨A, B, hA, hB, hsum⟩ := hrep (algebraMap F K) ρp hvars hdeg
  refine ⟨fun j x => a * eval (BitString.bitPoint x) (A j),
    fun j x => eval (BitString.bitPoint x) (B j),
    fun j x y hxy => congrArg (a * ·) (dependsOn_eval_bitPoint (by exact_mod_cast hA j) hxy),
    fun j =>
      dependsOn_eval_bitPoint fun t ht => Finset.disjoint_left.mp (hB j) ht, fun x => ?_⟩
  rw [hev x, hsum, map_sum, mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]

/-- **One dictionary for every Vandermonde minor table.** A syntactically multilinear circuit over
`F` with `s` gates and `N` inputs computing the multilinear representative of the incidence-graph
2-CNF on a vertex set containing `VdmV d` has one dictionary of at most `(N + s) (s + 1) + d` labels
with sets of between `1` and `t` of the `d` coordinates, and at most
`(2 s + 2) ^ (2 ⌊d / t⌋)` sets of labels, writing every Vandermonde minor table over an infinite
`F`-algebra field `K` as a sum of products of its factors, for `t ≥ 1`. The dictionary is chosen
before the Vandermonde parameters. This is the decomposition of the manuscript
[Anonymous, Section 7.1][Anonymous2026MonotoneCNF], from its dictionary lemma
(`Cslib.Circuits.Circuit.exists_dictionary`) and Corollary 8, with explicit counts: for
`q = log (2 + s + N)` they give `log D = O(q)` and `log L = O((d / t) q)`, as in the manuscript. -/
theorem exists_vandermondeDictionaryRepresentable {F : Type*} [Field F] [Algebra F K]
    [Infinite K] {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W)
    (c : Circuit (arithSignature F) N 1) (hc : c.IsSyntacticallyMultilinear)
    (hf : c.ComputesMultilinear fun z => H W (z ∘ e.symm)) (g : VdmV d ↪ W) {t : ℕ}
    (ht : 0 < t) :
    ∃ D ≤ (N + c.size) * (c.size + 1) + d, ∃ L ≤ (2 * c.size + 2) ^ (2 * (d / t)),
      VandermondeDictionaryRepresentable K d t D L := by
  obtain ⟨D, A, L, term, hD, hL, hA, hterm, hrep⟩ := c.exists_dictionary hc
    (colVars e g) (colVars_disjoint e g) ht fun j => (card_colVars_le_one e g j).trans ht
  rw [Fintype.card_fin] at hD hL
  refine ⟨D, hD, L, hL, A, term, hA, hterm, fun v hv => ?_⟩
  obtain ⟨ρp, hvars, hdeg, a, hev⟩ := exists_vdmInputs_minorTable e hf g hv
  obtain ⟨P, coef, hP, hsum⟩ := hrep K (algebraMap F K) ρp hvars hdeg
  refine ⟨fun f x => eval (BitString.bitPoint x) (P f), fun ℓ => a * coef ℓ,
    fun f => dependsOn_eval_bitPoint (by exact_mod_cast hP f), fun x => ?_⟩
  rw [hev x, hsum, map_sum, mul_sum]
  exact sum_congr rfl fun ℓ _ => by rw [map_mul, eval_C, map_prod, mul_assoc]

end Cslib.Circuits.IncidenceCNF
