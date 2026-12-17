/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Depth-three circuits for elementary symmetric polynomials

This module establishes an unconditional exponential separation between depth-three (`ΣΠΣ`)
arithmetic circuits with product fan-in at most `2 * k` (in particular covering homogeneous ones)
and non-homogeneous depth-three circuits over every sufficiently large field, using the elementary
symmetric polynomials `MvPolynomial.esymm (Fin n) K d`:

1. **All-characteristic polytabloid partial-derivative lower bound
   (`MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm`):**
   Over arbitrary fields, the disjointness matrix of `k`-th order derivatives of `esymm (Fin n) K
   (2 * k)` can drop rank below `choose n k` in positive characteristic (e.g. over `ZMod 2`).
   Nevertheless, for any finite variable set `A` and distinct `a, b ∈ A`,
   `(pderiv a - pderiv b) e_{A, r + 2} = (X b - X a) * e_{A \ {a, b}, r}`.
   Iterating this identity over `k` disjoint pairs `(a_j, b_j)` places the polytabloid
   `∏ j, (X (b_j) - X (a_j))` inside `MvPolynomial.partialDerivatives k (esymm σ R (2 * k))` over
   every commutative ring (`MvPolynomial.esymm_polytabloid_mem_partialDerivatives`). Pairing each
   ballot `k`-subset `S` (counted as `choose n k - choose n (k - 1)` by André's reflection
   principle) with the first `k` elements of `Sᶜ` yields polytabloids whose leading monomial `x^S`
   strictly maximizes the coordinate-index sum, proving linear independence over every field `K` and
   `choose n k - choose n (k - 1) ≤ (partialDerivatives k (esymm (Fin n) K (2 * k))).rank`.
2. **Exponential homogeneous depth-three lower bound
   (`Cslib.Circuits.DepthThree.choose_sub_le_mul_cost_esymm`,
   `Cslib.Circuits.DepthThree.two_pow_pred_le_cost_esymm`):**
   Composing with `Cslib.Circuits.DepthThree.rank_partialDerivatives_le_mul_cost`
   [NisanWigderson1996; Saptharishi2026Survey] proves that every depth-three circuit of product
   fan-in at most `2 * k` computing `esymm (Fin (4 * k)) K (2 * k)` over any field `K` uses at
   least `2 ^ (k - 1)` product gates for every `k ≥ 1`.
3. **Ben-Or's `(n + 1)`-product-gate non-homogeneous upper bound and separation
   (`Cslib.Circuits.DepthThree.exists_cost_le_succ_esymm_benOr`,
   `Cslib.Circuits.DepthThree.esymm_depthThree_separation`):**
   Over any field `K` with at least `n + 1` distinct elements `α : Fin (n + 1) ↪ K`, Lagrange
   interpolation applied to Vieta's identity `∏ i, (t + X i) = ∑ r, esymm r * t ^ (n - r)` yields
   a non-homogeneous depth-three circuit of product fan-in `n` computing `esymm (Fin n) K d` with
   at most `n + 1` product gates (an unpublished observation of Michael Ben-Or; see
   [ShpilkaWigderson2001] and [Saptharishi2026Survey]). Paired with the `2 ^ (k - 1)` lower bound,
   this gives an unconditional exponential separation between depth-three circuits with product
   fan-in at most `2 * k` (in particular covering homogeneous ones) and non-homogeneous depth-three
   circuits.

## Main results

* `MvPolynomial.esymm_polytabloid_mem_partialDerivatives`: every `k`-pair polytabloid lies in the
  `k`-th order partial-derivative span of `esymm σ R (2 * k)` over any commutative ring `R`.
* `MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm`: all-characteristic lower bound
  `n.choose k - n.choose (k - 1) ≤ (partialDerivatives k (esymm (Fin n) K (2 * k))).rank`.
* `Cslib.Circuits.DepthThree.choose_sub_le_mul_cost_esymm`,
  `Cslib.Circuits.DepthThree.two_pow_pred_le_cost_esymm`: all-characteristic exponential lower
  bounds on bounded-fan-in depth-three circuits for `esymm`.
* `Cslib.Circuits.DepthThree.exists_cost_le_succ_esymm_benOr`: Ben-Or's `(n + 1)`-product-gate
  non-homogeneous depth-three upper bound for `esymm (Fin n) K d`.
* `Cslib.Circuits.DepthThree.esymm_depthThree_separation`: unconditional `2 ^ (k - 1)` vs.
  `4 * k + 1` exponential separation between depth-three circuits with product fan-in at most
  `2 * k` (in particular covering homogeneous ones) and non-homogeneous depth-three circuits on
  `esymm (Fin (4 * k)) K (2 * k)`.

## References

* [N. Nisan, A. Wigderson, *Lower bounds on arithmetic circuits via partial
  derivatives*][NisanWigderson1996], §2.2 and §3
* [A. Shpilka, A. Wigderson, *Depth-3 arithmetic circuits over fields of characteristic
  zero*][ShpilkaWigderson2001] (citing Michael Ben-Or's unpublished interpolation construction for
  elementary symmetric polynomials)
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey] (covering partial-derivative depth-3 bounds and Ben-Or's
  construction)
-/

public section

namespace MvPolynomial

open Finset

/-! ### Subset elementary symmetric polynomials and polytabloid derivatives -/

section Polytabloids

variable {R σ : Type*} [CommRing R]

/-- Elementary symmetric polynomial of degree `r` on a variable subset `A ⊆ σ`. -/
private noncomputable def esymmOn (A : Finset σ) (r : ℕ) : MvPolynomial σ R :=
  ∑ T ∈ A.powersetCard r, ∏ i ∈ T, X i

private theorem esymmOn_univ [Fintype σ] (r : ℕ) :
    esymmOn (R := R) (Finset.univ : Finset σ) r = esymm σ R r := rfl

private theorem esymmOn_zero (A : Finset σ) : esymmOn (R := R) A 0 = 1 := by
  simp [esymmOn]

private theorem esymmOn_insert [DecidableEq σ] {a : σ} {B : Finset σ} (ha : a ∉ B) (r : ℕ) :
    esymmOn (R := R) (insert a B) (r + 1) =
      X a * esymmOn (R := R) B r + esymmOn (R := R) B (r + 1) := by
  unfold esymmOn
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, add_comm]
  · rw [Finset.sum_image]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert haT]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
      have h2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT1).1 h)
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
    exact haT (Finset.mem_insert_self a U)

private theorem pderiv_prod_eq_zero {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (x : σ) (hf : ∀ j ∈ s, pderiv x (f j) = 0) :
    pderiv x (∏ j ∈ s, f j) = 0 :=
  Finset.prod_induction f (fun p => pderiv x p = 0)
    (fun _ _ ha hb => by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero])
    (Derivation.map_one_eq_zero (pderiv x)) hf

private theorem pderiv_esymmOn_of_notMem {a : σ} {B : Finset σ} (ha : a ∉ B) (r : ℕ) :
    pderiv a (esymmOn (R := R) B r) = 0 := by
  classical
  rw [esymmOn, map_sum]
  refine Finset.sum_eq_zero fun T hT => pderiv_prod_eq_zero T X a fun i hi => ?_
  have hia : i ≠ a := fun h => ha ((Finset.mem_powersetCard.mp hT).1 (h ▸ hi))
  rw [pderiv_X, Pi.single_eq_of_ne hia]

private theorem pderiv_esymmOn_of_mem [DecidableEq σ] {a : σ} {A : Finset σ} (ha : a ∈ A) (r : ℕ) :
    pderiv a (esymmOn (R := R) A (r + 1)) = esymmOn (R := R) (A.erase a) r := by
  have ha' : a ∉ A.erase a := Finset.notMem_erase a A
  rw [← Finset.insert_erase ha, esymmOn_insert ha' r, map_add, Derivation.leibniz, pderiv_X_self,
    pderiv_esymmOn_of_notMem ha' r, pderiv_esymmOn_of_notMem ha' (r + 1)]
  simp

/-- Two-variable difference-derivative identity on subset elementary symmetric polynomials:
`(∂_a - ∂_b) e_{A, r + 2} = (X b - X a) * e_{A \ {a, b}, r}` over any commutative ring. -/
private theorem pderiv_sub_pderiv_esymmOn [DecidableEq σ] {a b : σ} {A : Finset σ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (r : ℕ) :
    pderiv a (esymmOn (R := R) A (r + 2)) - pderiv b (esymmOn (R := R) A (r + 2)) =
      (X b - X a) * esymmOn (R := R) ((A.erase a).erase b) r := by
  rw [pderiv_esymmOn_of_mem ha (r + 1), pderiv_esymmOn_of_mem hb (r + 1)]
  set B := (A.erase a).erase b
  have hbB : b ∉ B := Finset.notMem_erase b _
  have haB : a ∉ B := fun h => (Finset.notMem_erase a A) (Finset.mem_of_mem_erase h)
  have hAa : A.erase a = insert b B :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).symm
  have hAb : A.erase b = insert a B := by
    rw [show B = (A.erase b).erase a from Finset.erase_right_comm]
    exact (Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, ha⟩)).symm
  rw [hAa, hAb, esymmOn_insert hbB r, esymmOn_insert haB r]
  ring

/-- Iterated difference-derivative operator `∏ j, (∂_{a j} - ∂_{b j})`. -/
private noncomputable def diffPDeriv :
    {k : ℕ} → (Fin k → σ) → (Fin k → σ) → MvPolynomial σ R →ₗ[R] MvPolynomial σ R
  | 0, _, _ => LinearMap.id
  | _ + 1, a, b =>
    LinearMap.comp
      ((pderiv (a 0) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)).toLinearMap -
        (pderiv (b 0) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)).toLinearMap)
      (diffPDeriv (Fin.tail a) (Fin.tail b))

private theorem diffPDeriv_mem_range_partialDerivatives [Fintype σ] :
    ∀ {k : ℕ} (a b : Fin k → σ) (p : MvPolynomial σ R),
      diffPDeriv a b p ∈ LinearMap.range (partialDerivatives k p)
  | 0, _, _, p => by
    rw [range_partialDerivatives]
    exact Submodule.subset_span ⟨Fin.elim0, rfl⟩
  | k + 1, a, b, p => by
    have ih := diffPDeriv_mem_range_partialDerivatives (Fin.tail a) (Fin.tail b) p
    rw [range_partialDerivatives] at ih ⊢
    have hstep : ∀ x : σ,
        (pderiv x).toLinearMap (diffPDeriv (Fin.tail a) (Fin.tail b) p) ∈
          Submodule.span R (Set.range fun α : Fin (k + 1) → σ => iteratedPDeriv α p) := fun x => by
      have hmap := Submodule.mem_map_of_mem (f := (pderiv x).toLinearMap) ih
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨Fin.cons x β, rfl⟩
    simp only [diffPDeriv, LinearMap.comp_apply, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (hstep (a 0)) (hstep (b 0))

private theorem diffPDeriv_esymmOn [DecidableEq σ] :
    ∀ {k : ℕ} (pair : Fin k ⊕ Fin k ↪ σ) (A : Finset σ),
      (∀ z, pair z ∈ A) → ∀ r : ℕ,
      diffPDeriv (fun j => pair (.inl j)) (fun j => pair (.inr j))
          (esymmOn (R := R) A (r + 2 * k)) =
        (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)))) *
          esymmOn (R := R) (A \ Finset.univ.image pair) r
  | 0, _, _, _, _ => by simp [diffPDeriv]
  | k + 1, pair, A, hA, r => by
    let pair' : Fin k ⊕ Fin k ↪ σ :=
      ⟨fun z => pair (Sum.map Fin.succ Fin.succ z),
        pair.injective.comp (Sum.map_injective.mpr ⟨Fin.succ_injective k, Fin.succ_injective k⟩)⟩
    have hdeg : r + 2 * (k + 1) = (r + 2) + 2 * k := by omega
    simp only [diffPDeriv, LinearMap.comp_apply, LinearMap.sub_apply, Derivation.coeFn_coe]
    change pderiv (pair (.inl 0)) (diffPDeriv (fun j => pair' (.inl j)) (fun j => pair' (.inr j))
        (esymmOn (R := R) A (r + 2 * (k + 1)))) -
      pderiv (pair (.inr 0)) (diffPDeriv (fun j => pair' (.inl j)) (fun j => pair' (.inr j))
        (esymmOn (R := R) A (r + 2 * (k + 1)))) = _
    rw [hdeg, diffPDeriv_esymmOn pair' A (fun z => hA _) (r + 2)]
    set Q : MvPolynomial σ R := ∏ j : Fin k, (X (pair' (.inr j)) - X (pair' (.inl j)))
    set B : Finset σ := A \ Finset.univ.image pair'
    have hnot : ∀ w, (w = .inl (0 : Fin (k + 1)) ∨ w = .inr 0) →
        pair w ∉ Finset.univ.image pair' := by
      rintro w hw hmem
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmem
      have hz' := pair.injective hz
      rcases hw with rfl | rfl <;> cases z <;> simp [Fin.succ_ne_zero] at hz'
    have hpQ : ∀ w, (w = .inl (0 : Fin (k + 1)) ∨ w = .inr 0) → pderiv (pair w) Q = 0 :=
      fun w hw => pderiv_prod_eq_zero Finset.univ _ _ fun j _ => by
        have hne : ∀ u : Fin k ⊕ Fin k, pair' u ≠ pair w := fun u h =>
          hnot w hw (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h⟩)
        rw [map_sub, pderiv_X, pderiv_X, Pi.single_eq_of_ne (hne (.inr j)),
          Pi.single_eq_of_ne (hne (.inl j)), sub_self]
    have haB : pair (.inl 0) ∈ B := Finset.mem_sdiff.mpr ⟨hA _, hnot _ (Or.inl rfl)⟩
    have hbB : pair (.inr 0) ∈ B := Finset.mem_sdiff.mpr ⟨hA _, hnot _ (Or.inr rfl)⟩
    have hab : pair (.inl 0) ≠ pair (.inr 0) := fun h => by cases pair.injective h
    have hleib : pderiv (pair (.inl 0)) (Q * esymmOn (R := R) B (r + 2)) -
        pderiv (pair (.inr 0)) (Q * esymmOn (R := R) B (r + 2)) =
        Q * (pderiv (pair (.inl 0)) (esymmOn (R := R) B (r + 2)) -
          pderiv (pair (.inr 0)) (esymmOn (R := R) B (r + 2))) := by
      rw [Derivation.leibniz, Derivation.leibniz, hpQ _ (Or.inl rfl), hpQ _ (Or.inr rfl)]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    have huniv : (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))) =
        insert (.inr 0) (insert (.inl 0) (Finset.univ.image (Sum.map Fin.succ Fin.succ))) := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      rcases z with j | j <;> refine j.cases ?_ (fun j' => ?_)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨.inl j', rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨.inr j', rfl⟩)
    have hset : (B.erase (pair (.inl 0))).erase (pair (.inr 0)) = A \ Finset.univ.image pair := by
      rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_image,
        Finset.sdiff_insert, Finset.sdiff_insert]
      rfl
    rw [hleib, pderiv_sub_pderiv_esymmOn haB hbB hab r, hset, Fin.prod_univ_succ]
    simp only [Q, pair', Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr]
    ring

/-- **Polytabloid membership in `partialDerivatives` (all characteristics):** for any `k` pairwise
disjoint pairs of variables encoded as `pair : Fin k ⊕ Fin k ↪ σ`, the polytabloid
`∏ j, (X (pair (.inr j)) - X (pair (.inl j)))` lies in the `k`-th order partial-derivative span of
`esymm σ R (2 * k)` over every commutative ring `R`. -/
theorem esymm_polytabloid_mem_partialDerivatives [Fintype σ] {k : ℕ}
    (pair : Fin k ⊕ Fin k ↪ σ) :
    (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)) : MvPolynomial σ R)) ∈
      LinearMap.range (partialDerivatives k (esymm σ R (2 * k))) := by
  classical
  have h := diffPDeriv_esymmOn (R := R) pair Finset.univ (fun _ => Finset.mem_univ _) 0
  rw [zero_add, esymmOn_univ, esymmOn_zero, mul_one] at h
  rw [← h]
  exact diffPDeriv_mem_range_partialDerivatives _ _ _

end Polytabloids

/-! ### Ballot subsets, André's reflection principle, and all-characteristic rank bound -/

section BallotRank

/-- A subset `S ⊆ Fin n` is a ballot subset if every prefix `{0, ..., m}` contains at most half
its elements in `S`: `2 * #(S.filter (· ≤ m)) ≤ m.val + 1`. -/
private def IsBallotSubset {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ m : Fin n, 2 * #(S.filter (· ≤ m)) ≤ m.val + 1

private instance {n : ℕ} : DecidablePred (IsBallotSubset (n := n)) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin n, _))

private def ballotSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter IsBallotSubset

private theorem card_filter_le_symmDiff_Iic {n : ℕ} (S : Finset (Fin n)) (m₀ m : Fin n)
    (hm : m ≤ m₀) :
    #((symmDiff S (Finset.Iic m₀)).filter (· ≤ m)) + #(S.filter (· ≤ m)) = m.val + 1 := by
  have h1 : (symmDiff S (Finset.Iic m₀)).filter (· ≤ m) = (Finset.Iic m).filter (· ∉ S) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_Iic]
    exact ⟨fun ⟨h, hxm⟩ => ⟨hxm, h.elim (fun h' => absurd (hxm.trans hm) h'.2) (·.2)⟩,
      fun ⟨hxm, hxS⟩ => ⟨Or.inr ⟨hxm.trans hm, hxS⟩, hxm⟩⟩
  have h2 : S.filter (· ≤ m) = (Finset.Iic m).filter (· ∈ S) := by
    ext x; simp [and_comm]
  rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not, Fin.card_Iic]

private theorem card_symmDiff_Iic {n : ℕ} (S : Finset (Fin n)) (m₀ : Fin n) :
    #(symmDiff S (Finset.Iic m₀)) + 2 * #(S.filter (· ≤ m₀)) = #S + (m₀.val + 1) := by
  have hsplit := (Finset.card_filter_add_card_filter_not (s := symmDiff S (Finset.Iic m₀))
    (p := (· ≤ m₀))).symm
  have hSsplit := (Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ m₀))).symm
  have hgt : (symmDiff S (Finset.Iic m₀)).filter (fun x => ¬ x ≤ m₀) =
      S.filter (fun x => ¬ x ≤ m₀) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_Iic]; tauto
  have hle := card_filter_le_symmDiff_Iic S m₀ m₀ le_rfl
  rw [hgt] at hsplit
  omega

private theorem card_filter_le_step {n : ℕ} (S : Finset (Fin n)) (m : Fin n) :
    let prev := if h : 0 < m.val then #(S.filter (· ≤ ⟨m.val - 1, by omega⟩)) else 0
    prev ≤ #(S.filter (· ≤ m)) ∧ #(S.filter (· ≤ m)) ≤ prev + 1 := by
  have herase : (S.filter (· ≤ m)).erase m =
      if h : 0 < m.val then S.filter (· ≤ ⟨m.val - 1, by omega⟩) else ∅ := by
    ext x
    split_ifs with hpos <;> simp only [Finset.mem_erase, Finset.mem_filter, Finset.notMem_empty,
      Fin.le_def, iff_false]
    · exact ⟨fun ⟨hne, hxS, hle⟩ => ⟨hxS, by omega⟩, fun ⟨hxS, hle⟩ => ⟨by omega, hxS, by omega⟩⟩
    · rintro ⟨hne, _, hle⟩; omega
  have hcard : #((S.filter (· ≤ m)).erase m) =
      if h : 0 < m.val then #(S.filter (· ≤ ⟨m.val - 1, by omega⟩)) else 0 := by
    rw [herase]; split_ifs <;> rfl
  have h1 := Finset.card_erase_le (s := S.filter (· ≤ m)) (a := m)
  have h2 := Finset.pred_card_le_card_erase (s := S.filter (· ≤ m)) (a := m)
  rw [hcard] at h1 h2
  exact ⟨h1, by omega⟩

/-- André's reflection principle: for `1 ≤ k` and `2 * k ≤ n`, there are exactly
`n.choose k - n.choose (k - 1)` ballot `k`-subsets of `Fin n`. -/
private theorem card_ballotSubsets {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    #(ballotSubsets n k) = n.choose k - n.choose (k - 1) := by
  let U := (Finset.univ : Finset (Fin n)).powersetCard k
  let bad := U.filter fun S => ¬ IsBallotSubset S
  have hpart : #(ballotSubsets n k) + #bad = n.choose k := by
    simpa [ballotSubsets, bad, U] using
      Finset.card_filter_add_card_filter_not (s := U) (p := IsBallotSubset)
  suffices hbad : #bad = n.choose (k - 1) by omega
  let V := (Finset.univ : Finset (Fin n)).powersetCard (k - 1)
  rw [show n.choose (k - 1) = #V by simp [V]]
  -- Parametric crossing predicate: `hi = true` for `2c > m + 1`, `hi = false` for `2c < m + 1`.
  let excess (hi : Bool) (S : Finset (Fin n)) (m : Fin n) : Prop :=
    if hi then m.val + 1 < 2 * #(S.filter (· ≤ m)) else 2 * #(S.filter (· ≤ m)) < m.val + 1
  let crossings (hi : Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (excess hi S)
  let firstCrossing (hi : Bool) (S : Finset (Fin n)) : Fin n :=
    if h : (crossings hi S).Nonempty then (crossings hi S).min' h else ⟨0, by omega⟩
  let reflect (hi : Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
    symmDiff S (Finset.Iic (firstCrossing hi S))
  have hexcess_symmDiff : ∀ (hi : Bool) (S : Finset (Fin n)) {m₀ m : Fin n}, m ≤ m₀ →
      (excess (!hi) (symmDiff S (Finset.Iic m₀)) m ↔ excess hi S m) := by
    intro hi S m₀ m hm
    have hsum := card_filter_le_symmDiff_Iic S m₀ m hm
    cases hi <;>
      simp only [excess, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  have hfirst_spec : ∀ (hi : Bool) (S : Finset (Fin n)), (crossings hi S).Nonempty →
      excess hi S (firstCrossing hi S) ∧ ∀ m < firstCrossing hi S, ¬ excess hi S m := by
    intro hi S hne
    have hmem : firstCrossing hi S ∈ crossings hi S := by
      simp only [firstCrossing, hne, ↓reduceDIte]
      exact Finset.min'_mem _ hne
    refine ⟨(Finset.mem_filter.mp hmem).2, fun m hlt hm => not_le_of_gt hlt ?_⟩
    simp only [firstCrossing, hne, ↓reduceDIte]
    exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
  have hreflect_inv : ∀ (hi : Bool) (S : Finset (Fin n)), (crossings hi S).Nonempty →
      reflect (!hi) (reflect hi S) = S := by
    intro hi S hne
    obtain ⟨hm₀, hmin⟩ := hfirst_spec hi S hne
    set m₀ := firstCrossing hi S
    have hm₀' : m₀ ∈ crossings (!hi) (reflect hi S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, (hexcess_symmDiff hi S le_rfl).mpr hm₀⟩
    have hne' : (crossings (!hi) (reflect hi S)).Nonempty := ⟨m₀, hm₀'⟩
    have hrec : firstCrossing (!hi) (reflect hi S) = m₀ := by
      simp only [firstCrossing, hne', ↓reduceDIte]
      refine le_antisymm (Finset.min'_le _ m₀ hm₀') ?_
      rw [Finset.le_min'_iff]
      intro m hm
      by_contra hlt
      push Not at hlt
      exact hmin m hlt ((hexcess_symmDiff hi S hlt.le).mp (Finset.mem_filter.mp hm).2)
    simpa only [reflect, hrec] using symmDiff_symmDiff_cancel_right (Finset.Iic m₀) S
  have hcard_reflect : ∀ (hi : Bool) (S : Finset (Fin n)), (crossings hi S).Nonempty →
      #(reflect hi S) + (if hi then 1 else 0) = #S + (if hi then 0 else 1) := by
    intro hi S hne
    obtain ⟨hm₀, hmin⟩ := hfirst_spec hi S hne
    dsimp only [reflect]
    set m₀ := firstCrossing hi S
    obtain ⟨hstep_lo, hstep_hi⟩ := card_filter_le_step S m₀
    have hsymm := card_symmDiff_Iic S m₀
    by_cases hpos : 0 < m₀.val
    · have hnot := hmin ⟨m₀.val - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
      simp only [dite_eq_left hpos] at hstep_lo hstep_hi
      cases hi <;> simp only [excess, Bool.false_eq_true, ↓reduceIte, not_lt] at hm₀ hnot ⊢ <;>
        omega
    · simp only [dite_eq_right hpos] at hstep_lo hstep_hi
      cases hi <;> simp only [excess, Bool.false_eq_true, ↓reduceIte] at hm₀ ⊢ <;> omega
  have hbad_ne : ∀ S ∈ bad, (crossings true S).Nonempty := by
    intro S hS
    have hnot := (Finset.mem_filter.mp hS).2
    unfold IsBallotSubset at hnot
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  have hV_ne : ∀ T ∈ V, (crossings false T).Nonempty := by
    intro T hT
    have hTcard : #T = k - 1 := (Finset.mem_powersetCard.mp hT).2
    refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hle : #(T.filter (· ≤ ⟨n - 1, by omega⟩)) ≤ #T := Finset.card_filter_le _ _
    simp only [excess, Bool.false_eq_true, ↓reduceIte]
    omega
  refine Finset.card_nbij' (reflect true) (reflect false) ?_ ?_
    (fun S hS => hreflect_inv true S (hbad_ne S hS))
    (fun T hT => hreflect_inv false T (hV_ne T hT))
  · intro S hS
    have hScard : #S = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hcard := hcard_reflect true S (hbad_ne S hS)
    simp only [↓reduceIte] at hcard
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
  · intro T hT
    have hTcard : #T = k - 1 := (Finset.mem_powersetCard.mp hT).2
    have hne := hV_ne T hT
    have hcard := hcard_reflect false T hne
    simp only [Bool.false_eq_true, ↓reduceIte] at hcard
    have hex := (hexcess_symmDiff false T le_rfl).mpr (hfirst_spec false T hne).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩,
      fun hbal => not_le_of_gt hex (hbal (firstCrossing false T))⟩

/-- Every ballot `k`-subset `S ⊆ Fin n` (`2 * k ≤ n`) admits an explicit left-matching
`pair : Fin k ⊕ Fin k ↪ Fin n` whose right image is `S` and `pair (.inl j) < pair (.inr j)`
for all `j`, constructed simply by pairing the `j`-th element of `Sᶜ` with the `j`-th element
of `S`. -/
private theorem exists_leftMatching_of_ballot {n k : ℕ} (hn : 2 * k ≤ n)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n k) :
    ∃ pair : Fin k ⊕ Fin k ↪ Fin n,
      Finset.univ.image (fun j => pair (.inr j)) = S ∧
      ∀ j : Fin k, pair (.inl j) < pair (.inr j) := by
  have hScard : #S = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hbal : IsBallotSubset S := (Finset.mem_filter.mp hS).2
  have hCcard : #Sᶜ = n - k := by rw [Finset.card_compl, Fintype.card_fin, hScard]
  let b : Fin k ↪o Fin n := S.orderEmbOfFin hScard
  let c : Fin (n - k) ↪o Fin n := Sᶜ.orderEmbOfFin hCcard
  let a : Fin k ↪o Fin n := (Fin.castLEOrderEmb (by omega : k ≤ n - k)).trans c
  have ha_mem : ∀ j, a j ∈ Sᶜ := fun j => Finset.orderEmbOfFin_mem Sᶜ hCcard _
  have hb_mem : ∀ j, b j ∈ S := fun j => Finset.orderEmbOfFin_mem S hScard j
  have hinj : Function.Injective (Sum.elim a b) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (a.injective h)
    · dsimp only [Sum.elim] at h
      exact absurd (h ▸ ha_mem i) (by simpa using hb_mem j)
    · dsimp only [Sum.elim] at h
      exact absurd (h.symm ▸ ha_mem j) (by simpa using hb_mem i)
    · exact congrArg Sum.inr (b.injective h)
  refine ⟨⟨Sum.elim a b, hinj⟩, Finset.image_orderEmbOfFin_univ S hScard, fun j => ?_⟩
  change a j < b j
  have hSfilt : S.filter (· ≤ b j) = (Finset.Iic j).image b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨hxS, hxle⟩
      obtain ⟨i, rfl⟩ : x ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hxS
      exact ⟨i, b.le_iff_le.mp hxle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hb_mem i, b.le_iff_le.mpr hi⟩
  have hScard_le : #(S.filter (· ≤ b j)) = j.val + 1 := by
    rw [hSfilt, Finset.card_image_of_injective _ b.injective, Fin.card_Iic]
  have hbalj := hbal (b j)
  have hCge : j.val + 1 ≤ #(Sᶜ.filter (· < b j)) := by
    have h1 : (Finset.Iic (b j)).filter (· ∈ S) = S.filter (· ≤ b j) := by
      ext x; simp [and_comm]
    have h2 : (Finset.Iic (b j)).filter (· ∉ S) = Sᶜ.filter (· < b j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_compl]
      exact ⟨fun ⟨hle, hxS⟩ => ⟨hxS, lt_of_le_of_ne hle fun h => hxS (h ▸ hb_mem j)⟩,
        fun ⟨hxS, hlt⟩ => ⟨hlt.le, hxS⟩⟩
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.Iic (b j)) (p := (· ∈ S))
    rw [h1, h2, Fin.card_Iic, hScard_le] at htot
    omega
  by_contra hle
  push Not at hle
  let j' : Fin (n - k) := ⟨j.val, by omega⟩
  have hsub : Sᶜ.filter (· < b j) ⊆ (Finset.Iio j').image c := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨i, rfl⟩ : x ∈ Set.range c := by rw [Finset.range_orderEmbOfFin]; exact hx.1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Iio.mpr (c.lt_iff_lt.mp (lt_of_lt_of_le hx.2 hle)),
      rfl⟩
  have hCle : #(Sᶜ.filter (· < b j)) ≤ j.val :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Fin.card_Iio j').le)
  omega

private noncomputable def indicatorMonom {n : ℕ} (T : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ T, Finsupp.single i 1

private theorem indicatorMonom_injective {n : ℕ} :
    Function.Injective (indicatorMonom (n := n)) := by
  intro T₁ T₂ heq
  ext i
  have h := DFunLike.congr_fun heq i
  simp only [indicatorMonom, sum_apply, Finsupp.single_apply,
    Finset.sum_boole, Nat.cast_id, Finset.filter_eq] at h
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp_all

private def indexSum {n : ℕ} (T : Finset (Fin n)) : ℕ :=
  ∑ i ∈ T, i.val

private theorem polytabloid_coeff_of_indexSum_le {K : Type*} [Field K] {n k : ℕ}
    (pair : Fin k ⊕ Fin k ↪ Fin n) {S T : Finset (Fin n)}
    (hS : Finset.univ.image (fun j => pair (.inr j)) = S)
    (hlt : ∀ j : Fin k, pair (.inl j) < pair (.inr j))
    (hle : indexSum S ≤ indexSum T) :
    (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)) : MvPolynomial (Fin n) K)).coeff
      (indicatorMonom T) = if T = S then 1 else 0 := by
  let choice (t : Finset (Fin k)) (j : Fin k) : Fin n :=
    if j ∈ t then pair (.inl j) else pair (.inr j)
  have hchoice_inj : ∀ t, Function.Injective (choice t) := fun t i j h => by
    dsimp only [choice] at h
    split_ifs at h
    · exact Sum.inl.inj (pair.injective h)
    · cases pair.injective h
    · cases pair.injective h
    · exact Sum.inr.inj (pair.injective h)
  have hexpand :
      (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)) : MvPolynomial (Fin n) K)) =
        ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
          ((-1 : K) ^ #t) • monomial (indicatorMonom (Finset.univ.image (choice t))) (1 : K) := by
    rw [Finset.prod_sub]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hprod : (∏ j ∈ Finset.univ \ t, (X (pair (.inr j)) : MvPolynomial (Fin n) K)) *
        (∏ j ∈ t, X (pair (.inl j))) = ∏ j : Fin k, X (choice t j) := by
      have h1 : (∏ j ∈ Finset.univ \ t, (X (pair (.inr j)) : MvPolynomial (Fin n) K)) =
          ∏ j ∈ Finset.univ \ t, X (choice t j) :=
        Finset.prod_congr rfl fun j hj => by simp [choice, (Finset.mem_sdiff.mp hj).2]
      have h2 : (∏ j ∈ t, (X (pair (.inl j)) : MvPolynomial (Fin n) K)) =
          ∏ j ∈ t, X (choice t j) :=
        Finset.prod_congr rfl fun j hj => by simp [choice, hj]
      rw [h1, h2, ← Finset.prod_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.mem_powerset.mp ht)]
    rw [mul_assoc, hprod, indicatorMonom, Finset.sum_image (fun _ _ _ _ h => hchoice_inj t h),
      monomial_sum_one, smul_eq_C_mul, map_pow, map_neg, map_one]
    rfl
  have hwt_lt : ∀ t : Finset (Fin k), t ≠ ∅ →
      indexSum (Finset.univ.image (choice t)) < indexSum S := by
    intro t ht
    obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp ht
    rw [indexSum, Finset.sum_image (fun _ _ _ _ h => hchoice_inj t h), ← hS, indexSum,
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (pair.injective h))]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, by simp [choice, hj₀, hlt j₀]⟩
    by_cases hj : j ∈ t
    · simp [choice, hj, (hlt j).le]
    · simp [choice, hj]
  rw [hexpand, coeff_sum, Finset.sum_eq_single ∅]
  · have himg : Finset.univ.image (choice ∅) = S := by simpa [choice] using hS
    rw [himg, Finset.card_empty, pow_zero, one_smul, coeff_monomial]
    exact if_congr indicatorMonom_injective.eq_iff rfl rfl
  · intro t _ ht
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
    have hne : indicatorMonom (Finset.univ.image (choice t)) ≠ indicatorMonom T := fun h => by
      have hlt' := hwt_lt t ht
      rw [indicatorMonom_injective h] at hlt'
      omega
    simp [hne.symm]
  · intro hmem; exact absurd (Finset.empty_mem_powerset _) hmem

/-- **All-characteristic partial-derivative lower bound for `esymm`:** for every field `K` (of
arbitrary characteristic, including `ZMod 2`) and all `1 ≤ k`, `2 * k ≤ n`, the `k`-th order
partial derivatives of `esymm (Fin n) K (2 * k)` span at least `n.choose k - n.choose (k - 1)`
dimensions. -/
theorem choose_sub_le_rank_partialDerivatives_esymm {K : Type*} [Field K] {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ((n.choose k - n.choose (k - 1) : ℕ) : Cardinal) ≤
      (partialDerivatives k (esymm (Fin n) K (2 * k))).rank := by
  classical
  let B := ballotSubsets n k
  choose pair hpair_img hpair_lt using fun S : B => exists_leftMatching_of_ballot hn S.property
  let v : B → LinearMap.range (partialDerivatives k (esymm (Fin n) K (2 * k))) := fun S =>
    ⟨∏ j : Fin k, (X (pair S (.inr j)) - X (pair S (.inl j))),
      esymm_polytabloid_mem_partialDerivatives (pair S)⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let supp := Finset.univ.filter fun S : B => c S ≠ 0
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨S, hS⟩ := hne
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
    obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image supp (fun S : B => indexSum S.val)
      hsupp_ne
    have hzero : (∑ S : B, c S • (v S).val).coeff (indicatorMonom S₀.val) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa using congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (indicatorMonom S₀.val)) hval
    rw [coeff_sum] at hzero
    have hsingle : (∑ S : B, (c S • (v S).val).coeff (indicatorMonom S₀.val)) = c S₀ := by
      rw [Finset.sum_eq_single S₀]
      · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          polytabloid_coeff_of_indexSum_le (pair S₀) (hpair_img S₀) (hpair_lt S₀) le_rfl]
        simp
      · intro S _ hSne
        by_cases hcS : c S = 0
        · simp [hcS]
        · have hle := hS₀_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcS⟩)
          have hSval_ne : S₀.val ≠ S.val := fun h => hSne (Subtype.ext h.symm)
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            polytabloid_coeff_of_indexSum_le (pair S) (hpair_img S) (hpair_lt S) hle]
          simp [hSval_ne]
      · intro hmem; exact absurd (Finset.mem_univ S₀) hmem
    rw [hsingle] at hzero
    exact (Finset.mem_filter.mp hS₀_mem).2 hzero
  have hcard := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_coe, card_ballotSubsets hk hn, Cardinal.lift_natCast,
    Cardinal.lift_uzero] at hcard
  exact hcard

end BallotRank

end MvPolynomial

/-! ### Exponential `DepthThree` lower bound vs. Ben-Or `(n + 1)`-gate upper bound -/

namespace Cslib.Circuits.DepthThree

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- **All-characteristic product-gate lower bound for `esymm`:** any depth-three circuit with
product fan-in at most `d` computing `esymm (Fin n) K (2 * k)` (`1 ≤ k`, `2 * k ≤ n`) over any
field `K` satisfies `n.choose k - n.choose (k - 1) ≤ d.choose k * cost`. -/
theorem choose_sub_le_mul_cost_esymm {n k d m : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (c : Circuit (SumOfTerms.signature (Term K (Fin n) d)) 0 m) (j : Fin m)
    (hcompute : c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j =
      esymm (Fin n) K (2 * k)) :
    n.choose k - n.choose (k - 1) ≤ d.choose k * c.program.cost SumOfTerms.termCost := by
  have h := rank_partialDerivatives_le_mul_cost c k j
  rw [hcompute] at h
  exact_mod_cast (MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm hk hn).trans h

/-- **Exponential homogeneous depth-three lower bound on `esymm` (all characteristics):** for every
`k ≥ 1` and every field `K`, any depth-three circuit of product fan-in at most `2 * k` (including
every homogeneous depth-three circuit) computing `esymm (Fin (4 * k)) K (2 * k)` needs at least
`2 ^ (k - 1)` product gates. -/
theorem two_pow_pred_le_cost_esymm {k m : ℕ} (hk : 1 ≤ k)
    (c : Circuit (SumOfTerms.signature (Term K (Fin (4 * k)) (2 * k))) 0 m) (j : Fin m)
    (hcompute : c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j =
      esymm (Fin (4 * k)) K (2 * k)) :
    2 ^ (k - 1) ≤ c.program.cost SumOfTerms.termCost := by
  have hlb := choose_sub_le_mul_cost_esymm hk (by omega) c j hcompute
  have hbinom : 2 ^ k * (2 * k).choose k ≤ (4 * k).choose k := by
    rw [show 4 * k = 2 * (2 * k) by omega]
    exact Nat.pow_mul_choose_le_choose_mul (by omega : 1 ≤ 2) (2 * k) k
  have htwo : 2 * (4 * k).choose (k - 1) ≤ (4 * k).choose k := by
    simpa only [pow_one] using
      Nat.pow_mul_choose_sub_le_choose_of_mul_le (m := 4 * k) (ℓ := k) (s := 1) (q := 2)
        hk (by omega)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hmul : 2 * ((2 * k).choose k * 2 ^ (k - 1)) ≤
      2 * ((2 * k).choose k * c.program.cost SumOfTerms.termCost) :=
    calc 2 * ((2 * k).choose k * 2 ^ (k - 1))
        = 2 ^ k * (2 * k).choose k := by rw [hpow]; ring
      _ ≤ (4 * k).choose k := hbinom
      _ ≤ 2 * ((4 * k).choose k - (4 * k).choose (k - 1)) := by omega
      _ ≤ 2 * ((2 * k).choose k * c.program.cost SumOfTerms.termCost) := Nat.mul_le_mul_left 2 hlb
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left hmul (by decide)) (Nat.choose_pos (by omega))

/-! ### Ben-Or's `(n + 1)`-product-gate non-homogeneous depth-three upper bound and separation -/

/-- Recursive `SumOfTerms` circuit summing `m + 1` dictionary terms using `m + 1` term gates. -/
private def sumTermsCircuit {T : Type*} :
    ∀ (m : ℕ), (Fin (m + 1) → T) → Circuit (SumOfTerms.signature T) 0 1
  | 0, f => Circuit.oneGate (.term (f 0)) Fin.elim0
  | m + 1, f =>
    let prev := sumTermsCircuit m (fun i => f i.castSucc)
    let p1 := prev.program.gate ⟨.term (f (Fin.last (m + 1))), Fin.elim0⟩
    let p2 := p1.gate ⟨.add, ![Wire.Renaming.castSucc (prev.outputs 0), .gate (Fin.last prev.size)]⟩
    { size := prev.size + 2, program := p2, outputs := ![.gate (Fin.last (prev.size + 1))] }

private theorem eval_sumTermsCircuit {T V : Type*} [AddCommMonoid V] (value : T → V) :
    ∀ (m : ℕ) (f : Fin (m + 1) → T),
      (sumTermsCircuit m f).eval (SumOfTerms.interpretation value) Fin.elim0 0 =
        ∑ i : Fin (m + 1), value (f i)
  | 0, f => by
    simp [sumTermsCircuit, Circuit.eval_oneGate]
  | m + 1, f => by
    let prev := sumTermsCircuit m (fun i => f i.castSucc)
    have ih := eval_sumTermsCircuit value m (fun i => f i.castSucc)
    change ((prev.program.gate ⟨.term (f (Fin.last (m + 1))), Fin.elim0⟩).gate
        ⟨.add, ![Wire.Renaming.castSucc (prev.outputs 0), .gate (Fin.last prev.size)]⟩).trace
        (SumOfTerms.interpretation value) Fin.elim0 (.gate (Fin.last (prev.size + 1))) = _
    rw [Program.trace_gate_last]
    simp only [SumOfTerms.interpretation_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Program.trace_gate_last, SumOfTerms.interpretation_term, Wire.Renaming.castSucc_apply]
    rw [Program.trace_gate_castSucc]
    change prev.eval (SumOfTerms.interpretation value) Fin.elim0 0 +
      value (f (Fin.last (m + 1))) = _
    rw [ih]
    exact (Fin.sum_univ_castSucc (fun i => value (f i))).symm

private theorem cost_sumTermsCircuit {T : Type*} :
    ∀ (m : ℕ) (f : Fin (m + 1) → T),
      (sumTermsCircuit m f).program.cost SumOfTerms.termCost = m + 1
  | 0, f => by
    simp [sumTermsCircuit, Circuit.oneGate, Program.cost_gate]
  | m + 1, f => by
    have ih := cost_sumTermsCircuit m (fun i => f i.castSucc)
    simp only [sumTermsCircuit, Program.cost_gate, SumOfTerms.dictionaryCost_add,
      SumOfTerms.dictionaryCost_term]
    omega

/-- **Ben-Or's `(n + 1)`-product-gate non-homogeneous depth-three upper bound:** over any field `K`
with at least `n + 1` distinct elements `α : Fin (n + 1) ↪ K`, every elementary symmetric polynomial
`esymm (Fin n) K d` (`d ≤ n`) is computed by a depth-three circuit of product fan-in `n` with at
most `n + 1` product gates (an unpublished observation of Michael Ben-Or; see
[ShpilkaWigderson2001] and [Saptharishi2026Survey]). -/
theorem exists_cost_le_succ_esymm_benOr {n d : ℕ} (hd : d ≤ n) (α : Fin (n + 1) ↪ K) :
    ∃ c : Circuit (SumOfTerms.signature (Term K (Fin n) n)) 0 1,
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 = esymm (Fin n) K d ∧
      c.program.cost SumOfTerms.termCost ≤ n + 1 := by
  classical
  cases n with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨Circuit.oneGate (.term ⟨Fin.elim0, Fin.elim0⟩) Fin.elim0, ?_, ?_⟩
    · simp [Circuit.eval_oneGate, Term.polynomial, MvPolynomial.esymm_zero]
    · simp [Circuit.oneGate, Program.cost_gate]
  | succ n' =>
    let N := n' + 1
    let c : Fin (N + 1) → K := fun j => (Lagrange.basis Finset.univ α j).coeff (N - d)
    have hlag : ∀ r ≤ N,
        ∑ j : Fin (N + 1), c j * (α j) ^ (N - r) = if r = d then 1 else 0 := by
      intro r hr
      have hdeg : ((Polynomial.X : Polynomial K) ^ (N - r)).degree <
          #(Finset.univ : Finset (Fin (N + 1))) := by
        rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast (show N - r < N + 1 by omega)
      have hint := Lagrange.eq_interpolate (s := Finset.univ) (v := α)
        (f := (Polynomial.X : Polynomial K) ^ (N - r))
        (Set.injOn_of_injective α.injective) hdeg
      have hcoeff := congrArg (fun p : Polynomial K => p.coeff (N - d)) hint
      simp only [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul] at hcoeff
      have hsum : ∑ j : Fin (N + 1), c j * (α j) ^ (N - r) =
          ∑ j : Fin (N + 1), (α j) ^ (N - r) * c j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hsum, ← hcoeff]
      have hiff : N - d = N - r ↔ r = d := by omega
      simp [hiff]
    -- Encode `C (c j) * ∏ i : Fin N, (X i + C (α j))` as a single `DepthThree.Term K (Fin N) N`.
    let benOrTerm (j : Fin (N + 1)) : Term K (Fin N) N :=
      { coefficients := fun i => if i = 0 then Pi.single 0 (c j) else Pi.single i 1
        constants := fun i => if i = 0 then c j * α j else α j }
    have hterm_poly : ∀ j : Fin (N + 1),
        (benOrTerm j).polynomial = C (c j) * ∏ i : Fin N, (X i + C (α j)) := fun j => by
      simp only [Term.polynomial, benOrTerm]
      rw [Fin.prod_univ_succ (n := n'), Fin.prod_univ_succ (n := n'), ← mul_assoc]
      congr 1
      · simp [Pi.single_apply, Finset.sum_ite_eq', smul_eq_C_mul, mul_add]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [Fin.succ_ne_zero i, Pi.single_apply, Finset.sum_ite_eq']
    have hvieta : ∀ j : Fin (N + 1),
        (∏ i : Fin N, (X i + C (α j))) =
          ∑ r ∈ Finset.range (N + 1), esymm (Fin N) K r * C ((α j) ^ (N - r)) := fun j => by
      have hv := congrArg (Polynomial.eval (C (α j)))
        (MvPolynomial.prod_C_add_X_eq_sum_esymm K (Fin N))
      simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Fintype.card_fin] at hv
      rw [Finset.prod_congr rfl fun i _ => add_comm _ _, hv]
      exact Finset.sum_congr rfl fun r _ => by rw [map_pow]
    refine ⟨sumTermsCircuit N benOrTerm, ?_, ?_⟩
    · rw [eval_sumTermsCircuit]
      trans ∑ r ∈ Finset.range (N + 1),
          esymm (Fin N) K r * C (∑ j : Fin (N + 1), c j * (α j) ^ (N - r))
      · sum_ring [hterm_poly, hvieta, map_sum, map_mul]
      · rw [Finset.sum_congr rfl (g := fun r => if r = d then esymm (Fin N) K d else 0)
            fun r hr => by
              rw [hlag r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
              split_ifs with h <;> simp [h], Finset.sum_ite_eq']
        simp [hd, N]
    · rw [cost_sumTermsCircuit]

/-- **Unconditional exponential homogeneous vs. non-homogeneous depth-three separation:** for every
`k ≥ 1`, every field `K`, and any `4 * k + 1` distinct field elements `α : Fin (4 * k + 1) ↪ K`,
computing `esymm (Fin (4 * k)) K (2 * k)` requires at least `2 ^ (k - 1)` product gates at product
fan-in `2 * k` (covering all homogeneous depth-three circuits), yet admits a non-homogeneous
depth-three circuit of product fan-in `4 * k` using at most `4 * k + 1` product gates. -/
theorem esymm_depthThree_separation {k : ℕ} (hk : 1 ≤ k) (α : Fin (4 * k + 1) ↪ K) :
    (∀ {m : ℕ} (c : Circuit (SumOfTerms.signature (Term K (Fin (4 * k)) (2 * k))) 0 m) (j : Fin m),
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j =
        esymm (Fin (4 * k)) K (2 * k) →
      2 ^ (k - 1) ≤ c.program.cost SumOfTerms.termCost) ∧
    (∃ c : Circuit (SumOfTerms.signature (Term K (Fin (4 * k)) (4 * k))) 0 1,
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 =
        esymm (Fin (4 * k)) K (2 * k) ∧
      c.program.cost SumOfTerms.termCost ≤ 4 * k + 1) :=
  ⟨fun c j h => two_pow_pred_le_cost_esymm hk c j h,
    exists_cost_le_succ_esymm_benOr (by omega) α⟩

end Cslib.Circuits.DepthThree
