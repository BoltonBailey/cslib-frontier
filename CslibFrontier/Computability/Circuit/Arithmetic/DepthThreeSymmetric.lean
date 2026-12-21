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
   (`Cslib.ForMathlib.MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm`):**
   Over arbitrary fields, the disjointness matrix of `k`-th order derivatives of `esymm (Fin n) K
   (2 * k)` can drop rank below `choose n k` in positive characteristic (e.g. over `ZMod 2`).
   Nevertheless, for any finite variable set `A` and distinct `a, b ∈ A`,
   `(pderiv a - pderiv b) e_{A, r + 2} = (X b - X a) * e_{A \ {a, b}, r}`.
   Iterating this identity over `k` disjoint pairs `(a_j, b_j)` places the polytabloid
   `∏ j, (X (b_j) - X (a_j))` inside `MvPolynomial.partialDerivatives k (esymm σ R (2 * k))` over
   every commutative ring
   (`Cslib.ForMathlib.MvPolynomial.esymm_polytabloid_mem_partialDerivatives`). Pairing each ballot
   `k`-subset `S` (counted as `choose n k - choose n (k - 1)` by André's reflection principle) with
   the first `k` elements of `Sᶜ` yields polytabloids whose leading monomial `x^S` strictly
   maximizes the coordinate-index sum, proving linear independence over every field `K` and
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

* `Cslib.ForMathlib.MvPolynomial.esymm_polytabloid_mem_partialDerivatives`: every `k`-pair
  polytabloid lies in the `k`-th order partial-derivative span of `esymm σ R (2 * k)` over any
  commutative ring `R`.
* `Cslib.ForMathlib.MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm`: all-characteristic
  lower bound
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

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Finset

/-! ### Subset elementary symmetric polynomials and polytabloid derivatives -/

section Polytabloids

variable {R σ : Type*} [CommRing R]

/-- Elementary symmetric polynomial of degree `r` on a variable subset `A ⊆ σ`. -/
private noncomputable def esymmOn (A : Finset σ) (r : ℕ) : MvPolynomial σ R :=
  ∑ T ∈ A.powersetCard r, ∏ i ∈ T, X i

private theorem esymmOn_insert [DecidableEq σ] {a : σ} {B : Finset σ} (ha : a ∉ B) (r : ℕ) :
    esymmOn (R := R) (insert a B) (r + 1) =
      X a * esymmOn (R := R) B r + esymmOn (R := R) B (r + 1) := by
  rw [esymmOn, powersetCard_succ_insert ha, sum_union, add_comm, sum_image, esymmOn, esymmOn,
    mul_sum]
  · exact congrArg (· + _)
      (sum_congr rfl fun T hT => prod_insert fun h => ha ((mem_powersetCard.mp hT).1 h))
  · exact fun T₁ hT₁ T₂ hT₂ heq => by
      simpa [erase_insert fun h => ha ((mem_powersetCard.mp hT₁).1 h),
        erase_insert fun h => ha ((mem_powersetCard.mp hT₂).1 h)] using congrArg (·.erase a) heq
  · exact disjoint_left.mpr fun T hT₁ hT₂ => by
      obtain ⟨U, _, rfl⟩ := mem_image.mp hT₂
      exact ha ((mem_powersetCard.mp hT₁).1 (mem_insert_self a U))

private theorem pderiv_prod_eq_zero {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (x : σ) (hf : ∀ j ∈ s, pderiv x (f j) = 0) :
    pderiv x (∏ j ∈ s, f j) = 0 :=
  prod_induction f (fun p => pderiv x p = 0)
    (fun _ _ ha hb => by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero])
    (Derivation.map_one_eq_zero (pderiv x)) hf

private theorem pderiv_esymmOn_of_notMem {a : σ} {B : Finset σ} (ha : a ∉ B) (r : ℕ) :
    pderiv a (esymmOn (R := R) B r) = 0 := by
  classical
  rw [esymmOn, map_sum]
  refine sum_eq_zero fun T hT => pderiv_prod_eq_zero T X a fun i hi => ?_
  have hia : i ≠ a := fun h => ha ((mem_powersetCard.mp hT).1 (h ▸ hi))
  rw [pderiv_X, Pi.single_eq_of_ne hia]

private theorem pderiv_esymmOn_of_mem [DecidableEq σ] {a : σ} {A : Finset σ} (ha : a ∈ A) (r : ℕ) :
    pderiv a (esymmOn (R := R) A (r + 1)) = esymmOn (R := R) (A.erase a) r := by
  have ha' : a ∉ A.erase a := notMem_erase a A
  rw [← insert_erase ha, esymmOn_insert ha' r, map_add, Derivation.leibniz, pderiv_X_self,
    pderiv_esymmOn_of_notMem ha' r, pderiv_esymmOn_of_notMem ha' (r + 1)]
  simp

/-- Two-variable difference-derivative identity on subset elementary symmetric polynomials:
`(∂_a - ∂_b) e_{A, r + 2} = (X b - X a) * e_{A \ {a, b}, r}` over any commutative ring. -/
private theorem pderiv_sub_pderiv_esymmOn [DecidableEq σ] {a b : σ} {A : Finset σ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (r : ℕ) :
    pderiv a (esymmOn (R := R) A (r + 2)) - pderiv b (esymmOn (R := R) A (r + 2)) =
      (X b - X a) * esymmOn (R := R) ((A.erase a).erase b) r := by
  rw [pderiv_esymmOn_of_mem ha (r + 1), pderiv_esymmOn_of_mem hb (r + 1)]
  conv_lhs =>
    rw [← insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), ← insert_erase (mem_erase.mpr ⟨hab, ha⟩),
      esymmOn_insert (notMem_erase _ _) r, esymmOn_insert (notMem_erase _ _) r]
  rw [erase_right_comm (s := A)]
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
    have hstep (x : σ) : (pderiv x).toLinearMap (diffPDeriv (Fin.tail a) (Fin.tail b) p) ∈
        Submodule.span R (Set.range fun α : Fin (k + 1) → σ => iteratedPDeriv α p) := by
      have hmap := Submodule.mem_map_of_mem (f := (pderiv x).toLinearMap) ih
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨Fin.cons x β, rfl⟩
    exact Submodule.sub_mem _ (hstep (a 0)) (hstep (b 0))

private theorem diffPDeriv_esymmOn [DecidableEq σ] :
    ∀ {k : ℕ} (pair : Fin k ⊕ Fin k ↪ σ) (A : Finset σ),
      (∀ z, pair z ∈ A) → ∀ r : ℕ,
      diffPDeriv (fun j => pair (.inl j)) (fun j => pair (.inr j))
          (esymmOn (R := R) A (r + 2 * k)) =
        (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)))) *
          esymmOn (R := R) (A \ univ.image pair) r
  | 0, _, _, _, _ => by simp [diffPDeriv]
  | k + 1, pair, A, hA, r => by
    let pair' : Fin k ⊕ Fin k ↪ σ :=
      ⟨fun z => pair (Sum.map Fin.succ Fin.succ z),
        pair.injective.comp (Sum.map_injective.mpr ⟨Fin.succ_injective k, Fin.succ_injective k⟩)⟩
    have hih := diffPDeriv_esymmOn pair' A (fun z => hA _) (r + 2)
    rw [show r + 2 + 2 * k = r + 2 * (k + 1) by omega] at hih
    simp only [diffPDeriv, LinearMap.comp_apply, LinearMap.sub_apply, Derivation.coeFn_coe,
      Fin.tail_def]
    rw [show (fun j => pair (.inl j.succ)) = fun j => pair' (.inl j) from rfl,
      show (fun j => pair (.inr j.succ)) = fun j => pair' (.inr j) from rfl, hih]
    have hne (w : Fin (k + 1) ⊕ Fin (k + 1)) (hw : w = .inl 0 ∨ w = .inr 0) (u : Fin k ⊕ Fin k) :
        pair' u ≠ pair w := fun h => by
      have := pair.injective h
      rcases hw with rfl | rfl <;> cases u <;> simp [Fin.succ_ne_zero] at this
    have hpQ (w) (hw : w = .inl (0 : Fin (k + 1)) ∨ w = .inr 0) :
        pderiv (pair w) (∏ j : Fin k, (X (pair' (.inr j)) - X (pair' (.inl j)) :
          MvPolynomial σ R)) = 0 :=
      pderiv_prod_eq_zero univ _ _ fun j _ => by simp [hne w hw (.inr j), hne w hw (.inl j)]
    have hset : ((A \ univ.image pair').erase (pair (.inl 0))).erase (pair (.inr 0)) =
        A \ univ.image pair := by
      ext x
      simp only [pair', mem_erase, mem_sdiff, mem_image, mem_univ, true_and,
        Function.Embedding.coeFn_mk, Sum.exists, Fin.exists_fin_succ, Sum.map_inl, Sum.map_inr]
      grind
    rw [Derivation.leibniz, Derivation.leibniz, hpQ _ (Or.inl rfl), hpQ _ (Or.inr rfl)]
    simp only [smul_eq_mul, mul_zero, add_zero, ← mul_sub]
    rw [pderiv_sub_pderiv_esymmOn (mem_sdiff.mpr ⟨hA _, by simp [hne _ (Or.inl rfl)]⟩)
      (mem_sdiff.mpr ⟨hA _, by simp [hne _ (Or.inr rfl)]⟩) (fun h => by cases pair.injective h) r,
      hset, Fin.prod_univ_succ]
    simp only [pair', Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr]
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
  have h := diffPDeriv_esymmOn (R := R) pair univ (fun _ => mem_univ _) 0
  simp only [zero_add, esymmOn, powersetCard_zero, sum_singleton, prod_empty, mul_one] at h
  exact h ▸ diffPDeriv_mem_range_partialDerivatives _ _ _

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

/-- Ballot-number identity: for `1 ≤ k` and `2 * k ≤ n`, there are exactly
`n.choose k - n.choose (k - 1)` ballot `k`-subsets of `Fin n`. -/
private theorem card_ballotSubsets {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    #(ballotSubsets n k) = n.choose k - n.choose (k - 1) := by
  suffices ∀ n k : ℕ, 2 * k ≤ n + 1 →
      #(ballotSubsets n k) + (if k = 0 then 0 else n.choose (k - 1)) = n.choose k by
    have h := this n k (by omega)
    simp only [show k ≠ 0 by omega, ↓reduceIte] at h
    omega
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [ballotSubsets, filter_singleton, IsBallotSubset]
  | succ n ih =>
    rintro (_ | k) hk
    · simp [ballotSubsets, filter_singleton, IsBallotSubset]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hlt : n + 1 < 2 * (k + 1)
      · have hempty : ballotSubsets (n + 1) (k + 1) = ∅ :=
          filter_eq_empty_iff.mpr fun S hS hbal => by
          have := hbal (Fin.last n)
          rw [filter_true_of_mem fun x _ => Fin.le_last x, (mem_powersetCard.mp hS).2] at this
          simp only [Fin.val_last] at this
          omega
        rw [hempty, card_empty, zero_add, show n + 1 = 2 * k + 1 by omega,
          Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + (k + 1) by omega)]
      · let lift (b : Bool) (T : Finset (Fin n)) :=
          if b then insert (Fin.last n) (T.map Fin.castSuccEmb) else T.map Fin.castSuccEmb
        let drop (S : Finset (Fin (n + 1))) :=
          S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
        have hfilt (b : Bool) (T : Finset (Fin n)) (m : Fin n) :
            #((lift b T).filter (· ≤ m.castSucc)) = #(T.filter (· ≤ m)) := by
          rw [← card_map (s := T.filter (· ≤ m)) Fin.castSuccEmb]
          exact congrArg card (Finset.ext fun x => Fin.lastCases
            (by cases b <;> simp [lift, not_le.mpr (Fin.castSucc_lt_last m)])
            (fun y => by cases b <;> simp [lift, Fin.castSucc_ne_last]) x)
        have hlift_drop (b : Bool) (S : Finset (Fin (n + 1)))
            (hb : (Fin.last n ∈ S) ↔ b = true) : lift b (drop S) = S :=
          Finset.ext fun x => Fin.lastCases (by cases b <;> simp [lift, hb])
            (fun y => by cases b <;> simp [lift, drop, Fin.castSucc_ne_last]) x
        have hcount (b : Bool) (r : ℕ) (hr : r + b.toNat = k + 1) :
            #((ballotSubsets (n + 1) (k + 1)).filter fun S => (Fin.last n ∈ S) ↔ b = true) =
              #(ballotSubsets n r) := by
          refine card_nbij' drop (lift b) ?_ ?_
            (fun S hS => hlift_drop b S (mem_filter.mp (mem_coe.mp hS)).2)
            (fun T _ => Finset.ext fun y => by
              cases b <;> simp [lift, drop, Fin.castSucc_ne_last]) <;>
            simp only [Set.MapsTo, ballotSubsets, mem_coe, mem_filter, mem_powersetCard,
              subset_univ, true_and]
          · rintro S ⟨⟨hSc, hSb⟩, hlast⟩
            have hS_eq := hlift_drop b S hlast
            refine ⟨by
                have := congrArg Finset.card hS_eq
                cases b <;> simp [lift, Fin.castSucc_ne_last, hSc] at this hr <;> omega,
              fun m => by simpa [← hfilt b (drop S) m, hS_eq] using hSb m.castSucc⟩
          · rintro T ⟨hTc, hTb⟩
            have hcard : #(lift b T) = k + 1 := by
              cases b <;> simp [lift, Fin.castSucc_ne_last, hTc] at hr ⊢ <;> omega
            refine ⟨⟨hcard, Fin.lastCases
                (by simpa [filter_true_of_mem fun x _ => Fin.le_last x, hcard] using
                  show 2 * (k + 1) ≤ n + 1 by omega)
                fun m => by simpa [hfilt b T m] using hTb m⟩,
              by cases b <;> simp [lift, Fin.castSucc_ne_last]⟩
        rw [← card_filter_add_card_filter_not (s := ballotSubsets (n + 1) (k + 1))
            (p := (Fin.last n ∈ ·)),
          (by simpa only [iff_true] using hcount true k rfl :
            #((ballotSubsets (n + 1) (k + 1)).filter (Fin.last n ∈ ·)) = #(ballotSubsets n k)),
          (by simpa only [Bool.false_eq_true, iff_false] using hcount false (k + 1) rfl :
            #((ballotSubsets (n + 1) (k + 1)).filter (¬Fin.last n ∈ ·)) =
              #(ballotSubsets n (k + 1)))]
        have hck : (n + 1).choose k = n.choose k + (if k = 0 then 0 else n.choose (k - 1)) := by
          cases k with
          | zero => simp
          | succ j =>
            simpa [Nat.succ_eq_add_one] using (Nat.choose_succ_succ n j).trans (add_comm _ _)
        have ih1 := ih (k + 1) (by omega)
        have ih2 := ih k (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih1
        simp only [hck, Nat.choose_succ_succ n k, Nat.succ_eq_add_one]
        omega

/-- Every ballot `k`-subset `S ⊆ Fin n` (`2 * k ≤ n`) admits an explicit left-matching
`pair : Fin k ⊕ Fin k ↪ Fin n` whose right image is `S` and `pair (.inl j) < pair (.inr j)`
for all `j`, constructed simply by pairing the `j`-th element of `Sᶜ` with the `j`-th element
of `S`. -/
private theorem exists_leftMatching_of_ballot {n k : ℕ} (hn : 2 * k ≤ n)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n k) :
    ∃ pair : Fin k ⊕ Fin k ↪ Fin n,
      univ.image (fun j => pair (.inr j)) = S ∧
      ∀ j : Fin k, pair (.inl j) < pair (.inr j) := by
  have hScard : #S = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have hCcard : #Sᶜ = n - k := by rw [card_compl, Fintype.card_fin, hScard]
  let b : Fin k ↪o Fin n := S.orderEmbOfFin hScard
  let c : Fin (n - k) ↪o Fin n := Sᶜ.orderEmbOfFin hCcard
  let a : Fin k ↪o Fin n := (Fin.castLEOrderEmb (by omega : k ≤ n - k)).trans c
  refine ⟨⟨Sum.elim a b, a.injective.sumElim b.injective fun i j h =>
      (mem_compl.mp (orderEmbOfFin_mem Sᶜ hCcard _)) (h ▸ orderEmbOfFin_mem S hScard j)⟩,
    image_orderEmbOfFin_univ S hScard, fun j => ?_⟩
  change a j < b j
  have hSge : j.val + 1 ≤ #(S.filter (· ≤ b j)) := by
    simpa [card_image_of_injective _ b.injective, Fin.card_Iic] using card_le_card
      (show (Iic j).image b ⊆ S.filter (· ≤ b j) from image_subset_iff.mpr fun i hi =>
        mem_filter.mpr ⟨orderEmbOfFin_mem S hScard i, b.le_iff_le.mpr (mem_Iic.mp hi)⟩)
  have hbalj := (mem_filter.mp hS).2 (b j)
  by_contra hle
  push Not at hle
  have hcov : Iio (b j) ⊆ (Iio j).image b ∪ (Iio (⟨j.val, by omega⟩ : Fin (n - k))).image c := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨i, rfl⟩ : x ∈ Set.range b := (range_orderEmbOfFin S hScard).symm ▸ hxS
      exact mem_union_left _ (mem_image.mpr ⟨i, mem_Iio.mpr (b.lt_iff_lt.mp (mem_Iio.mp hx)), rfl⟩)
    · obtain ⟨i, rfl⟩ : x ∈ Set.range c :=
        (range_orderEmbOfFin Sᶜ hCcard).symm ▸ mem_compl.mpr hxS
      exact mem_union_right _
        (mem_image.mpr ⟨i, mem_Iio.mpr (c.lt_iff_lt.mp (lt_of_lt_of_le (mem_Iio.mp hx) hle)), rfl⟩)
  have hcard :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  simp only [Fin.card_Iio] at hcard
  omega

private noncomputable def indicatorMonom {n : ℕ} (T : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ T, Finsupp.single i 1

private theorem indicatorMonom_injective {n : ℕ} :
    Function.Injective (indicatorMonom (n := n)) := by
  intro T₁ T₂ heq
  ext i
  have h := DFunLike.congr_fun heq i
  simp only [indicatorMonom, sum_apply, Finsupp.single_apply, sum_boole, Nat.cast_id,
    filter_eq] at h
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp_all

private def indexSum {n : ℕ} (T : Finset (Fin n)) : ℕ :=
  ∑ i ∈ T, i.val

private theorem polytabloid_coeff_of_indexSum_le {K : Type*} [Field K] {n k : ℕ}
    (pair : Fin k ⊕ Fin k ↪ Fin n) {S T : Finset (Fin n)}
    (hS : univ.image (fun j => pair (.inr j)) = S)
    (hlt : ∀ j : Fin k, pair (.inl j) < pair (.inr j))
    (hle : indexSum S ≤ indexSum T) :
    (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)) : MvPolynomial (Fin n) K)).coeff
      (indicatorMonom T) = if T = S then 1 else 0 := by
  let choice (t : Finset (Fin k)) (j : Fin k) : Fin n :=
    if j ∈ t then pair (.inl j) else pair (.inr j)
  have hchoice_inj (t : Finset (Fin k)) : Function.Injective (choice t) := fun i j h => by
    dsimp only [choice] at h
    split_ifs at h <;> have := pair.injective h <;> simp_all
  have hterm (t : Finset (Fin k)) :
      (∏ j ∈ univ \ t, (X (pair (.inr j)) : MvPolynomial (Fin n) K)) *
        (∏ j ∈ t, X (pair (.inl j))) = monomial (indicatorMonom (univ.image (choice t))) 1 := by
    rw [indicatorMonom, sum_image (fun _ _ _ _ h => hchoice_inj t h), monomial_sum_one,
      ← prod_sdiff (subset_univ t)]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun j hj => by simp [MvPolynomial.X, choice, (mem_sdiff.mp hj).2])
      (prod_congr rfl fun j hj => by simp [MvPolynomial.X, choice, hj])
  rw [prod_sub, coeff_sum, sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · rw [card_empty, pow_zero, one_mul, hterm,
      show univ.image (choice ∅) = S by simpa [choice] using hS,
      coeff_monomial]
    exact if_congr indicatorMonom_injective.eq_iff rfl rfl
  · intro t _ ht
    rw [mul_assoc, hterm, ← map_one C, ← map_neg C, ← map_pow C, ← smul_eq_C_mul,
      AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
    obtain ⟨j₀, hj₀⟩ := ne_empty_iff_nonempty.mp ht
    have hlt' : indexSum (univ.image (choice t)) < indexSum S := by
      rw [indexSum, sum_image (fun _ _ _ _ h => hchoice_inj t h), ← hS, indexSum,
        sum_image (fun _ _ _ _ h => Sum.inr.inj (pair.injective h))]
      exact sum_lt_sum (fun j _ => by
        dsimp only [choice]
        split_ifs
        · exact (hlt j).le
        · exact le_rfl)
        ⟨j₀, mem_univ j₀, by simp [choice, hj₀, hlt j₀]⟩
    have hne : indicatorMonom (univ.image (choice t)) ≠ indicatorMonom T := fun h => by
      rw [indicatorMonom_injective h] at hlt'
      omega
    simp [hne.symm]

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
    let supp := univ.filter fun S : B => c S ≠ 0
    obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := exists_max_image supp (fun S : B => indexSum S.val)
      (let ⟨S, hS⟩ := hne; ⟨S, mem_filter.mpr ⟨mem_univ S, hS⟩⟩)
    have hzero : (∑ S : B, c S • (v S).val).coeff (indicatorMonom S₀.val) = 0 := by
      simpa using congrArg (fun p : LinearMap.range _ => p.val.coeff (indicatorMonom S₀.val)) hc
    rw [coeff_sum, sum_eq_single_of_mem S₀ (mem_univ _)] at hzero
    · simp only [v, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        polytabloid_coeff_of_indexSum_le (pair S₀) (hpair_img S₀) (hpair_lt S₀) le_rfl,
        ↓reduceIte, mul_one] at hzero
      exact (mem_filter.mp hS₀_mem).2 hzero
    · intro S _ hSne
      by_cases hcS : c S = 0
      · simp [hcS]
      · simp only [v, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          polytabloid_coeff_of_indexSum_le (pair S) (hpair_img S) (hpair_lt S)
            (hS₀_max S (mem_filter.mpr ⟨mem_univ S, hcS⟩)),
          show S₀.val ≠ S.val from fun h => hSne (Subtype.ext h.symm), ↓reduceIte, mul_zero]
  simpa [B, Cardinal.mk_fintype, card_ballotSubsets hk hn] using hli.cardinal_lift_le_rank

end BallotRank

end Cslib.ForMathlib.MvPolynomial

/-! ### Exponential `DepthThree` lower bound vs. Ben-Or `(n + 1)`-gate upper bound -/

namespace Cslib.Circuits.DepthThree

open MvPolynomial Cslib.ForMathlib.MvPolynomial Finset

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
  exact_mod_cast (choose_sub_le_rank_partialDerivatives_esymm hk hn).trans h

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
    simpa [show 2 * (2 * k) = 4 * k by omega] using
      Nat.pow_mul_choose_le_choose_mul (by omega : 1 ≤ 2) (2 * k) k
  have htwo : 2 * (4 * k).choose (k - 1) ≤ (4 * k).choose k := by
    simpa only [pow_one] using
      Nat.pow_mul_choose_sub_le_choose_of_mul_le (m := 4 * k) (ℓ := k) (s := 1) (q := 2)
        hk (by omega)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hsub : (4 * k).choose k ≤ 2 * ((4 * k).choose k - (4 * k).choose (k - 1)) := by omega
  have hpos := Nat.choose_pos (show k ≤ 2 * k by omega)
  nlinarith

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
  | 0, f => by simp [sumTermsCircuit, Circuit.eval_oneGate]
  | m + 1, f => by
    have ih := eval_sumTermsCircuit value m (fun i => f i.castSucc)
    rw [Fin.sum_univ_castSucc, ← ih]
    dsimp only [sumTermsCircuit, Circuit.eval, Function.comp_apply, Matrix.cons_val_zero]
    rw [Program.trace_gate_last]
    simp only [SumOfTerms.interpretation_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Program.trace_gate_last, SumOfTerms.interpretation_term, Wire.Renaming.castSucc_apply,
      Program.trace_gate_castSucc]

private theorem cost_sumTermsCircuit {T : Type*} :
    ∀ (m : ℕ) (f : Fin (m + 1) → T),
      (sumTermsCircuit m f).program.cost SumOfTerms.termCost = m + 1
  | 0, f => by simp [sumTermsCircuit, Circuit.oneGate, Program.cost_gate]
  | m + 1, f => by
    simp [sumTermsCircuit, Program.cost_gate, cost_sumTermsCircuit m]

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
    obtain rfl : d = 0 := by omega
    exact ⟨Circuit.oneGate (.term ⟨Fin.elim0, Fin.elim0⟩) Fin.elim0,
      by simp [Circuit.eval_oneGate, Term.polynomial], by simp [Circuit.oneGate, Program.cost_gate]⟩
  | succ n' =>
    let N := n' + 1
    let c : Fin (N + 1) → K := fun j => (Lagrange.basis univ α j).coeff (N - d)
    have hlag (r : ℕ) (hr : r ≤ N) :
        ∑ j : Fin (N + 1), c j * (α j) ^ (N - r) = if r = d then 1 else 0 := by
      have hcoeff := congrArg (fun p : Polynomial K => p.coeff (N - d))
        (Lagrange.eq_interpolate (s := univ) (v := α) (f := Polynomial.X ^ (N - r))
          (Set.injOn_of_injective α.injective) (by
            rw [Polynomial.degree_X_pow, card_univ, Fintype.card_fin]
            exact_mod_cast (show N - r < N + 1 by omega)))
      simp only [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul] at hcoeff
      simpa [c, mul_comm, show N - d = N - r ↔ r = d by omega] using hcoeff.symm
    let benOrTerm (j : Fin (N + 1)) : Term K (Fin N) N :=
      { coefficients := fun i => if i = 0 then Pi.single 0 (c j) else Pi.single i 1
        constants := fun i => if i = 0 then c j * α j else α j }
    have hterm_poly (j : Fin (N + 1)) :
        (benOrTerm j).polynomial = C (c j) * ∏ i : Fin N, (X i + C (α j)) := by
      rw [Term.polynomial, Fin.prod_univ_succ (n := n'), Fin.prod_univ_succ (n := n'), ← mul_assoc]
      exact congrArg₂ (· * ·)
        (by simp [benOrTerm, Pi.single_apply, sum_ite_eq', smul_eq_C_mul, mul_add])
        (prod_congr rfl fun i _ => by
          simp [benOrTerm, Fin.succ_ne_zero i, Pi.single_apply, sum_ite_eq'])
    have hvieta (j : Fin (N + 1)) :
        (∏ i : Fin N, (X i + C (α j))) =
          ∑ r ∈ range (N + 1), esymm (Fin N) K r * C ((α j) ^ (N - r)) := by
      simpa [add_comm, map_pow, Polynomial.eval_prod, Polynomial.eval_finsetSum, Fintype.card_fin]
        using congrArg (Polynomial.eval (C (α j))) (prod_C_add_X_eq_sum_esymm K (Fin N))
    refine ⟨sumTermsCircuit N benOrTerm, ?_, by rw [cost_sumTermsCircuit]⟩
    rw [eval_sumTermsCircuit]
    trans ∑ r ∈ range (N + 1), esymm (Fin N) K r * C (∑ j : Fin (N + 1), c j * (α j) ^ (N - r))
    · sum_ring [hterm_poly, hvieta, map_sum, map_mul]
    · rw [sum_eq_single_of_mem d (mem_range.mpr (by omega))]
      · simp [hlag d hd, N]
      · intro r hr hrd
        simp [hlag r (Nat.lt_succ_iff.mp (mem_range.mp hr)), hrd]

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
