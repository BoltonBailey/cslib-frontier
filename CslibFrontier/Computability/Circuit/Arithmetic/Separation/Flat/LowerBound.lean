/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flat.NetworkTensor
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProjection
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.BorderCover
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flat.Convexity
import CslibFrontier.Foundations.Analysis.Normed.Module.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Hubs
import CslibFrontier.Tactic.SumRing

/-!
# Balanced products and the first flat-case lower bound: Lemma E.4 and Proposition E.5

Balanced product decompositions of small arithmetic circuits (`Flat.exists_balanced_products`,
Lemma E.4 of [AnthropicVPVNP2026], also proving the exact-size claim of
[OpenAI2026HamiltonianPermanent], Lemma 3.3, while degree-component border size remains open in
#8623), the numerical wire-sum bound (`Flat.lower_numbers`), hub-tensor coverings of small circuits
(`Flat.coveredBy_hubTensor`, `Flat.networkTensor_coveredBy_hubTensor`), and Proposition E.5
(`Flat.networkPolynomial_size_ge`): for every `k ≥ 2` and sufficiently large `ℓ`, every circuit for
`f_{k,ℓ}` has at least `2 ^ (ℓ k^{3/2} / 6)` nodes.

## Main definitions

* `Flat.balancedSets`: balanced sets of blocks `k ≤ 3 |S| ≤ 2 k`.

## Main results

* `Flat.card_balancedSets_le`, `Flat.balancedSets_nonempty`,
  `Flat.exists_balanced_products_of_steps`, `Flat.exists_balanced_products`: Lemma E.4
  (balanced products).
* `Flat.sum_pair_add_add_swap`, `Flat.lower_numbers`: numerical inequalities for Proposition E.5.
* `Flat.coveredBy_hubTensor`, `Flat.networkTensor_coveredBy_hubTensor`,
  `Flat.networkTensor_borderCoveredBy_hubTensor`, `Flat.networkPolynomial_size_ge`: hub-tensor
  covering (exact and approximate) and Proposition E.5.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Lemma E.4 and Proposition E.5 (pp. 33–34); modules `Nc.CaseI.Multi`, `Nc.CaseI.Lower`, and
  `Paper.Flat`
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 3.3
  ][OpenAI2026HamiltonianPermanent] (balanced cuts), the claim for exact circuit size
-/

/-! ## Balanced products -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset MvPolynomial

variable {σ K : Type*} [CommSemiring K] {k : ℕ}

/-- The balanced subsets of a set of blocks. -/
private def bal (S : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  S.powerset.filter fun A => k ≤ 3 * A.card ∧ 3 * A.card ≤ 2 * k

private theorem mem_bal {S A : Finset (Fin k)} :
    A ∈ bal S ↔ A ⊆ S ∧ k ≤ 3 * A.card ∧ 3 * A.card ≤ 2 * k := by
  rw [bal, mem_filter, mem_powerset]

/-! ### Balanced sets -/

/-- The balanced sets of nodes: the sets `S` of nodes with `k ≤ 3 |S| ≤ 2 k`. -/
def balancedSets (k : ℕ) : Finset (Finset (Fin k)) := {S | k ≤ 3 * #S ∧ 3 * #S ≤ 2 * k}

/-- The balanced sets are those with `k ≤ 3 |S| ≤ 2 k`. -/
@[simp] theorem mem_balancedSets {S : Finset (Fin k)} :
    S ∈ balancedSets k ↔ k ≤ 3 * #S ∧ 3 * #S ≤ 2 * k := by
  simp [balancedSets]

/-- There are at most `2 ^ k` balanced sets. -/
theorem card_balancedSets_le (k : ℕ) : #(balancedSets k) ≤ 2 ^ k :=
  (card_filter_le _ _).trans_eq (by simp)

/-- There is a balanced set of `k ≥ 2` nodes. -/
theorem balancedSets_nonempty (hk : 2 ≤ k) : (balancedSets k).Nonempty := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := k / 2)
    (by simp only [card_univ, Fintype.card_fin]; omega)
  exact ⟨S, mem_balancedSets.2 (by omega)⟩

/-- `f` is a sum, over the gates `δ < s` and the balanced sets `A ⊆ S`, of the part of the gate
on `A` times a polynomial that is set-multilinear on the rest of `S`. -/
private def Dec (blk : σ → Fin k) (l : ℕ → MvPolynomial σ K) (s : ℕ) (S : Finset (Fin k))
    (f : MvPolynomial σ K) : Prop :=
  ∃ h : Fin s → Finset (Fin k) → MvPolynomial σ K,
    (∀ δ, ∀ A ∈ bal S, IsSetMultilinear blk (S \ A) (h δ A)) ∧
      f = ∑ δ : Fin s, ∑ A ∈ bal S, smProj blk A (l δ) * h δ A

section Dec

variable {blk : σ → Fin k} {l : ℕ → MvPolynomial σ K} {s : ℕ} {S : Finset (Fin k)}

private theorem Dec.zero : Dec blk l s S 0 :=
  ⟨fun _ _ => 0, fun _ _ _ => .zero, by simp⟩

private theorem Dec.add {f g : MvPolynomial σ K} (hf : Dec blk l s S f) (hg : Dec blk l s S g) :
    Dec blk l s S (f + g) := by
  obtain ⟨h, h1, rfl⟩ := hf
  obtain ⟨h', h1', rfl⟩ := hg
  refine ⟨fun δ A => h δ A + h' δ A, fun δ A hA => (h1 δ A hA).add (h1' δ A hA), ?_⟩
  simp only [mul_add, sum_add_distrib]

private theorem Dec.sum {ι : Type*} (B : Finset ι) {f : ι → MvPolynomial σ K}
    (hf : ∀ i ∈ B, Dec blk l s S (f i)) : Dec blk l s S (∑ i ∈ B, f i) := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using Dec.zero
  | insert i B hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self i B)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- One product: the part of a gate on a balanced set, times a polynomial on the rest. -/
private theorem Dec.single {A : Finset (Fin k)} (hA : A ∈ bal S) {δ : ℕ} (hδ : δ < s)
    {q : MvPolynomial σ K} (hq : IsSetMultilinear blk (S \ A) q) :
    Dec blk l s S (smProj blk A (l δ) * q) := by
  classical
  refine ⟨fun δ' A' => if δ' = ⟨δ, hδ⟩ ∧ A' = A then q else 0, fun δ' A' _ => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h.2 ▸ hq
    · exact .zero
  · simp [ite_and, mul_ite, hA]

/-- A decomposition on `S` times a polynomial on the rest of a larger set `S'`. -/
private theorem Dec.mul {S' : Finset (Fin k)} (hS : S ⊆ S') {f q : MvPolynomial σ K}
    (hf : Dec blk l s S f) (hq : IsSetMultilinear blk (S' \ S) q) :
    Dec blk l s S' (f * q) := by
  classical
  obtain ⟨h, h1, rfl⟩ := hf
  have hsub : bal S ⊆ bal S' := fun A hA =>
    mem_bal.2 ⟨(mem_bal.1 hA).1.trans hS, (mem_bal.1 hA).2⟩
  refine ⟨fun δ A => if A ∈ bal S then h δ A * q else 0, fun δ A _ => ?_, ?_⟩
  · dsimp only
    split_ifs with hA
    · have hSA : S' \ A = S \ A ∪ S' \ S := by
        have := (mem_bal.1 hA).1
        ext i
        simp only [mem_union, mem_sdiff]
        grind
      rw [hSA]
      exact (h1 δ A hA).mul hq (disjoint_left.2 fun i hi hi' =>
        (mem_sdiff.1 hi').2 (mem_sdiff.1 hi).1)
    · exact .zero
  · rw [sum_mul]
    refine sum_congr rfl fun δ _ => ?_
    rw [sum_mul, ← sum_subset hsub fun A _ hA => by simp only [ite_eq_right hA, mul_zero]]
    exact sum_congr rfl fun A hA => by simp only [ite_eq_left hA, mul_assoc]

end Dec

/-- The induction over the gates: the part of a gate on more than `2 k / 3` blocks is a sum of
balanced products. -/
private theorem dec_gate {s : ℕ} {l : ℕ → MvPolynomial σ K} (blk : σ → Fin k)
    (hl : ∀ γ < s, (∃ i, l γ = X i) ∨ (∃ a, l γ = C a) ∨
      (∃ i < γ, ∃ j < γ, l γ = l i + l j) ∨ (∃ i < γ, ∃ j < γ, l γ = l i * l j))
    (hk : 2 ≤ k) (γ : Fin s) (S : Finset (Fin k)) (hS : 2 * k < 3 * S.card) :
    Dec blk l s S (smProj blk S (l γ)) := by
  induction γ using (measure (Fin.val : Fin s → ℕ)).wf.induction generalizing S with
  | h γ ih =>
    have prev (i : ℕ) (hi : i < γ.val) := ih ⟨i, hi.trans γ.isLt⟩ hi
    rcases hl γ γ.isLt with ⟨i, h1⟩ | ⟨c, h1⟩ | ⟨i, hi, j, hj, h1⟩ | ⟨i, hi, j, hj, h1⟩
    · rw [h1, smProj_X, ite_eq_right fun h => by rw [h, card_singleton] at hS; omega]
      exact Dec.zero
    · rw [h1, smProj_C, ite_eq_right fun h => by rw [h, card_empty] at hS; omega]
      exact Dec.zero
    · rw [h1, map_add]
      exact (prev i hi S hS).add (prev j hj S hS)
    · rw [h1, smProj_mul]
      refine Dec.sum _ fun A hA => ?_
      have hAS := mem_powerset.1 hA
      have hcard : (S \ A).card + A.card = S.card := card_sdiff_add_card_eq_card hAS
      have hSA : S \ (S \ A) = A := Finset.sdiff_sdiff_eq_self hAS
      by_cases c1 : 2 * k < 3 * A.card
      · exact (prev i hi A c1).mul hAS (isSetMultilinear_smProj blk _ _)
      by_cases c2 : k ≤ 3 * A.card
      · exact Dec.single (mem_bal.2 ⟨hAS, c2, by omega⟩) (by omega)
          (isSetMultilinear_smProj blk _ _)
      rw [mul_comm]
      by_cases c3 : 2 * k < 3 * (S \ A).card
      · exact (prev j hj _ c3).mul sdiff_subset
          (hSA.symm ▸ isSetMultilinear_smProj blk _ _)
      · exact Dec.single (mem_bal.2 ⟨sdiff_subset, by omega, by omega⟩) (by omega)
          (hSA.symm ▸ isSetMultilinear_smProj blk _ _)

/-- **Balanced products, for a list of gates** ([AnthropicVPVNP2026], Lemma E.4). If every entry
`l γ`, `γ < s`, of a list of polynomials is a variable, a constant, or the sum or product of two
earlier entries, then the set-multilinear part of an entry on all of `k ≥ 2` blocks is a sum, over
the sets `S` of blocks with `k ≤ 3 |S| ≤ 2 k`, of `s` products of a polynomial that is
set-multilinear on `S` and one that is set-multilinear on the other blocks. -/
theorem exists_balanced_products_of_steps {s : ℕ} {l : ℕ → MvPolynomial σ K} (blk : σ → Fin k)
    (hl : ∀ γ < s, (∃ i, l γ = X i) ∨ (∃ a, l γ = C a) ∨
      (∃ i < γ, ∃ j < γ, l γ = l i + l j) ∨ (∃ i < γ, ∃ j < γ, l γ = l i * l j))
    (hk : 2 ≤ k) {γ : ℕ} (hγ : γ < s) :
    ∃ g h : Finset (Fin k) → Fin s → MvPolynomial σ K,
      (∀ S δ, IsSetMultilinear blk S (g S δ)) ∧ (∀ S δ, IsSetMultilinear blk Sᶜ (h S δ)) ∧
      smProj blk univ (l γ) =
        ∑ S ∈ balancedSets k, ∑ δ, g S δ * h S δ := by
  classical
  obtain ⟨h, h1, h2⟩ := dec_gate blk hl hk ⟨γ, hγ⟩ univ (by simp; omega)
  have hbal : bal (univ : Finset (Fin k)) = balancedSets k := by
    ext S
    simp [mem_bal]
  refine ⟨fun S δ => smProj blk S (l δ), fun S δ => if S ∈ bal univ then h δ S else 0,
    fun S δ => isSetMultilinear_smProj blk S _, fun S δ => ?_, ?_⟩
  · dsimp only
    split_ifs with hS
    · exact compl_eq_univ_sdiff S ▸ h1 δ S hS
    · exact .zero
  · rw [h2, sum_comm, ← hbal]
    exact sum_congr rfl fun S hS => sum_congr rfl fun δ _ => by simp only [ite_eq_left hS]

/-- **Balanced products** ([AnthropicVPVNP2026], Lemma E.4). If a polynomial is computed by a
circuit with at most `s` nodes, then its set-multilinear part on all of `k ≥ 2` blocks of
variables is a sum, over the sets `S` of blocks with `k ≤ 3 |S| ≤ 2 k`, of `s` products of a
polynomial that is set-multilinear on `S` and one that is set-multilinear on the other blocks. -/
theorem exists_balanced_products {P : MvPolynomial σ K} {s : ℕ} (hP : ComputedWithin P s)
    (blk : σ → Fin k) (hk : 2 ≤ k) :
    ∃ g h : Finset (Fin k) → Fin s → MvPolynomial σ K,
      (∀ S δ, IsSetMultilinear blk S (g S δ)) ∧ (∀ S δ, IsSetMultilinear blk Sᶜ (h S δ)) ∧
      smProj blk univ P =
        ∑ S ∈ balancedSets k, ∑ δ, g S δ * h S δ := by
  obtain ⟨l, hl, γ, hγ, rfl⟩ := hP.exists_steps
  exact exists_balanced_products_of_steps blk hl hk hγ

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Numerical inequalities for Proposition E.5 -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset

variable {k : ℕ}

/-- A sum over the ends of the wires, with an error `δ` at each end, is the sum over the ordered
pairs of distinct nodes plus `δ` for each of the `k (k - 1)` ends. -/
theorem sum_pair_add_add_swap (G : Fin k → Fin k → ℝ) (δ : ℝ) :
    ∑ e : Pair k, ((G e.low e.high + δ) + (G e.high e.low + δ)) =
      (∑ a, ∑ b, if a = b then 0 else G a b) + 2 * ((k : ℝ) * (k - 1) / 2) * δ := by
  sum_ring [← sum_pair_add_swap, ← sum_pair_one]

/-- **The numbers of the lower bound.** -/
theorem lower_numbers {k ℓ c N δ S1 S2 S3 lg : ℝ} (hk1 : 1 ≤ k) (hℓ0 : 0 ≤ ℓ) (hc : 0 ≤ c)
    (hN : N = k * (k - 1) / 2) (hδ : δ = 1 / (150 * k)) (hlog : 0 ≤ lg) (hℓc : 100 * c ≤ ℓ)
    (hw : N * (1 - δ) ≤ c * S1) (hh : c * S2 ≤ N - k / 12 + 2 * N * δ)
    (hm : c * S3 ≤ 1 / (3 * √k) + δ) (h1 : ℓ * S1 ≤ k + ℓ * S2 + S3 * lg) :
    ℓ * (k * √k) / 6 ≤ lg := by
  have h3 : ℓ * (N * (1 - δ)) ≤
      c * k + ℓ * (N - k / 12 + 2 * N * δ) + (1 / (3 * √k) + δ) * lg := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left hw hℓ0,
      mul_le_mul_of_nonneg_left hh hℓ0, mul_le_mul_of_nonneg_right hm hlog]
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 ≤ s ∧ s ^ 2 = k :=
    ⟨√k, Real.one_le_sqrt.2 hk1, Real.sq_sqrt (by linarith)⟩
  rw [Real.sqrt_sq (by linarith)] at h3 ⊢
  subst hN hδ
  have hs0 : 0 < s := by linarith
  field_simp at h3
  -- `h3` says `ℓ (792 s⁴ + 108 s²) ≤ 10800 s⁴ c + (3600 s + 72) lg`.
  have h4 : 612 * (ℓ * s ^ 4) ≤ 3672 * (s * lg) := by
    nlinarith [mul_le_mul_of_nonneg_left hℓc (by positivity : (0 : ℝ) ≤ s ^ 4),
      mul_le_mul_of_nonneg_right hs hlog, mul_nonneg hℓ0 (sq_nonneg s)]
  by_contra h
  nlinarith [mul_lt_mul_of_pos_left (not_le.1 h) hs0]

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Hub-tensor coverings and Proposition E.5 -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset MvPolynomial Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.TwoCases
open Cslib.ForMathlib (dist_self_neg)

variable {k : ℕ}

/-! ### The tensor of a small circuit -/

/-- What the nodes see when the ends of the wires hold the strings with the numbers `z`. -/
private abbrev views {ℓ : ℕ} (z : (Σ _ : Pair k, Bool) → Fin (2 ^ ℓ)) :
    Fin k → Fin k → BitString ℓ :=
  assemble fun e d => (BitString.equivFin ℓ).symm (z ⟨e, d⟩)

/-- What the nodes of `S` see depends only on the strings at the ends at these nodes. -/
private theorem ofProd_views_congr {ℓ : ℕ} {S : Finset (Fin k)}
    {z z' : (Σ _ : Pair k, Bool) → Fin (2 ^ ℓ)} (h : ∀ a, a.1.node a.2 ∈ S → z a = z' a) :
    BlockChoice.ofProd S (views z) = BlockChoice.ofProd S (views z') := by
  have key (i : Fin k) (hi : i ∈ S) : views z i = views z' i :=
    assemble_congr (fun e he => by rw [h ⟨e, false⟩ (show e.low ∈ S from he ▸ hi)])
      (fun e he => by rw [h ⟨e, true⟩ (show e.high ∈ S from he ▸ hi)])
  funext i
  exact Subtype.ext (Prod.ext rfl (key i i.property))

/-- **A small circuit routes the network tensor through two hubs** ([AnthropicVPVNP2026], proof of
Proposition E.5, p. 34, by Lemmas E.4 and A.3). Let `P` be a polynomial over a commutative
semiring in the variables of the network polynomial `f_{k,ℓ}`, `k ≥ 2`, computed by a circuit with
at most `s` nodes, and let the ends of the wires be at the parties `π`. Consider the tensor on the
ends whose entry at the strings `z` is the coefficient of `P` at the monomial of what the nodes see
(for `P = f_{k,ℓ}` this is `T_{k,ℓ}`, by `networkTensor_entry`). It is covered by the tensors
`hubTensor` of Lemma A.3, one for each balanced set `S`, with the hubs `o₁ S` and `o₂ S` and a
wire of dimension `s` between them. -/
theorem coveredBy_hubTensor {K : Type} [CommSemiring K] {I : Type} [Fintype I] [DecidableEq I]
    {ℓ : ℕ} {P : MvPolynomial (Fin k × (Fin k → BitString ℓ)) K} {s : ℕ}
    (hP : ComputedWithin P s) (hk : 2 ≤ k) (π : (Σ _ : Pair k, Bool) → I)
    (o₁ o₂ : Finset (Fin k) → I) :
    (push π ((networkTensor K k ℓ).withEntry fun z => P.coeff (blockMonomial Prod.fst univ
        (BlockChoice.ofProd univ (assemble fun e d => (BitString.equivFin ℓ).symm (z ⟨e, d⟩)))))
      ).CoveredBy fun S : balancedSets k => hubTensor K ℓ s π S (o₁ S) (o₂ S) := by
  classical
  obtain ⟨g, h, hg, hh, he⟩ := exists_balanced_products hP Prod.fst hk
  -- the factors of the products of Lemma E.4, as functions of the strings at the ends
  let α (S : Finset (Fin k)) (δ : Fin s) (z : (Σ _ : Pair k, Bool) → Fin (2 ^ ℓ)) : K :=
    (g S δ).coeff (blockMonomial Prod.fst S (BlockChoice.ofProd S (views z)))
  let β (S : Finset (Fin k)) (δ : Fin s) (z : (Σ _ : Pair k, Bool) → Fin (2 ^ ℓ)) : K :=
    (h S δ).coeff (blockMonomial Prod.fst Sᶜ (BlockChoice.ofProd Sᶜ (views z)))
  refine ((CoveredBy.withEntry _ (fun (S : balancedSets k) z => ∑ δ, α S δ z * β S δ z)
    fun z => ?_).push π).mono fun S => ?_
  · rw [withEntry_entry, ← coeff_smProj_of_mem ⟨_, rfl⟩, he, coeff_sum]
    change ∑ S ∈ balancedSets k, _ = _
    rw [← sum_coe_sort]
    exact sum_congr rfl fun S _ => (coeff_sum ..).trans
      (sum_congr rfl fun δ _ => coeff_mul_blockMonomial_ofProd (hg _ δ) (hh _ δ) _)
  · refine (push_le_prod_wire_hubs π _ (fun a => a.1.node a.2 ∈ (S : Finset (Fin k))) (α S) (β S)
      (fun δ z z' hz => by simp only [α, ofProd_views_congr hz])
      (fun δ z z' hz => by simp only [β, ofProd_views_congr fun a ha => hz a (mem_compl.1 ha)])
      (fun z => rfl) (o₁ S) (o₂ S)).trans_eq ?_
    exact congrArg (· * _) (congrArg prod (funext fun a =>
      congrArg (wire K · _ _) (Fintype.card_fin _)))

/-- **A small circuit for `f_{k,ℓ}` routes `T_{k,ℓ}` through two hubs** ([AnthropicVPVNP2026],
proof of Proposition E.5, p. 34): if a circuit with at most `s` nodes computes `f_{k,ℓ}`, `k ≥ 2`,
then `T_{k,ℓ}` with the ends at the parties `π` is covered by the tensors `hubTensor` of the
balanced sets `S`, with the hubs `o₁ S` and `o₂ S` and a wire of dimension `s` between them. -/
theorem networkTensor_coveredBy_hubTensor {K : Type} [CommSemiring K] {I : Type} [Fintype I]
    [DecidableEq I] {ℓ s : ℕ} (hP : ComputedWithin (networkPolynomial K k ℓ) s) (hk : 2 ≤ k)
    (π : (Σ _ : Pair k, Bool) → I) (o₁ o₂ : Finset (Fin k) → I) :
    (push π (networkTensor K k ℓ)).CoveredBy
      fun S : balancedSets k => hubTensor K ℓ s π S (o₁ S) (o₂ S) := by
  have h := coveredBy_hubTensor hP hk π o₁ o₂
  rwa [← congrArg (networkTensor K k ℓ).withEntry (funext networkTensor_entry)] at h

/-- **A small approximating circuit for `f_{k,ℓ}` border-covers `T_{k,ℓ}` by two-hub tensors**
([AnthropicVPVNP2026], §N.2, p. 62, toward Theorem N.5). The source truncates functionals
after applying Lemma E.4. Here truncating the circuit constants to
Laurent polynomials (`ApproximatedWithin.exists_laurentPolynomial`), applying Lemma E.4
(`coveredBy_hubTensor`) over `K[ε, ε⁻¹]`, and clearing denominators
(`exists_borderCoveredBy_of_coveredBy_laurentPolynomial`) gives a border cover of `T_{k,ℓ}` by the
hub tensors of the balanced sets. -/
theorem networkTensor_borderCoveredBy_hubTensor {K : Type} [CommRing K] {I : Type} [Fintype I]
    [DecidableEq I] {ℓ s : ℕ} (hP : ApproximatedWithin (networkPolynomial K k ℓ) s) (hk : 2 ≤ k)
    (π : (Σ _ : Pair k, Bool) → I) (o₁ o₂ : Finset (Fin k) → I) :
    ∃ D : ℕ, (push π (networkTensor K k ℓ)).BorderCoveredBy D
      fun S : balancedSets k => hubTensor K ℓ s π S (o₁ S) (o₂ S) := by
  obtain ⟨Q, hQ, hQf⟩ := hP.exists_laurentPolynomial
  refine exists_borderCoveredBy_of_coveredBy_laurentPolynomial (v := fun x =>
    Q.coeff (blockMonomial Prod.fst univ (BlockChoice.ofProd univ (assemble fun e d =>
      (BitString.equivFin ℓ).symm (x (π ⟨e, d⟩) ⟨⟨e, d⟩, rfl⟩))))) (fun x i hi => ?_)
    ?_
  · have h := hQf (blockMonomial Prod.fst univ (BlockChoice.ofProd univ (assemble fun e d =>
      (BitString.equivFin ℓ).symm (x (π ⟨e, d⟩) ⟨⟨e, d⟩, rfl⟩)))) i hi
    rw [coeff_map, RingTheory.LaurentSeries.coeff_ofLaurentPolynomial] at h
    exact h.trans (if_congr Iff.rfl
      (networkTensor_entry (fun a => x (π a) ⟨a, rfl⟩)).symm rfl)
  · simpa only [hubTensor, mapEntries_mul, mapEntries_prod, mapEntries_wire] using!
      coveredBy_hubTensor hQ hk π o₁ o₂

/-! ### Proposition E.5 -/

/-- If `2 ^ a` is at most a sum of `2 ^ f S` over a nonempty set of at most `2 ^ k` indices, then
`a ≤ k + f S` for one of them. -/
private theorem exists_le_add_of_two_rpow_le_sum {ι : Type*} {B : Finset ι} (hB : B.Nonempty)
    (hcard : #B ≤ 2 ^ k) {a : ℝ} {f : ι → ℝ} (h : (2 : ℝ) ^ a ≤ ∑ S ∈ B, (2 : ℝ) ^ f S) :
    ∃ S ∈ B, a ≤ k + f S := by
  obtain ⟨A, hA, hmax⟩ := exists_max_image B f hB
  refine ⟨A, hA, (Real.rpow_le_rpow_left_iff one_lt_two).1 (h.trans ?_)⟩
  calc ∑ S ∈ B, (2 : ℝ) ^ f S ≤ #B • (2 : ℝ) ^ f A :=
        sum_le_card_nsmul _ _ _ fun S hS =>
          Real.rpow_le_rpow_of_exponent_le one_le_two (hmax S hS)
    _ ≤ (2 : ℝ) ^ k * 2 ^ f A := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast hcard
    _ = 2 ^ ((k : ℝ) + f A) := by rw [Real.rpow_add two_pos, Real.rpow_natCast]

/-- **Paper: Proposition E.5** (a first lower bound for the network polynomial, p. 33). In the flat
case, for every `k ≥ 2` there is `ℓ₀` such that for `ℓ ≥ ℓ₀` every circuit over `K` for
`f_{k,ℓ}` has at least `2 ^ (ℓ k^{3/2} / 6)` nodes. The polynomial here is `networkPolynomial`,
which has a variable for every node and every family of strings; a circuit for the polynomial in
the variables printed in the paper (`networkPolynomialOnViews`) is one for it with the same number
of nodes (`rename_networkPolynomialOnViews`), so the bound holds for that polynomial too. -/
theorem networkPolynomial_size_ge {K : Type} [Field K] (hK : FlatCase K) (hk : 2 ≤ k) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ s : ℕ, ComputedWithin (networkPolynomial K k ℓ) s →
      (2 : ℝ) ^ ((ℓ : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / 6) ≤ s := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  -- the hubs `±x S` of the balanced sets `S`
  choose x hx using fun S : Finset (Fin k) =>
    if hS : S ∈ balancedSets k then
      (exists_norm_eq_sum_dist_endPoint_le (by omega) S (mem_balancedSets.1 hS).1
        (mem_balancedSets.1 hS).2).imp fun _ hx _ => hx
    else ⟨0, fun h => absurd h hS⟩
  -- a spectral point on the ends and the hubs, close to their distances up to the factor `c`
  let place : (Σ _ : Pair k, Bool) ⊕ (Finset (Fin k) × Bool) → EuclideanSpace ℝ (Fin k) :=
    Sum.elim (fun a => endPoint (a.1.node a.2) (a.1.node !a.2))
      fun o => if o.2 then x o.1 else -x o.1
  set δ : ℝ := 1 / (150 * k) with hδ
  obtain ⟨F, c, hc, hF⟩ := (hK k _ place).exists_spectralPoint id (by positivity : 0 < δ)
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_ge (100 * c)
  refine ⟨ℓ₀, fun ℓ hℓ s hP => ?_⟩
  have hs : 1 ≤ s := hP.pos
  -- the network tensor is covered by the hub tensors, with the hubs `(S, true)` and `(S, false)`,
  -- so `F` at it is at most `2 ^ k` times `F` at one of them
  have h1 : F (push Sum.inl (networkTensor K k ℓ)) ≤ ∑ S : balancedSets k,
      F (hubTensor K ℓ s Sum.inl S (.inr (S, true)) (.inr (S, false))) :=
    F.le_sum _ _ (networkTensor_coveredBy_hubTensor hP hk Sum.inl (fun S => .inr (S, true))
      fun S => .inr (S, false))
  rw [apply_push_networkTensor, sum_coe_sort (balancedSets k)
    fun S => F (hubTensor K ℓ s Sum.inl S (.inr (S, true)) (.inr (S, false)))] at h1
  simp only [apply_hubTensor F hs] at h1
  obtain ⟨A, hA, h2⟩ := exists_le_add_of_two_rpow_le_sum (balancedSets_nonempty hk)
    (card_balancedSets_le k) h1
  obtain ⟨hxn, hxs⟩ := hx A hA
  -- the three estimates of the wire exponents by the distances
  have hw : (k : ℝ) * (k - 1) / 2 * (1 - δ) ≤
      c * ∑ e, F.wireExponent (Sum.inl ⟨e, false⟩) (Sum.inl ⟨e, true⟩) := by
    rw [← sum_pair_one, sum_mul, mul_sum]
    refine sum_le_sum fun e _ => ?_
    have h3 := (abs_lt.1 (hF (Sum.inl ⟨e, false⟩) (Sum.inl ⟨e, true⟩))).2
    have h4 : dist (place (Sum.inl ⟨e, false⟩)) (place (Sum.inl ⟨e, true⟩)) = 1 :=
      dist_endPoint e.low_lt_high.ne
    simp only [id, h4] at h3; linarith
  have hh : c * ∑ a, F.wireExponent (Sum.inl a)
      (if a.1.node a.2 ∈ A then .inr (A, true) else .inr (A, false)) ≤
      (k : ℝ) * (k - 1) / 2 - k / 12 + 2 * ((k : ℝ) * (k - 1) / 2) * δ := by
    have h3 (a : Σ _ : Pair k, Bool) : c * F.wireExponent (Sum.inl a)
        (if a.1.node a.2 ∈ A then .inr (A, true) else .inr (A, false)) ≤
          dist (endPoint (a.1.node a.2) (a.1.node !a.2))
            (if a.1.node a.2 ∈ A then x A else -x A) + δ := by
      have h4 := (abs_lt.1 (hF (Sum.inl a)
        (if a.1.node a.2 ∈ A then .inr (A, true) else .inr (A, false)))).1
      split_ifs at h4 ⊢ <;>
        simp only [id, place, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true,
          ite_false] at h4 <;> linarith
    rw [mul_sum]
    calc _ ≤ _ := sum_le_sum fun a _ => h3 a
      _ = ∑ e : Pair k, ((dist (endPoint e.low e.high) (if e.low ∈ A then x A else -x A) + δ) +
          (dist (endPoint e.high e.low) (if e.high ∈ A then x A else -x A) + δ)) := by
        rw [Fintype.sum_sigma]
        exact sum_congr rfl fun e _ => by rw [Fintype.sum_bool]; exact add_comm _ _
      _ = _ := sum_pair_add_add_swap (fun a b => dist (endPoint a b)
          (if a ∈ A then x A else -x A)) δ
      _ ≤ _ := by linarith
  have hm : c * F.wireExponent (.inr (A, true)) (.inr (A, false)) ≤ 1 / (3 * √k) + δ := by
    have h3 := (abs_lt.1 (hF (.inr (A, true)) (.inr (A, false)))).1
    have h4 : dist (place (.inr (A, true))) (place (.inr (A, false))) = 1 / (3 * √k) := by
      change dist (x A) (-x A) = _
      rw [dist_self_neg, hxn]; ring
    simp only [id, h4] at h3; linarith
  have key := lower_numbers hk1 (Nat.cast_nonneg ℓ) hc rfl hδ
    (Real.logb_nonneg one_lt_two (by exact_mod_cast hs)) (hℓ₀.trans (by exact_mod_cast hℓ))
    hw hh hm (h2.trans_eq (add_assoc _ _ _).symm)
  rwa [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add' (Nat.cast_nonneg k) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
    ← Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast hs)]

end Cslib.Circuits.Arithmetic.Separation.Flat

end
