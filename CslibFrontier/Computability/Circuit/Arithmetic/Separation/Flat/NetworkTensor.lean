/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent

/-!
# Wires, network polynomial, and network tensor of the complete network

Wires `low < high` of the complete network on `k` nodes (`Flat.Pair`), the complete-network
polynomial `f_{k,ℓ}` (`Flat.networkPolynomial`) and its node-view assembly (`Flat.assemble`), and
the associated party tensor `T_{k,ℓ}` (`Flat.networkTensor`) and two-hub tensors (`Flat.hubTensor`)
with their spectral-point evaluations.

## Main definitions

* `Flat.Pair`, `Flat.pairEquiv`: wires `low < high` of the complete network.
* `Flat.assemble`, `Flat.networkPolynomial`: node views and complete-network polynomial `f_{k,ℓ}`.
* `Flat.Pair.node`, `Flat.networkTensor`, `Flat.hubTensor`: wire-end tensor `T_{k,ℓ}` and hub
  tensors.

## Main results

* `Flat.sum_pair_add_swap`, `Flat.sum_pair_one`: wire summation and count `k (k - 1) / 2`.
* `Flat.assemble_injective`, `Flat.assemble_congr`, `Flat.coeff_networkPolynomial`: node-view
  injectivity and coefficients of `f_{k,ℓ}`.
* `Flat.networkTensor_entry`, `Flat.apply_push_networkTensor`, `Flat.apply_hubTensor`: entries and
  spectral-point evaluations of `T_{k,ℓ}` and `hubTensor`.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Appendix E (p. 33); modules `Nc.CaseI.Fkl`, `Nc.CaseI.Lower`, and `Paper.Flat`
-/

/-! ## Wires of the complete network -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset

variable {k : ℕ}

/-- A wire of the complete network on `k` nodes: a pair of nodes `low < high`. -/
@[ext]
structure Pair (k : ℕ) where
  /-- The smaller node of a wire. -/
  low : Fin k
  /-- The larger node of a wire. -/
  high : Fin k
  /-- The smaller node precedes the larger node. -/
  low_lt_high : low < high
  deriving DecidableEq

/-- Wires as pairs of nodes in increasing order. -/
@[expose] def pairEquiv (k : ℕ) : Pair k ≃ {e : Fin k × Fin k // e.1 < e.2} where
  toFun e := ⟨(e.low, e.high), e.low_lt_high⟩
  invFun := fun ⟨(a, b), h⟩ => ⟨a, b, h⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePair : Fintype (Pair k) := Fintype.ofEquiv _ (pairEquiv k).symm

/-- A sum over the wires of a term for each end is the sum over the ordered pairs of distinct
nodes. -/
theorem sum_pair_add_swap {M : Type*} [AddCommMonoid M] (G : Fin k → Fin k → M) :
    ∑ e : Pair k, (G e.low e.high + G e.high e.low) = ∑ a, ∑ b, if a = b then 0 else G a b := by
  rw [← (pairEquiv k).symm.sum_comp]
  change ∑ e : {e : Fin k × Fin k // e.1 < e.2}, (G e.val.1 e.val.2 + G e.val.2 e.val.1) = _
  rw [← Fintype.sum_prod_type' (f := fun a b => if a = b then (0 : M) else G a b),
    sum_add_distrib,
    ← sum_subtype (univ.filter fun e : Fin k × Fin k => e.1 < e.2) (by simp)
      (fun e : Fin k × Fin k => G e.1 e.2),
    ← sum_subtype (univ.filter fun e : Fin k × Fin k => e.1 < e.2) (by simp)
      (fun e : Fin k × Fin k => G e.2 e.1), sum_filter, sum_filter,
    Fintype.sum_equiv (Equiv.prodComm _ _) (fun e : Fin k × Fin k => if e.1 < e.2 then G e.2 e.1
      else 0) (fun e => if e.2 < e.1 then G e.1 e.2 else 0) fun e => rfl, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases lt_trichotomy e.1 e.2 with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

/-- The complete network on `k` nodes has `k (k - 1) / 2` wires. -/
theorem sum_pair_one : ∑ _e : Pair k, (1 : ℝ) = k * (k - 1) / 2 := by
  have h := sum_pair_add_swap (k := k) fun _ _ => (1 / 2 : ℝ)
  have h2 (a : Fin k) : ∑ b : Fin k, (if a = b then (0 : ℝ) else 1 / 2) = (k - 1) / 2 := by
    rw [sum_ite, sum_const_zero, zero_add, filter_ne, sum_const, card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_of_lt a.isLt)]
    ring
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h ⊢
  linarith

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Polynomial of the complete network -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset MvPolynomial

variable {k ℓ : ℕ}

/-- What the nodes see when every wire has a string at each of its two ends (`false` for the
smaller node, `true` for the larger one): the node `a` sees, for the node `b`, the string at its
end of the wire between them, and the zero string for itself. -/
@[expose] def assemble (x : Pair k → Bool → BitString ℓ) (a b : Fin k) : BitString ℓ :=
  if h : a < b then x ⟨a, b, h⟩ false else if h : b < a then x ⟨b, a, h⟩ true else fun _ => false

theorem assemble_low (x : Pair k → Bool → BitString ℓ) (e : Pair k) :
    assemble x e.low e.high = x e false :=
  dite_eq_left e.low_lt_high

theorem assemble_high (x : Pair k → Bool → BitString ℓ) (e : Pair k) :
    assemble x e.high e.low = x e true :=
  (dite_eq_right e.low_lt_high.asymm).trans (dite_eq_left e.low_lt_high)

theorem assemble_self (x : Pair k → Bool → BitString ℓ) (a : Fin k) :
    assemble x a a = fun _ => false :=
  (dite_eq_right (lt_irrefl a)).trans (dite_eq_right (lt_irrefl a))

/-- The views of the nodes determine the strings at the ends of the wires. -/
theorem assemble_injective :
    Function.Injective (assemble : (Pair k → Bool → BitString ℓ) → Fin k → Fin k → BitString ℓ) :=
  fun x y h => funext fun e => funext fun d => by
    cases d
    · rw [← assemble_low x, ← assemble_low y, h]
    · rw [← assemble_high x, ← assemble_high y, h]

/-- The view of a node depends only on the strings at the ends at this node. -/
theorem assemble_congr {x y : Pair k → Bool → BitString ℓ} {a : Fin k}
    (hlow : ∀ e : Pair k, e.low = a → x e false = y e false)
    (hhigh : ∀ e : Pair k, e.high = a → x e true = y e true) : assemble x a = assemble y a := by
  funext b
  unfold assemble
  split_ifs with h1 h2
  · exact hlow ⟨a, b, h1⟩ rfl
  · exact hhigh ⟨b, a, h2⟩ rfl
  · rfl

/-- **The polynomial of the complete network** on `k` nodes with strings of `ℓ` bits: the sum,
over the strings on all wires, of the product of the variables of what the nodes see. -/
@[expose] noncomputable def networkPolynomial (F : Type*) [CommSemiring F] (k ℓ : ℕ) :
    MvPolynomial (Fin k × (Fin k → BitString ℓ)) F :=
  ∑ s : Pair k → BitString ℓ, ∏ a, X (a, assemble (fun e _ => s e) a)

variable {F : Type*} [CommSemiring F]

/-- **The coefficients of the polynomial of the complete network.** At the monomial of the views
that come from strings at the ends of the wires, the coefficient is `1` if the two ends of every
wire have the same string, and `0` otherwise. -/
theorem coeff_networkPolynomial (x : Pair k → Bool → BitString ℓ) :
    (networkPolynomial F k ℓ).coeff
        (blockMonomial Prod.fst univ (BlockChoice.ofProd univ (assemble x))) =
      if ∀ e, x e false = x e true then 1 else 0 := by
  classical
  have key (s : Pair k → BitString ℓ) :
      blockMonomial Prod.fst univ (BlockChoice.ofProd univ (assemble fun e _ => s e)) =
          blockMonomial Prod.fst univ (BlockChoice.ofProd univ (assemble x)) ↔
        s = (fun e => x e false) ∧ ∀ e, x e false = x e true := by
    rw [(blockMonomial_injective _ _).eq_iff, BlockChoice.ofProd_injective.eq_iff,
      assemble_injective.eq_iff]
    refine ⟨fun h => ⟨funext fun e => congrFun (congrFun h e) false, fun e => ?_⟩, ?_⟩
    · rw [← h]
    · rintro ⟨rfl, h⟩
      exact funext fun e => funext fun d => by cases d <;> simp only [h e]
  simp only [networkPolynomial, coeff_sum, prod_X_eq_monomial_blockMonomial_ofProd,
    coeff_monomial, fun s => eq_comm.trans (key s), ite_and]
  rw [sum_ite_eq' univ (fun e => x e false), ite_eq_left (mem_univ _)]

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Network tensor and hub tensors -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset MvPolynomial Cslib.PartyTensor

variable {k ℓ : ℕ}

/-- The node at an end of a wire: `e.low` at the end `false`, `e.high` at the end `true`. -/
@[expose] def Pair.node (e : Pair k) (d : Bool) : Fin k := bif d then e.high else e.low

/-- **The tensor `T_{k,ℓ}`** of the network polynomial on the ends of the wires (p. 33): the unit
tensor of size `2^ℓ` on the two ends of every wire. -/
@[expose] def networkTensor (K : Type) [CommSemiring K] (k ℓ : ℕ) :
    PartyTensor K (Σ _ : Pair k, Bool) :=
  outer fun _ => unit K Bool (2 ^ ℓ)

/-- The entries of `T_{k,ℓ}` are the coefficients of the network polynomial: with the index at
every end read as a string of `ℓ` bits, the entry is the coefficient of the monomial of what the
nodes see. -/
theorem networkTensor_entry {K : Type} [CommSemiring K] (z : (Σ _ : Pair k, Bool) → Fin (2 ^ ℓ)) :
    (networkTensor K k ℓ).entry z = (networkPolynomial K k ℓ).coeff (blockMonomial Prod.fst univ
      (BlockChoice.ofProd univ (assemble fun e d => (BitString.equivFin ℓ).symm (z ⟨e, d⟩)))) := by
  rw [coeff_networkPolynomial]
  change ∏ e, (unit K Bool (2 ^ ℓ)).entry (fun d => z ⟨e, d⟩) = _
  simp only [unit_entry, Bool.forall_bool, and_true, true_and, Equiv.apply_eq_iff_eq]
  rw [prod_ite_zero]
  simp only [mem_univ, true_imp_iff, prod_const_one]
  exact if_congr ⟨fun h e => (h e).1, fun h e => ⟨h e, (h e).symm⟩⟩ rfl rfl

variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I] (F : SpectralPoint K I)

/-- A spectral point at `T_{k,ℓ}` with the ends at the parties `π`. -/
theorem apply_push_networkTensor (π : (Σ _ : Pair k, Bool) → I) :
    F (push π (networkTensor K k ℓ)) =
      2 ^ (ℓ * ∑ e, F.wireExponent (π ⟨e, false⟩) (π ⟨e, true⟩)) := by
  rw [networkTensor, F.congr (antisymmRel_push_outer π _), F.map_prod, mul_sum,
    Real.rpow_sum_of_pos two_pos]
  refine prod_congr rfl fun e _ => ?_
  have h : Set.range (fun d => π ⟨e, d⟩) = Set.range ![π ⟨e, false⟩, π ⟨e, true⟩] := by
    ext x
    simp [or_comm]
  rw [F.congr (antisymmRel_push_unit_congr _ _ h _)]
  change F (wire K _ _ _) = _
  rw [F.apply_wire _ _ Nat.one_le_two_pow, Real.rpow_mul two_pos.le]
  norm_cast

/-- **The tensor of Lemma A.3 for a set `S` of nodes** (proof of Proposition E.5, p. 34): a wire
of dimension `2^ℓ` from every end, at the party `π` of the end, to the hub `o₁` if its node is in
`S` and to `o₂` otherwise, and a wire of dimension `L` between the hubs. -/
@[expose] def hubTensor (K : Type) [CommSemiring K] (ℓ L : ℕ) (π : (Σ _ : Pair k, Bool) → I)
    (S : Finset (Fin k)) (o₁ o₂ : I) : PartyTensor K I :=
  prod (fun a : Σ _ : Pair k, Bool => wire K (2 ^ ℓ) (π a) (if a.1.node a.2 ∈ S then o₁ else o₂)) *
    wire K L o₁ o₂

/-- A spectral point at the tensor of Lemma A.3 with a wire of dimension `L ≥ 1` between the
hubs. -/
theorem apply_hubTensor {L : ℕ} (hL : 1 ≤ L) (π : (Σ _ : Pair k, Bool) → I) (S : Finset (Fin k))
    (o₁ o₂ : I) :
    F (hubTensor K ℓ L π S o₁ o₂) = 2 ^ (ℓ * ∑ a, F.wireExponent (π a)
      (if a.1.node a.2 ∈ S then o₁ else o₂) + F.wireExponent o₁ o₂ * Real.logb 2 L) := by
  rw [hubTensor, F.map_mul, F.map_prod, F.apply_wire _ _ hL, Real.rpow_add two_pos, mul_sum,
    Real.rpow_sum_of_pos two_pos, mul_comm (F.wireExponent o₁ o₂), Real.rpow_mul two_pos.le,
    Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hL)]
  refine congrArg (· * _) (prod_congr rfl fun a _ => ?_)
  rw [F.apply_wire _ _ Nat.one_le_two_pow, Real.rpow_mul two_pos.le]
  norm_cast

end Cslib.Circuits.Arithmetic.Separation.Flat

end
