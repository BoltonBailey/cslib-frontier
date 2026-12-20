/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Contraction through bounded vertex fibers

Represent the vertices of a graph by occupied slots in `W × I`, with an executable partial
inverse. Contract each fiber to its vertex in `W`, moving the slot into the edge label. Empty
slots carry self-loops. The new degree is `|I|` times the original degree, and no enumeration or
choice is used by the rotation program.

When every fiber is inhabited, contraction loses at most a factor of `|I|` in the one-sided
spectral gap. Pulling a function back to the original vertices preserves its edge energy, while
a section of the fibers compares the two variances. Laziness turns this into an absolute
spectral gap with an additional factor of two. This is the size-adjustment step needed when
a constructive expander tower supplies only selected vertex counts. Quotient/remainder indexing
also contracts `Fin m` to `Fin n` whenever
`n ≤ m ≤ k*n`. Numbering the tower's vertices and certifying uniform efficiency remain separate.

## Main definitions

* `Cslib.RotationMap.contractDart`: move the slot of a represented vertex into its edge label.
* `Cslib.RotationMap.contractRot`: the functional rotation program.
* `Cslib.RotationMap.contract`: contraction with self-loops in unoccupied slots.
* `Cslib.RotationMap.finSlotEncode`, `Cslib.RotationMap.finSlotDecode`: executable indexing.
* `Cslib.RotationMap.contractFin`: contraction of an indexed graph using those maps.

## Main results

* `Cslib.RotationMap.card_interedges_le_contract`: original crossing darts survive contraction.
* `Cslib.RotationMap.sum_edgeCost_contract`: contraction preserves sums of zero-diagonal edge
  costs, including squared distances.
* `Cslib.RotationMap.le_card_interedges_compl_contract`: inhabited fibers retain edge expansion.
* `Cslib.RotationMap.secondEigenvalue_contract_le`: inhabited fibers lose at most the slot
  count in the one-sided spectral gap.
* `Cslib.RotationMap.spectralExpansion_contract_lazy_le`: laziness gives a spectral gap with
  loss depending only on the number of slots.
* `Cslib.RotationMap.spectralExpansion_contractFin_lazy_le`: the indexed specialization.

The direct contraction comparison is an original library argument. Its normalization uses the
existing Rayleigh characterization of the second eigenvalue and the lazy-walk bound.
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V W I D : Type*}

/-- Move the slot of a represented vertex into its edge label. -/
def contractDart (encode : V → W × I) (p : V × D) : W × (I × D) :=
  let target := encode p.1
  (target.1, (target.2, p.2))

/-- Decode an occupied slot, rotate there, and encode the result; unused slots are self-loops. -/
def contractRot (encode : V → W × I) (decode : W × I → Option V)
    (rotate : V × D → V × D) : W × (I × D) → W × (I × D) :=
  Function.uncurry fun w s =>
    (decode (w, s.1)).elim (w, s) fun v => contractDart encode (rotate (v, s.2))

variable (encode : V → W × I) (decode : W × I → Option V)
  (h : Function.IsPartialInv encode decode)

include h in
/-- An occupied dart executes the original rotation and retains both return labels. -/
theorem contractRot_contractDart (rotate : V × D → V × D) (p : V × D) :
    contractRot encode decode rotate (contractDart encode p) =
      contractDart encode (rotate p) := by
  simp [contractRot, contractDart, h.eq]

/-- Contract the occupied slots over each vertex, completing the degree with self-loops. -/
@[reducible]
def contract (G : RotationMap V D) : RotationMap W (I × D) where
  rot := contractRot encode decode G.rot
  rot_involutive := by
    rintro ⟨w, i, d⟩
    cases hd : decode (w, i) with
    | none => simp [contractRot, hd]
    | some v =>
      have hp : (w, (i, d)) = contractDart encode (v, d) := by simp [contractDart, (h ..).1 hd]
      rw [hp, contractRot_contractDart _ _ h, contractRot_contractDart _ _ h, G.rot_rot]

variable (G : RotationMap V D)

/-- The rotation map of `contract encode decode h G` decodes the slot, rotates in `G`, and
re-encodes the resulting vertex, leaving an unoccupied slot as a self-loop. -/
theorem rot_contract (w : W) (i : I) (d : D) :
    (contract encode decode h G).rot (w, (i, d)) =
      (decode (w, i)).elim (w, (i, d)) fun v => contractDart encode (G.rot (v, d)) :=
  rfl

include h in
/-- On an occupied slot `contractDart encode p`, the rotation map of `contract encode decode h G`
rotates `p` in `G` and re-encodes the resulting dart. -/
@[simp]
theorem rot_contract_contractDart (p : V × D) :
    (contract encode decode h G).rot (contractDart encode p) = contractDart encode (G.rot p) :=
  contractRot_contractDart encode decode h G.rot p

/-- The neighbor of an occupied slot is the image of its original neighbor. -/
theorem neighbor_contract (v : V) (d : D) :
    (contract encode decode h G).neighbor (encode v).1 ((encode v).2, d) =
      (encode (G.neighbor v d)).1 :=
  congrArg Prod.fst (rot_contract_contractDart encode decode h G (v, d))

include h in
/-- Distinct original darts remain distinct after moving the slot into the label. -/
theorem contractDart_injective : Function.Injective (contractDart (D := D) encode) :=
  fun _ _ he => Prod.ext (h.injective (Prod.ext (congrArg (Prod.fst (β := I × D)) he)
    (congrArg (fun p : W × (I × D) => p.2.1) he))) (congrArg (fun p : W × (I × D) => p.2.2) he)

/-- Contraction preserves the sum of every edge cost that vanishes on the diagonal. Occupied
darts carry their original cost, and unused slots contribute only zero-cost loops. -/
theorem sum_edgeCost_contract [Fintype V] [Fintype W] [Fintype I] [Fintype D]
    {M : Type*} [AddCommMonoid M] (cost : W → W → M) (hcost : ∀ w, cost w w = 0) :
    (∑ p : W × (I × D), cost p.1 ((contract encode decode h G).rot p).1) =
      ∑ p : V × D, cost (encode p.1).1 (encode (G.rot p).1).1 := by
  classical
  rw [← sum_subset (subset_univ (univ.image (contractDart encode))),
    sum_image (contractDart_injective encode decode h).injOn]
  · exact sum_congr rfl fun p _ => congrArg (cost (encode p.1).1)
      (congrArg Prod.fst (rot_contract_contractDart encode decode h G p))
  · rintro ⟨w, slot, d⟩ _ hp
    cases hd : decode (w, slot) with
    | none => simpa only [contractRot, Function.uncurry, hd, Option.elim_none] using hcost w
    | some v => exact (hp (mem_image.2 ⟨(v, d), mem_univ _,
        by simp only [contractDart, (h v (w, slot)).1 hd]⟩)).elim

variable [Fintype V] [Fintype I] [Fintype D] [DecidableEq V] [DecidableEq W]

/-- Every original edge crossing between lifted sets gives a distinct edge of the contraction.
The inequality also permits loops arising from unused slots when the two sets overlap. -/
theorem card_interedges_le_contract (S T : Finset W) :
    #(G.interedges {v | (encode v).1 ∈ S} {v | (encode v).1 ∈ T}) ≤
      #((contract encode decode h G).interedges S T) :=
  card_le_card_of_injOn (contractDart encode) (fun _ hp => by
    simp only [mem_coe, mem_interedges, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, by simpa only [contractDart, neighbor_contract] using hp.2⟩)
    (contractDart_injective encode decode h).injOn

variable [Fintype W]

omit [DecidableEq V] in
/-- If each new vertex has an original representative, contraction retains the original
unnormalized edge-expansion lower bound. -/
theorem le_card_interedges_compl_contract
    (hcover : Function.Surjective (fun v => (encode v).1)) {S : Finset W}
    (hS : 2 * #S ≤ Fintype.card W) :
    (1 - G.spectralExpansion) * Fintype.card D * #S / 2 ≤
      #((contract encode decode h G).interedges S Sᶜ) := by
  classical
  have hcard (T : Finset W) : #T ≤ #{v | (encode v).1 ∈ T} :=
    card_le_card_of_surjOn (fun v => (encode v).1) fun w hw =>
      let ⟨v, hv⟩ := hcover w
      ⟨v, by simpa only [mem_coe, mem_filter, mem_univ, true_and, hv] using hw, hv⟩
  let A : Finset V := {v | (encode v).1 ∈ S}
  have hAc : Aᶜ = ({v | (encode v).1 ∈ Sᶜ} : Finset V) := Finset.ext fun _ => by simp [A]
  obtain ⟨B, hB, hSB, hE⟩ : ∃ B : Finset V, 2 * #B ≤ Fintype.card V ∧ #S ≤ #B ∧
      #(G.interedges B Bᶜ) = #(G.interedges A Aᶜ) :=
    (le_or_gt (2 * #A) (Fintype.card V)).elim (fun hA => ⟨A, hA, hcard S, rfl⟩) fun hA =>
      ⟨Aᶜ, by grind [card_add_card_compl A],
        (by grind [card_add_card_compl S] : #S ≤ #Sᶜ).trans (hAc ▸ hcard Sᶜ),
        by rw [compl_compl, G.card_interedges_comm]⟩
  refine (le_trans ?_ (G.le_card_interedges_compl_of_two_mul_card_le hB)).trans
    (Nat.cast_le.mpr (hE.trans_le (hAc ▸ card_interedges_le_contract encode decode h G S Sᶜ)))
  have : 0 ≤ 1 - G.spectralExpansion := sub_nonneg.mpr G.spectralExpansion_le_one
  gcongr

omit [DecidableEq V] [DecidableEq W] in
/-- Contracting inhabited fibers with at most `|I|` slots loses at most a factor of `|I|`
in the one-sided spectral gap. No balance condition on the fiber sizes is needed. -/
theorem secondEigenvalue_contract_le [Nontrivial W] [Nonempty D]
    (hcover : Function.Surjective (fun v => (encode v).1)) :
    (contract encode decode h G).secondEigenvalue ≤
      1 - (1 - G.secondEigenvalue) / Fintype.card I := by
  classical
  let U := contract encode decode h G
  refine U.secondEigenvalue_le_iff.2 fun f hf => ?_
  have : Nonempty I := ⟨(encode (Function.surjInv hcover (Classical.arbitrary W))).2⟩
  let c := 𝔼 v, f (encode v).1
  let u (v : V) := f (encode v).1 - c
  have hvar : ∑ w, (f w - c) ^ 2 ≤ ∑ v, u v ^ 2 :=
    sum_le_sum_of_injOn (Function.surjInv hcover) (Function.injective_surjInv hcover).injOn
      (fun _ _ => mem_univ _) (fun _ _ => by simp only [u, Function.surjInv_eq hcover, le_refl])
      fun _ _ _ => sq_nonneg _
  simp only [← Fintype.card_mul_expect, sub_sq, expect_sub_distrib, expect_add_distrib,
    ← mul_expect, ← expect_mul, hf, Fintype.expect_const] at hvar
  replace hvar : Fintype.card W * 𝔼 w, f w ^ 2 ≤ Fintype.card V * 𝔼 v, u v ^ 2 := by
    nlinarith only [hvar, sq_nonneg c, Nat.cast_nonneg (α := ℝ) (Fintype.card W)]
  have he := (sum_edgeCost_contract encode decode h G (fun w w' => (f w - f w') ^ 2)
    fun _ => by simp only [sub_self, zero_pow two_ne_zero]).trans
    (sum_congr (g := fun p : V × D => (u p.1 - u (G.rot p).1) ^ 2) rfl
      fun _ _ => congrArg (· ^ 2) (sub_sub_sub_cancel_right _ _ c).symm)
  have hU := U.expect_expect_sub_sq_neighbor f
  have hG := G.expect_expect_sub_sq_neighbor u
  simp only [← Fintype.card_mul_expect, Fintype.card_prod, Nat.cast_mul] at he
  simp only [neighbor] at hU hG
  rw [Fintype.expect_prod_type (β := I × D), Fintype.expect_prod_type (β := D), hU, hG] at he
  replace he : (Fintype.card W : ℝ) * Fintype.card I * ((𝔼 w, f w ^ 2) - 𝔼 w, f w * U.walk f w) =
      Fintype.card V * ((𝔼 v, u v ^ 2) - 𝔼 v, u v * G.walk u v) :=
    mul_right_cancel₀ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := D))))
      (by linear_combination he)
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have hbound := ((mul_le_mul_of_nonneg_left hvar (sub_nonneg.2 G.secondEigenvalue_le_one)).trans_eq
    (by ring : _ = Fintype.card V * (𝔼 v, u v ^ 2 - G.secondEigenvalue * 𝔼 v, u v ^ 2))).trans <|
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (G.expect_mul_walk_le_secondEigenvalue_mul (f := u)
      (Fintype.expect_balance _)) _) (Nat.cast_nonneg (Fintype.card V))).trans_eq he.symm
  refine le_of_mul_le_mul_left ?_ (mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := W))) hI)
  exact (le_sub_comm.1 (mul_sub (α := ℝ) .. ▸ hbound)).trans_eq (by field_simp)

omit [DecidableEq V] [DecidableEq W] in
/-- Contracting inhabited fibers with at most `|I|` slots and then making the walk lazy gives
spectral expansion at most `1 - (1 - λ(G)) / (2 |I|)`. -/
theorem spectralExpansion_contract_lazy_le [Nontrivial W] [Nonempty D]
    (hcover : Function.Surjective (fun v => (encode v).1)) :
    (contract encode decode h G).lazy.spectralExpansion ≤
      1 - (1 - G.spectralExpansion) / (2 * Fintype.card I) := by
  rw [div_mul_eq_div_div_swap]
  linarith [(contract encode decode h G).spectralExpansion_lazy_le_one_add_secondEigenvalue_div_two,
    secondEigenvalue_contract_le encode decode h G hcover,
    div_le_div_of_nonneg_right (sub_le_sub_left G.secondEigenvalue_le_spectralExpansion 1)
      (Nat.cast_nonneg (Fintype.card I))]

section FiniteIndices

variable {m n k : ℕ}

/-- Place consecutive indices in columns of height `n`, using at most `k` slots per vertex. -/
def finSlotEncode (hcap : m ≤ k * n) (v : Fin m) : Fin n × Fin k :=
  ((Fin.castLE hcap v).modNat, (Fin.castLE hcap v).divNat)

/-- Decode a column and slot, rejecting unused slots beyond the original vertex count. -/
def finSlotDecode (p : Fin n × Fin k) : Option (Fin m) :=
  if hp : (finProdFinEquiv (p.2, p.1)).val < m then
    some ⟨(finProdFinEquiv (p.2, p.1)).val, hp⟩
  else none

/-- Quotient/remainder indexing and a checked multiply/add are partial inverses. -/
theorem isPartialInv_finSlots (hcap : m ≤ k * n) :
    Function.IsPartialInv (finSlotEncode hcap) (finSlotDecode (m := m)) := fun v p => by
  rw [← (finProdFinEquiv.symm_apply_eq.symm.trans Prod.swap_inj.symm :
    Fin.castLE hcap v = finProdFinEquiv (p.2, p.1) ↔ finSlotEncode hcap v = p), finSlotDecode]
  split_ifs with hp
  · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_castLE, eq_comm]
  · exact iff_of_false id fun h => hp (h ▸ v.isLt)

/-- If there are at least `n` original vertices, every new vertex has a representative. -/
theorem finSlotEncode_fst_surjective (hcap : m ≤ k * n) (hsize : n ≤ m) :
    Function.Surjective (fun v => (finSlotEncode hcap v).1) := fun w =>
  ⟨⟨w.val, w.isLt.trans_le hsize⟩, Fin.ext (Nat.mod_eq_of_lt w.isLt)⟩

/-- Contract an indexed graph from `m` vertices to `n` vertices, using `k` slots per vertex. -/
def contractFin (G : RotationMap (Fin m) D) (hcap : m ≤ k * n) :
    RotationMap (Fin n) (Fin k × D) :=
  contract (finSlotEncode hcap) finSlotDecode (isPartialInv_finSlots hcap) G

/-- An indexed graph with `n ≤ m ≤ k*n` contracts to `n ≥ 2` vertices. After adding laziness,
the gap bound depends on `k`, not on `m` or `n`, and is positive when the original gap is. -/
theorem spectralExpansion_contractFin_lazy_le [Nonempty D] (G : RotationMap (Fin m) D)
    (hcap : m ≤ k * n) (hsize : n ≤ m) (hn : 2 ≤ n) :
    (G.contractFin hcap).lazy.spectralExpansion ≤
      1 - (1 - G.spectralExpansion) / (2 * k) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  simpa only [contractFin, contract, Fintype.card_fin] using
    spectralExpansion_contract_lazy_le (finSlotEncode hcap) finSlotDecode
      (isPartialInv_finSlots hcap) G (finSlotEncode_fst_surjective hcap hsize)

end FiniteIndices

end Cslib.RotationMap
