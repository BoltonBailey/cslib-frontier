/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntryCorrect
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceBlockIndex
import CslibFrontier.Computability.PolyTime.GaloisRingSeries
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Contraction of the incidence network for a fixed degree array

In the network of Lemma D.2 of [OpenAI2026ETH] (p. 56), every edge added for padding
is forced to zero by its row and has column entry one. Summing over all assignments
therefore leaves a sum over just the main index wires. Both endpoints of a block read
the same rank. Every tuple of ranks that fits all binomial capacities determines a unique
tuple of subsets of the required sizes, and an out-of-range index makes a row zero.
Thus `truncNatHom_polyContraction_network_eq_sum_blockSubsets` expresses the actual
contraction as the sum of the row incidence coefficients and column weights over these
choices for a fixed live degree array.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity GaloisRingArith Cslib.BitString Finset Cslib.ForMathlib.Finset

/-- The value of an incidence vertex at the bits of an edge word on its ports. -/
noncomputable def vertexValue (P ℓ : ℕ) (word : List Bool) (v : List ℕ × Desc) :
    Ring P (truncFl ℓ) :=
  val P (truncFl ℓ) (incEntry v.2 (DescribedNetwork.wordBits word v.1))

private theorem vertexValue_padRow (P ℓ e : ℕ) (w : List Bool) :
    vertexValue P ℓ w (padRow e) = if w.getD e false = false then 1 else 0 := by
  simp only [vertexValue, padRow, DescribedNetwork.wordBits, List.map_cons, List.map_nil,
    incEntry_inr_inr, tableEntry, ExplicitTensorNetwork.entry, val_singleton]
  cases w.getD e false <;> simp [lsbValue]

private theorem vertexValue_padCol (P ℓ e : ℕ) (w : List Bool) :
    vertexValue P ℓ w (padCol e) = 1 := by
  simp only [vertexValue, padCol, DescribedNetwork.wordBits, List.map_cons, List.map_nil,
    incEntry_inr_inr, tableEntry, ExplicitTensorNetwork.entry, val_singleton]
  cases w.getD e false <;> simp [lsbValue]

private theorem vertexValue_append {P ℓ m : ℕ} (x : Fin m → Bool) (tail : List Bool)
    (v : List ℕ × Desc) (hv : ∀ e ∈ v.1, e < m) :
    vertexValue P ℓ (List.ofFn x ++ tail) v = vertexValue P ℓ (List.ofFn x) v := by
  apply congrArg (fun bits => val P (truncFl ℓ) (incEntry v.2 bits))
  exact List.map_congr_left fun e he => List.getD_append (List.ofFn x) tail false e
    (by simpa using hv e he)

private theorem prod_padRow (P ℓ m q : ℕ) (x : Fin m → Bool) (y : Fin q → Bool) :
    ((List.range q).map fun j =>
      vertexValue P ℓ (List.ofFn x ++ List.ofFn y) (padRow (m + j))).prod =
      if y = fun _ => false then 1 else 0 := by
  rw [List.prod_map_range]
  have hget (i : Fin q) : (List.ofFn x ++ List.ofFn y).getD (m + i.val) false = y i := by
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
      List.getD_ofFn]
  simp only [vertexValue_padRow, hget, prod_boole, mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h _ => congrFun h _⟩

/-- The contraction of a live array equals the sum of the row and column products over the
main wires. This removes all padding, including when there are zero main wires. -/
theorem truncNatHom_polyContraction_network_of_live (P ℓ J K s n : ℕ)
    (sys : List (List (List ℕ))) (d : List ℕ) (hl : live J K d) :
    truncNatHom P ℓ ((network P ℓ J K s n sys d).2.polyContraction incEntry) =
      ∑ x : Fin (numWires J sys d) → Bool,
        ((List.range J).map fun g => vertexValue P ℓ (List.ofFn x) (rowVertex P ℓ J sys d g)).prod *
        ((List.range J).map fun h =>
          vertexValue P ℓ (List.ofFn x) (colVertex P J n sys d h)).prod := by
  let m := numWires J sys d
  let q := s - m
  let rs := (List.range J).map (rowVertex P ℓ J sys d)
  let cs := (List.range J).map (colVertex P J n sys d)
  have hG : (network P ℓ J K s n sys d).2 = ⟨m + q,
      (rs ++ (List.range q).map (fun j => padRow (m + j))) ++
      (cs ++ (List.range q).map (fun j => padCol (m + j)))⟩ := by
    simp [network, rows, cols, mainWires, hl, m, q, rs, cs]
  rw [DescribedNetwork.truncNatHom_polyContraction, hG, DescribedNetwork.contraction]
  change (∑ x : Fin (m + q) → Bool, (List.map (vertexValue P ℓ (List.ofFn x)) _).prod) = _
  rw [← (Fin.appendEquiv m q).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ y : Fin q → Bool,
    (List.map (vertexValue P ℓ (List.ofFn (Fin.append x y))) _).prod) = _
  simp only [List.ofFn_fin_append, List.map_append, List.prod_append, List.map_map,
    Function.comp_def, vertexValue_padCol, List.map_const', List.prod_replicate, one_pow,
    mul_one, prod_padRow]
  have h (y : Fin q → Bool) (g : ℕ) (hg : g ∈ List.range J) :=
    vertexValue_append (P := P) (ℓ := ℓ) x (List.ofFn y) (rowVertex P ℓ J sys d g)
      (fun _ he => lt_of_mem_rowPorts (List.mem_range.mp hg) he)
  have h' (y : Fin q → Bool) (g : ℕ) (hg : g ∈ List.range J) :=
    vertexValue_append (P := P) (ℓ := ℓ) x (List.ofFn y) (colVertex P J n sys d g)
      (fun _ he => lt_of_mem_colPorts (List.mem_range.mp hg) he)
  simp [rs, cs, List.map_map, Function.comp_def, List.map_congr_left (h _),
    List.map_congr_left (h' _), mul_ite, ite_mul]

/-- Product of the incidence coefficients of a row group on its selected incidence pairs.
The first coordinate is the position in this group's test list. -/
@[expose] noncomputable def rowFactor (P ℓ J : ℕ) (sys : List (List (List ℕ))) (g : Fin J)
    (sel : Finset (ℕ × ℕ)) : Ring P (truncFl ℓ) :=
  let group := List.residueClass J sys.length g
  let tests := group.map (sys.getD · [])
  truncRingHom P ℓ (∏ t ∈ range group.length,
    parityCoeff ℓ (((tests.getD t []).map List.toFinset).toFinset) (prodFiber sel t))

/-- The contribution of a variable group to the incidence weight. -/
@[expose] noncomputable def columnFactor (P ℓ J n : ℕ) (h : Fin J) (sel : Finset (ℕ × ℕ)) :
    Ring P (truncFl ℓ) :=
  ∏ v ∈ (List.residueClass J n h).toFinset, if v ∈ sel.image Prod.snd then 1 else 2

/-- The subset of a block selected by its index in the common edge word. -/
private def wireSubset (J : ℕ) (sys : List (List (List ℕ))) (d : List ℕ) (word : List Bool)
    (b : Fin (J * J)) : Finset (ℕ × ℕ) :=
  (selectBlock (incidenceBlock J sys d b) (wireIndex (blockWidth J sys d) word b)).toFinset

private theorem vertexValue_row (P ℓ J : ℕ) (sys : List (List (List ℕ))) (d : List ℕ)
    (word : List Bool) (g : Fin J) (hcan : ∀ eq ∈ sys, IsCanonicalEquation eq) :
    let blk := incidenceBlock J sys d
    let r := wireIndex (blockWidth J sys d) word
    vertexValue P ℓ word (rowVertex P ℓ J sys d g) =
      if ∀ h : Fin J, let b := finProdFinEquiv (g, h)
        r b < (blk b).incidences.length.choose (blk b).selected then
        rowFactor P ℓ J sys g (univ.biUnion fun h : Fin J =>
          wireSubset J sys d word (finProdFinEquiv (g, h)))
      else 0 := by
  intro blk r
  rw [vertexValue, val_incEntry_rowVertex _ _ _ _ _ _ _ hcan]
  let blocks := rowBlocks J sys d g
  let idx := blockIndices blocks (DescribedNetwork.wordBits word (rowPorts J sys d g))
  change (if validIndices blocks idx then rowFactor P ℓ J sys g (selected blocks idx).toFinset
    else 0) = _
  dsimp only [idx, blocks]
  simp only [blockIndices_rowPorts_fin]
  simp only [rowBlocks_eq_map_fin, validIndices_map_iff, selected_map_toFinset]
  simp [blk, r, wireSubset]

private theorem vertexValue_column (P ℓ J n : ℕ) (sys : List (List (List ℕ))) (d : List ℕ)
    (word : List Bool) (h : Fin J) :
    vertexValue P ℓ word (colVertex P J n sys d h) =
      columnFactor P ℓ J n h (univ.biUnion fun g : Fin J =>
        wireSubset J sys d word (finProdFinEquiv (g, h))) := by
  rw [vertexValue, val_incEntry_colVertex]
  let ss := selected (colBlocks J sys d h)
    (blockIndices (colBlocks J sys d h) (DescribedNetwork.wordBits word (colPorts J sys d h)))
  change (∏ v ∈ _, if v ∈ ss.map Prod.snd then (1 : Ring P (truncFl ℓ)) else 2) = _
  have he : ss.toFinset = univ.biUnion fun g : Fin J =>
      wireSubset J sys d word (finProdFinEquiv (g, h)) := by
    dsimp only [ss]
    rw [blockIndices_colPorts_fin, colBlocks_eq_map_fin, selected_map_toFinset]
    simp [wireSubset]
  rw [← he, columnFactor]
  apply prod_congr rfl
  intro v _
  have hv : v ∈ ss.map Prod.snd ↔ v ∈ ss.toFinset.image Prod.snd := by simp
  exact if_congr hv rfl rfl

/-- For a subset of each incidence block, the union of the pairs seen by a row group. -/
@[expose] def rowSelection {J : ℕ} (S : Fin (J * J) → Finset (ℕ × ℕ)) (g : Fin J) :
    Finset (ℕ × ℕ) := univ.biUnion fun h : Fin J => S (finProdFinEquiv (g, h))

/-- The product of all row and column factors for a fixed tuple of block subsets. -/
@[expose] noncomputable def blockChoiceWeight (P ℓ J n : ℕ) (sys : List (List (List ℕ)))
    (S : Fin (J * J) → Finset (ℕ × ℕ)) : Ring P (truncFl ℓ) :=
  (∏ g : Fin J, rowFactor P ℓ J sys g (rowSelection S g)) *
  (∏ h : Fin J, columnFactor P ℓ J n h (univ.biUnion fun g : Fin J => S (finProdFinEquiv (g, h))))

/-- The contraction for a live degree array is precisely the sum over one subset of the
specified size in each block, with its incidence coefficients and its variable weight.
An infeasible degree makes the type of tuples empty. -/
theorem truncNatHom_polyContraction_network_eq_sum_blockSubsets (P ℓ J K s n : ℕ)
    (sys : List (List (List ℕ))) (d : List ℕ) (hl : live J K d)
    (hcan : ∀ eq ∈ sys, IsCanonicalEquation eq) :
    let blk := incidenceBlock J sys d
    truncNatHom P ℓ ((network P ℓ J K s n sys d).2.polyContraction incEntry) =
      ∑ S : (b : Fin (J * J)) → ↥((blk b).incidences.toFinset.powersetCard (blk b).selected),
        blockChoiceWeight P ℓ J n sys (fun b => (S b).val) := by
  intro blk
  have hs := sum_wireIndices_eq_sum_blockSubsets (J * J) blk (blockWidth J sys d)
    (fun b => nodup_pairInc _ _ _ _) (fun b => by
      rw [← blockWires_incidenceBlock]
      exact Nat.le_pow_clog one_lt_two _) (blockChoiceWeight P ℓ J n sys)
  simp only [wireIndices_val] at hs
  rw [truncNatHom_polyContraction_network_of_live _ _ _ _ _ _ _ _ hl]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) hs
  let w := List.ofFn x
  let good (b : Fin (J * J)) :=
    wireIndex (blockWidth J sys d) w b < (blk b).incidences.length.choose (blk b).selected
  change _ = if ∀ b, good b then _ else _
  simp only [List.prod_map_range, vertexValue_row _ _ _ _ _ _ _ hcan, vertexValue_column]
  by_cases hall : ∀ b, good b
  · rw [ite_eq_left hall, blockChoiceWeight]
    congr 1
    apply prod_congr rfl
    intro g _
    rw [ite_eq_left (fun h => hall (finProdFinEquiv (g, h)))]
    rfl
  · obtain ⟨b, hb⟩ := not_forall.mp hall
    obtain ⟨⟨g, h⟩, rfl⟩ := finProdFinEquiv.surjective b
    rw [ite_eq_right hall, prod_eq_zero (mem_univ g) (ite_eq_right (fun ha => hb (ha h))), zero_mul]

end Cslib.Circuits.Frontier.IncidenceNetwork
