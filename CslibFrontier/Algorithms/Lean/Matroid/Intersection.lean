/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Matroid intersection: min–max theorem and augmenting paths

For matroids `M₁ M₂ : Matroid α` and a finite candidate ground set `E : Finset α`, this module
proves **Edmonds' matroid intersection theorem**: the maximum cardinality of a common independent
subset of `E` equals the minimum over `U ⊆ E` of `M₁.eRk U + M₂.eRk (E \ U)`. The proof is
algorithmic and follows [Schrijver2017], Section 10.5. It defines the exchange digraph
`H(M₁, M₂, I)` of a common independent set `I`, shows that augmenting `I` along a shortest
source-to-sink walk gives a common independent set with one more element (Theorem 10.6), and shows
that if no such walk exists then the set of vertices unreachable from the sources certifies that
`I` is maximum (Theorem 10.7). Iterating the two cases gives the min–max equality (Theorem 10.9).

The matroids need not have ground set `E`: elements of `E` outside `Mᵢ.E` behave as loops of `Mᵢ`
(they lie in no independent set), and `eRk` only depends on the part of a set inside the ground
set. Taking `E` to be the common finite
ground set recovers [Schrijver2017], Theorem 10.9 verbatim (`iSup_encard_eq_iInf_eRk_add_eRk`).

## Main definitions

* `Cslib.Algorithms.Lean.Matroid.IsCommonIndep`, `IsMaxCommonIndep`: common independent sets of
  two matroids and maximum-cardinality common independent subsets of `E`.
* `Cslib.Algorithms.Lean.Matroid.IsExchSource`, `IsExchSink`: the source set `X₁(I)` and sink set
  `X₂(I)` of the exchange digraph.
* `Cslib.Algorithms.Lean.Matroid.IsExchArc`, `IsExchWalk`, `IsExchAugWalk`,
  `IsShortestExchAugWalk`: arcs and walks of the exchange digraph `H(M₁, M₂, I)` on `E`, and
  (shortest) walks from `X₁(I)` to `X₂(I)`.
* `Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid`: the unit-capacity partition matroid of a
  map `f : α → β`, in which a set is independent when `f` is injective on it.

## Main results

* `Cslib.Algorithms.Lean.Matroid.encard_le_eRk_add_eRk`,
  `Cslib.Algorithms.Lean.Matroid.IsCommonIndep.card_le_eRk_add_eRk`,
  `Cslib.Algorithms.Lean.Matroid.IsCommonIndep.card_le_rk_add_rk`: weak duality.
* `Cslib.Algorithms.Lean.Matroid.indep_exchange_chain`: exchanging along a chordless
  ("triangular") exchange sequence preserves independence, the case of [Schrijver2017], Lemma 10.2
  used by the augmenting-path step.
* `Cslib.Algorithms.Lean.Matroid.card_eq_eRk_add_eRk_of_closed`: a set of elements closed under the
  exchange arcs that contains `X₁(I)` and avoids `X₂(I)` certifies optimality of `I`.
* `Cslib.Algorithms.Lean.Matroid.exists_isShortestExchAugWalk`,
  `Cslib.Algorithms.Lean.Matroid.IsShortestExchAugWalk.nodup`: existence and simplicity of
  shortest augmenting walks.
* `Cslib.Algorithms.Lean.Matroid.IsShortestExchAugWalk.augment`: augmenting along a shortest
  augmenting walk gives a common independent set of size `I.card + 1` ([Schrijver2017],
  Theorem 10.6).
* `Cslib.Algorithms.Lean.Matroid.exists_separator_of_not_exists_exchAugWalk`: without an augmenting
  walk, the unreachable set attains the bound ([Schrijver2017], Theorem 10.7).
* `Cslib.Algorithms.Lean.Matroid.exists_commonIndep_card_eq_eRk_add_eRk`,
  `Cslib.Algorithms.Lean.Matroid.exists_commonIndep_card_eq_rk_add_rk`,
  `Cslib.Algorithms.Lean.Matroid.iSup_card_eq_iInf_eRk_add_eRk`,
  `Cslib.Algorithms.Lean.Matroid.iSup_encard_eq_iInf_eRk_add_eRk`: **Edmonds' matroid intersection
  theorem** ([Edmonds1970]; [Schrijver2017], Theorem 10.9).

## References

* [J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*][Edmonds1970]
* [E. L. Lawler, *Matroid Intersection Algorithms*][Lawler1975]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
  Chapter 41
* [A. Schrijver, *A Course in Combinatorial Optimization*][Schrijver2017], Sections 10.4–10.5
-/

public section

namespace Cslib.Algorithms.Lean.Matroid

open scoped symmDiff

/-! ### Common independent sets and weak duality -/

section WeakDuality

variable {α : Type*}

/-- `I : Finset α` is a common independent set of `M₁` and `M₂`. -/
@[expose] def IsCommonIndep (M₁ M₂ : Matroid α) (I : Finset α) : Prop :=
  M₁.Indep (I : Set α) ∧ M₂.Indep (I : Set α)

theorem IsCommonIndep.indep_left {M₁ M₂ : Matroid α} {I : Finset α}
    (h : IsCommonIndep M₁ M₂ I) : M₁.Indep (I : Set α) := h.1

theorem IsCommonIndep.indep_right {M₁ M₂ : Matroid α} {I : Finset α}
    (h : IsCommonIndep M₁ M₂ I) : M₂.Indep (I : Set α) := h.2

/-- The empty set is a common independent set of any two matroids. -/
@[simp] theorem isCommonIndep_empty (M₁ M₂ : Matroid α) : IsCommonIndep M₁ M₂ ∅ := by
  simp [IsCommonIndep]

/-- `I` is a maximum-cardinality common independent subset of `E : Finset α`. -/
@[expose] def IsMaxCommonIndep (M₁ M₂ : Matroid α) (E I : Finset α) : Prop :=
  I ⊆ E ∧ IsCommonIndep M₁ M₂ I ∧
    ∀ J : Finset α, J ⊆ E → IsCommonIndep M₁ M₂ J → J.card ≤ I.card

/-- **Weak duality for matroid intersection** (`Set` form): a set `I ⊆ X` independent in both `M₁`
and `M₂` has `I.encard ≤ M₁.eRk U + M₂.eRk (X \ U)` for every `U`. No finiteness is needed. -/
theorem encard_le_eRk_add_eRk {M₁ M₂ : Matroid α} {X I : Set α} (hIX : I ⊆ X)
    (h₁ : M₁.Indep I) (h₂ : M₂.Indep I) (U : Set α) :
    I.encard ≤ M₁.eRk U + M₂.eRk (X \ U) := by
  rw [← Set.encard_sdiff_add_encard_inter I U, add_comm]
  exact add_le_add
    ((h₁.subset Set.inter_subset_left).encard_le_eRk_of_subset Set.inter_subset_right)
    ((h₂.subset Set.sdiff_subset).encard_le_eRk_of_subset (Set.sdiff_subset_sdiff_left hIX))

/-- **Weak duality for matroid intersection** (`ℕ∞` rank): for any common independent subset `I ⊆ E`
and any `U : Finset α`, `(I.card : ℕ∞) ≤ M₁.eRk ↑U + M₂.eRk ↑(E \ U)`. -/
theorem IsCommonIndep.card_le_eRk_add_eRk [DecidableEq α] {M₁ M₂ : Matroid α} {E I : Finset α}
    (hI : IsCommonIndep M₁ M₂ I) (hIE : I ⊆ E) (U : Finset α) :
    (I.card : ℕ∞) ≤ M₁.eRk (U : Set α) + M₂.eRk ((E \ U : Finset α) : Set α) := by
  rw [← Set.encard_coe_eq_coe_finsetCard, Finset.coe_sdiff]
  exact encard_le_eRk_add_eRk (Finset.coe_subset.mpr hIE) hI.indep_left hI.indep_right _

/-- The ranks of finite sets are finite, so the `ℕ` rank sum of `U` and `E \ U` casts back to the
`ℕ∞` one. Shared by the `ℕ` rank forms of weak duality and of Edmonds' theorem. -/
private theorem cast_toNat_eRk_add_toNat_eRk [DecidableEq α] (M₁ M₂ : Matroid α)
    (E U : Finset α) :
    (((M₁.eRk (U : Set α)).toNat + (M₂.eRk ((E \ U : Finset α) : Set α)).toNat : ℕ) : ℕ∞) =
      M₁.eRk (U : Set α) + M₂.eRk ((E \ U : Finset α) : Set α) := by
  rw [Nat.cast_add, ENat.natCast_toNat (M₁.isRkFinite_of_finite U.finite_toSet).eRk_lt_top.ne,
    ENat.natCast_toNat (M₂.isRkFinite_of_finite (E \ U).finite_toSet).eRk_lt_top.ne]

/-- **Weak duality for matroid intersection** (`ℕ` rank): for any common independent subset `I ⊆ E`
and any `U : Finset α`, `I.card ≤ (M₁.eRk ↑U).toNat + (M₂.eRk ↑(E \ U)).toNat`. -/
theorem IsCommonIndep.card_le_rk_add_rk [DecidableEq α] {M₁ M₂ : Matroid α} {E I : Finset α}
    (hI : IsCommonIndep M₁ M₂ I) (hIE : I ⊆ E) (U : Finset α) :
    I.card ≤ (M₁.eRk (U : Set α)).toNat + (M₂.eRk ((E \ U : Finset α) : Set α)).toNat :=
  Nat.cast_le.1 <| (cast_toNat_eRk_add_toNat_eRk M₁ M₂ E U).symm ▸
    hI.card_le_eRk_add_eRk hIE U

/-- A common independent subset `I ⊆ E` attaining `M₁.eRk ↑U + M₂.eRk ↑(E \ U)` for some `U` is
maximum among all common independent subsets of `E`. -/
theorem isMaxCommonIndep_of_card_eq_eRk_add_eRk [DecidableEq α] {M₁ M₂ : Matroid α}
    {E I U : Finset α} (hIE : I ⊆ E) (hI : IsCommonIndep M₁ M₂ I)
    (heq : (I.card : ℕ∞) = M₁.eRk (U : Set α) + M₂.eRk ((E \ U : Finset α) : Set α)) :
    IsMaxCommonIndep M₁ M₂ E I :=
  ⟨hIE, hI, fun _ hJE hJ => Nat.cast_le.1 <| heq ▸ hJ.card_le_eRk_add_eRk hJE U⟩

end WeakDuality

/-! ### Chordless exchange sequences and the unreachable-set certificate -/

section ExchangeTheory

variable {α : Type*} [DecidableEq α]

/-- Exchanging `k` distinct elements `x i ∈ I` of `insert y₀ I` for `k` distinct elements
`y i ∉ insert y₀ I` preserves its cardinality. -/
theorem card_exchange {I : Finset α} {y₀ : α} {k : ℕ} {x y : Fin k → α}
    (hx_mem : ∀ i, x i ∈ I) (hx_inj : Function.Injective x)
    (hy_not : ∀ i, y i ∉ insert y₀ I) (hy_inj : Function.Injective y) :
    ((insert y₀ I \ Finset.univ.image x) ∪ Finset.univ.image y).card = (insert y₀ I).card := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_right.2 fun _ _ _ => by grind),
    Finset.card_image_of_injective _ hy_inj, ← Finset.card_image_of_injective _ hx_inj,
    Finset.card_sdiff_add_card_eq_card (Finset.image_subset_iff.2 fun _ _ => by grind)]

/-- Fundamental-circuit characterization of single-element exchange in a finite independent set:
if `y ∈ M.E \ I` makes `insert y I` dependent, then `M.fundCircuit y ↑I` is a circuit whose
members in `I` are exactly the elements `x` replaceable by `y`. -/
private theorem fundCircuit_exchange_spec {M : Matroid α} {I : Finset α} {y : α}
    (hI : M.Indep (I : Set α)) (hyI : y ∉ I) (hyE : y ∈ M.E)
    (hdep : ¬ M.Indep ((insert y I : Finset α) : Set α)) :
    M.IsCircuit (M.fundCircuit y (I : Set α)) ∧
      ∀ x ∈ I, x ∈ M.fundCircuit y (I : Set α) ↔
        M.Indep ((insert y (I.erase x) : Finset α) : Set α) := by
  have hy_cl : y ∈ M.closure (I : Set α) :=
    hI.mem_closure_iff'.2 ⟨hyE, fun h => (hdep (by rwa [Finset.coe_insert])).elim⟩
  refine ⟨hI.fundCircuit_isCircuit hy_cl hyI, fun x hxI => ?_⟩
  rw [Finset.coe_insert, Finset.coe_erase,
    Set.insert_sdiff_singleton_comm (show y ≠ x from fun h => hyI (h ▸ hxI)),
    ← hI.mem_fundCircuit_iff hy_cl hyI]

/-- **Chordless exchange sequences preserve independence.** Let `insert y₀ I` be independent in `M`,
and let `x, y : Fin k → α` be injective families with `x i ∈ I` and `y i ∉ insert y₀ I` such that
* `¬ M.Indep ↑(insert (y i) I)`: each `y i` spans a fundamental circuit of `I`;
* `M.Indep ↑(insert (y i) (I.erase (x i)))`: `y i` can replace `x i`; and
* for all `i < j`, `¬ M.Indep ↑(insert (y j) (I.erase (x i)))`: there are no forward chords.

Then `(insert y₀ I \ {x i}) ∪ {y i}` is independent in `M`.

This is the matroid step of [Schrijver2017], Theorem 10.6. In the source, it is Lemma 10.2 applied
to the unique perfect matching `{x i, y i}` in the exchange graph `H(M, I)` (the triangular
no-chord condition gives uniqueness), followed by a rank argument that adds `y₀`. Here the
statement is proved directly, by downward induction on `i`, showing that every `x i` lies in the
closure of the new set. -/
theorem indep_exchange_chain {M : Matroid α} {I : Finset α} {y₀ : α} {k : ℕ}
    (hB_indep : M.Indep ((insert y₀ I : Finset α) : Set α))
    {x y : Fin k → α}
    (hx_mem : ∀ i, x i ∈ I)
    (hx_inj : Function.Injective x)
    (hy_not : ∀ i, y i ∉ insert y₀ I)
    (hy_inj : Function.Injective y)
    (hy_dep : ∀ i, ¬ M.Indep ((insert (y i) I : Finset α) : Set α))
    (hdiag : ∀ i, M.Indep ((insert (y i) (I.erase (x i)) : Finset α) : Set α))
    (hno_chord : ∀ i j : Fin k, i < j →
      ¬ M.Indep ((insert (y j) (I.erase (x i)) : Finset α) : Set α)) :
    M.Indep
      ((((insert y₀ I \ Finset.univ.image x) ∪ Finset.univ.image y : Finset α)) : Set α) := by
  let B := insert y₀ I
  let Xset := Finset.univ.image x
  let I' := (B \ Xset) ∪ Finset.univ.image y
  have hI_indep := hB_indep.subset (Finset.coe_subset.2 (Finset.subset_insert y₀ I))
  have hx_closure (i : Fin k) : x i ∈ M.closure (I' : Set α) := by
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      obtain ⟨hC, hmem⟩ := fundCircuit_exchange_spec hI_indep
        (fun h => hy_not i (Finset.mem_insert_of_mem h))
        ((hdiag i).subset_ground (by simp)) (hy_dep i)
      refine M.closure_subset_closure_of_subset_closure ?_
        (hC.mem_closure_sdiff_singleton_of_mem ((hmem _ (hx_mem i)).2 (hdiag i)))
      rintro z ⟨hzC, hzne⟩
      rcases Set.mem_insert_iff.1 (M.fundCircuit_subset_insert _ _ hzC) with rfl | hzI
      · exact M.mem_closure_of_mem' (by grind) ((hdiag i).subset_ground (by simp))
      · by_cases hzX : z ∈ Xset
        · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hzX
          exact ih r (lt_of_le_of_ne (not_lt.1 fun h => hno_chord r i h ((hmem _ (hx_mem r)).1 hzC))
            fun h => hzne (congrArg x h.symm))
        · exact M.mem_closure_of_mem' (by grind) (hI_indep.subset_ground hzI)
  refine (M.isRkFinite_of_finite I'.finite_toSet).indep_of_encard_le_eRk ?_
  rw [Set.encard_coe_eq_coe_finsetCard, card_exchange hx_mem hx_inj hy_not hy_inj,
    ← Set.encard_coe_eq_coe_finsetCard, ← hB_indep.eRk_eq_encard, ← M.eRk_closure_eq (I' : Set α)]
  refine M.eRk_mono fun a ha => ?_
  by_cases haX : a ∈ Xset
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 haX
    exact hx_closure i
  · exact M.mem_closure_of_mem' (by grind) (hB_indep.subset_ground ha)

/-- Helper for the unreachable-set certificate: if no `y ∈ T \ I` extends `I` or replaces any
`x ∈ I \ T`, then every `y ∈ T ∩ M.E` lies in `M.closure ↑(I ∩ T)` via its fundamental circuit
in `I`, so `M.eRk ↑T = (I ∩ T).card`. -/
private theorem eRk_eq_card_inter_of_forall_not_indep {M : Matroid α} {I T : Finset α}
    (hI : M.Indep (I : Set α))
    (hins : ∀ y ∈ T \ I, ¬ M.Indep ((insert y I : Finset α) : Set α))
    (hexch : ∀ y ∈ T \ I, ∀ x ∈ I \ T, ¬ M.Indep ((insert y (I.erase x) : Finset α) : Set α)) :
    M.eRk (T : Set α) = ((I ∩ T).card : ℕ∞) := by
  have hind : M.Indep ((I ∩ T : Finset α) : Set α) :=
    hI.subset (Finset.coe_subset.2 Finset.inter_subset_left)
  refine le_antisymm ?_ (by simpa only [Set.encard_coe_eq_coe_finsetCard] using
    hind.encard_le_eRk_of_subset (Finset.coe_subset.2 Finset.inter_subset_right))
  rw [← M.eRk_inter_ground, ← Set.encard_coe_eq_coe_finsetCard, ← hind.eRk_eq_encard,
    ← M.eRk_closure_eq ((I ∩ T : Finset α) : Set α)]
  refine M.eRk_mono fun y ⟨hyT, hyE⟩ => ?_
  by_cases hyI : y ∈ I
  · exact M.mem_closure_of_mem' (Finset.mem_inter.2 ⟨hyI, hyT⟩) hyE
  · have hyTI : y ∈ T \ I := Finset.mem_sdiff.2 ⟨hyT, hyI⟩
    obtain ⟨hC, hmem⟩ := fundCircuit_exchange_spec hI hyI hyE (hins y hyTI)
    refine M.closure_subset_closure ?_
      (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit y _))
    rintro x ⟨hxC, hxy⟩
    have hxI := (Set.mem_insert_iff.1 (M.fundCircuit_subset_insert _ _ hxC)).resolve_left hxy
    exact Finset.mem_inter.2 ⟨hxI, by_contra fun hxT =>
      hexch y hyTI x (Finset.mem_sdiff.2 ⟨hxI, hxT⟩) ((hmem x hxI).1 hxC)⟩

/-- **The unreachable-set certificate** ([Schrijver2017], proof of Theorem 10.7): let `I ⊆ E` be a
common independent set of `M₁` and `M₂`. Let `R` contain the source set `X₁(I)`, avoid the sink set
`X₂(I)`, and be closed under the exchange arcs: `M₁`-arcs from `x ∈ R ∩ I` to `y ∈ E \ I`, and
`M₂`-arcs from `y ∈ R \ I` to `x ∈ I`. Then `I.card = M₁.eRk ↑(E \ R) + M₂.eRk ↑R`, so `I` and
the separator `U := E \ R` attain equality in weak duality. In the source, `U` is the set of
vertices not reachable from `X₁(I)`, and the two summands are (27) `r₁(U) = |I ∩ U|` and its `M₂`
counterpart `r₂(E \ U) = |I \ U|`. -/
theorem card_eq_eRk_add_eRk_of_closed {M₁ M₂ : Matroid α} {E I R : Finset α}
    (hIE : I ⊆ E) (hI : IsCommonIndep M₁ M₂ I)
    (hX1 : ∀ y ∈ E \ I, M₁.Indep ((insert y I : Finset α) : Set α) → y ∈ R)
    (hX2 : ∀ y ∈ R \ I, ¬ M₂.Indep ((insert y I : Finset α) : Set α))
    (hcl1 : ∀ x ∈ R ∩ I, ∀ y ∈ E \ I,
      M₁.Indep ((insert y (I.erase x) : Finset α) : Set α) → y ∈ R)
    (hcl2 : ∀ y ∈ R \ I, ∀ x ∈ I,
      M₂.Indep ((insert y (I.erase x) : Finset α) : Set α) → x ∈ R) :
    (I.card : ℕ∞) = M₁.eRk ((E \ R : Finset α) : Set α) + M₂.eRk (R : Set α) := by
  rw [eRk_eq_card_inter_of_forall_not_indep hI.1 (fun _ _ _ => by grind) fun _ _ _ _ _ => by grind,
    eRk_eq_card_inter_of_forall_not_indep hI.2 hX2 fun _ _ _ _ _ => by grind,
    ← Nat.cast_add, ← Finset.inter_sdiff_assoc, Finset.inter_eq_left.2 hIE,
    add_comm, Finset.card_inter_add_card_sdiff]

end ExchangeTheory

/-! ### The exchange digraph, shortest augmenting walks, and Edmonds' theorem -/

section ExchangeWalkAugmentation

variable {α : Type*} [DecidableEq α]

/-- `y` lies in the source set `X₁(I)` of the exchange digraph ([Schrijver2017], (24)):
`y ∈ E \ I` and `insert y I` is independent in `M₁`. -/
@[expose] def IsExchSource (M₁ : Matroid α) (E I : Finset α) (y : α) : Prop :=
  y ∈ E \ I ∧ M₁.Indep ((insert y I : Finset α) : Set α)

/-- `y` lies in the sink set `X₂(I)` of the exchange digraph ([Schrijver2017], (24)):
`y ∈ E \ I` and `insert y I` is independent in `M₂`. -/
@[expose] def IsExchSink (M₂ : Matroid α) (E I : Finset α) (y : α) : Prop :=
  y ∈ E \ I ∧ M₂.Indep ((insert y I : Finset α) : Set α)

/-- `u → v` is an arc of the exchange digraph `H(M₁, M₂, I)` on `E` ([Schrijver2017], (23)):
* from `u ∈ I` to `v ∈ E \ I` when `insert v (I.erase u)` is independent in `M₁`;
* from `u ∈ E \ I` to `v ∈ I` when `insert u (I.erase v)` is independent in `M₂`. -/
@[expose] def IsExchArc (M₁ M₂ : Matroid α) (E I : Finset α) (u v : α) : Prop :=
  (u ∈ I ∧ v ∈ E \ I ∧ M₁.Indep ((insert v (I.erase u) : Finset α) : Set α)) ∨
    (u ∈ E \ I ∧ v ∈ I ∧ M₂.Indep ((insert u (I.erase v) : Finset α) : Set α))

/-- `p` is a directed walk in the exchange digraph `H(M₁, M₂, I)` on `E`. -/
@[expose] def IsExchWalk (M₁ M₂ : Matroid α) (E I : Finset α) (p : List α) : Prop :=
  (∀ z ∈ p, z ∈ E) ∧ List.IsChain (IsExchArc M₁ M₂ E I) p

/-- `p` is a nonempty walk in `H(M₁, M₂, I)` from the source set `X₁(I)` to the sink set `X₂(I)`.
A single vertex of `X₁(I) ∩ X₂(I)` is such a walk (of length `0` in the source's arc count). -/
@[expose] def IsExchAugWalk (M₁ M₂ : Matroid α) (E I : Finset α) (p : List α) : Prop :=
  ∃ hne : p ≠ [], IsExchSource M₁ E I (p.head hne) ∧ IsExchSink M₂ E I (p.getLast hne) ∧
    IsExchWalk M₁ M₂ E I p

/-- `p` is an `X₁(I)`-to-`X₂(I)` walk in `H(M₁, M₂, I)` with the minimum number of vertices. -/
@[expose] def IsShortestExchAugWalk (M₁ M₂ : Matroid α) (E I : Finset α) (p : List α) : Prop :=
  IsExchAugWalk M₁ M₂ E I p ∧ ∀ q : List α, IsExchAugWalk M₁ M₂ E I q → p.length ≤ q.length

/-- If some `X₁(I)`-to-`X₂(I)` walk exists, then a shortest one exists. -/
theorem exists_isShortestExchAugWalk {M₁ M₂ : Matroid α} {E I : Finset α}
    (hex : ∃ p : List α, IsExchAugWalk M₁ M₂ E I p) :
    ∃ p : List α, IsShortestExchAugWalk M₁ M₂ E I p := by
  obtain ⟨p, hp, hmin⟩ := (measure List.length).wf.has_min {p | IsExchAugWalk M₁ M₂ E I p} hex
  exact ⟨p, hp, fun q hq => not_lt.1 (hmin q hq)⟩

/-- A walk in `H(M₁, M₂, I)` starting outside `I` alternates membership in `I` by index parity. -/
theorem isExchWalk_parity {M₁ M₂ : Matroid α} {E I : Finset α} {p : List α}
    (hchain : List.IsChain (IsExchArc M₁ M₂ E I) p)
    (hne : p ≠ []) (h0 : p.head hne ∉ I) :
    ∀ t (ht : t < p.length), (p[t]'ht ∈ I ↔ t % 2 = 1) := by
  intro t
  induction t with
  | zero => exact fun _ => by simpa [List.head_eq_getElem] using h0
  | succ t ih =>
    intro ht
    have hih := ih (by omega)
    rcases hchain.getElem t ht with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩
    · have := hih.1 h₁
      exact iff_of_false (Finset.mem_sdiff.1 h₂).2 (by omega)
    · have := mt hih.2 (Finset.mem_sdiff.1 h₁).2
      exact iff_of_true h₂ (by omega)

/-- Reversing every arc of `H(M₁, M₂, I)` gives `H(M₂, M₁, I)`. -/
theorem isExchArc_swap {M₁ M₂ : Matroid α} {E I : Finset α} {u v : α} :
    IsExchArc M₂ M₁ E I v u ↔ IsExchArc M₁ M₂ E I u v := by
  simp only [IsExchArc]
  tauto

/-- Reading an `X₁(I)`-to-`X₂(I)` walk of `H(M₁, M₂, I)` backwards gives an augmenting walk of
`H(M₂, M₁, I)`: its sources and sinks trade places. -/
theorem IsExchAugWalk.reverse {M₁ M₂ : Matroid α} {E I : Finset α} {p : List α}
    (hp : IsExchAugWalk M₁ M₂ E I p) : IsExchAugWalk M₂ M₁ E I p.reverse := by
  obtain ⟨hne, hX1, hX2, hmemE, hchain⟩ := hp
  exact ⟨List.reverse_ne_nil_iff.2 hne, by rwa [List.head_reverse],
    by rwa [List.getLast_reverse],
    fun z hz => hmemE z (List.mem_reverse.1 hz),
    List.isChain_reverse.2 (hchain.imp fun _ _ => isExchArc_swap.2)⟩

/-- A shortest augmenting walk has no shortcuts: an arc from `p[i]` to `p[j]` forces
`j ≤ i + 1`, since otherwise `p[0..i] ++ p[j..]` would be a shorter augmenting walk. -/
private theorem IsShortestExchAugWalk.le_succ_of_isExchArc {M₁ M₂ : Matroid α} {E I : Finset α}
    {p : List α} (hshort : IsShortestExchAugWalk M₁ M₂ E I p) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) (harc : IsExchArc M₁ M₂ E I (p[i]'hi) (p[j]'hj)) : j ≤ i + 1 := by
  obtain ⟨⟨hne, hX1, hX2, hmemE, hchain⟩, hmin⟩ := hshort
  have ht : p.take (i + 1) ≠ [] := by simp [hne]
  have hd : p.drop j ≠ [] := by simp [List.drop_eq_nil_iff, hj.not_ge]
  have hlen := hmin (p.take (i + 1) ++ p.drop j) ⟨List.append_ne_nil_of_left_ne_nil ht _,
    by rwa [List.head_append_of_ne_nil ht, List.head_take],
    by rwa [List.getLast_append_of_ne_nil _ hd, List.getLast_drop],
    fun z hz => (List.mem_append.1 hz).elim (fun h => hmemE z (List.mem_of_mem_take h))
      (fun h => hmemE z (List.mem_of_mem_drop h)),
    (hchain.take _).append (hchain.drop _) fun x hx y hy => by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega),
        Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem hi, Option.mem_some_iff] at hx
      rw [List.head?_drop, List.getElem?_eq_getElem hj, Option.mem_some_iff] at hy
      exact hx.symm ▸ hy.symm ▸ harc⟩
  simp only [List.length_append, List.length_take, List.length_drop] at hlen
  omega

/-- Only the first vertex of a shortest augmenting walk is a source: if `p[j] ∈ X₁(I)`, then
`p[j..]` is an augmenting walk, so `j = 0`. -/
private theorem IsShortestExchAugWalk.eq_zero_of_isExchSource {M₁ M₂ : Matroid α}
    {E I : Finset α} {p : List α} (hshort : IsShortestExchAugWalk M₁ M₂ E I p) {j : ℕ}
    (hj : j < p.length) (hsrc : IsExchSource M₁ E I (p[j]'hj)) : j = 0 := by
  obtain ⟨⟨hne, -, hX2, hmemE, hchain⟩, hmin⟩ := hshort
  have hlen := hmin (p.drop j) ⟨by simp [hj.not_ge], by rwa [List.head_drop],
    by rwa [List.getLast_drop],
    fun z hz => hmemE z (List.mem_of_mem_drop hz), hchain.drop j⟩
  rw [List.length_drop] at hlen
  omega

/-- A shortest augmenting walk visits no vertex twice: a repeated vertex would give a source after
the first position or a shortcut arc. -/
theorem IsShortestExchAugWalk.nodup {M₁ M₂ : Matroid α} {E I : Finset α} {p : List α}
    (hshort : IsShortestExchAugWalk M₁ M₂ E I p) : p.Nodup := by
  obtain ⟨hne, hX1, -, -, hchain⟩ := hshort.1
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  by_contra hne_idx
  wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne_idx) (by simp only [Fin.mk.injEq] at hne_idx; omega)
  cases i with
  | zero => exact absurd (hshort.eq_zero_of_isExchSource hj
      (by rwa [← heq, ← List.head_eq_getElem hne])) (by omega)
  | succ i => exact absurd (hshort.le_succ_of_isExchArc (i := i) (j := j) (by omega) hj
      (heq ▸ hchain.getElem i (by omega))) (by omega)

/-- Decomposes the symmetric difference `I ∆ p.toFinset` of an odd-length nodup walk `p`
alternating between `Iᶜ` (even indices) and `I` (odd indices) into its source `y₀ = p[0]` and
injective exchange sequences `x i = p[2i + 1] ∈ I` and `y i = p[2i + 2] ∉ insert y₀ I`. -/
theorem symmDiff_of_alt_walk {I : Finset α} {p : List α} {t : ℕ}
    (hlen : p.length = 2 * t + 1) (hnodup : p.Nodup)
    (hpar : ∀ r (hr : r < p.length), (p[r]'hr ∈ I ↔ r % 2 = 1)) :
    let y₀ : α := p[0]'(by omega)
    let x : Fin t → α := fun i => p[2 * i.val + 1]'(by omega)
    let y : Fin t → α := fun i => p[2 * i.val + 2]'(by omega)
    I ∆ p.toFinset = (insert y₀ I \ Finset.univ.image x) ∪ Finset.univ.image y ∧
      y₀ ∉ I ∧ (∀ i, x i ∈ I) ∧ Function.Injective x ∧
      (∀ i, y i ∉ insert y₀ I) ∧ Function.Injective y := by
  intro y₀ x y
  have hy₀_not_I : y₀ ∉ I := fun h => by simpa [y₀] using (hpar 0 (by omega)).1 h
  have hx_mem : ∀ i, x i ∈ I := fun i => (hpar _ _).2 (by omega)
  have hy_not_I : ∀ i, y i ∉ I := fun i h =>
    Nat.zero_ne_one (by simpa [y, Nat.add_mod] using (hpar (2 * i.val + 2) (by omega)).1 h)
  have hx_inj : Function.Injective x := fun _ _ h =>
    Fin.ext (Nat.mul_left_cancel two_pos (Nat.add_right_cancel (hnodup.getElem_inj_iff.1 h)))
  have hy_inj : Function.Injective y := fun _ _ h =>
    Fin.ext (Nat.mul_left_cancel two_pos (Nat.add_right_cancel (hnodup.getElem_inj_iff.1 h)))
  have hy_not : ∀ i, y i ∉ insert y₀ I := fun i h => (Finset.mem_insert.1 h).elim
    (fun heq => Nat.succ_ne_zero _ (hnodup.getElem_inj_iff.1 heq)) (hy_not_I i)
  have hmem_p (a : α) : a ∈ p ↔ a = y₀ ∨ (∃ i, x i = a) ∨ ∃ i, y i = a := by
    simp only [List.mem_iff_getElem]
    refine ⟨fun ⟨r, hr, hre⟩ => ?_, fun h => by
      rcases h with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨_, by omega, rfl⟩⟩
    rcases r with _ | r
    · exact .inl hre.symm
    · rcases Nat.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact .inr (.inl ⟨⟨s, by omega⟩, by simpa [x, show 2 * s + 1 = r + 1 by omega] using hre⟩)
      · exact .inr (.inr ⟨⟨s, by omega⟩, by simpa [y, show 2 * s + 2 = r + 1 by omega] using hre⟩)
  refine ⟨Finset.ext fun a => by
    simp only [Finset.mem_symmDiff, List.mem_toFinset, hmem_p, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    grind, hy₀_not_I, hx_mem, hx_inj, hy_not, hy_inj⟩

/-- **The `M₁` half of the augmentation.** Read a shortest augmenting walk `p` of `H(M₁, M₂, I)` as
`y₀, x₀, y₁, x₁, …, y_k` (so `x i = p[2i+1] ∈ I` and `y i = p[2i+2] ∉ I`). Then `y₀ ∈ X₁(I)`, each
`x i → y i` is an `M₁`-arc, minimality rules out the chords `x i → y j` (`i < j`) and the sources
`y i ∈ X₁(I)`, so `indep_exchange_chain` makes `I ∆ p` independent in `M₁`; it has `I.card + 1`
elements. The `M₂` half is this lemma applied to the reversed walk. -/
private theorem IsShortestExchAugWalk.indep_left_symmDiff {M₁ M₂ : Matroid α} {E I : Finset α}
    {p : List α} (hshort : IsShortestExchAugWalk M₁ M₂ E I p) :
    M₁.Indep ((I ∆ p.toFinset : Finset α) : Set α) ∧ (I ∆ p.toFinset).card = I.card + 1 := by
  obtain ⟨hne, hX1, hX2, hmemE, hchain⟩ := hshort.1
  have hpar := isExchWalk_parity hchain hne (Finset.mem_sdiff.1 hX1.1).2
  set k := (p.length - 1) / 2
  have hlen : p.length = 2 * k + 1 := by
    have := List.length_pos_of_ne_nil hne
    have : ¬ (p.length - 1) % 2 = 1 := fun h => (Finset.mem_sdiff.1 hX2.1).2
      (by simpa [List.getLast_eq_getElem hne] using (hpar _ (by omega)).2 h)
    omega
  obtain ⟨hI', hy₀_not, hx_mem, hx_inj, hy_not, hy_inj⟩ :=
    symmDiff_of_alt_walk hlen hshort.nodup hpar
  have hy_E (i : Fin k) : p[2 * i.val + 2]'(by omega) ∈ E \ I :=
    Finset.mem_sdiff.2 ⟨hmemE _ (List.getElem_mem _), mt Finset.mem_insert_of_mem (hy_not i)⟩
  rw [hI', card_exchange hx_mem hx_inj hy_not hy_inj, Finset.card_insert_of_notMem hy₀_not]
  exact ⟨indep_exchange_chain (by simpa [List.head_eq_getElem hne] using hX1.2)
    hx_mem hx_inj hy_not hy_inj
    (fun i hind => Nat.succ_ne_zero _ (hshort.eq_zero_of_isExchSource _ ⟨hy_E i, hind⟩))
    (fun i => (hchain.getElem (2 * i.val + 1) (by omega)).elim (fun h => h.2.2)
      fun h => absurd (hx_mem i) (Finset.mem_sdiff.1 h.1).2)
    (fun i j hij hind => absurd (hshort.le_succ_of_isExchArc (i := 2 * i.val + 1)
      (j := 2 * j.val + 2) (by omega) (by omega) (.inl ⟨hx_mem i, hy_E j, hind⟩)) (by omega)), rfl⟩

/-- **Augmenting along a shortest walk** ([Schrijver2017], Theorem 10.6): if `I ⊆ E` and `p` is a
shortest `X₁(I)`-to-`X₂(I)` walk in the exchange digraph `H(M₁, M₂, I)`, then `I ∆ p` is a common
independent subset of `E` with one more element than `I`. The walk alternates between `E \ I` and
`I`, so `I ∆ p` is the source's `(I \ {z₁, …, zₘ}) ∪ {y₀, …, yₘ}`. Minimality makes the walk
chordless in both directions, and `indep_exchange_chain` applies once to `M₁` (reading the walk
forwards) and once to `M₂` (reading it backwards). The independence of `I` itself is not needed:
it follows from `y₀ ∈ X₁(I)` and `yₘ ∈ X₂(I)`. -/
theorem IsShortestExchAugWalk.augment {M₁ M₂ : Matroid α} {E I : Finset α} {p : List α}
    (hshort : IsShortestExchAugWalk M₁ M₂ E I p) (hIE : I ⊆ E) :
    I ∆ p.toFinset ⊆ E ∧
      IsCommonIndep M₁ M₂ (I ∆ p.toFinset) ∧
      (I ∆ p.toFinset).card = I.card + 1 := by
  obtain ⟨hind₁, hcard⟩ := hshort.indep_left_symmDiff
  have hind₂ := (IsShortestExchAugWalk.indep_left_symmDiff
    ⟨hshort.1.reverse, fun q hq => by simpa using hshort.2 q.reverse hq.reverse⟩).1
  rw [List.toFinset_reverse] at hind₂
  exact ⟨symmDiff_le_sup.trans (Finset.union_subset hIE fun a ha =>
    hshort.1.2.2.2.1 a (List.mem_toFinset.1 ha)), ⟨hind₁, hind₂⟩, hcard⟩

/-- **No augmenting walk certifies optimality** ([Schrijver2017], Theorem 10.7): if `I ⊆ E` is a
common independent set and the exchange digraph `H(M₁, M₂, I)` has no `X₁(I)`-to-`X₂(I)` walk,
then the set `U ⊆ E` of vertices not reachable from `X₁(I)` satisfies
`(I.card : ℕ∞) = M₁.eRk ↑U + M₂.eRk ↑(E \ U)`. -/
theorem exists_separator_of_not_exists_exchAugWalk {M₁ M₂ : Matroid α} {E I : Finset α}
    (hIE : I ⊆ E) (hI : IsCommonIndep M₁ M₂ I)
    (hno : ¬ ∃ p : List α, IsExchAugWalk M₁ M₂ E I p) :
    ∃ U : Finset α, U ⊆ E ∧
      (I.card : ℕ∞) = M₁.eRk (U : Set α) + M₂.eRk ((E \ U : Finset α) : Set α) := by
  classical
  let R : Finset α := E.filter fun z => ∃ q : List α, ∃ hne : q ≠ [],
    IsExchSource M₁ E I (q.head hne) ∧ q.getLast hne = z ∧ IsExchWalk M₁ M₂ E I q
  have extend_walk (u : α) (huR : u ∈ R) (v : α) (hvE : v ∈ E)
      (harc : IsExchArc M₁ M₂ E I u v) : v ∈ R := by
    obtain ⟨_, q, hne, hq1, hqlast, hqmem, hqchain⟩ := Finset.mem_filter.1 huR
    exact Finset.mem_filter.2 ⟨hvE, q ++ [v], by simp,
      by rwa [List.head_append_of_ne_nil hne], by simp,
      fun z hz => (List.mem_append.1 hz).elim (hqmem z) fun h => List.mem_singleton.1 h ▸ hvE,
      hqchain.append (List.isChain_singleton v) fun a ha b hb => by
        rw [List.getLast?_eq_some_getLast hne, hqlast, Option.mem_some_iff] at ha
        exact ha.symm ▸ (Option.mem_some_iff.1 hb).symm ▸ harc⟩
  refine ⟨E \ R, Finset.sdiff_subset, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ E)]
  exact card_eq_eRk_add_eRk_of_closed hIE hI
    (fun y hyE hind => Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hyE).1, [y], by simp,
      ⟨hyE, hind⟩, rfl, by simp [(Finset.mem_sdiff.1 hyE).1], List.isChain_singleton y⟩)
    (fun y hy hind₂ => by
      obtain ⟨hyR, hyI⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨hyE, q, hne, hq1, hqlast, hqwalk⟩ := Finset.mem_filter.1 hyR
      exact hno ⟨q, hne, hq1, hqlast.symm ▸ ⟨Finset.mem_sdiff.2 ⟨hyE, hyI⟩, hind₂⟩, hqwalk⟩)
    (fun x hx y hy hind => extend_walk x (Finset.mem_inter.1 hx).1 y
      (Finset.mem_sdiff.1 hy).1 (.inl ⟨(Finset.mem_inter.1 hx).2, hy, hind⟩))
    (fun y hy x hx hind => extend_walk y (Finset.mem_sdiff.1 hy).1 x (hIE hx)
      (.inr ⟨Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 (Finset.mem_sdiff.1 hy).1).1,
        (Finset.mem_sdiff.1 hy).2⟩, hx, hind⟩))

/-- **Edmonds' matroid intersection theorem** (`ℕ∞` rank form; [Edmonds1970]; [Schrijver2017],
Theorem 10.9; [Schrijver2003], Chapter 41): for matroids `M₁ M₂ : Matroid α` and a finite candidate
ground set `E : Finset α`, some maximum common independent subset `I ⊆ E` and some `U ⊆ E` satisfy
`(I.card : ℕ∞) = M₁.eRk ↑U + M₂.eRk ↑(E \ U)`. Together with weak duality
(`IsCommonIndep.card_le_eRk_add_eRk`), the maximum equals the minimum; see
`iSup_card_eq_iInf_eRk_add_eRk`. The proof is the augmenting-path algorithm: start from `∅`,
augment along shortest exchange walks (`IsShortestExchAugWalk.augment`) until none exists, then
read off `U` (`exists_separator_of_not_exists_exchAugWalk`). -/
theorem exists_commonIndep_card_eq_eRk_add_eRk (M₁ M₂ : Matroid α) (E : Finset α) :
    ∃ I U : Finset α, U ⊆ E ∧ IsMaxCommonIndep M₁ M₂ E I ∧
      (I.card : ℕ∞) = M₁.eRk (U : Set α) + M₂.eRk ((E \ U : Finset α) : Set α) := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (E.powerset.filter (IsCommonIndep M₁ M₂)) Finset.card ⟨∅, by simp⟩
  obtain ⟨hIE, hI⟩ := Finset.mem_filter.1 hI
  rw [Finset.mem_powerset] at hIE
  obtain ⟨U, hUE, heq⟩ := exists_separator_of_not_exists_exchAugWalk hIE hI fun hex => by
    obtain ⟨p, hshort⟩ := exists_isShortestExchAugWalk hex
    obtain ⟨hI'E, hI', hcard⟩ := hshort.augment hIE
    have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hI'E, hI'⟩)
    omega
  exact ⟨I, U, hUE, isMaxCommonIndep_of_card_eq_eRk_add_eRk hIE hI heq, heq⟩

/-- **Edmonds' matroid intersection theorem** (`ℕ` rank form): some maximum common independent
subset `I ⊆ E` and some `U ⊆ E` satisfy `I.card = (M₁.eRk ↑U).toNat + (M₂.eRk ↑(E \ U)).toNat`.
The ranks are finite because `E` is. -/
theorem exists_commonIndep_card_eq_rk_add_rk (M₁ M₂ : Matroid α) (E : Finset α) :
    ∃ I U : Finset α, U ⊆ E ∧ IsMaxCommonIndep M₁ M₂ E I ∧
      I.card = (M₁.eRk (U : Set α)).toNat + (M₂.eRk ((E \ U : Finset α) : Set α)).toNat := by
  obtain ⟨I, U, hUE, hmax, heq⟩ := exists_commonIndep_card_eq_eRk_add_eRk M₁ M₂ E
  exact ⟨I, U, hUE, hmax, Nat.cast_injective <|
    heq.trans (cast_toNat_eRk_add_toNat_eRk M₁ M₂ E U).symm⟩

/-- **Edmonds' matroid intersection theorem** (min–max form; [Edmonds1970]; [Schrijver2017],
Theorem 10.9): for matroids `M₁ M₂ : Matroid α` and a finite candidate ground set `E : Finset α`,
the maximum cardinality of a common independent subset of `E` equals the minimum over `U ⊆ E` of
`M₁.eRk ↑U + M₂.eRk ↑(E \ U)`. -/
theorem iSup_card_eq_iInf_eRk_add_eRk (M₁ M₂ : Matroid α) (E : Finset α) :
    ⨆ (I : Finset α) (_ : I ⊆ E ∧ IsCommonIndep M₁ M₂ I), (I.card : ℕ∞) =
      ⨅ (U : Finset α) (_ : U ⊆ E), M₁.eRk (U : Set α) + M₂.eRk ((E \ U : Finset α) : Set α) := by
  refine le_antisymm (iSup₂_le fun J hJ => le_iInf₂ fun V _ =>
    hJ.2.card_le_eRk_add_eRk hJ.1 V) ?_
  obtain ⟨I, U, hUE, hmax, heq⟩ := exists_commonIndep_card_eq_eRk_add_eRk M₁ M₂ E
  exact (iInf₂_le U hUE).trans (heq ▸ le_iSup₂
    (f := fun (I : Finset α) (_ : I ⊆ E ∧ IsCommonIndep M₁ M₂ I) => (I.card : ℕ∞))
    I ⟨hmax.1, hmax.2.1⟩)

omit [DecidableEq α] in
/-- **Edmonds' matroid intersection theorem** (`Set` min–max form; [Edmonds1970]; [Schrijver2017],
Theorem 10.9): for matroids `M₁ M₂ : Matroid α` and a finite set `X : Set α`, the supremum of
`I.encard` over sets `I ⊆ X` independent in both matroids equals the infimum over `U ⊆ X` of
`M₁.eRk U + M₂.eRk (X \ U)`. Taking `X` to be the common finite ground set of `M₁` and `M₂` gives
the source statement. The proof uses finiteness of `X`; infinite ground sets are not treated. -/
theorem iSup_encard_eq_iInf_eRk_add_eRk (M₁ M₂ : Matroid α) {X : Set α} (hX : X.Finite) :
    ⨆ (I : Set α) (_ : I ⊆ X ∧ M₁.Indep I ∧ M₂.Indep I), I.encard =
      ⨅ (U : Set α) (_ : U ⊆ X), M₁.eRk U + M₂.eRk (X \ U) := by
  classical
  refine le_antisymm (iSup₂_le fun J hJ => le_iInf₂ fun V _ =>
    encard_le_eRk_add_eRk hJ.1 hJ.2.1 hJ.2.2 V) ?_
  obtain ⟨I, U, hUE, hmax, heq⟩ := exists_commonIndep_card_eq_eRk_add_eRk M₁ M₂ hX.toFinset
  refine (iInf₂_le (U : Set α) (hX.coe_toFinset ▸ Finset.coe_subset.2 hUE)).trans ?_
  rw [← hX.coe_toFinset, ← Finset.coe_sdiff, ← heq, ← Set.encard_coe_eq_coe_finsetCard]
  exact le_iSup₂ (f := fun (I : Set α) (_ : I ⊆ ↑hX.toFinset ∧ M₁.Indep I ∧ M₂.Indep I) => I.encard)
    (I : Set α) ⟨Finset.coe_subset.2 hmax.1, hmax.2.1.1, hmax.2.1.2⟩

end ExchangeWalkAugmentation

/-! ### Unit-capacity partition matroids -/

section PartitionMatroid

variable {α β : Type*}

/-- The unit-capacity partition matroid of `f : α → β`: its ground set is all of `α`, and a set `I`
is independent exactly when `f` is injective on `I`, so each fibre of `f` is a block of capacity
one. It is the free matroid on `β` pulled back along `f`. -/
def unitPartitionMatroid (f : α → β) : Matroid α :=
  (Matroid.freeOn Set.univ).comap f

/-- A set `I` is independent in `unitPartitionMatroid f` iff `f` is injective on `I`. -/
theorem unitPartitionMatroid_indep_iff {f : α → β} {I : Set α} :
    (unitPartitionMatroid f).Indep I ↔ Set.InjOn f I := by
  simp [unitPartitionMatroid]

/-- The rank of `X` in the unit-capacity partition matroid of `f` is the number of blocks that
`X` meets. -/
theorem unitPartitionMatroid_eRk (f : α → β) (X : Set α) :
    (unitPartitionMatroid f).eRk X = (f '' X).encard := by
  rw [unitPartitionMatroid, Matroid.eRk_comap, Matroid.eRk_freeOn (Set.subset_univ _)]

end PartitionMatroid

end Cslib.Algorithms.Lean.Matroid
