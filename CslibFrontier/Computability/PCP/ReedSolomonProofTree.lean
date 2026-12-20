/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonRowsColumns
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.NatDegree
import Mathlib.FieldTheory.Finiteness

/-!
# Proof trees for additive Reed–Solomon codes

The nodes use the row and column domains from [BenSassonSudan2008], §6.2,
Definitions 6.5 and 6.7. A basis family supplies an ordered basis for each
subspace. In the noncomputable setting it can be chosen using `Module.finBasis`.

A node stores values at the table addresses outside the input graph, and has a
subtree for each row and column. A leaf stores no data. Acceptance of every leaf
is a separate predicate on a word and an arbitrary tree. Every codeword admits
such a tree, giving the honest proof-tree step of Proposition 6.10. The oracle
verifier, resource bounds, and soundness are tracked in #10719.
-/

public section

namespace Cslib.PCP

open Code Module Polynomial
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- An ordered basis for each subspace visited by the additive Reed–Solomon recursion. -/
abbrev ReedSolomonBases (F : Type*) [Field F] [Algebra (ZMod 2) F] :=
  (L : Submodule (ZMod 2) F) → Basis (Fin (finrank (ZMod 2) L)) (ZMod 2) L

/-- The recursive split associated to the supplied basis of a subspace of dimension at least
seven. -/
@[expose] noncomputable def reedSolomonSplitOfSubmodule (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) : ReedSolomonSplit F :=
  reedSolomonSplitOfBasis (Subtype.val ∘ bases L) (by omega)

private theorem span_basis_val {ι : Type*} {L : Submodule (ZMod 2) F}
    (b : Basis ι (ZMod 2) L) :
    Submodule.span (ZMod 2) (Set.range (Subtype.val ∘ b)) = L := by
  rw [show Set.range (Subtype.val ∘ b) = L.subtype '' Set.range b from Set.range_comp _ _,
    ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The submodule split has distinct vertical coordinates, contains the input graph, and has
the indicated row and column fibers and dimensions. -/
theorem reedSolomon_row_column_domains_of_submodule [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let k := finrank (ZMod 2) L
    Set.InjOn split.vertical.eval split.rowLabels ∧
      (∀ z : L, ((z : F), split.vertical.eval (z : F)) ∈ split.tableAddresses) ∧
      (∀ label ∈ split.rowLabels, {x | (x, split.vertical.eval label) ∈ split.tableAddresses} =
        (split.rowSpace label : Set F)) ∧
      (∀ x ∈ split.columnLabels, {y | (x, y) ∈ split.tableAddresses} =
        (split.columnSpace : Set F)) ∧
      (∀ label, finrank (ZMod 2) (split.rowSpace label) = k / 2 + 3) ∧
      finrank (ZMod 2) split.columnSpace = k - k / 2 := by
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨hinj, hgraph, hrow, hcol, hrowDim, hcolDim⟩ :=
    reedSolomon_row_column_domains_of_basis (Subtype.val ∘ bases L) hv (by omega)
  exact ⟨hinj, fun z => hgraph z ((span_basis_val (bases L)).symm ▸ z.property),
    hrow, hcol, hrowDim, hcolDim⟩

/-- Both kinds of recursive slice have strictly smaller dimension than the parent subspace. -/
theorem finrank_children_lt_of_reedSolomonSplitOfSubmodule [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    (∀ label, finrank (ZMod 2) (split.rowSpace label) < finrank (ZMod 2) L) ∧
      finrank (ZMod 2) split.columnSpace < finrank (ZMod 2) L := by
  obtain ⟨_, _, _, _, hrows, hcolumns⟩ :=
    reedSolomon_row_column_domains_of_submodule bases L hlarge
  exact ⟨fun label => (hrows label).trans_lt (by omega), hcolumns.trans_lt (by omega)⟩

/-- The split's vertical map is injective on row labels. The table, column labels, and
recursive slices have the indicated point counts. -/
theorem reedSolomonSplitOfBasis_injOn_and_card [FiniteDimensional (ZMod 2) F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    Set.InjOn split.vertical.eval split.rowLabels ∧
      Nat.card split.tableAddresses = 8 * Nat.card L ∧
      Nat.card split.columnLabels = 4 * 2 ^ (k / 2) ∧
      (∀ label, Nat.card (split.rowSpace label) = 2 ^ (k / 2 + 3)) ∧
      Nat.card split.columnSpace = 2 ^ (k - k / 2) := by
  intro split
  let : Finite F := Module.finite_of_finite (ZMod 2)
  have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨hinj, _, _, _, hrowDim, hcolDim⟩ :=
    reedSolomon_row_column_domains_of_basis (Subtype.val ∘ b) hv hk
  have card (S : Submodule (ZMod 2) F) : Nat.card S = 2 ^ finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  refine ⟨hinj, ?_,
    (Nat.card_coe_set_eq _ ▸ Set.ncard_eq_toFinset_card _ _).trans
      (card_toFinset_reedSolomonSplitOfBasis_columnLabels _ hv hk),
    fun l => (card _).trans (congrArg (2 ^ ·) (hrowDim l)),
    (card _).trans (congrArg (2 ^ ·) hcolDim)⟩
  rw [card L, finrank_eq_card_basis b, Fintype.card_fin]
  exact natCard_reedSolomonSplitOfBasis_tableAddresses _ hv hk

/-- Addresses from Definition 6.5 at which a proof supplies values. The input word supplies the
graph addresses. -/
@[expose] def ReedSolomonSplit.proofAddresses (split : ReedSolomonSplit F)
    (L : Submodule (ZMod 2) F) : Set (F × F) :=
  split.tableAddresses \ {a | a.1 ∈ L ∧ a.2 = split.vertical.eval a.1}

namespace ReedSolomonSplit

/-- Route a table coordinate to the input word or to the off-graph proof. A coordinate
outside both domains has no source. -/
@[expose] noncomputable def tableSource (split : ReedSolomonSplit F) (L : Submodule (ZMod 2) F)
    (x y : F) : Option (L ⊕ split.proofAddresses L) :=
  open Classical in
  if h : x ∈ L ∧ y = split.vertical.eval x then some (.inl ⟨x, h.1⟩)
  else if h' : (x, y) ∈ split.tableAddresses then
    some (.inr ⟨(x, y), And.intro h' h⟩)
  else none

/-- Read the input word on its graph and the proof values on the other table addresses.
Outside these domains, use zero. -/
@[expose] noncomputable def combinedTable (split : ReedSolomonSplit F) {L : Submodule (ZMod 2) F}
    (word : L → F) (proofValues : split.proofAddresses L → F) (x y : F) : F :=
  ((split.tableSource L x y).map (Sum.elim word proofValues)).getD 0

/-- The combined table reads the input word at a graph address. -/
theorem combinedTable_on_graph (split : ReedSolomonSplit F) {L : Submodule (ZMod 2) F}
    (word : L → F) (proofValues : split.proofAddresses L → F) (z : L) :
    split.combinedTable word proofValues z (split.vertical.eval z) = word z := by
  classical
  unfold combinedTable tableSource
  rw [dite_eq_left (show (z : F) ∈ L ∧ _ from ⟨z.property, rfl⟩)]
  rfl

/-- For any ordered basis of the current domain, a Reed–Solomon codeword has off-graph
proof values that make every row and column of its combined table a codeword. -/
theorem exists_proofValues_mem_reedSolomon_slices [FiniteDimensional (ZMod 2) F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    {word : L → F} (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    ∃ values : split.proofAddresses L → F,
      (∀ label : split.rowLabels,
        (fun z : split.rowSpace label => split.combinedTable word values z
          (split.vertical.eval label.val)) ∈
          reedSolomon Subtype.val (Nat.card (split.rowSpace label) / 8)) ∧
      (∀ x : split.columnLabels,
        (fun y : split.columnSpace => split.combinedTable word values x y) ∈
          reedSolomon Subtype.val (Nat.card split.columnSpace / 8)) := by
  intro split
  have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hword
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    finrank_eq_card_basis b, Fintype.card_fin] at hp
  have : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
  obtain ⟨table, hagree, hrow, hcol⟩ :=
    exists_additive_reedSolomon_recursive_table (Subtype.val ∘ b) hv hk p (by nat_degree)
  obtain ⟨_, _, _, hcolumnAddresses, _, _⟩ :=
    reedSolomon_row_column_domains_of_basis (Subtype.val ∘ b) hv hk
  let values : split.proofAddresses L → F := fun a => table a.val.1 a.val.2
  have htable {x y : F} (hxy : (x, y) ∈ split.tableAddresses) :
      split.combinedTable (fun z : L => p.eval z) values x y = table x y := by
    classical
    unfold combinedTable tableSource
    split_ifs with h
    · exact (hagree x ((span_basis_val b).symm ▸ h.1)).symm.trans (congrArg (table x) h.2.symm)
    · rfl
  exact ⟨values,
    fun l => (funext fun z : split.rowSpace l => htable ⟨l, l.property, z.property, rfl⟩).symm ▸
      hrow l l.property,
    fun x => (funext fun y : split.columnSpace =>
      htable ((Set.ext_iff.mp (hcolumnAddresses x x.property) y).mpr y.property)).symm ▸
      hcol x x.property⟩

end ReedSolomonSplit

private theorem card_graph_disagreements_le_table [FiniteDimensional (ZMod 2) F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    (f g : F → F → F) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    Nat.card {z : L | f z (split.vertical.eval z) ≠ g z (split.vertical.eval z)} ≤
      Nat.card {a : split.tableAddresses | f a.val.1 a.val.2 ≠ g a.val.1 a.val.2} := by
  intro split
  let : Finite F := Module.finite_of_finite (ZMod 2)
  obtain ⟨_, hgraph, _, _, _, _⟩ := reedSolomon_row_column_domains_of_basis (Subtype.val ∘ b)
    (b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)) hk
  exact Nat.card_le_card_of_injective
    (fun a => ⟨⟨(a.val, split.vertical.eval a.val),
      hgraph a.val ((span_basis_val b).symm ▸ a.val.property)⟩, a.property⟩)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a => a.val.val.1) h))

/-- The fraction of disagreements on the input graph is at most eight times the
fraction on the whole table. This is the graph-versus-table size factor used in
[BenSassonSudan2008], §6.4, Step 2. -/
theorem graph_disagreement_fraction_le [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L)
    (f g : F → F → F) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    (Nat.card {z : L | f z (split.vertical.eval z) ≠ g z (split.vertical.eval z)} : ℝ) /
      Nat.card L ≤ 8 * ((Nat.card {a : split.tableAddresses |
        f a.val.1 a.val.2 ≠ g a.val.1 a.val.2} : ℝ) / Nat.card split.tableAddresses) := by
  intro split
  obtain ⟨_, htable, _, _, _⟩ := reedSolomonSplitOfBasis_injOn_and_card (bases L) (by omega)
  change Nat.card split.tableAddresses = 8 * Nat.card L at htable
  rw [htable, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
  gcongr
  exact card_graph_disagreements_le_table (bases L) (by omega) f g

omit [Field F] [Algebra (ZMod 2) F] in
open Classical in
private theorem card_disagreements_eq_hammingDist {S : Set F} (hS : S.Finite) (f g : F → F) :
    Nat.card {x : S | f x ≠ g x} =
      hammingDist (fun x : hS.toFinset => f x) (fun x : hS.toFinset => g x) :=
  (Nat.card_congr (Equiv.subtypeEquiv hS.subtypeEquivToFinset fun _ => Iff.rfl)).trans
    (natCard_ne_eq_hammingDist (fun x : hS.toFinset => f x) (fun x : hS.toFinset => g x))

/-- Given a low-bidegree fit on the common grid and a low-degree fit on each enlarged row,
the input graph is close to a Reed–Solomon codeword. The bound sums the enlarged-row fit
errors and three times the two fit errors on the common columns. This is a conditional
table-to-graph step for [BenSassonSudan2008], §6.4, Steps 2 and 3. -/
theorem exists_reedSolomon_graph_of_row_fits [FiniteDimensional (ZMod 2) F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    (f : F → F → F) (Q : F[X][Y])
    (hcoeff : ∀ i, (Q.coeff i).degree < ↑(2 ^ (k / 2) : ℕ))
    (hdegree : Q.degree < ↑(2 ^ (k - k / 2) / 8 : ℕ)) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    ∀ p : split.rowLabels → F[X],
      (∀ label, (p label).degree < ↑(2 ^ (k / 2) : ℕ)) →
      ∃ word ∈ reedSolomon Subtype.val (Nat.card L / 8),
        Nat.card {z : L | f z (split.vertical.eval z) ≠ word z} ≤
          ∑ label : split.rowLabels,
            let y := split.vertical.eval (label : F)
            Nat.card {x : split.rowSpace label | f x y ≠ (p label).eval (x : F)} +
              3 * (Nat.card {x : split.columnLabels | f x y ≠ (p label).eval (x : F)} +
                Nat.card {x : split.columnLabels | f x y ≠ Q.evalEval (x : F) y}) := by
  classical
  intro split p hp
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite split.rowLabels
  obtain ⟨hinj, _, hcols, hrows, _⟩ := reedSolomonSplitOfBasis_injOn_and_card b hk
  refine ⟨fun z => Q.evalEval z (split.vertical.eval z), ?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      finrank_eq_card_basis b, Fintype.card_fin]
    exact evalEval_additiveGraph_mem_reedSolomon (Subtype.val ∘ b) hk Q hcoeff hdegree (L : Set F)
  apply (card_graph_disagreements_le_table b hk f Q.evalEval).trans
  let rowsEquiv :
      {a : split.tableAddresses | f a.val.1 a.val.2 ≠ Q.evalEval a.val.1 a.val.2} ≃
      Σ l : split.rowLabels,
        {x : split.rowSpace l | f x (split.vertical.eval l) ≠
          Q.evalEval (x : F) (split.vertical.eval l)} :=
    (Equiv.subtypeEquivOfSubtype (split.sigmaRowsEquivTableAddresses hinj)).symm.trans
      ⟨fun ⟨⟨l, x⟩, hx⟩ => ⟨l, x, hx⟩, fun ⟨l, x, hx⟩ => ⟨⟨l, x⟩, hx⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr rowsEquiv, Nat.card_sigma]
  refine Finset.sum_le_sum fun label _ => ?_
  let y := split.vertical.eval (label : F)
  let hA := Set.toFinite (split.columnLabels : Set F)
  let hB := Set.toFinite (split.rowSpace label : Set F)
  have hAcard : hA.toFinset.card = 4 * 2 ^ (k / 2) :=
    (Nat.card_coe_set_eq _ ▸ Set.ncard_eq_toFinset_card _ hA).symm.trans hcols
  have hBcard : hB.toFinset.card = 2 * hA.toFinset.card := by
    rw [show hB.toFinset.card = 2 ^ (k / 2 + 3) from
        (Nat.card_coe_set_eq _ ▸ Set.ncard_eq_toFinset_card _ hB).symm.trans (hrows label),
      hAcard, pow_add]
    omega
  have hfit := hammingDist_evalEval_row_le_of_row_fit hA.toFinset hB.toFinset hAcard.ge hBcard.le
    (f · y) (p label) Q y (hp label) hcoeff
  rw [← card_disagreements_eq_hammingDist hB (f · y) (Q.evalEval · y),
    ← card_disagreements_eq_hammingDist hB (f · y) (p label).eval,
    ← card_disagreements_eq_hammingDist hA (f · y) (p label).eval,
    ← card_disagreements_eq_hammingDist hA (f · y) (Q.evalEval · y)] at hfit
  exact hfit

private theorem card_product_filter {ι : Type*} [Fintype ι] {S : Submodule (ZMod 2) F}
    (hS : (S : Set F).Finite) (T : Finset F) (e : ι ≃ T) {φ : ι → F} (hφ : ∀ i, (e i : F) = φ i)
    (P : F → F → Prop) [∀ x y, Decidable (P x y)] :
    ((hS.toFinset ×ˢ T).filter fun z => P z.1 z.2).card =
      ∑ i : ι, Nat.card {x : S | P x (φ i)} := by
  rw [Finset.card_filter, Finset.sum_product_right, ← Finset.sum_attach T,
    Finset.attach_eq_univ, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hφ i, ← Finset.card_filter, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    ⟨fun ⟨x, hx⟩ => ⟨⟨x, hS.mem_toFinset.mp (Finset.mem_filter.mp hx).1⟩,
      (Finset.mem_filter.mp hx).2⟩,
     fun ⟨⟨x, hx⟩, hp⟩ => ⟨x, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hx, hp⟩⟩,
     fun _ => rfl, fun _ => rfl⟩

private theorem card_product_filter_left {ι : Type*} [Fintype ι] {S : Submodule (ZMod 2) F}
    (T : Finset F) (hS : (S : Set F).Finite) (e : ι ≃ T) {φ : ι → F} (hφ : ∀ i, (e i : F) = φ i)
    (P : F → F → Prop) [∀ x y, Decidable (P x y)] :
    ((T ×ˢ hS.toFinset).filter fun z => P z.1 z.2).card =
      ∑ i : ι, Nat.card {y : S | P (φ i) y} :=
  (Finset.card_equiv (Equiv.prodComm _ _) fun _ => by simp [and_comm]).trans
    (card_product_filter hS T e hφ fun y x => P x y)

/-- Transfer the errors of supplied low-degree row and column fits to a Reed–Solomon fit
on the input graph. Errors are counted on each full recursive slice. This combines the
common-grid estimate with the enlarged-row argument of [BenSassonSudan2008], §6.4,
Steps 1–3. -/
theorem exists_reedSolomon_graph_of_row_column_fits [FiniteDimensional (ZMod 2) F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    (f : F → F → F) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ∀ (p : split.rowLabels → F[X]) (q : split.columnLabels → F[X]),
      (∀ label, (p label).degree < ↑(Nat.card (split.rowSpace label) / 8)) →
      (∀ x, (q x).degree < ↑(Nat.card split.columnSpace / 8)) →
      ∃ word ∈ reedSolomon Subtype.val (Nat.card L / 8),
        Nat.card {z : L | f z (split.vertical.eval z) ≠ word z} ≤
          55 * (∑ label : split.rowLabels,
            Nat.card {x : split.rowSpace label |
              f x (split.vertical.eval label) ≠ (p label).eval (x : F)}) +
          51 * (∑ x : split.columnLabels,
            Nat.card {y : split.columnSpace | f x y ≠ (q x).eval (y : F)}) := by
  classical
  intro split p q hp hq
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite split.rowLabels
  let := Fintype.ofFinite split.columnLabels
  obtain ⟨hinj, _, hcolLabels, _, hcolSize⟩ := reedSolomonSplitOfBasis_injOn_and_card b hk
  obtain ⟨hrowCut, hcolCut⟩ := additive_rowColumn_cutoffs (Subtype.val ∘ b)
    (b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)) hk
  let hA := Set.toFinite (split.columnLabels : Set F)
  let hB := Set.toFinite (split.columnSpace : Set F)
  let eA : split.columnLabels ≃ hA.toFinset := hA.subtypeEquivToFinset
  let eB : split.rowLabels ≃ hB.toFinset :=
    (Equiv.Set.imageOfInjOn split.vertical.eval _ hinj).trans hB.subtypeEquivToFinset
  let rows (y : F) : F[X] := if hy : y ∈ hB.toFinset then p (eB.symm ⟨y, hy⟩) else 0
  let cols (x : F) : F[X] := if hx : x ∈ hA.toFinset then q (eA.symm ⟨x, hx⟩) else 0
  obtain ⟨Q, hQX, hQY, hgrid⟩ := exists_bivariate_close_to_received_grid hA.toFinset hB.toFinset
    f rows cols (a := 2 ^ (k / 2)) (b := 2 ^ (k - k / 2) / 8)
    (Nat.two_pow_pos _)
    (Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k - k / 2)) (by decide))
    ((Nat.card_coe_set_eq _ ▸ Set.ncard_eq_toFinset_card _ hA).symm.trans hcolLabels).ge
    (((Nat.card_coe_set_eq _ ▸ Set.ncard_eq_toFinset_card _ hB).symm.trans hcolSize) ▸ by omega)
    (fun y hy => by simpa only [rows, dite_eq_left hy] using hrowCut _ ▸ hp (eB.symm ⟨y, hy⟩))
    (fun x hx => by simpa only [cols, dite_eq_left hx] using hcolCut ▸ hq (eA.symm ⟨x, hx⟩))
  rw [card_product_filter hA hB.toFinset eB (φ := fun l => split.vertical.eval l) (fun _ => rfl)
      (fun x y => f x y ≠ Q.evalEval x y),
    card_product_filter hA hB.toFinset eB (φ := fun l => split.vertical.eval l) (fun _ => rfl)
      (fun x y => f x y ≠ (rows y).eval x),
    card_product_filter_left hA.toFinset hB eA (φ := Subtype.val) (fun _ => rfl)
      (fun x y => f x y ≠ (cols x).eval y)] at hgrid
  simp only [show ∀ l : split.rowLabels, rows (split.vertical.eval l) = p l from fun l =>
      (dite_eq_left (eB l).property).trans (congrArg p (eB.symm_apply_apply l)),
    show ∀ x : split.columnLabels, cols x = q x from fun x =>
      (dite_eq_left (eA x).property).trans (congrArg q (eA.symm_apply_apply x))] at hgrid
  have hcore : (∑ l : split.rowLabels, Nat.card {x : split.columnLabels |
      f x (split.vertical.eval l) ≠ (p l).eval (x : F)}) ≤
      ∑ l : split.rowLabels, Nat.card {x : split.rowSpace l |
        f x (split.vertical.eval l) ≠ (p l).eval (x : F)} :=
    Finset.sum_le_sum fun l _ => Nat.card_le_card_of_injective
      (Subtype.map (Submodule.inclusion le_sup_left) fun _ => id)
      (Subtype.map_injective _ (Submodule.inclusion_injective _))
  obtain ⟨word, hword, hdist⟩ := exists_reedSolomon_graph_of_row_fits b hk f Q hQX hQY p
    (fun l => hrowCut _ ▸ hp l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hdist
  refine ⟨word, hword, ?_⟩
  dsimp only [split] at hgrid hcore ⊢
  omega

/-- The proof data for additive Reed–Solomon proximity. Internal nodes store off-graph values and
the row and column subproofs. Neither a word nor any acceptance condition is part of the data. -/
inductive AdditiveReedSolomonProofTree (bases : ReedSolomonBases F) : Submodule (ZMod 2) F → Type _
  | leaf {L : Submodule (ZMod 2) F} (hsmall : finrank (ZMod 2) L ≤ 6) :
      AdditiveReedSolomonProofTree bases L
  | node {L : Submodule (ZMod 2) F} (hlarge : 7 ≤ finrank (ZMod 2) L)
      (values : (reedSolomonSplitOfSubmodule bases L hlarge).proofAddresses L → F)
      (rows : (label : (reedSolomonSplitOfSubmodule bases L hlarge).rowLabels) →
        AdditiveReedSolomonProofTree bases
          ((reedSolomonSplitOfSubmodule bases L hlarge).rowSpace label))
      (columns : (reedSolomonSplitOfSubmodule bases L hlarge).columnLabels →
        AdditiveReedSolomonProofTree bases
          (reedSolomonSplitOfSubmodule bases L hlarge).columnSpace) :
      AdditiveReedSolomonProofTree bases L

/-- A sequence of valid row or column choices ending when the subspace dimension is at most six. -/
inductive AdditiveReedSolomonPath (bases : ReedSolomonBases F) : Submodule (ZMod 2) F → Type _
  | leaf {L : Submodule (ZMod 2) F} (hsmall : finrank (ZMod 2) L ≤ 6) :
      AdditiveReedSolomonPath bases L
  | row {L : Submodule (ZMod 2) F} (hlarge : 7 ≤ finrank (ZMod 2) L)
      (label : (reedSolomonSplitOfSubmodule bases L hlarge).rowLabels)
      (path : AdditiveReedSolomonPath bases
        ((reedSolomonSplitOfSubmodule bases L hlarge).rowSpace label)) :
      AdditiveReedSolomonPath bases L
  | column {L : Submodule (ZMod 2) F} (hlarge : 7 ≤ finrank (ZMod 2) L)
      (x : (reedSolomonSplitOfSubmodule bases L hlarge).columnLabels)
      (path : AdditiveReedSolomonPath bases
        (reedSolomonSplitOfSubmodule bases L hlarge).columnSpace) :
      AdditiveReedSolomonPath bases L

namespace AdditiveReedSolomonProofTree

variable {bases : ReedSolomonBases F}

/-- Acceptance after following the specified row and column choices. Each recursive word is
read from the combined table on just the selected row or column. -/
@[expose] noncomputable def AcceptsPath :
    {L : Submodule (ZMod 2) F} → AdditiveReedSolomonProofTree bases L →
      AdditiveReedSolomonPath bases L → (L → F) → Prop
  | L, .leaf _, _, word => word ∈ reedSolomon Subtype.val (Nat.card L / 8)
  | L, .node hlarge values rows _, .row _ label path, word =>
      let split := reedSolomonSplitOfSubmodule bases L hlarge
      (rows label).AcceptsPath path
        (fun x => split.combinedTable word values x (split.vertical.eval label))
  | L, .node hlarge values _ columns, .column _ x path, word =>
      let split := reedSolomonSplitOfSubmodule bases L hlarge
      (columns x).AcceptsPath path (fun y => split.combinedTable word values x y)
  | _, .node hlarge _ _ _, .leaf hsmall, _ => False.elim (by omega)

/-- Every valid row and column path accepts at its selected leaf. -/
@[expose] noncomputable def AllLeavesAccept {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) : Prop :=
  ∀ path, tree.AcceptsPath path word

variable [FiniteDimensional (ZMod 2) F]

/-- If every leaf accepts for an arbitrary proof tree, the input is a codeword.
This is the zero-rejection case of [BenSassonSudan2008], Lemma 6.11. -/
theorem mem_reedSolomon_of_allLeavesAccept {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) {word : L → F} (h : tree.AllLeavesAccept word) :
    word ∈ reedSolomon Subtype.val (Nat.card L / 8) := by
  induction tree with
  | leaf hsmall => exact h (.leaf hsmall)
  | @node L hlarge values rows columns ihRows ihColumns =>
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    obtain ⟨p, hp, heval⟩ := mem_reedSolomon.mp <|
      mem_reedSolomon_additiveGraph_of_rows_columns (Subtype.val ∘ bases L) hv (by omega)
        (split.combinedTable word values)
        (fun l => ihRows l fun path => h (.row hlarge l path))
        (fun x => ihColumns x fun path => h (.column hlarge x path))
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact mem_reedSolomon.mpr ⟨p, hp, funext fun z =>
      (congrFun heval ⟨z, (span_basis_val (bases L)).symm ▸ z.property⟩).trans
        (split.combinedTable_on_graph word values z)⟩

/-- Every additive Reed–Solomon codeword has a proof tree whose leaves all accept. The tree
stores the honest table's restriction to the proof addresses. -/
theorem exists_allLeavesAccept_of_mem_reedSolomon (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ tree : AdditiveReedSolomonProofTree bases L, tree.AllLeavesAccept word := by
  by_cases hsmall : finrank (ZMod 2) L ≤ 6
  · exact ⟨.leaf hsmall, fun _ => hword⟩
  have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
  let split := reedSolomonSplitOfSubmodule bases L hlarge
  obtain ⟨values, hrow, hcol⟩ :=
    ReedSolomonSplit.exists_proofValues_mem_reedSolomon_slices (bases L) (by omega) hword
  choose rowTree hrowTree using fun l : split.rowLabels =>
    exists_allLeavesAccept_of_mem_reedSolomon bases (split.rowSpace l) (hrow l)
  choose columnTree hcolumnTree using fun x : split.columnLabels =>
    exists_allLeavesAccept_of_mem_reedSolomon bases split.columnSpace (hcol x)
  exact ⟨.node hlarge values rowTree columnTree, fun
    | .leaf hsmall => by omega
    | .row _ label path => hrowTree label path
    | .column _ x path => hcolumnTree x path⟩
termination_by finrank (ZMod 2) L
decreasing_by
  all_goals first
    | exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).1 _
    | exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).2

end AdditiveReedSolomonProofTree

end Cslib.PCP
