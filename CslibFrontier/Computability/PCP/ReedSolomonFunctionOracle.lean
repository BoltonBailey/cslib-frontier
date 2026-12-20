/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
public import CslibFrontier.Computability.PCP.ReedSolomonRandomOracle
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.PolyTime.SubspacePolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import Mathlib.Data.Fin.Tuple.Take

/-!
# Function oracle interface for the additive Reed–Solomon verifier

Private sampling uses only fair bits, with a bound in the input dimension.
A finite table of proof replies suffices to reproduce the recursive outcome law.

An ambient binary basis gives fixed-width field words for replies and address coordinates.
Input coordinates and proof addresses use separate channels. A proof address records the
route through the tree with a two-bit tag per node and ends with the two coordinates of a
proof cell. The word program preserves the query bound and the outcome distribution of
the typed verifier. The payload budget charges every request bit and the full
fixed-width reply cap. Machine running time is tracked in #10719.

For a recursive table cell, the encoded router computes parent-span membership and the
vertical coordinate from the ordered parent basis and the field multiplication table.
A request from a selected row or column can be lifted back to the parent using this router
or by prefixing the corresponding branch address.
-/

public section

namespace Cslib.PCP

open Module Probability
open BinaryField (fieldBits length_fieldBits)
open scoped ENNReal

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
  {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}

private theorem fieldBits_append_inj (B : Basis (Fin n) (ZMod 2) F)
    {x y : F} {u v : List Bool} (h : fieldBits B x ++ u = fieldBits B y ++ v) :
    x = y ∧ u = v := by
  obtain ⟨hxy, htail⟩ := List.append_inj h (by simp only [length_fieldBits])
  exact ⟨(fieldBits B).injective hxy, htail⟩

private def proofCellBits (x y : List Bool) : List Bool := false :: false :: (x ++ y)

private def proofBranchBits (row : Bool) (label child : List Bool) : List Bool :=
  (!row) :: row :: (label ++ child)

/-- Encode a proof cell and its root-to-cell branch choices. A left label is a row
and a right label is a column. Each branch contributes its tag and fixed-width
label before the tagged pair of field coordinates. -/
noncomputable def reedSolomonProofCellRequest (B : Basis (Fin n) (ZMod 2) F)
    (path : List (F ⊕ F)) (x y : F) : Bool × List Bool :=
  (true, path.foldr (fun branch =>
    branch.elim (proofBranchBits true ∘ fieldBits B) (proofBranchBits false ∘ fieldBits B))
    (proofCellBits (fieldBits B x) (fieldBits B y)))

/-- A proof-cell address uses the proof channel. -/
theorem reedSolomonProofCellRequest_tag (B : Basis (Fin n) (ZMod 2) F)
    (path : List (F ⊕ F)) (x y : F) :
    (reedSolomonProofCellRequest B path x y).1 = true := by
  rfl

private theorem proofCellPayload_injective (B : Basis (Fin n) (ZMod 2) F) :
    Function.Injective (fun a : List (F ⊕ F) × (F × F) =>
      (reedSolomonProofCellRequest B a.1 a.2.1 a.2.2).2) := by
  rintro ⟨path, x, y⟩ ⟨other, u, v⟩ h
  induction path generalizing other <;> cases other
  case' nil.cons branch _ => cases branch
  case' cons.nil branch _ _ => cases branch
  case' cons.cons branch _ ih branch' _ => cases branch <;> cases branch'
  all_goals
    simp only [reedSolomonProofCellRequest, List.foldr_nil, List.foldr_cons, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, proofCellBits, proofBranchBits, Bool.not_true,
      Bool.not_false, List.cons.injEq, reduceCtorEq, true_and, false_and] at h
  case nil.nil =>
    obtain ⟨hx, hy⟩ := fieldBits_append_inj B h
    rw [hx, (fieldBits B).injective hy]
  all_goals
    obtain ⟨hl, htail⟩ := fieldBits_append_inj B h
    cases hl
    obtain ⟨hp, hc⟩ := Prod.mk.inj (ih _ htail)
    rw [hp, hc]

private noncomputable def proofAddressCoordinates :
    {S : Submodule (ZMod 2) F} → AdditiveReedSolomonProofAddress bases S →
      List (F ⊕ F) × (F × F)
  | _, .value _ a => ([], a.val)
  | _, .row _ label a =>
    let child := proofAddressCoordinates a
    (.inl label.val :: child.1, child.2)
  | _, .column _ label a =>
    let child := proofAddressCoordinates a
    (.inr label.val :: child.1, child.2)

private theorem proofAddressCoordinates_injective :
    Function.Injective (proofAddressCoordinates (bases := bases) (S := L)) := by
  intro a b h
  induction a
  case value _ a =>
    cases b <;>
      simp only [proofAddressCoordinates, Prod.mk.injEq, reduceCtorEq, true_and, false_and] at h
    exact congrArg _ (Subtype.ext h)
  case row _ label a ih | column _ label a ih =>
    cases b <;> simp only [proofAddressCoordinates, Prod.mk.injEq, List.cons.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
    obtain ⟨⟨hl, hp⟩, hc⟩ := h
    cases Subtype.ext hl
    exact congrArg _ (ih (Prod.ext hp hc))

private noncomputable def proofAddressBits (B : Basis (Fin n) (ZMod 2) F)
    (a : AdditiveReedSolomonProofAddress bases L) : List Bool :=
  let c := proofAddressCoordinates a
  (reedSolomonProofCellRequest B c.1 c.2.1 c.2.2).2

private theorem proofAddressBits_injective (B : Basis (Fin n) (ZMod 2) F) :
    Function.Injective (proofAddressBits (bases := bases) (L := L) B) :=
  (proofCellPayload_injective B).comp proofAddressCoordinates_injective

/-- One fixed bit-list reply function realizes all field symbols of the structured
proof on their encoded addresses. -/
theorem ReedSolomonBasisProof.exists_wordReplies {k : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) {basis : Basis (Fin k) (ZMod 2) L}
    (proof : ReedSolomonBasisProof basis) :
    ∃ reply : List Bool → List Bool,
      ∀ path (cell : reedSolomonBasisProofCells basis path),
        BinaryField.fieldOfBits B
          (reply (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2) =
            proof path cell := by
  let query (a : Σ path, reedSolomonBasisProofCells basis path) :=
    (reedSolomonProofCellRequest B a.1 a.2.val.1 a.2.val.2).2
  have hquery : Function.Injective query := by
    rintro ⟨p, c⟩ ⟨q, d⟩ h
    obtain ⟨rfl, hc⟩ := Prod.mk.inj (proofCellPayload_injective B h)
    cases Subtype.ext hc
    rfl
  let values (a : Σ path, reedSolomonBasisProofCells basis path) := fieldBits B (proof a.1 a.2)
  refine ⟨Function.extend query values (fun _ => []), fun path cell => ?_⟩
  change BinaryField.fieldOfBits B
    (Function.extend query values (fun _ => []) (query ⟨path, cell⟩)) = proof path cell
  rw [hquery.extend_apply]
  exact BinaryField.fieldOfBits_fieldBits B (proof path cell)

private noncomputable def encodeRequest (B : Basis (Fin n) (ZMod 2) F) :
    L ⊕ AdditiveReedSolomonProofAddress bases L → Bool × List Bool
  | .inl x => (false, fieldBits B x)
  | .inr a => (true, proofAddressBits B a)

private theorem encodeRequest_injective (B : Basis (Fin n) (ZMod 2) F) :
    Function.Injective (encodeRequest (bases := bases) (L := L) B) := by
  intro q q' h
  cases q <;> cases q' <;> simp only [encodeRequest, Prod.mk.injEq, reduceCtorEq,
    true_and, false_and, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
  · exact Subtype.ext ((fieldBits B).injective h)
  · exact proofAddressBits_injective B h

/-- Use the `false` channel for an input coordinate and `true` for a proof address.
Each field coordinate or reply uses the basis order. Tags `00`, `01`, and `10` precede,
respectively, a pair of cell coordinates, a row label and its child address, and a column
label and its child address. -/
noncomputable def reedSolomonOracleCodec (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleCodec Bool (L ⊕ AdditiveReedSolomonProofAddress bases L) fun _ => F where
  encodeQuery := encodeRequest B
  decodeQuery := Function.partialInv (encodeRequest B)
  decodeQuery_eq_some_iff _ _ := (encodeRequest_injective B).isPartialInv _ _
  encodeReply _ := fieldBits B

/-- Encode a source in the current split table. The input channel carries a field
coordinate. The proof channel carries the cell tag and the two coordinates. -/
noncomputable def ReedSolomonSplit.encodeTableSource (split : ReedSolomonSplit F)
    (B : Basis (Fin n) (ZMod 2) F) {L : Submodule (ZMod 2) F} :
    L ⊕ split.proofAddresses L → Bool × List Bool
  | .inl x => (false, fieldBits B x)
  | .inr a => reedSolomonProofCellRequest B [] a.val.1 a.val.2

private theorem encodeTableSource_eq_encodeQuery (B : Basis (Fin n) (ZMod 2) F)
    (h : 7 ≤ finrank (ZMod 2) L) :
    (reedSolomonSplitOfSubmodule bases L h).encodeTableSource B =
      (reedSolomonOracleCodec B bases L).encodeQuery ∘ Sum.map id (.value h) := by
  funext a
  cases a <;> rfl

open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM

/-- Route a cell of the split table. The parent subspace is supplied as a binary pivot basis,
and `graphY` is the encoded vertical map value at `x`. A graph cell reads the parent word.
Every other cell of the table reads the tagged proof cell. -/
def reedSolomonTableRequest (pivots : PivotBasis) (x y graphY : List Bool) : Bool × List Bool :=
  if inSpanBool 2 pivots (x.map Bool.toNat) && decide (y = graphY) then (false, x)
  else (true, proofCellBits x y)

/-- Routing one encoded table cell is polynomial time in the supplied coordinates, pivot
basis, and vertical value. -/
theorem computableInPolyTime_reedSolomonTableRequest {γ : Type} {input : γ ↪ List Bool}
    {pivots : γ → PivotBasis} {x y graphY : γ → List Bool}
    (hpivots : ComputableInPolyTime pivots input encPivotBasis)
    (hx : ComputableInPolyTime x input encBits) (hy : ComputableInPolyTime y input encBits)
    (hgraphY : ComputableInPolyTime graphY input encBits) :
    ComputableInPolyTime (fun a => reedSolomonTableRequest (pivots a) (x a) (y a) (graphY a))
      input (encProd encBool encBits) := by
  open ComputableInPolyTime in
  have hinSpan := computableInPolyTime_inSpanBool.comp
    (((const 2).prod hpivots).prod (BinaryField.computableInPolyTime_boolToNatVector.comp hx))
  exact ite' (bool_and' hinSpan (hy.decide_eq' hgraphY))
    ((const false).prod hx)
    ((const true).prod (bitsAppend (const [false, false]) (bitsAppend hx hy)))

private theorem tableSource_map_eq_tableRequest (B : Basis (Fin n) (ZMod 2) F)
    (split : ReedSolomonSplit F) (pivots : PivotBasis) (hpivots : IsPivotBasis 2 n pivots)
    (hspan : spanOfBasis 2 n pivots = L.map B.equivFun.toLinearMap)
    (x y : F) (hcell : (x, y) ∈ split.tableAddresses) :
    (split.tableSource L x y).map (split.encodeTableSource B) =
      some (reedSolomonTableRequest pivots (fieldBits B x) (fieldBits B y)
        (fieldBits B (split.vertical.eval x))) := by
  classical
  have hmem : inSpanBool 2 pivots ((fieldBits B x).map Bool.toNat) = true ↔ x ∈ L :=
    BinaryField.inSpanBool_basisEquivBits_iff B hpivots hspan x
  simp only [ReedSolomonSplit.tableSource, reedSolomonTableRequest, Bool.and_eq_true,
    decide_eq_true_eq, hmem, (fieldBits B).injective.eq_iff]
  split_ifs <;> rfl

private def verticalWord (table : List (List (List Bool))) (parent : List (List Bool))
    (x : List Bool) : List Bool :=
  (BinaryField.subspaceEvalWords table (parent.take (parent.length / 2)) [x]).headD []

private theorem computableInPolyTime_verticalWord
    {γ : Type} {input : γ ↪ List Bool} {table : γ → List (List (List Bool))}
    {parent : γ → List (List Bool)} {x : γ → List Bool}
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => verticalWord (table a) (parent a) (x a)) input encBits := by
  open ComputableInPolyTime in
  have hprefix := listTakeWithInput hparent ((unary_div_const 2).comp hparent.length_list')
  have heval := BinaryField.computableInPolyTime_subspaceEvalWords htable hprefix
    ((cons encBits).comp (hx.prod (const [])))
  exact (headD (encA := encBits) (encL := encList encBits) []).comp heval

private theorem verticalWord_eq_fieldBits (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k) (x : F) :
    let parent := List.ofFn fun i => fieldBits B (b i).val
    verticalWord table parent (fieldBits B x) =
      fieldBits B ((reedSolomonSplitOfBasis (Subtype.val ∘ b) hk).vertical.eval x) := by
  intro parent
  let lower : Fin (k / 2) → F := fun i => (b (Fin.castLE (Nat.div_le_self k 2) i)).val
  have hprefix : parent.take (parent.length / 2) = List.ofFn (fieldBits B ∘ lower) := by
    rw [show parent.length = k from List.length_ofFn]
    exact (Fin.ofFn_take_eq_take_ofFn (Nat.div_le_self k 2)
      (fun i => fieldBits B (b i).val)).symm
  unfold verticalWord
  rw [hprefix]
  exact congrArg (·.headD []) (BinaryField.subspaceEvalWords_of_basis htable lower [x])

/-- Route a split-table cell from the ordered parent-basis words and the field multiplication
table. The first half of the basis supplies the generators of the vertical map. -/
def reedSolomonTableRequestOfBasis (table : List (List (List Bool))) (parent : List (List Bool))
    (x y : List Bool) : Bool × List Bool :=
  reedSolomonTableRequest (BinaryField.pivotBasisOfWords parent) x y (verticalWord table parent x)

open ComputableInPolyTime in
/-- Computing the encoded request for one split-table cell is polynomial time in the supplied
multiplication table, framed list of parent-basis words, and cell coordinates. -/
theorem computableInPolyTime_reedSolomonTableRequestOfBasis
    {γ : Type} {input : γ ↪ List Bool} {table : γ → List (List (List Bool))}
    {parent : γ → List (List Bool)} {x y : γ → List Bool}
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (hx : ComputableInPolyTime x input encBits) (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun a => reedSolomonTableRequestOfBasis (table a) (parent a) (x a) (y a))
      input (encProd encBool encBits) :=
  computableInPolyTime_reedSolomonTableRequest
    (BinaryField.computableInPolyTime_pivotBasisOfWords.comp hparent) hx hy
    (computableInPolyTime_verticalWord htable hparent hx)

/-- For an ordered basis of the current subspace, the router computes the encoded
source of every valid split-table cell. The basis can depend on the descent history. -/
theorem reedSolomonTableRequestOfBasis_eq_tableSource (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k) (x y : F)
    (hcell : (x, y) ∈ (reedSolomonSplitOfBasis (Subtype.val ∘ b) hk).tableAddresses) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    (split.tableSource L x y).map (split.encodeTableSource B) =
      some (reedSolomonTableRequestOfBasis table parent (List.ofFn (BinaryField.basisEquivBits B x))
        (List.ofFn (BinaryField.basisEquivBits B y))) := by
  obtain ⟨hpivots, hspan⟩ := BinaryField.pivotBasisOfWords_of_basis B b
  intro split parent
  change (split.tableSource L x y).map (split.encodeTableSource B) =
    some (reedSolomonTableRequestOfBasis table (List.ofFn fun i => fieldBits B (b i).val)
      (fieldBits B x) (fieldBits B y))
  rw [reedSolomonTableRequestOfBasis, verticalWord_eq_fieldBits B htable b hk x]
  exact tableSource_map_eq_tableRequest B _ _ hpivots hspan x y hcell

/-- Decode the fixed replies at the input and proof sources of the split's table.
A coordinate outside both source domains has value zero. -/
@[expose] noncomputable def ReedSolomonSplit.combinedTableOfReply (split : ReedSolomonSplit F)
    (B : Basis (Fin n) (ZMod 2) F) (L : Submodule (ZMod 2) F)
    (reply : Bool × List Bool → List Bool) (x y : F) : F :=
  let read := BinaryField.fieldOfBits B ∘ reply ∘ split.encodeTableSource B (L := L)
  split.combinedTable (fun z => read (.inl z)) (fun a => read (.inr a)) x y

/-- The decoded table serves the input on its graph and reads unprefixed proof
cells at the other table coordinates. -/
theorem ReedSolomonSplit.combinedTableOfReply_eq_proofCells (split : ReedSolomonSplit F)
    (B : Basis (Fin n) (ZMod 2) F) (L : Submodule (ZMod 2) F)
    (reply : Bool × List Bool → List Bool) :
    split.combinedTableOfReply B L reply =
      split.combinedTable (L := L)
        (fun z => BinaryField.fieldOfBits B
          (reply (false, List.ofFn (BinaryField.basisEquivBits B z.val))))
        (fun a => BinaryField.fieldOfBits B
          (reply (reedSolomonProofCellRequest B [] a.val.1 a.val.2))) := by
  rfl

private theorem fieldOfBits_reply_eq_combinedTableOfReply (B : Basis (Fin n) (ZMod 2) F)
    (split : ReedSolomonSplit F) (x y : F) (request : Bool × List Bool)
    (hsource : (split.tableSource L x y).map (split.encodeTableSource B) = some request)
    (reply : Bool × List Bool → List Bool) :
    BinaryField.fieldOfBits B (reply request) = split.combinedTableOfReply B L reply x y := by
  have hvalue := congrArg
    (fun source : Option (Bool × List Bool) =>
      (source.map (BinaryField.fieldOfBits B ∘ reply)).getD 0) hsource
  simp only [Option.map_some, Option.getD_some, Option.map_map, Function.comp_apply] at hvalue
  unfold ReedSolomonSplit.combinedTableOfReply ReedSolomonSplit.combinedTable
  rw [← hvalue]
  congr 2 with a
  cases a <;> rfl

/-- On the input graph, the decoded table reads the input channel at the point's
coordinates. -/
theorem ReedSolomonSplit.combinedTableOfReply_on_graph (split : ReedSolomonSplit F)
    (B : Basis (Fin n) (ZMod 2) F) (reply : Bool × List Bool → List Bool) (z : L) :
    split.combinedTableOfReply B L reply z (split.vertical.eval z) =
      BinaryField.fieldOfBits B
        (reply (false, List.ofFn (BinaryField.basisEquivBits B z.val))) := by
  rw [combinedTableOfReply, combinedTable_on_graph]
  rfl

/-- Reading a valid table cell through the encoded router gives the corresponding value
of the typed table formed from the decoded word and proof replies. -/
theorem fieldOfBits_reedSolomonTableRequestOfBasis (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k) (x y : F)
    (hcell : (x, y) ∈ (reedSolomonSplitOfBasis (Subtype.val ∘ b) hk).tableAddresses)
    (reply : Bool × List Bool → List Bool) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    BinaryField.fieldOfBits B (reply (reedSolomonTableRequestOfBasis table parent
      (List.ofFn (BinaryField.basisEquivBits B x)) (List.ofFn (BinaryField.basisEquivBits B y)))) =
      split.combinedTableOfReply B L reply x y :=
  fieldOfBits_reply_eq_combinedTableOfReply B _ x y _
    (reedSolomonTableRequestOfBasis_eq_tableSource B htable b hk x y hcell) reply

/-- Lift a word request from a selected slice to its parent. The choice word is a row label
when `row` is true and a column coordinate otherwise. A proof request keeps its channel
and gains the branch tag and choice. An input request goes through the split-table router. -/
def reedSolomonPullbackRequest (table : List (List (List Bool))) (parent : List (List Bool))
    (row : Bool) (choice : List Bool) (request : Bool × List Bool) : Bool × List Bool :=
  if request.1 then (true, proofBranchBits row choice request.2)
  else if row then
    reedSolomonTableRequestOfBasis table parent request.2 (verticalWord table parent choice)
  else reedSolomonTableRequestOfBasis table parent choice request.2

/-- The parent request for a child proof cell prepends the selected typed label. -/
theorem reedSolomonPullbackRequest_proofCell (B : Basis (Fin n) (ZMod 2) F)
    (table : List (List (List Bool))) (parent : List (List Bool)) (row : Bool)
    (label : F) (path : List (F ⊕ F)) (x y : F) :
    reedSolomonPullbackRequest table parent row (List.ofFn (BinaryField.basisEquivBits B label))
        (reedSolomonProofCellRequest B path x y) =
      reedSolomonProofCellRequest B ((if row then .inl label else .inr label) :: path) x y := by
  cases row <;> rfl

/-- Lifting one request is polynomial time in the supplied table, parent basis, branch
choice and child request. The request uses the word codec's channel and payload pair. -/
theorem computableInPolyTime_reedSolomonPullbackRequest
    {γ : Type} {input : γ ↪ List Bool} {table : γ → List (List (List Bool))}
    {parent : γ → List (List Bool)} {row : γ → Bool} {choice : γ → List Bool}
    {request : γ → Bool × List Bool}
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (hrow : ComputableInPolyTime row input encBool)
    (hchoice : ComputableInPolyTime choice input encBits)
    (hrequest : ComputableInPolyTime request input (encProd encBool encBits)) :
    ComputableInPolyTime
      (fun a => reedSolomonPullbackRequest (table a) (parent a) (row a) (choice a) (request a))
      input (encProd encBool encBits) := by
  open ComputableInPolyTime in
  have htag : ComputableInPolyTime (fun a => [!row a, row a]) input encBits :=
    (of_finite (fun r : Bool => [!r, r])).comp hrow
  exact ite' hrequest.fst'
    ((const true).prod (bitsAppend htag (bitsAppend hchoice hrequest.snd')))
    (ite' hrow
      (computableInPolyTime_reedSolomonTableRequestOfBasis htable hparent hrequest.snd'
        (computableInPolyTime_verticalWord htable hparent hchoice))
      (computableInPolyTime_reedSolomonTableRequestOfBasis htable hparent hchoice hrequest.snd'))

/-- For the current ordered basis, a row's input request reads its cell in the parent
table, with the parent source selected by the typed router. -/
theorem reedSolomonPullbackRequest_row_eq_tableSource (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    ∀ (label : split.rowLabels) (z : split.rowSpace label),
      (split.tableSource L z (split.vertical.eval label.val)).map (split.encodeTableSource B) =
        some (reedSolomonPullbackRequest table parent true
          (List.ofFn (BinaryField.basisEquivBits B label.val))
          (false, List.ofFn (BinaryField.basisEquivBits B z.val))) := by
  intro split parent label z
  have hcell : ((z : F), split.vertical.eval label.val) ∈ split.tableAddresses :=
    ⟨label, label.property, z.property, rfl⟩
  let words := List.ofFn fun i => fieldBits B (b i).val
  change _ = some (reedSolomonTableRequestOfBasis table words (fieldBits B z)
    (verticalWord table words (fieldBits B label)))
  rw [verticalWord_eq_fieldBits B htable b hk label]
  exact reedSolomonTableRequestOfBasis_eq_tableSource B htable b hk z _ hcell

/-- The decoded child input word after a row descent is the corresponding row of the
parent table built from the fixed replies. -/
theorem fieldOfBits_reedSolomonPullbackRequest_row (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    (reply : Bool × List Bool → List Bool) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    ∀ label : split.rowLabels,
      (fun z : split.rowSpace label => BinaryField.fieldOfBits B
        (reply (reedSolomonPullbackRequest table parent true
          (List.ofFn (BinaryField.basisEquivBits B label.val))
          (false, List.ofFn (BinaryField.basisEquivBits B z.val))))) =
      fun z : split.rowSpace label =>
        split.combinedTableOfReply B L reply z (split.vertical.eval label.val) := by
  intro split parent label
  funext z
  exact fieldOfBits_reply_eq_combinedTableOfReply B split z (split.vertical.eval label.val) _
    (reedSolomonPullbackRequest_row_eq_tableSource B htable b hk label z) reply

/-- On a valid row request, lifting agrees with the address translation used by the typed
fixed-path plan. -/
theorem reedSolomonPullbackRequest_row_eq_encodeQuery (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    (h : 7 ≤ finrank (ZMod 2) L) (label : (reedSolomonSplitOfSubmodule bases L h).rowLabels)
    (request : let child := (reedSolomonSplitOfSubmodule bases L h).rowSpace label
      child ⊕ AdditiveReedSolomonProofAddress bases child) :
    let split := reedSolomonSplitOfSubmodule bases L h
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (bases L i).val)
    (AdditiveReedSolomonPath.routeRow h label request).map
        (reedSolomonOracleCodec B bases L).encodeQuery =
      some (reedSolomonPullbackRequest table parent true
        (List.ofFn (BinaryField.basisEquivBits B label.val))
        ((reedSolomonOracleCodec B bases (split.rowSpace label)).encodeQuery request)) := by
  cases request with
  | inr a => rfl
  | inl z =>
    dsimp only
    rw [AdditiveReedSolomonPath.routeRow, Sum.elim_inl, Option.map_map,
      ← encodeTableSource_eq_encodeQuery B h]
    exact reedSolomonPullbackRequest_row_eq_tableSource B htable (bases L) (by omega) label z

variable [FiniteDimensional (ZMod 2) F]

/-- For the current ordered basis, a column's input request reads its cell in the parent
table, with the parent source selected by the typed router. -/
theorem reedSolomonPullbackRequest_column_eq_tableSource (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    ∀ (label : split.columnLabels) (z : split.columnSpace),
      (split.tableSource L label z).map (split.encodeTableSource B) =
        some (reedSolomonPullbackRequest table parent false
          (List.ofFn (BinaryField.basisEquivBits B label.val))
          (false, List.ofFn (BinaryField.basisEquivBits B z.val))) := by
  intro split parent label z
  have hb := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨_, _, _, hcol, _, _⟩ := reedSolomon_row_column_domains_of_basis _ hb hk
  have hcell : ((label : F), (z : F)) ∈ split.tableAddresses :=
    (Set.ext_iff.mp (hcol label label.property) z).mpr z.property
  exact reedSolomonTableRequestOfBasis_eq_tableSource B htable b hk label z hcell

/-- The decoded child input word after a column descent is the corresponding column of
the parent table built from the fixed replies. -/
theorem fieldOfBits_reedSolomonPullbackRequest_column (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    (reply : Bool × List Bool → List Bool) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    ∀ label : split.columnLabels,
      (fun z : split.columnSpace => BinaryField.fieldOfBits B
        (reply (reedSolomonPullbackRequest table parent false
          (List.ofFn (BinaryField.basisEquivBits B label.val))
          (false, List.ofFn (BinaryField.basisEquivBits B z.val))))) =
      fun z : split.columnSpace => split.combinedTableOfReply B L reply label z := by
  intro split parent label
  funext z
  exact fieldOfBits_reply_eq_combinedTableOfReply B split label z _
    (reedSolomonPullbackRequest_column_eq_tableSource B htable b hk label z) reply

/-- On a valid column request, lifting agrees with the address translation used by the typed
fixed-path plan. -/
theorem reedSolomonPullbackRequest_column_eq_encodeQuery (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    (h : 7 ≤ finrank (ZMod 2) L) (x : (reedSolomonSplitOfSubmodule bases L h).columnLabels)
    (request : let child := (reedSolomonSplitOfSubmodule bases L h).columnSpace
      child ⊕ AdditiveReedSolomonProofAddress bases child) :
    let split := reedSolomonSplitOfSubmodule bases L h
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (bases L i).val)
    (AdditiveReedSolomonPath.routeColumn h x request).map
        (reedSolomonOracleCodec B bases L).encodeQuery =
      some (reedSolomonPullbackRequest table parent false
        (List.ofFn (BinaryField.basisEquivBits B x.val))
        ((reedSolomonOracleCodec B bases split.columnSpace).encodeQuery request)) := by
  cases request with
  | inr a => rfl
  | inl y =>
    dsimp only
    rw [AdditiveReedSolomonPath.routeColumn, Sum.elim_inl, Option.map_map,
      ← encodeTableSource_eq_encodeQuery B h]
    exact reedSolomonPullbackRequest_column_eq_tableSource B htable (bases L) (by omega) x y

/-- One selected slice, with the ordered basis of its parent and its branch choice. -/
structure ReedSolomonPathFrame where
  /-- Ordered ambient coordinate words for the parent basis. -/
  parent : List (List Bool)
  /-- True for a row, false for a column. -/
  row : Bool
  /-- The ambient word for the row label or column coordinate. -/
  choice : List Bool

namespace ReedSolomonPathFrame

/-- Framed list of parent-basis words, then the framed branch bit and raw choice word. -/
enc_structure enc : ReedSolomonPathFrame where
  parent : (encList encBits), row : encBool, choice : encBits

end ReedSolomonPathFrame

/-- Lift a leaf input request to the root. Frames are listed in root-to-leaf order,
so the last frame is applied first. -/
def reedSolomonPathRequest (table : List (List (List Bool))) (frames : List ReedSolomonPathFrame)
    (point : List Bool) : Bool × List Bool :=
  frames.foldr (fun frame request =>
    reedSolomonPullbackRequest table frame.parent frame.row frame.choice request) (false, point)

/-- Prepending a frame pulls the remaining path's request back through that frame. -/
theorem reedSolomonPathRequest_cons (table : List (List (List Bool)))
    (frame : ReedSolomonPathFrame) (frames : List ReedSolomonPathFrame) (point : List Bool) :
    reedSolomonPathRequest table (frame :: frames) point =
      reedSolomonPullbackRequest table frame.parent frame.row frame.choice
        (reedSolomonPathRequest table frames point) := by
  simp only [reedSolomonPathRequest, List.foldr_cons]

private theorem length_verticalWord_le (table : List (List (List Bool)))
    (parent : List (List Bool)) (point : List Bool) :
    (verticalWord table parent point).length ≤ max table.length point.length := by
  unfold verticalWord
  generalize h : BinaryField.subspaceEvalWords table (parent.take (parent.length / 2)) [point] =
    words
  cases words with
  | nil => exact Nat.zero_le _
  | cons word words =>
    simp only [List.headD_cons]
    exact BinaryField.length_le_of_mem_subspaceEvalWords _ _ _
      (fun p hp => (List.mem_singleton.mp hp) ▸ le_rfl) (h ▸ List.mem_cons_self ..)

private theorem length_reedSolomonPullbackRequest_le (table : List (List (List Bool)))
    (frame : ReedSolomonPathFrame) (request : Bool × List Bool) :
    (reedSolomonPullbackRequest table frame.parent frame.row frame.choice request).2.length ≤
      request.2.length + (frame.choice.length + table.length + 2) := by
  have hwidth : max table.length frame.choice.length ≤ frame.choice.length + table.length :=
    max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hvertical := (length_verticalWord_le table frame.parent frame.choice).trans hwidth
  unfold reedSolomonPullbackRequest reedSolomonTableRequestOfBasis reedSolomonTableRequest
  split_ifs <;>
    simp only [proofBranchBits, proofCellBits, List.length_cons, List.length_append] <;> omega

open ComputableInPolyTime in
open scoped ReedSolomonPathFrame in
/-- The root request for a supplied encoded path is polynomial time in the multiplication
table, framed path and leaf point. Each lift adds at most a polynomial number of bits. -/
theorem computableInPolyTime_reedSolomonPathRequest {γ : Type} {input : γ ↪ List Bool}
    {table : γ → List (List (List Bool))} {frames : γ → List ReedSolomonPathFrame}
    {point : γ → List Bool}
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hframes : ComputableInPolyTime frames input (encList ReedSolomonPathFrame.enc))
    (hpoint : ComputableInPolyTime point input encBits) :
    ComputableInPolyTime (fun a => reedSolomonPathRequest (table a) (frames a) (point a))
      input (encProd encBool encBits) := by
  let encRequest := encProd encBool encBits
  have hwidth := ((length_list (encList encBits)).comp htable).polyBounded
  have hgrowth := (hframes.polyBounded_length.add hwidth).add (PolyBounded.const 2)
  have hstep := computableInPolyTime_reedSolomonPullbackRequest
    (fst' (fst' (id' (encIn := encProd (encProd BinaryField.encTable encRequest)
      ReedSolomonPathFrame.enc))))
    (ReedSolomonPathFrame.enc_parent_polyTime (snd' id'))
    (ReedSolomonPathFrame.enc_row_polyTime (snd' id'))
    (ReedSolomonPathFrame.enc_choice_polyTime (snd' id')) (snd' (fst' id'))
  refine (foldlWith_of_bounded_growth (encA := ReedSolomonPathFrame.enc) (encB := encRequest)
    (step := fun table request frame =>
      reedSolomonPullbackRequest table frame.parent frame.row frame.choice request)
    htable ((listReverse ReedSolomonPathFrame.enc).comp hframes) ((const false).prod hpoint)
    hstep hgrowth fun a request frame hmem => ?_).of_enc_eq fun a => by
      simp only [reedSolomonPathRequest, List.foldr_eq_foldl_reverse, Function.comp_apply,
        encRequest]
  have hchoice := (ReedSolomonPathFrame.enc_choice_length_le frame).trans
    (length_le_encList_of_mem _ (List.mem_reverse.mp hmem))
  have hstepSize := length_reedSolomonPullbackRequest_le (table a) frame request
  simp only [encRequest, length_encProd, encBool_apply, encBits_apply, Function.comp_apply,
    List.length_singleton] at hchoice ⊢
  omega

/-- With no routing frames, a leaf point is requested from the input word. -/
theorem reedSolomonPathRequest_nil (table : List (List (List Bool))) (point : List Bool) :
    reedSolomonPathRequest table [] point = (false, point) := by
  simp only [reedSolomonPathRequest, List.foldr_nil]

/-- Encode the choices and parent bases of the typed path, from the root to the leaf. -/
noncomputable def AdditiveReedSolomonPath.requestFrames (B : Basis (Fin n) (ZMod 2) F) :
    {L : Submodule (ZMod 2) F} → AdditiveReedSolomonPath bases L → List ReedSolomonPathFrame
  | _, .leaf _ => []
  | L, .row _ label path =>
    ⟨List.ofFn fun i => fieldBits B (bases L i).val, true, fieldBits B label.val⟩ ::
      path.requestFrames B
  | L, .column _ x path =>
    ⟨List.ofFn fun i => fieldBits B (bases L i).val, false, fieldBits B x.val⟩ ::
      path.requestFrames B

omit [FiniteDimensional (ZMod 2) F] in
/-- The terminal path has no request frames. -/
theorem AdditiveReedSolomonPath.requestFrames_leaf (B : Basis (Fin n) (ZMod 2) F)
    (hsmall : finrank (ZMod 2) L ≤ 6) :
    (AdditiveReedSolomonPath.leaf (bases := bases) hsmall).requestFrames B = [] := by
  rw [AdditiveReedSolomonPath.requestFrames]

/-- For every leaf point, folding the encoded frames gives the root word or proof request
specified by the typed fixed-path plan. -/
theorem reedSolomonPathRequest_eq_encodeQuery (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    (path : AdditiveReedSolomonPath bases L) (z : path.queryPlan.domain) :
    (path.queryPlan.source z).map (reedSolomonOracleCodec B bases L).encodeQuery =
      some (reedSolomonPathRequest table (path.requestFrames B)
        (List.ofFn (BinaryField.basisEquivBits B z.val))) := by
  have lift {Addr Parent : Type} {source : Option Addr} {route : Addr → Option Parent}
      {encodeChild : Addr → Bool × List Bool} {encodeParent : Parent → Bool × List Bool}
      {step : (Bool × List Bool) → Bool × List Bool} {child : Bool × List Bool}
      (hchild : source.map encodeChild = some child)
      (hroute : ∀ a, (route a).map encodeParent = some (step (encodeChild a))) :
      (source.bind route).map encodeParent = some (step child) := by
    cases source with
    | none => contradiction
    | some a => exact (hroute a).trans (congrArg (some ∘ step) (Option.some.inj hchild))
  induction path with
  | leaf hsmall => rfl
  | row h label path ih =>
    exact lift (ih z) (reedSolomonPullbackRequest_row_eq_encodeQuery B htable h label)
  | column h x path ih =>
    exact lift (ih z) (reedSolomonPullbackRequest_column_eq_encodeQuery B htable h x)

/-- Run the randomized check with word requests. The program uses only the first `n` bits of an
arbitrary reply, with missing bits interpreted as zero. The codec-backed oracle sends exactly `n`
bits per reply. Private coin draws are forwarded by the oracle codec. -/
noncomputable def reedSolomonFunctionOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) : FunctionOracleComp Bool Bool :=
  (reedSolomonOracleCodec B bases L).toWord (fun _ => n) (fun _ => BinaryField.fieldOfBits B)
    (reedSolomonRandomOracleCheck bases L)

/-- The word verifier makes at most 64 external queries. -/
theorem isQueryBounded_reedSolomonFunctionOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    (reedSolomonFunctionOracleCheck B bases L).IsQueryBounded 64 :=
  (reedSolomonOracleCodec B bases L).isQueryBounded_toWord _ _
    (isQueryBounded_reedSolomonRandomOracleCheck bases L)

private theorem proofAddressBits_length_le (B : Basis (Fin n) (ZMod 2) F)
    (a : AdditiveReedSolomonProofAddress bases L) :
    (proofAddressBits B a).length ≤ (n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + n := by
  have step {k d : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3) :
      (n + 2) * Nat.clog 2 (d - 5) + n + (n + 2) ≤ (n + 2) * Nat.clog 2 (k - 5) + n := by
    have hm := Nat.mul_le_mul_left (n + 2) (AdditiveReedSolomonPath.child_clog_lt hk hd)
    rw [Nat.mul_succ] at hm
    omega
  induction a <;>
    simp only [proofAddressBits, proofAddressCoordinates, reedSolomonProofCellRequest,
      List.foldr_nil, List.foldr_cons, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      proofCellBits, proofBranchBits, List.length_cons, List.length_append, length_fieldBits] at *
  case value L h a => have := step h (Nat.zero_le _); omega
  case row L h label a ih =>
    have := step h ((reedSolomon_row_column_domains_of_submodule bases L h).2.2.2.2.1 label).le
    omega
  case column L h x a ih =>
    have hcol := (reedSolomon_row_column_domains_of_submodule bases L h).2.2.2.2.2
    have := step h (show finrank (ZMod 2) _ ≤ _ by rw [hcol]; omega)
    omega

/-- At input dimension `k`, a request payload uses at most `(n + 2) * clog₂(k - 5) + n` bits.
The last proof tag uses two field coordinates, and every earlier tag uses one. -/
theorem length_reedSolomonOracleCodec_encodeQuery_le (B : Basis (Fin n) (ZMod 2) F)
    (q : L ⊕ AdditiveReedSolomonProofAddress bases L) :
    ((reedSolomonOracleCodec B bases L).encodeQuery q).2.length ≤
      (n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + n := by
  cases q with
  | inl x => simpa only [reedSolomonOracleCodec, encodeRequest, length_fieldBits] using
      Nat.le_add_left n _
  | inr a => exact proofAddressBits_length_le B a

/-- Across all external calls, charge the request payload and the full `n`-bit reply cap
on each call. The operation selector and private coins are outside this payload budget. -/
theorem isCostBounded_reedSolomonFunctionOracleCheck_payload (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun q => q.2.length + n))
      (reedSolomonFunctionOracleCheck B bases L)
      (64 * ((n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + 2 * n)) := by
  unfold reedSolomonFunctionOracleCheck
  apply (reedSolomonOracleCodec B bases L).isCostBounded_toWord
    (cost := fun _ => (n + 2) * Nat.clog 2 (finrank (ZMod 2) L - 5) + 2 * n)
  · intro q
    have h := length_reedSolomonOracleCodec_encodeQuery_le B q
    omega
  · exact (isQueryBounded_reedSolomonRandomOracleCheck bases L :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        (reedSolomonRandomOracleCheck bases L) 64).mul_of_le
      (fun q => by cases q <;> simp)

/-- Against fixed replies, the word verifier samples a typed path and evaluates its query
plan with the decoded replies. This also covers replies shorter or longer than the field width. -/
theorem run_reedSolomonFunctionOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F)
    (reply : Bool × List Bool → List Bool) :
    (reedSolomonFunctionOracleCheck B bases L).run (fun a => pure (reply a)) = (do
      let path ← AdditiveReedSolomonPath.sampler bases L
      pure (OracleComp.evalPure
        (fun a => BinaryField.fieldOfBits B
          (reply ((reedSolomonOracleCodec B bases L).encodeQuery a)))
        path.queryPlan.oracleCheck)) := by
  unfold reedSolomonFunctionOracleCheck OracleCodec.toWord reedSolomonRandomOracleCheck
  rw [ProbOracleComp.run_simulate]
  simp only [OracleCodec.queryWord, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    BinaryField.fieldOfBits_take, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  exact bind_congr fun path => by
    rw [ProbOracleComp.run, OracleComp.interpret_sumHandler_liftRight,
      OracleComp.interpret_pure_eq_evalPure]

/-- For fixed bit-list replies, the codec-backed verifier at a nonterminal root chooses
a branch fairly and its label uniformly, then runs the child verifier with pulled-back
replies. The child uses its ordered basis from `bases`. -/
theorem eval_run_reedSolomonFunctionOracleCheck_of_large (B : Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F)
    (hlarge : 7 ≤ finrank (ZMod 2) L) (reply : Bool × List Bool → List Bool) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (bases L i).val)
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ProbComp.eval ((reedSolomonFunctionOracleCheck B bases L).run (fun a => pure (reply a))) =
      (Probability.PMF.uniformOfFintype Bool).bind fun row =>
        if row then (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
          ProbComp.eval ((reedSolomonFunctionOracleCheck B bases (split.rowSpace label)).run
            (fun a => pure (reply (reedSolomonPullbackRequest table parent true
              (List.ofFn (BinaryField.basisEquivBits B label.val)) a))))
        else (Probability.PMF.uniformOfFintype split.columnLabels).bind fun label =>
          ProbComp.eval ((reedSolomonFunctionOracleCheck B bases split.columnSpace).run
            (fun a => pure (reply (reedSolomonPullbackRequest table parent false
              (List.ofFn (BinaryField.basisEquivBits B label.val)) a)))) := by
  intro split parent
  have evalResult (S : Submodule (ZMod 2) F) (answer : Bool × List Bool → List Bool) :
      ProbComp.eval ((reedSolomonFunctionOracleCheck B bases S).run (fun a => pure (answer a))) =
        (AdditiveReedSolomonPath.sample bases S).bind fun path =>
          PMF.pure (OracleComp.evalPure
            (fun a => BinaryField.fieldOfBits B
              (answer ((reedSolomonOracleCodec B bases S).encodeQuery a)))
            path.queryPlan.oracleCheck) := by
    rw [run_reedSolomonFunctionOracleCheck, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure, AdditiveReedSolomonPath.sample]
  have pullback {S : Submodule (ZMod 2) F} (path : AdditiveReedSolomonPath bases S)
      (route : (S ⊕ AdditiveReedSolomonProofAddress bases S) →
        Option (L ⊕ AdditiveReedSolomonProofAddress bases L))
      (lift : Bool × List Bool → Bool × List Bool)
      (hroute : ∀ q, (route q).map (reedSolomonOracleCodec B bases L).encodeQuery =
        some (lift ((reedSolomonOracleCodec B bases S).encodeQuery q))) :
      OracleComp.evalPure
        (fun a => BinaryField.fieldOfBits B
          (reply ((reedSolomonOracleCodec B bases L).encodeQuery a)))
        (path.queryPlan.pullback route).oracleCheck =
      OracleComp.evalPure
        (fun a => BinaryField.fieldOfBits B
          (reply (lift ((reedSolomonOracleCodec B bases S).encodeQuery a))))
        path.queryPlan.oracleCheck := by
    rw [Bool.eq_iff_iff, ReedSolomonQueryPlan.evalPure_oracleCheck,
      ReedSolomonQueryPlan.evalPure_oracleCheck, ReedSolomonQueryPlan.word_pullback]
    have hreplies (q : S ⊕ AdditiveReedSolomonProofAddress bases S) :
        ((route q).map (fun a => BinaryField.fieldOfBits B
          (reply ((reedSolomonOracleCodec B bases L).encodeQuery a)))).getD 0 =
          BinaryField.fieldOfBits B
            (reply (lift ((reedSolomonOracleCodec B bases S).encodeQuery q))) := by
      change ((route q).map ((BinaryField.fieldOfBits B ∘ reply) ∘
        (reedSolomonOracleCodec B bases L).encodeQuery)).getD 0 = _
      rw [← Option.map_map, hroute]
      rfl
    simp only [hreplies]
    rfl
  rw [evalResult, AdditiveReedSolomonPath.sample_of_large bases L hlarge, PMF.bind_bind]
  congr 1
  funext row
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true, PMF.bind_bind, PMF.bind_map] <;>
    congr 1 <;> funext label <;> rw [evalResult] <;> congr 1 <;> funext path <;>
    apply congrArg PMF.pure
  · exact pullback path (AdditiveReedSolomonPath.routeColumn hlarge label) _
      (reedSolomonPullbackRequest_column_eq_encodeQuery B htable hlarge label)
  · exact pullback path (AdditiveReedSolomonPath.routeRow hlarge label) _
      (reedSolomonPullbackRequest_row_eq_encodeQuery B htable hlarge label)

/-- With the encoded input word and proof tree as oracles, the word verifier has the same
outcome distribution as the recursive randomized check. -/
theorem eval_run_reedSolomonFunctionOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) :
    ProbComp.eval ((reedSolomonFunctionOracleCheck B bases L).run
      ((reedSolomonOracleCodec B bases L).functionOracle
        (fun q => pure (Sum.elim word tree.read q)))) = tree.randomCheck word := by
  unfold reedSolomonFunctionOracleCheck
  rw [OracleCodec.run_functionOracle_toWord, ProbOracleComp.eval_run_eq_evalWith]
  · simpa only [ProbComp.eval_pure] using evalWith_reedSolomonRandomOracleCheck tree word
  · intro q r _
    exact (length_fieldBits B r).le
  · intro _ r
    exact BinaryField.fieldOfBits_fieldBits B r

/-- The word verifier's private sampling requests are binary. Each draws one fair bit. -/
theorem queriesSatisfy_reedSolomonFunctionOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True))
      (reedSolomonFunctionOracleCheck B bases L) :=
  (reedSolomonOracleCodec B bases L).queriesSatisfy_toWord _ _ (fun _ _ => trivial)
    (queriesSatisfy_reedSolomonRandomOracleCheck bases L)

/-- At input dimension `k`, the word verifier draws at most `k + 4 * clog₂(k - 5)` private
bits, for every choice of coins and every oracle reply sequence. -/
theorem isCostBounded_reedSolomonFunctionOracleCheck_randomBits (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (reedSolomonFunctionOracleCheck B bases L)
      (reedSolomonTapeBudget (finrank (ZMod 2) L)) := by
  apply (reedSolomonOracleCodec B bases L).isCostBounded_toWord _ _ (fun _ => le_rfl)
  simpa only [Nat.mul_one] using
    isCostBounded_reedSolomonRandomOracleCheck_coins (fun _ => 1) bases L

/-- Answer input queries through the codec and proof queries from a fixed-width bit table.
Proof addresses outside the table receive the empty word. -/
noncomputable def reedSolomonWordProofOracle (B : Basis (Fin n) (ZMod 2) F) (word : L → F)
    {cells : Finset (List Bool)} (table : cells → BitString n) :
    Bool × List Bool → ProbComp (List Bool)
  | (false, payload) => (reedSolomonOracleCodec B bases L).functionOracle
      (fun q => pure (Sum.elim word (fun _ => 0) q)) (false, payload)
  | (true, payload) => pure (if h : payload ∈ cells then List.ofFn (table ⟨payload, h⟩) else [])

/-- The word verifier accesses a finite set of proof addresses fixed by the bases and the
input subspace. Its proof contents require at most `64 * 2 ^ (k + 4 * clog₂(k - 5)) * n` bits
at input dimension `k`. Each tree supplies a table on those addresses that preserves the
outcome law for every input word. -/
theorem exists_proofTable_reedSolomonFunctionOracleCheck (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    ∃ cells : Finset (List Bool),
      cells.card * n ≤ 64 * 2 ^ (reedSolomonTapeBudget (finrank (ZMod 2) L)) * n ∧
      (reedSolomonFunctionOracleCheck B bases L).QueriesSatisfy
          (fun q => q.1 = true → q.2 ∈ cells) ∧
      ∀ tree : AdditiveReedSolomonProofTree bases L, ∃ table : cells → BitString n,
        ∀ word : L → F, ProbComp.eval
          ((reedSolomonFunctionOracleCheck B bases L).run
              (reedSolomonWordProofOracle B (bases := bases)
            word table)) = tree.randomCheck word := by
  classical
  obtain ⟨typedCells, hcard, htyped⟩ := exists_proofAddresses_reedSolomonRandomOracleCheck bases L
  let codec := reedSolomonOracleCodec B bases L
  let encodeCell (a : AdditiveReedSolomonProofAddress bases L) := (codec.encodeQuery (.inr a)).2
  let cells := typedCells.image encodeCell
  let allowed : Bool × List Bool → Prop
    | (false, payload) => ∃ x : L, (codec.encodeQuery (.inl x)).2 = payload
    | (true, payload) => payload ∈ cells
  have hallowed : (reedSolomonFunctionOracleCheck B bases L).QueriesSatisfy allowed := by
    refine codec.queriesSatisfy_toWord _ _ ?_ htyped
    intro q hq
    cases q with
    | inl x => exact ⟨x, rfl⟩
    | inr a => exact Finset.mem_image_of_mem encodeCell hq
  refine ⟨cells, Nat.mul_le_mul_right n (Finset.card_image_le.trans hcard),
    hallowed.mono (fun ⟨_, _⟩ hb h => by subst h; exact hb), fun tree => ?_⟩
  let table (p : cells) : BitString n :=
    BinaryField.basisEquivBits B
      (((codec.decodeQuery (true, p.val)).map (Sum.elim (fun _ => 0) tree.read)).getD 0)
  refine ⟨table, fun word => ?_⟩
  rw [← eval_run_reedSolomonFunctionOracleCheck B tree word]
  refine ProbOracleComp.QueriesSatisfy.eval_run_congr hallowed ?_
  rintro ⟨false | true, payload⟩ hq
  · obtain ⟨x, hx⟩ := hq
    have hd := (codec.decodeQuery_eq_some_iff (false, payload) (.inl x)).mpr (Prod.ext rfl hx)
    simp [reedSolomonWordProofOracle, OracleCodec.functionOracle, codec, hd]
  · have hmem : payload ∈ cells := hq
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    have hd := (codec.decodeQuery_eq_some_iff (true, payload) (.inr a)).mpr (Prod.ext rfl ha)
    simp only [reedSolomonWordProofOracle, dite_eq_left hmem, table, OracleCodec.functionOracle,
      codec, hd, Option.map_some, Option.getD_some, Sum.elim_inr, map_pure]
    rfl

/-- Every supplied proof table determines a recursive tree that gives the same distribution
for every input word. Missing replies enter the tree as zero field elements. -/
theorem exists_proofTree_of_reedSolomonWordProofOracle (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) {cells : Finset (List Bool)}
    (table : cells → BitString n) :
    ∃ tree : AdditiveReedSolomonProofTree bases L, ∀ word : L → F,
      ProbComp.eval ((reedSolomonFunctionOracleCheck B bases L).run
        (reedSolomonWordProofOracle B (bases := bases) word table)) = tree.randomCheck word := by
  let codec := reedSolomonOracleCodec B bases L
  let reply (a : AdditiveReedSolomonProofAddress bases L) : F :=
    if h : proofAddressBits B a ∈ cells then
      (BinaryField.basisEquivBits B).symm (table ⟨proofAddressBits B a, h⟩)
    else 0
  let tree := AdditiveReedSolomonProofTree.ofReplies reply
  refine ⟨tree, fun word => ?_⟩
  let oracle := reedSolomonWordProofOracle B (bases := bases) word table
  have hdecode (v : BitString n) :
      BinaryField.fieldOfBits B ((List.ofFn v).take n) = (BinaryField.basisEquivBits B).symm v := by
    rw [List.take_of_length_le (by simp), BinaryField.fieldOfBits_ofFn_eq_basisEquivBits_symm]
  have hrun (q : L ⊕ AdditiveReedSolomonProofAddress bases L) :
      (codec.queryWord (fun _ => n) (fun _ => BinaryField.fieldOfBits B) q).run oracle =
        pure (Sum.elim word tree.read q) := by
    simp only [OracleCodec.queryWord, ProbOracleComp.run_map, ProbOracleComp.run_query]
    cases q with
    | inl x =>
      rw [show oracle (codec.encodeQuery (.inl x)) = codec.functionOracle
          (fun q => pure (Sum.elim word (fun _ => 0) q)) (codec.encodeQuery (.inl x)) from rfl,
        codec.functionOracle_encodeQuery]
      simp only [map_pure, Sum.elim_inl]
      exact congrArg pure ((hdecode _).trans (AddEquiv.symm_apply_apply _ _))
    | inr a =>
      simp only [oracle, reedSolomonWordProofOracle, codec, reedSolomonOracleCodec, encodeRequest,
        Sum.elim_inr, tree, AdditiveReedSolomonProofTree.read_ofReplies, reply, map_pure]
      split
      · rw [hdecode]
      · rw [List.take_nil, BinaryField.fieldOfBits_nil]
  rw [reedSolomonFunctionOracleCheck, OracleCodec.toWord, ProbOracleComp.run_simulate]
  rw [show (fun q => (codec.queryWord (fun _ => n) (fun _ => BinaryField.fieldOfBits B) q).run
      oracle) = (fun q => pure (Sum.elim word tree.read q)) from funext hrun]
  rw [ProbOracleComp.eval_run_eq_evalWith]
  simpa only [ProbComp.eval_pure] using evalWith_reedSolomonRandomOracleCheck tree word

/-- For any supplied proof table, the input's relative distance to a Reed–Solomon codeword is
at most the word verifier's rejection probability times `880 ^ Nat.clog 2 (k - 5)`,
where `k` is the input dimension. This transfers the recursive soundness bound to the function
oracle. The input channel serves the given field-valued word through the codec. -/
theorem exists_reedSolomon_close_of_wordProofOracle (B : Basis (Fin n) (ZMod 2) F)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) {cells : Finset (List Bool)}
    (table : cells → BitString n) (word : L → F) :
    ∃ w ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ w z} : ℝ≥0∞) / Nat.card L ≤
        (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) L - 5) *
          ProbComp.eval ((reedSolomonFunctionOracleCheck B bases L).run
            (reedSolomonWordProofOracle B (bases := bases) word table)) false := by
  obtain ⟨tree, hlaw⟩ := exists_proofTree_of_reedSolomonWordProofOracle B bases L table
  rw [hlaw word]
  exact tree.exists_reedSolomon_close_of_randomCheck word

end Cslib.PCP
