/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.PPAD.Internal.PolytopeSystem
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Shapley-oriented executable Lemke–Howson graph for `Bimatrix.PPAD`

Privately imported graph substrate for `Bimatrix.PPAD`: vertex encoding (`encodeNodes`), perturbed
polytope feasibility (`isFeasibleBasisRows`), division-free pivoting (`pivotBasisRows`), `ValidPair`
invariants, executable Shapley orientation (`halfEdgeIndexExec`), `stepGraph`, and end-of-line
completeness (`endOfLineRel_stepGraph_complete_basis`).
-/

public section

namespace Cslib.GameTheory.BimatrixCode.PPADInternal

open Cslib Cslib.BitString Cslib.Circuits.Rational Cslib.Complexity Cslib.GameTheory.BimatrixGame
  Mathlib.Tactic.Matrix Matrix
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.GameTheory.BimatrixCode.PPADInternal

/-! ### Section 1: Target sign, vertex encoding, and perturbed polytopes -/

private def targetSign (c : BimatrixCode) : ℤ :=
  if decide (((c.rows + c.cols : ℤ) - 2 * ((c.rows + c.cols : ℤ).tdiv 2)) = 0) then 1 else -1

private lemma targetSign_eq (c : BimatrixCode) : targetSign c = (-1 : ℤ) ^ (c.rows + c.cols) := by
  have hsub (k : ℕ) : (k : ℤ) - 2 * ((k : ℤ).tdiv 2) = ((k % 2 : ℕ) : ℤ) := by
    change (k : ℤ) - 2 * ((k / 2 : ℕ) : ℤ) = _
    omega
  dsimp only [targetSign]
  rw [← Int.natCast_add, hsub, ← Nat.div_add_mod (c.rows + c.cols) 2]
  rcases Nat.mod_two_eq_zero_or_one (c.rows + c.cols) with h | h <;> simp [h, pow_add, pow_mul]

private lemma targetSign_eq_one_or_neg_one (c : BimatrixCode) :
    targetSign c = 1 ∨ targetSign c = -1 :=
  targetSign_eq c ▸ neg_one_pow_eq_or ℤ _

private def encodeNodes (c : BimatrixCode) (T₁ T₂ : List ℕ) : List Bool :=
  let d := c.rows + c.cols
  (List.range (2 * d)).map fun k =>
    if k < d then decide (k ∈ T₁) != originMask c.rows false k
    else decide (k - d ∈ T₂) != originMask c.rows true (k - d)

private lemma length_encodeNodes (c : BimatrixCode) (T₁ T₂ : List ℕ) :
    (encodeNodes c T₁ T₂).length = 2 * (c.rows + c.cols) := by
  simp [encodeNodes]

private lemma encodeNodes_origin (c : BimatrixCode) :
    encodeNodes c (List.range c.rows) ((List.range c.cols).map (· + c.rows)) =
      zeroVertex (2 * (c.rows + c.cols)) := by
  refine List.ext_getElem (by simp [encodeNodes]) fun k hk _ => ?_
  simp only [encodeNodes, List.length_map, List.length_range] at hk
  simp only [encodeNodes, zeroVertex, originMask, List.getElem_map, List.getElem_range,
    List.getElem_replicate, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hkd
  · simp [List.mem_range, bne_self_eq_false]
  · have hmem : k - (c.rows + c.cols) ∈ (List.range c.cols).map (· + c.rows) ↔
        c.rows ≤ k - (c.rows + c.cols) := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨fun ⟨_, _, hj⟩ => by omega,
        fun _ => ⟨k - (c.rows + c.cols) - c.rows, by omega, by omega⟩⟩
    simp [hmem, bne_self_eq_false]

private lemma encodeNodes_decode {c : BimatrixCode} {u : List Bool}
    (hu : u.length = 2 * (c.rows + c.cols)) :
    encodeNodes c (decodeBasis c false u) (decodeBasis c true u) = u := by
  refine List.ext_getElem (by simp [encodeNodes, hu]) fun k hk1 hk2 => ?_
  simp only [encodeNodes, List.length_map, List.length_range] at hk1
  simp only [encodeNodes, List.getElem_map, List.getElem_range]
  have hget : u.getD k false = u[k] := List.getD_eq_getElem u false hk2
  by_cases hkd : k < c.rows + c.cols
  · simp only [hkd, ↓reduceIte, decodeBasis, Bool.false_eq_true, List.mem_filter, List.mem_range,
      true_and, hget, Bool.decide_eq_true, Bool.bne_self_right]
  · simp only [hkd, ↓reduceIte, decodeBasis, List.mem_filter, List.mem_range,
      show k - (c.rows + c.cols) < c.rows + c.cols by omega, true_and,
      show c.rows + c.cols + (k - (c.rows + c.cols)) = k by omega, hget, Bool.decide_eq_true,
      Bool.bne_self_right]

private lemma mem_decodeBasis_encodeNodes {c : BimatrixCode} (T₁ T₂ : List ℕ) (side : Bool)
    {k : ℕ} (hk : k < c.rows + c.cols) :
    k ∈ decodeBasis c side (encodeNodes c T₁ T₂) ↔ k ∈ (if side then T₂ else T₁) := by
  have hl : (if side then c.rows + c.cols + k else k) < (encodeNodes c T₁ T₂).length := by
    rw [length_encodeNodes]
    cases side <;> simp <;> omega
  simp only [decodeBasis, List.mem_filter, List.mem_range, hk, true_and]
  rw [List.getD_eq_getElem _ false hl]
  cases side <;> simp only [encodeNodes, List.getElem_map, List.getElem_range, hk,
    show ¬ c.rows + c.cols + k < c.rows + c.cols by omega, Bool.false_eq_true, ↓reduceIte,
    Nat.add_sub_cancel_left, Bool.bne_self_right, decide_eq_true_eq]

private lemma decodeBasis_encodeNodes_eq {c : BimatrixCode} {v : List Bool} {L₁ L₂ : List ℕ}
    (side : Bool) (hv : v = encodeNodes c L₁ L₂)
    (hsort : (if side then L₂ else L₁).Pairwise (· < ·))
    (hlt : ∀ k ∈ (if side then L₂ else L₁), k < c.rows + c.cols) :
    decodeBasis c side v = if side then L₂ else L₁ :=
  (decodeBasis_sorted c side v).eq_of_mem_iff hsort fun k =>
    ⟨fun hk => (mem_decodeBasis_encodeNodes L₁ L₂ side (decodeBasis_lt c side v hk)).1 (hv ▸ hk),
     fun hk => hv ▸ (mem_decodeBasis_encodeNodes L₁ L₂ side (hlt k hk)).2 hk⟩

private def allRhsP (c : BimatrixCode) : List ℤ :=
  let E := bitBoundVal c
  (List.range (c.rows + c.cols)).map fun r =>
    if r < c.rows then 0
    else ((2 ^ (E * c.cols) : ℕ) : ℤ) + ((2 ^ (E * (c.cols - 1 - (r - c.rows))) : ℕ) : ℤ)

private def allRhsQ (c : BimatrixCode) : List ℤ :=
  let E := bitBoundVal c
  (List.range (c.rows + c.cols)).map fun r =>
    if r < c.rows then
      ((2 ^ (E * c.rows) : ℕ) : ℤ) + ((2 ^ (E * (c.rows - 1 - r)) : ℕ) : ℤ)
    else 0

private abbrev sysPertP {c : BimatrixCode} (hc : c.WellFormed) : IntSystem c.rows c.cols c.rows :=
  ⟨intMatP (clearDenomPosB c.toMatA c.toMatB),
    pertRhsPInt c.rows c.cols
      ((2 : ℤ) ^ bitBound c.rows c.cols (clearDenomBound c.toMatA c.toMatB)),
    allRowsP c, allRhsP c, allRowsP_spec hc, fun r => HVal_eq_clearDenomBound hc ▸
      getD_map_range_sumElim (fun i => ite_eq_left i.isLt)
        (fun _ => by simp [bitBoundVal, pow_mul]) r⟩

private abbrev sysPertQ {c : BimatrixCode} (hc : c.WellFormed) : IntSystem c.rows c.cols c.cols :=
  ⟨intMatQ (clearDenomPosA c.toMatA c.toMatB),
    pertRhsQInt c.rows c.cols
      ((2 : ℤ) ^ bitBound c.rows c.cols (clearDenomBound c.toMatA c.toMatB)),
    allRowsQ c, allRhsQ c, allRowsQ_spec hc, fun r => HVal_eq_clearDenomBound hc ▸
      getD_map_range_sumElim (fun i => by simp [i.isLt, bitBoundVal, pow_mul])
        (fun _ => by simp) r⟩

private abbrev LHNode {c : BimatrixCode} (hc : c.WellFormed) : Type :=
  LemkeHowson.Node (sysPertP hc).matQ (sysPertP hc).rhsQ (sysPertQ hc).matQ (sysPertQ hc).rhsQ
    (.inl ⟨0, hc.1⟩)

private lemma pertP_nondegenerate {c : BimatrixCode} (hc : c.WellFormed) :
    IsNondegenerateSystem (sysPertP hc).matQ (sysPertP hc).rhsQ :=
  isNondegenerateSystem_pertP (one_le_clearDenomBound _ _)
    (fun i j => ⟨(clearDenomPos_bounds _ _ i j).2.2.1, (clearDenomPos_bounds _ _ i j).2.2.2⟩)
    (by exact_mod_cast kernelVecBound_mul_lt_two_pow_bitBound hc.1 hc.2.1)

private lemma pertQ_nondegenerate {c : BimatrixCode} (hc : c.WellFormed) :
    IsNondegenerateSystem (sysPertQ hc).matQ (sysPertQ hc).rhsQ :=
  isNondegenerateSystem_pertQ (one_le_clearDenomBound _ _)
    (fun i j => ⟨(clearDenomPos_bounds _ _ i j).1, (clearDenomPos_bounds _ _ i j).2.1⟩)
    (by exact_mod_cast kernelVecBound_mul_lt_two_pow_bitBound_symm hc.1 hc.2.1)

private lemma isVertex_ratBasisSol_rat {m n k : ℕ} (S : IntSystem m n k)
    {T : Finset (Fin m ⊕ Fin n)} {hT : T.card = k} (hfb : IsFeasibleBasis S.M S.b T hT) :
    IsVertex S.matQ S.rhsQ (ratBasisSol S.M S.b T hT) := by
  simpa only [Rat.cast_id] using (isVertex_ratBasisSol_of_isFeasibleBasis hfb (K := ℚ)).1

private def isFeasibleBasisRows (k d : ℕ) (allRows : List (List ℤ)) (rhsAll : List ℤ)
    (T : List ℕ) : Bool :=
  let M := subRows k allRows T
  let D := detRows M
  let cv := cramerVecRows k M rhsAll T
  decide (D ≠ 0) &&
    (List.range d).all fun r =>
      let row := (List.range k).map fun j => rowEntry allRows r j
      decide (D.sign * ListMatrix.dotProduct k row cv ≤ (D.natAbs : ℤ) * rhsAll.getD r 0)

@[local fun_prop]
private theorem isFeasibleBasisRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {k d : α → ℕ} {allRows : α → List (List ℤ)} {rhsAll : α → List ℤ} {T : α → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hall : ComputableInPolyTime allRows encIn encIntTable)
    (hrhs : ComputableInPolyTime rhsAll encIn (encList encIntBin))
    (hT : ComputableInPolyTime T encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun x => isFeasibleBasisRows (k x) (d x) (allRows x) (rhsAll x) (T x)) encIn encBool := by
  polytime [isFeasibleBasisRows]

private lemma isFeasibleBasisRows_iff {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    isFeasibleBasisRows k (m + n) S.rows S.rhs T = true ↔
      IsFeasibleBasis S.M S.b (finsetOfList m n T) hT.card := by
  obtain ⟨_, _, hdet⟩ := subRows_eq_basisMat S hT
  obtain ⟨_, hcv⟩ := cramerVecRows_eq_cramerVec S hT
  have hdot (r : Fin (m + n)) :
      ListMatrix.dotProduct k ((List.range k).map fun j => rowEntry S.rows r.val j)
        (cramerVecRows k (subRows k S.rows T) S.rhs T) =
        S.M (finSumFinEquiv.symm r) ⬝ᵥ cramerVec S.M S.b (finsetOfList m n T) hT.card := by
    rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]
    exact Finset.sum_congr rfl fun j _ => by rw [List.getD_map_range _ 0 j.isLt, S.hrows r j, hcv j]
  simp only [isFeasibleBasisRows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Int.natCast_natAbs, hdet, IsFeasibleBasis]
  refine ⟨fun ⟨hne, h⟩ => ⟨hne, fun r => ?_⟩, fun ⟨hne, h⟩ => ⟨hne, fun r hr => ?_⟩⟩
  · simpa only [hdot (finSumFinEquiv r), S.hrhs (finSumFinEquiv r), Equiv.symm_apply_apply] using
      h (finSumFinEquiv r).val (finSumFinEquiv r).isLt
  · exact S.hrhs ⟨r, hr⟩ ▸ hdot ⟨r, hr⟩ ▸ h (finSumFinEquiv.symm ⟨r, hr⟩)

/-! ### Section 2: Executable pivoting and Shapley orientation -/

private def replaceSorted (d : ℕ) (T : List ℕ) (l c : ℕ) : List ℕ :=
  (List.range d).filter fun x => decide (x = c) || (decide (x ∈ T) && !decide (x = l))

private lemma finsetOfList_replaceSorted {m n : ℕ} {T : List ℕ} {l' c' : Fin m ⊕ Fin n} :
    finsetOfList m n (replaceSorted (m + n) T (finSumFinEquiv l').val (finSumFinEquiv c').val) =
      insert c' ((finsetOfList m n T).erase l') := by
  ext r
  have heq (a b : Fin m ⊕ Fin n) : (finSumFinEquiv a).val = (finSumFinEquiv b).val ↔ a = b :=
    ⟨fun h => finSumFinEquiv.injective (Fin.ext h), congrArg (fun z => (finSumFinEquiv z).val)⟩
  simp only [Finset.mem_decodeFinEquiv, Finset.mem_insert, Finset.mem_erase, replaceSorted,
    List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, (finSumFinEquiv r).isLt, true_and, ne_eq, heq,
    and_comm]

private lemma IsBasisList.replace {m n k : ℕ} {T : List ℕ} (hT : IsBasisList m n k T)
    {l' c' : Fin m ⊕ Fin n} (hl' : l' ∈ finsetOfList m n T) (hc' : c' ∉ finsetOfList m n T) :
    IsBasisList m n k
      (replaceSorted (m + n) T (finSumFinEquiv l').val (finSumFinEquiv c').val) := by
  set L := replaceSorted (m + n) T (finSumFinEquiv l').val (finSumFinEquiv c').val
  have hsort : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hlt : ∀ r ∈ L, r < m + n := fun _ hr => List.mem_range.1 (List.mem_filter.1 hr).1
  refine ⟨hsort, hlt,
    (Finset.card_decodeFinEquiv (e := finSumFinEquiv (m := m) (n := n)) hsort.nodup hlt).symm.trans
      ?_⟩
  change (finsetOfList m n L).card = k
  rw [finsetOfList_replaceSorted]
  finset_card [hT.card]

private def pivotBasisRows (k d : ℕ) (allRows : List (List ℤ)) (rhsAll : List ℤ)
    (T : List ℕ) (l : ℕ) : List ℕ :=
  ((List.range d).find? fun c =>
    !decide (c ∈ T) && isFeasibleBasisRows k d allRows rhsAll (replaceSorted d T l c)).elim T
    (replaceSorted d T l)

private lemma exists_insert_erase_of_subset {κ : Type*} [DecidableEq κ] {k : ℕ}
    {A B : Finset κ} {l : κ} (hA : A.card = k) (hB : B.card = k)
    (hlA : l ∈ A) (hlB : l ∉ B) (hsub : A.erase l ⊆ B) :
    ∃ c ∉ A, B = insert c (A.erase l) := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (by finset_card [hA, hB] : (B \ A.erase l).card = 1)
  have hcmem : c ∈ B \ A.erase l := by simp [hc]
  refine ⟨c, fun h => (Finset.mem_sdiff.1 hcmem).2
      (Finset.mem_erase.2 ⟨fun he => hlB (he ▸ (Finset.mem_sdiff.1 hcmem).1), h⟩), ?_⟩
  rw [← Finset.union_sdiff_of_subset hsub, hc, Finset.union_comm, Finset.singleton_union]

private lemma isFeasibleBasis_of_isVertex_eq {m n k : ℕ} (S : IntSystem m n k)
    (hnd : IsNondegenerateSystem S.matQ S.rhsQ) {x : Fin k → ℚ} (hx : IsVertex S.matQ S.rhsQ x)
    {T : List ℕ} (hT : IsBasisList m n k T)
    (ht : tightRows S.matQ S.rhsQ x = finsetOfList m n T) :
    IsFeasibleBasis S.M S.b (finsetOfList m n T) hT.card := by
  obtain ⟨_, hfb, -⟩ := exists_isFeasibleBasis_of_isVertex hnd hx
  revert hfb
  simp only [ht]
  exact id

private lemma pivotBasisRows_spec {m n k : ℕ} (S : IntSystem m n k)
    (hnd : IsNondegenerateSystem S.matQ S.rhsQ)
    (hrec : ∀ v : Fin k → ℚ, S.matQ *ᵥ v ≤ 0 → v = 0)
    {T : List ℕ} (hT : IsBasisList m n k T)
    (hfb : IsFeasibleBasis S.M S.b (finsetOfList m n T) hT.card)
    {l' : Fin m ⊕ Fin n} (hl' : l' ∈ finsetOfList m n T) :
    let T' := pivotBasisRows k (m + n) S.rows S.rhs T (finSumFinEquiv l').val
    ∃ hT' : IsBasisList m n k T',
      IsFeasibleBasis S.M S.b (finsetOfList m n T') hT'.card ∧
        finsetOfList m n T' = tightRows S.matQ S.rhsQ
          (pivotVertex S.matQ S.rhsQ (ratBasisSol S.M S.b (finsetOfList m n T) hT.card) l') := by
  intro T'
  set l := (finSumFinEquiv l').val
  set x := ratBasisSol S.M S.b (finsetOfList m n T) hT.card
  have hx_v := isVertex_ratBasisSol_rat S hfb
  have htx : tightRows S.matQ S.rhsQ x = finsetOfList m n T := tightRows_ratBasisSol_eq hfb hnd
  have hl_tight : l' ∈ tightRows S.matQ S.rhsQ x := htx ▸ hl'
  obtain ⟨hy_v, _, hy_sub⟩ := hx_v.pivotVertex_spec hnd hrec hl_tight
  set y := pivotVertex S.matQ S.rhsQ x l'
  obtain ⟨hTy, -, -⟩ := exists_isFeasibleBasis_of_isVertex hnd hy_v
  obtain ⟨c', hc'_not, hTy_eq⟩ := exists_insert_erase_of_subset hT.card hTy hl'
    (hx_v.notMem_tightRows_pivotVertex hnd hrec hl_tight) (htx ▸ hy_sub)
  set p := fun c => !decide (c ∈ T) &&
    isFeasibleBasisRows k (m + n) S.rows S.rhs (replaceSorted (m + n) T l c)
  have htest_c : p (finSumFinEquiv c').val = true := by
    have hrep_c := hT.replace hl' hc'_not
    simp only [p, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h => hc'_not (Finset.mem_decodeFinEquiv.2 h), (isFeasibleBasisRows_iff S hrep_c).2 <|
      isFeasibleBasis_of_isVertex_eq S hnd hy_v hrep_c
        (hTy_eq.trans finsetOfList_replaceSorted.symm)⟩
  obtain ⟨c₀, hfind⟩ := Option.isSome_iff_exists.1 <|
    List.find?_isSome.2 ⟨_, List.mem_range.2 (finSumFinEquiv c').isLt, htest_c⟩
  have hT'_eq : T' = replaceSorted (m + n) T l c₀ := by
    change ((List.range (m + n)).find? p).elim _ _ = _
    rw [hfind]
    rfl
  have hc₀_pred := List.find?_some hfind
  simp only [p, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc₀_pred
  set c₀' : Fin m ⊕ Fin n :=
    finSumFinEquiv.symm ⟨c₀, List.mem_range.1 (List.mem_of_find?_eq_some hfind)⟩
  have hc₀_val : (finSumFinEquiv c₀').val = c₀ := by simp [c₀']
  have hc₀'_not : c₀' ∉ finsetOfList m n T := by simpa [c₀'] using hc₀_pred.1
  have hT' : IsBasisList m n k T' := hT'_eq ▸ hc₀_val ▸ hT.replace hl' hc₀'_not
  have hfb_T' : IsFeasibleBasis S.M S.b (finsetOfList m n T') hT'.card :=
    (isFeasibleBasisRows_iff S hT').1 (hT'_eq ▸ hc₀_pred.2)
  have hT'_fin : finsetOfList m n T' = insert c₀' ((finsetOfList m n T).erase l') :=
    hT'_eq ▸ hc₀_val ▸ finsetOfList_replaceSorted
  set z := ratBasisSol S.M S.b (finsetOfList m n T') hT'.card
  have htz : tightRows S.matQ S.rhsQ z = finsetOfList m n T' := tightRows_ratBasisSol_eq hfb_T' hnd
  have hzx : z ≠ x := fun h =>
    hc₀'_not <| htx ▸ h ▸ htz.symm ▸ hT'_fin.symm ▸ Finset.mem_insert_self ..
  have hzy : z = y := hx_v.eq_pivotVertex hnd hrec hl_tight (isVertex_ratBasisSol_rat S hfb_T') hzx
    (by
      rw [htx, htz, hT'_fin]
      exact Finset.subset_insert _ _)
  exact ⟨hT', hfb_T', by rw [← htz, hzy]⟩

private lemma leaveLabel_comm {κ : Type*} [DecidableEq κ] [LinearOrder κ]
    (A B : Finset κ) (k₀ : κ) :
    LemkeHowson.leaveLabel A B k₀ = LemkeHowson.leaveLabel B A k₀ := by
  simp only [LemkeHowson.leaveLabel, Finset.union_comm A B, Finset.inter_comm A B]

private def leaveLabelExec (T₁ T₂ : List ℕ) : ℕ :=
  if decide (0 ∈ T₁) || decide (0 ∈ T₂) then 0
  else (T₁.filter fun x => decide (x ∈ T₂)).getD 0 0

private lemma leaveLabelExec_eq {m n : ℕ} (hm : 0 < m)
    {T₁ T₂ : List ℕ} (hsort₁ : T₁.Pairwise (· < ·)) (hlt₁ : ∀ r ∈ T₁, r < m + n) :
    (finSumFinEquiv (LemkeHowson.leaveLabel (finsetOfList m n T₁) (finsetOfList m n T₂)
      (Sum.inl ⟨0, hm⟩))).val = leaveLabelExec T₁ T₂ := by
  set T₁s := finsetOfList m n T₁
  set T₂s := finsetOfList m n T₂
  set k₀ : Fin m ⊕ Fin n := Sum.inl ⟨0, hm⟩
  have hk₀_mem : k₀ ∈ T₁s ∪ T₂s ↔ 0 ∈ T₁ ∨ 0 ∈ T₂ := by simp [T₁s, T₂s, k₀]
  by_cases h0 : 0 ∈ T₁ ∨ 0 ∈ T₂
  · simp [LemkeHowson.leaveLabel, hk₀_mem.2 h0, leaveLabelExec, h0, k₀]
  · simp only [LemkeHowson.leaveLabel, ite_eq_right (mt hk₀_mem.1 h0), leaveLabelExec,
      Bool.or_eq_true, decide_eq_true_eq, ite_eq_right h0]
    set F := T₁.filter fun x => decide (x ∈ T₂)
    have hmemF (x : Fin m ⊕ Fin n) : x ∈ T₁s ∩ T₂s ↔ (finSumFinEquiv x).val ∈ F := by
      simp [T₁s, T₂s, F]
    rcases hFc : F with _ | ⟨a, rest⟩
    · have hemp : ¬(T₁s ∩ T₂s).Nonempty := fun ⟨x, hx⟩ => by simpa [hFc] using (hmemF x).1 hx
      simp [hemp, k₀]
    · have haF : a ∈ F := hFc ▸ List.mem_cons_self
      set a' : Fin m ⊕ Fin n := finSumFinEquiv.symm ⟨a, hlt₁ a (List.mem_filter.1 haF).1⟩
      have ha'_mem : a' ∈ T₁s ∩ T₂s := (hmemF a').2 (by simpa [a'] using haF)
      have hne : (T₁s ∩ T₂s).Nonempty := ⟨a', ha'_mem⟩
      rw [dite_eq_left hne]
      have hF_sort : F.Pairwise (· < ·) := hsort₁.filter _
      have hle1 : (finSumFinEquiv ((T₁s ∩ T₂s).min' hne)).val ≤ (finSumFinEquiv a').val :=
        Finset.min'_le _ a' ha'_mem
      exact le_antisymm (by simpa [a'] using hle1) <|
        (List.mem_cons.1 (hFc ▸ (hmemF _).1 (Finset.min'_mem _ hne))).elim ge_of_eq
          fun h => ((List.pairwise_cons.1 (hFc ▸ hF_sort)).1 _ h).le

private def halfEdgeList (T₁ T₂ : List ℕ) (side : Bool) : List ℕ :=
  let l := leaveLabelExec T₁ T₂
  (if !side then T₁.map fun x => if decide (x = l) then 0 else x else T₁) ++
    (if side then T₂.map fun x => if decide (x = l) then 0 else x else T₂)

private def permRows (d : ℕ) (L : List ℕ) : List (List ℤ) :=
  tabulateTable d d fun i j => if decide (L.getD i 0 = j) then 1 else 0

private lemma detRows_permRows {d : ℕ} (σ : Equiv.Perm (Fin d)) {L : List ℕ}
    (hL : ∀ i : Fin d, (σ i).val = L.getD i.val 0) :
    detRows (permRows d L) = (Equiv.Perm.sign σ : ℤ) := by
  have hentry (i j : Fin d) : rowEntry (permRows d L) i.val j.val =
      ((1 : Matrix (Fin d) (Fin d) ℤ).submatrix σ id) i j := by
    rw [permRows, rowEntry_tabulateTable, ite_eq_left ⟨i.isLt, j.isLt⟩, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, ← hL i]
    by_cases hij : σ i = j <;> simp [hij, Fin.val_inj]
  simp [detRows_eq_det_of_rowEntry _ (by simp [permRows, tabulateTable]) hentry, Matrix.det_permute]

@[local fun_prop]
private theorem permRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {L : α → List ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hL : ComputableInPolyTime L encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => permRows (d x) (L x)) encIn encIntTable := by
  unfold permRows
  fun_prop

private def halfEdgeIndexExec (c : BimatrixCode) (T₁ T₂ : List ℕ) (side : Bool) : ℤ :=
  let d := c.rows + c.cols
  let M₁ := subRows c.rows (allRowsP c) T₁
  let M₂ := subRows c.cols (allRowsQ c) T₂
  detRows (permRows d (halfEdgeList T₁ T₂ side)) * (detRows M₁).sign * (detRows M₂).sign

private lemma map_leaveLabel_getD {m n k : ℕ} (hm : 0 < m) {T : List ℕ} (hT : IsBasisList m n k T)
    {l' : Fin m ⊕ Fin n} {l : ℕ} (hl : (finSumFinEquiv l').val = l) (j : Fin k) :
    let r : Fin m ⊕ Fin n := (finsetOfList m n T).orderIsoOfFin hT.card j
    (finSumFinEquiv (if r = l' then .inl ⟨0, hm⟩ else r)).val =
      (T.map fun x => if decide (x = l) then 0 else x).getD j.val 0 := by
  intro r
  have hord : (finSumFinEquiv r).val = T.getD j.val 0 := orderIsoOfFin_finsetOfList hT j
  rw [List.getD_map_of_lt _ T 0 0 (hT.len ▸ j.isLt)]
  by_cases hr : r = l'
  · rw [ite_eq_left hr, ite_eq_left (decide_eq_true (hord.symm.trans (hr ▸ hl)))]
    rfl
  · have hne : T.getD j.val 0 ≠ l := fun h =>
      hr (finSumFinEquiv.injective (Fin.ext (hord.trans (h.trans hl.symm))))
    rw [ite_eq_right hr, ite_eq_right (fun h => hne (of_decide_eq_true h))]
    exact hord

/-! ### Section 3: Valid basis pairs, graph transitions, and end-of-line completeness -/

private def isValidNodeExec (c : BimatrixCode) (u : List Bool) : Bool :=
  let d := c.rows + c.cols
  let T₁ := decodeBasis c false u
  let T₂ := decodeBasis c true u
  c.wellFormedB && decide (u.length = 2 * d) &&
    decide (T₁.length = c.rows) && decide (T₂.length = c.cols) &&
    ((List.range d).all fun k => decide (k = 0) || decide (k ∈ T₁) || decide (k ∈ T₂)) &&
    isFeasibleBasisRows c.rows d (allRowsP c) (allRhsP c) T₁ &&
    isFeasibleBasisRows c.cols d (allRowsQ c) (allRhsQ c) T₂

private def sideWanted (wantNeg : Bool) (c : BimatrixCode) : ℤ :=
  if wantNeg then -targetSign c else targetSign c

private lemma sideWanted_not (wantNeg : Bool) (c : BimatrixCode) :
    sideWanted (!wantNeg) c = -sideWanted wantNeg c := by
  cases wantNeg <;> simp [sideWanted]

private def activeSide (c : BimatrixCode) (T₁ T₂ : List ℕ) (side : Bool) (wanted : ℤ) : Bool :=
  !decide (0 ∈ if side then T₁ else T₂) && decide (halfEdgeIndexExec c T₁ T₂ side = wanted)

@[local simp]
private lemma activeSide_eq_true (c : BimatrixCode) (T₁ T₂ : List ℕ) (side : Bool) (w : ℤ) :
    activeSide c T₁ T₂ side w = true ↔
      (0 ∉ if side then T₁ else T₂) ∧ halfEdgeIndexExec c T₁ T₂ side = w := by
  simp [activeSide]

private def pivotSide (c : BimatrixCode) (side : Bool) (T₁ T₂ : List ℕ) : List Bool :=
  let d := c.rows + c.cols
  let l := leaveLabelExec T₁ T₂
  if side then encodeNodes c T₁ (pivotBasisRows c.cols d (allRowsQ c) (allRhsQ c) T₂ l)
  else encodeNodes c (pivotBasisRows c.rows d (allRowsP c) (allRhsP c) T₁ l) T₂

/-- Follow the active half-edge with orientation `-targetSign c` (`wantNeg = true`) or
`targetSign c` (`wantNeg = false`), fixing non-valid or non-matching nodes. -/
def stepGraph (wantNeg : Bool) (c : BimatrixCode) (u : List Bool) : List Bool :=
  if !isValidNodeExec c u then u
  else
    let T₁ := decodeBasis c false u
    let T₂ := decodeBasis c true u
    let wanted := sideWanted wantNeg c
    if activeSide c T₁ T₂ false wanted then pivotSide c false T₁ T₂
    else if activeSide c T₁ T₂ true wanted then pivotSide c true T₁ T₂
    else u

theorem stepGraph_polytime (wantNeg : Bool) :
    ComputableInPolyTime (fun p : BimatrixCode × List Bool => stepGraph wantNeg p.1 p.2)
      (encProd encBimatrix encBits) encBits := by
  have _ : ComputableInPolyTime allRhsP encBimatrix (encList encIntBin) := by polytime [allRhsP]
  have _ : ComputableInPolyTime allRhsQ encBimatrix (encList encIntBin) := by polytime [allRhsQ]
  have _ : ComputableInPolyTime targetSign encBimatrix encIntBin := by polytime [targetSign]
  have _ : ComputableInPolyTime (fun p : BimatrixCode × List Bool => isValidNodeExec p.1 p.2)
      (encProd encBimatrix encBits) encBool := by polytime [isValidNodeExec]
  polytime [stepGraph, pivotSide, activeSide, sideWanted, pivotBasisRows, replaceSorted,
    halfEdgeIndexExec, halfEdgeList, encodeNodes, originMask, leaveLabelExec]

theorem length_stepGraph (wantNeg : Bool) (c : BimatrixCode) (u : List Bool)
    (hu : u.length = if c.wellFormedB then 2 * (c.rows + c.cols) else 0) :
    (stepGraph wantNeg c u).length = if c.wellFormedB then 2 * (c.rows + c.cols) else 0 := by
  dsimp only [stepGraph]
  cases hv : isValidNodeExec c u
  · simpa using hu
  · have hwf : c.wellFormedB = true := by
      simp only [isValidNodeExec, Bool.and_eq_true] at hv
      exact hv.1.1.1.1.1.1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [pivotSide, length_encodeNodes, hwf, hu]

private structure ValidPair {c : BimatrixCode} (hc : c.WellFormed) (T₁ T₂ : List ℕ) : Prop where
  hT₁ : IsBasisList c.rows c.cols c.rows T₁
  hT₂ : IsBasisList c.rows c.cols c.cols T₂
  hacl : ∀ k : Fin c.rows ⊕ Fin c.cols, k ≠ .inl ⟨0, hc.1⟩ →
    k ∈ finsetOfList c.rows c.cols T₁ ∨ k ∈ finsetOfList c.rows c.cols T₂
  hfb₁ : IsFeasibleBasis (sysPertP hc).M (sysPertP hc).b (finsetOfList c.rows c.cols T₁) hT₁.card
  hfb₂ : IsFeasibleBasis (sysPertQ hc).M (sysPertQ hc).b (finsetOfList c.rows c.cols T₂) hT₂.card

private noncomputable def ValidPair.node {c : BimatrixCode} {hc : c.WellFormed} {T₁ T₂ : List ℕ}
    (h : ValidPair hc T₁ T₂) : LHNode hc :=
  ⟨ratBasisSol (sysPertP hc).M (sysPertP hc).b _ h.hT₁.card,
    ratBasisSol (sysPertQ hc).M (sysPertQ hc).b _ h.hT₂.card,
    isVertex_ratBasisSol_rat (sysPertP hc) h.hfb₁,
    isVertex_ratBasisSol_rat (sysPertQ hc) h.hfb₂,
    fun k hk => (tightRows_ratBasisSol_eq h.hfb₁ (pertP_nondegenerate hc)).symm ▸
      (tightRows_ratBasisSol_eq h.hfb₂ (pertQ_nondegenerate hc)).symm ▸ h.hacl k hk⟩

private lemma ValidPair.htx {c : BimatrixCode} {hc : c.WellFormed} {T₁ T₂ : List ℕ}
    (h : ValidPair hc T₁ T₂) :
    tightRows (sysPertP hc).matQ (sysPertP hc).rhsQ h.node.x = finsetOfList c.rows c.cols T₁ :=
  tightRows_ratBasisSol_eq h.hfb₁ (pertP_nondegenerate hc)

private lemma ValidPair.hty {c : BimatrixCode} {hc : c.WellFormed} {T₁ T₂ : List ℕ}
    (h : ValidPair hc T₁ T₂) :
    tightRows (sysPertQ hc).matQ (sysPertQ hc).rhsQ h.node.y = finsetOfList c.rows c.cols T₂ :=
  tightRows_ratBasisSol_eq h.hfb₂ (pertQ_nondegenerate hc)

private lemma acl_all_iff {m n : ℕ} (hm : 0 < m) (T₁ T₂ : List ℕ) :
    ((List.range (m + n)).all fun k =>
      decide (k = 0) || decide (k ∈ T₁) || decide (k ∈ T₂)) = true ↔
      ∀ k : Fin m ⊕ Fin n, k ≠ .inl ⟨0, hm⟩ →
        k ∈ finsetOfList m n T₁ ∨ k ∈ finsetOfList m n T₂ := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · rcases h (finSumFinEquiv k).val (finSumFinEquiv k).isLt with (h0 | h1) | h2
    · exact absurd (finSumFinEquiv.injective (Fin.ext h0)) hk
    · exact .inl (Finset.mem_decodeFinEquiv.2 h1)
    · exact .inr (Finset.mem_decodeFinEquiv.2 h2)
  · by_cases hk0 : k = 0
    · exact .inl (.inl hk0)
    · have hk' : finSumFinEquiv.symm ⟨k, hk⟩ ≠ .inl ⟨0, hm⟩ := fun he =>
        hk0 <| by simpa using congrArg (fun z => (finSumFinEquiv z).val) he
      exact (h _ hk').elim (fun h1 => .inl (.inr (by simpa using h1)))
        fun h2 => .inr (by simpa using h2)

private lemma ValidPair.isValid_encode {c : BimatrixCode} {hc : c.WellFormed} {T₁ T₂ : List ℕ}
    (h : ValidPair hc T₁ T₂) :
    decodeBasis c false (encodeNodes c T₁ T₂) = T₁ ∧
      decodeBasis c true (encodeNodes c T₁ T₂) = T₂ ∧
      isValidNodeExec c (encodeNodes c T₁ T₂) = true := by
  have hd₁ : decodeBasis c false (encodeNodes c T₁ T₂) = T₁ :=
    decodeBasis_encodeNodes_eq (L₁ := T₁) (L₂ := T₂) false rfl h.hT₁.sorted h.hT₁.lt
  have hd₂ : decodeBasis c true (encodeNodes c T₁ T₂) = T₂ :=
    decodeBasis_encodeNodes_eq (L₁ := T₁) (L₂ := T₂) true rfl h.hT₂.sorted h.hT₂.lt
  refine ⟨hd₁, hd₂, ?_⟩
  simp only [isValidNodeExec, (wellFormed_iff_wellFormedB c).1 hc, length_encodeNodes, hd₁, hd₂,
    h.hT₁.len, h.hT₂.len, (acl_all_iff hc.1 T₁ T₂).2 h.hacl,
    (isFeasibleBasisRows_iff (sysPertP hc) h.hT₁).2 h.hfb₁,
    (isFeasibleBasisRows_iff (sysPertQ hc) h.hT₂).2 h.hfb₂, decide_true, Bool.and_self]

private theorem validPair_of_exec {c : BimatrixCode} (hc : c.WellFormed)
    {u : List Bool} (hu : isValidNodeExec c u = true) :
    u.length = 2 * (c.rows + c.cols) ∧
      ValidPair hc (decodeBasis c false u) (decodeBasis c true u) := by
  simp only [isValidNodeExec, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with ⟨⟨⟨⟨⟨⟨_, hlen_u⟩, hlen₁⟩, hlen₂⟩, hall⟩, hf1⟩, hf2⟩
  have hT₁ : IsBasisList c.rows c.cols c.rows (decodeBasis c false u) :=
    ⟨decodeBasis_sorted c false u, fun _ => decodeBasis_lt c false u, hlen₁⟩
  have hT₂ : IsBasisList c.rows c.cols c.cols (decodeBasis c true u) :=
    ⟨decodeBasis_sorted c true u, fun _ => decodeBasis_lt c true u, hlen₂⟩
  exact ⟨hlen_u, hT₁, hT₂, (acl_all_iff hc.1 _ _).1 hall,
    (isFeasibleBasisRows_iff (sysPertP hc) hT₁).1 hf1,
    (isFeasibleBasisRows_iff (sysPertQ hc) hT₂).1 hf2⟩

private lemma validPair_origin {c : BimatrixCode} (hc : c.WellFormed) :
    ValidPair hc (List.range c.rows) ((List.range c.cols).map (· + c.rows)) := by
  have hK : (0 : ℤ) < (2 : ℤ) ^ bitBound c.rows c.cols (clearDenomBound c.toMatA c.toMatB) := by
    positivity
  obtain ⟨hv₁, ht₁⟩ := isVertex_zero_pertP (clearDenomPosB c.toMatA c.toMatB) hK (K := ℚ)
  obtain ⟨hv₂, ht₂⟩ := isVertex_zero_pertQ (clearDenomPosA c.toMatA c.toMatB) hK (K := ℚ)
  have hB₁ := isBasisList_range_rows c.rows c.cols
  have hB₂ := isBasisList_map_add_rows c.rows c.cols
  exact ⟨hB₁, hB₂,
    fun | .inl i, _ => .inl (by simp [i.isLt]) | .inr j, _ => .inr (by simp [Nat.add_comm]),
    isFeasibleBasis_of_isVertex_eq (sysPertP hc) (pertP_nondegenerate hc) hv₁ hB₁
      (ht₁.trans (finsetOfList_range_rows c.rows c.cols).symm),
    isFeasibleBasis_of_isVertex_eq (sysPertQ hc) (pertQ_nondegenerate hc) hv₂ hB₂
      (ht₂.trans (finsetOfList_map_add_rows c.rows c.cols).symm)⟩

private lemma halfEdgeIndexExec_eq_of_eq {c : BimatrixCode} {hc : c.WellFormed} {T₁ T₂ : List ℕ}
    (h : ValidPair hc T₁ T₂) {A₁ A₂ : Finset (Fin c.rows ⊕ Fin c.cols)}
    (e₁ : A₁ = finsetOfList c.rows c.cols T₁) (e₂ : A₂ = finsetOfList c.rows c.cols T₂)
    (side : Bool) (h0 : 0 ∉ if side then T₁ else T₂) :
    halfEdgeIndexExec c T₁ T₂ side =
      LemkeHowson.halfEdgeIndex (sysPertP hc).matQ (sysPertQ hc).matQ
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) A₁ A₂
        (e₁ ▸ h.hT₁.card) (e₂ ▸ h.hT₂.card) (.inl ⟨0, hc.1⟩) side := by
  subst e₁ e₂
  have hact : if side then
        (.inl ⟨0, hc.1⟩ : Fin c.rows ⊕ Fin c.cols) ∉ finsetOfList c.rows c.cols T₁
      else .inl ⟨0, hc.1⟩ ∉ finsetOfList c.rows c.cols T₂ := by
    cases side <;> simpa using h0
  have hbij := LemkeHowson.halfEdgeFun_bijective_of_acl (Fintype.card_sum.trans (by simp))
    h.hT₁.card h.hT₂.card h.hacl hact
  rw [LemkeHowson.halfEdgeIndex, dite_eq_left hbij]
  set f := LemkeHowson.halfEdgeFun (finsetOfList c.rows c.cols T₁) (finsetOfList c.rows c.cols T₂)
    h.hT₁.card h.hT₂.card (.inl ⟨0, hc.1⟩) side
  set σ : Equiv.Perm (Fin (c.rows + c.cols)) :=
    Equiv.permCongr finSumFinEquiv ((Equiv.ofBijective f hbij).trans (Equiv.refl _).symm)
  have hleave := leaveLabelExec_eq hc.1 (T₂ := T₂) h.hT₁.sorted h.hT₁.lt
  have hσ_list (i : Fin (c.rows + c.cols)) :
      (σ i).val = (halfEdgeList T₁ T₂ side).getD i.val 0 := by
    have hlhs_len : (if !side then
        T₁.map fun x => if decide (x = leaveLabelExec T₁ T₂) then 0 else x
        else T₁).length = c.rows := by cases side <;> simp [h.hT₁.len]
    refine Eq.trans ?_ (apply_finSumFinEquiv_symm (h := fun r => (halfEdgeList T₁ T₂ side).getD r 0)
      (f := fun a => (finSumFinEquiv (f (.inl a))).val)
      (g := fun b => (finSumFinEquiv (f (.inr b))).val)
      (fun a => by
        rw [halfEdgeList, List.getD_append _ _ 0 a.val (hlhs_len.symm ▸ a.isLt)]
        cases side <;> simp only [f, LemkeHowson.halfEdgeFun, Sum.elim_inl, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · exact (map_leaveLabel_getD hc.1 h.hT₁ hleave a).symm
        · exact (orderIsoOfFin_finsetOfList h.hT₁ a).symm)
      (fun b => by
        rw [halfEdgeList, List.getD_append_right _ _ 0 (c.rows + b.val) (by omega), hlhs_len,
          Nat.add_sub_cancel_left]
        cases side <;> simp only [f, LemkeHowson.halfEdgeFun, Sum.elim_inr, Bool.false_eq_true,
          ↓reduceIte]
        · exact (orderIsoOfFin_finsetOfList h.hT₂ b).symm
        · exact (map_leaveLabel_getD hc.1 h.hT₂ hleave b).symm) i).symm
    change (finSumFinEquiv (f (finSumFinEquiv.symm i))).val = _
    cases finSumFinEquiv.symm i <;> rfl
  dsimp only [halfEdgeIndexExec] at hbij ⊢
  rw [(detRows_permRows σ hσ_list).trans (by rw [Equiv.Perm.sign_permCongr]),
    (subRows_eq_basisMat (sysPertP hc) h.hT₁).2.2, (subRows_eq_basisMat (sysPertQ hc) h.hT₂).2.2,
    show ((sysPertP hc).matQ.submatrix _ (Equiv.refl _)).det =
      ((basisMat (sysPertP hc).M _ h.hT₁.card).det : ℚ) from (Int.cast_det _).symm,
    show ((sysPertQ hc).matQ.submatrix _ (Equiv.refl _)).det =
      ((basisMat (sysPertQ hc).M _ h.hT₂.card).det : ℚ) from (Int.cast_det _).symm,
    LemkeHowson.signOfK_intCast, LemkeHowson.signOfK_intCast]

private lemma ValidPair.halfEdgeIndexExec_eq {c : BimatrixCode} {hc : c.WellFormed} {T₁ T₂ : List ℕ}
    (h : ValidPair hc T₁ T₂) (side : Bool) (h0 : 0 ∉ if side then T₁ else T₂) :
    halfEdgeIndexExec c T₁ T₂ side =
      LemkeHowson.halfEdgeIndex (sysPertP hc).matQ (sysPertQ hc).matQ
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
        (tightRows (sysPertP hc).matQ (sysPertP hc).rhsQ h.node.x)
        (tightRows (sysPertQ hc).matQ (sysPertQ hc).rhsQ h.node.y)
        (h.htx ▸ h.hT₁.card) (h.hty ▸ h.hT₂.card) (.inl ⟨0, hc.1⟩) side :=
  halfEdgeIndexExec_eq_of_eq h h.htx h.hty side h0

private lemma ValidPair.halfEdgeIndexExec_true_eq_neg_false {c : BimatrixCode} {hc : c.WellFormed}
    {T₁ T₂ : List ℕ} (h : ValidPair hc T₁ T₂) (h01 : 0 ∉ T₁) (h02 : 0 ∉ T₂) :
    halfEdgeIndexExec c T₁ T₂ true = -halfEdgeIndexExec c T₁ T₂ false := by
  rw [h.halfEdgeIndexExec_eq true h01, h.halfEdgeIndexExec_eq false h02]
  exact LemkeHowson.halfEdgeIndex_true_eq_neg_false (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Fintype.card_sum.trans (by simp)) h.node (hT₁ := h.htx ▸ h.hT₁.card)
    (hT₂ := h.hty ▸ h.hT₂.card) fun hcl => ((LemkeHowson.completelyLabeled_iff.1 hcl)
      (.inl ⟨0, hc.1⟩)).elim (by simpa [h.htx] using h01) (by simpa [h.hty] using h02)

private lemma leaveLabel_mem_left_of_acl {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    {k k_fix : ℕ} {A B : Finset κ} {k₀ : κ} (hsum : Fintype.card κ = k + k_fix)
    (hA : A.card = k) (hB : B.card = k_fix)
    (hacl : ∀ r : κ, r ≠ k₀ → r ∈ A ∨ r ∈ B) (hk₀ : k₀ ∉ B) :
    LemkeHowson.leaveLabel A B k₀ ∈ A := by
  by_cases h : k₀ ∈ A
  · simp [LemkeHowson.leaveLabel, Finset.mem_union.2 (.inl h), h]
  · exact (Finset.mem_inter.1 (LemkeHowson.mem_inter_of_acl_not_mem hsum hA hB hacl
      (Finset.notMem_union.2 ⟨h, hk₀⟩)).1).1

private lemma erase_leaveLabel_subset_of_acl {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    {k k_fix : ℕ} {A A' B : Finset κ} {k₀ : κ} (hsum : Fintype.card κ = k + k_fix)
    (hA' : A'.card = k) (hB : B.card = k_fix)
    (hacl : ∀ r : κ, r ≠ k₀ → r ∈ A ∨ r ∈ B)
    (hacl' : ∀ r : κ, r ≠ k₀ → r ∈ A' ∨ r ∈ B) (hk₀ : k₀ ∉ B) :
    A'.erase (LemkeHowson.leaveLabel A' B k₀) ⊆ A := by
  intro z hz
  rw [Finset.mem_erase] at hz
  have hnot_B : z ∉ B := fun hzB => by
    by_cases hk₀' : k₀ ∈ A'
    · exact Finset.notMem_empty z <|
        LemkeHowson.inter_eq_empty_of_mem_union hsum hA' hB hacl'
          (Finset.mem_union.2 (.inl hk₀')) ▸ Finset.mem_inter.2 ⟨hz.2, hzB⟩
    · exact hz.1 (Finset.mem_singleton.1 ((LemkeHowson.mem_inter_of_acl_not_mem hsum hA' hB hacl'
        (Finset.notMem_union.2 ⟨hk₀', hk₀⟩)).2 ▸ Finset.mem_inter.2 ⟨hz.2, hzB⟩))
  have hzk₀ : z ≠ k₀ := fun hzk =>
    hz.1 (hzk.trans (by simp [LemkeHowson.leaveLabel, Finset.mem_union.2 (.inl (hzk ▸ hz.2))]))
  exact (hacl z hzk₀).resolve_right hnot_B

private lemma pivotBasisRows_acl_roundTrip {m n k k_fix : ℕ} (hm : 0 < m)
    (hk_sum : k + k_fix = m + n) (S : IntSystem m n k)
    (hnd : IsNondegenerateSystem S.matQ S.rhsQ)
    (hrec : ∀ v : Fin k → ℚ, S.matQ *ᵥ v ≤ 0 → v = 0)
    {T T_fix : List ℕ} (hT : IsBasisList m n k T)
    (hcard_fix : (finsetOfList m n T_fix).card = k_fix)
    (hfb : IsFeasibleBasis S.M S.b (finsetOfList m n T) hT.card)
    (hacl : ∀ r : Fin m ⊕ Fin n, r ≠ .inl ⟨0, hm⟩ →
      r ∈ finsetOfList m n T ∨ r ∈ finsetOfList m n T_fix)
    (hk₀_not_fix : (.inl ⟨0, hm⟩ : Fin m ⊕ Fin n) ∉ finsetOfList m n T_fix)
    {l_fn : List ℕ → ℕ}
    (hl_fn : ∀ L, IsBasisList m n k L →
      (finSumFinEquiv (LemkeHowson.leaveLabel (finsetOfList m n L)
        (finsetOfList m n T_fix) (.inl ⟨0, hm⟩))).val = l_fn L) :
    let x := ratBasisSol S.M S.b (finsetOfList m n T) hT.card
    let T' := pivotBasisRows k (m + n) S.rows S.rhs T (l_fn T)
    ∃ hT' : IsBasisList m n k T',
      IsFeasibleBasis S.M S.b (finsetOfList m n T') hT'.card ∧ T' ≠ T ∧
      (∀ r : Fin m ⊕ Fin n, r ≠ .inl ⟨0, hm⟩ →
        r ∈ finsetOfList m n T' ∨ r ∈ finsetOfList m n T_fix) ∧
      ratBasisSol S.M S.b (finsetOfList m n T') hT'.card ≠ x ∧
      VertexAdj S.matQ S.rhsQ x (ratBasisSol S.M S.b (finsetOfList m n T') hT'.card) ∧
      pivotBasisRows k (m + n) S.rows S.rhs T' (l_fn T') = T := by
  intro x T'
  set Ts := finsetOfList m n T
  set Tfs := finsetOfList m n T_fix
  set k₀ : Fin m ⊕ Fin n := .inl ⟨0, hm⟩
  set l' := LemkeHowson.leaveLabel Ts Tfs k₀
  have hsum_card : Fintype.card (Fin m ⊕ Fin n) = k + k_fix := by simp [hk_sum]
  have hx_v := isVertex_ratBasisSol_rat S hfb
  have htx : tightRows S.matQ S.rhsQ x = Ts := tightRows_ratBasisSol_eq hfb hnd
  have hl'_in_Ts : l' ∈ Ts :=
    leaveLabel_mem_left_of_acl hsum_card hT.card hcard_fix hacl hk₀_not_fix
  obtain ⟨hT', hfb', hT'_tight⟩ := hl_fn T hT ▸ pivotBasisRows_spec S hnd hrec hT hfb hl'_in_Ts
  have hl'_in_x : l' ∈ tightRows S.matQ S.rhsQ x := htx ▸ hl'_in_Ts
  obtain ⟨hq_v, hq_ne, hq_sub⟩ := hx_v.pivotVertex_spec hnd hrec hl'_in_x
  set q := pivotVertex S.matQ S.rhsQ x l'
  have hacl_q : ∀ r : Fin m ⊕ Fin n, r ≠ k₀ → r ∈ finsetOfList m n T' ∨ r ∈ Tfs := fun r hr => by
    by_cases hrl : r = l'
    · subst hrl
      have hk₀_not_T : k₀ ∉ Ts := fun h => hr (by simp [l', LemkeHowson.leaveLabel, h])
      exact .inr (Finset.mem_inter.1 (LemkeHowson.mem_inter_of_acl_not_mem hsum_card hT.card
        hcard_fix hacl (Finset.notMem_union.2 ⟨hk₀_not_T, hk₀_not_fix⟩)).1).2
    · exact (hacl r hr).imp (fun h1 => hT'_tight ▸ hq_sub (Finset.mem_erase.2 ⟨hrl, htx ▸ h1⟩)) id
  let m'_fin := LemkeHowson.leaveLabel (finsetOfList m n T') Tfs k₀
  have hm'_in_T' : m'_fin ∈ finsetOfList m n T' :=
    leaveLabel_mem_left_of_acl hsum_card hT'.card hcard_fix hacl_q hk₀_not_fix
  have hqm'_eq_x : pivotVertex S.matQ S.rhsQ q m'_fin = x :=
    (hq_v.eq_pivotVertex hnd hrec (hT'_tight ▸ hm'_in_T') hx_v hq_ne.symm
      (by
        rw [← hT'_tight, htx]
        exact erase_leaveLabel_subset_of_acl hsum_card hT'.card hcard_fix hacl hacl_q
          hk₀_not_fix)).symm
  have hrat_q : ratBasisSol S.M S.b (finsetOfList m n T') hT'.card = q :=
    (isVertex_ratBasisSol_rat S hfb').eq_of_tightRows_eq
      ((tightRows_ratBasisSol_eq hfb' hnd).trans hT'_tight)
  have hpiv_back := pivotBasisRows_spec S hnd hrec hT' hfb' hm'_in_T'
  dsimp only at hpiv_back
  rw [hrat_q, hqm'_eq_x, hl_fn T' hT', htx] at hpiv_back
  obtain ⟨hTb, -, hTb_fin⟩ := hpiv_back
  exact ⟨hT', hfb',
    fun heq => hx_v.notMem_tightRows_pivotVertex hnd hrec hl'_in_x
      (hT'_tight ▸ congrArg (finsetOfList m n) heq ▸ hl'_in_Ts),
    hacl_q, hrat_q ▸ hq_ne,
    hrat_q ▸ (vertexAdj_iff_exists_pivotVertex hnd hrec hx_v).2 ⟨l', hl'_in_x, rfl⟩,
    hTb.eq_of_finset_eq hT hTb_fin⟩

private lemma ValidPair.stepGraph_back {c : BimatrixCode} {hc : c.WellFormed}
    (wantNeg side : Bool) {u : List Bool} (hlen : u.length = 2 * (c.rows + c.cols))
    {T₁' T₂' : List ℕ} (hq : ValidPair hc T₁' T₂')
    (h0 : 0 ∉ if side then T₁' else T₂')
    (hidx : halfEdgeIndexExec c T₁' T₂' side = sideWanted (!wantNeg) c)
    (hne : if side then T₂' ≠ decodeBasis c true u else T₁' ≠ decodeBasis c false u)
    (hback : pivotSide c side T₁' T₂' =
      encodeNodes c (decodeBasis c false u) (decodeBasis c true u)) :
    let v := encodeNodes c T₁' T₂'
    isValidNodeExec c v = true ∧ v ≠ u ∧ stepGraph (!wantNeg) c v = u := by
  obtain ⟨hd₁, hd₂, hval⟩ := hq.isValid_encode
  refine ⟨hval, fun heq => ?_, ?_⟩
  · cases side
    · exact hne (hd₁.symm.trans (congrArg (decodeBasis c false) heq))
    · exact hne (hd₂.symm.trans (congrArg (decodeBasis c true) heq))
  · simp only [stepGraph, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd₁, hd₂]
    cases side
    · rw [ite_eq_left ((activeSide_eq_true c T₁' T₂' false _).2 ⟨h0, hidx⟩), hback]
      exact encodeNodes_decode hlen
    · have hL_false : activeSide c T₁' T₂' false (sideWanted (!wantNeg) c) = false :=
        Bool.eq_false_iff.2 fun h => by
          obtain ⟨h02', heq_f⟩ := (activeSide_eq_true c T₁' T₂' false _).1 h
          have hopp := hq.halfEdgeIndexExec_true_eq_neg_false h0 h02'
          rw [hidx, heq_f] at hopp
          rcases targetSign_eq_one_or_neg_one c with hts | hts <;> cases wantNeg <;>
            simp_all [sideWanted]
      rw [ite_eq_right (Bool.eq_false_iff.1 hL_false),
        ite_eq_left ((activeSide_eq_true c T₁' T₂' true _).2 ⟨h0, hidx⟩), hback]
      exact encodeNodes_decode hlen

private lemma stepGraph_roundTrip {c : BimatrixCode} (hc : c.WellFormed) (wantNeg : Bool)
    {u : List Bool} (hu : isValidNodeExec c u = true)
    (hact : activeSide c (decodeBasis c false u) (decodeBasis c true u) false (sideWanted wantNeg c)
        = true ∨
      activeSide c (decodeBasis c false u) (decodeBasis c true u) true (sideWanted wantNeg c)
        = true) :
    let v := stepGraph wantNeg c u
    isValidNodeExec c v = true ∧ v ≠ u ∧ stepGraph (!wantNeg) c v = u := by
  intro v
  have hsum : Fintype.card (Fin c.rows ⊕ Fin c.cols) = c.rows + c.cols := by simp
  obtain ⟨hlen, hp⟩ := validPair_of_exec hc hu
  let T₁ := decodeBasis c false u
  let T₂ := decodeBasis c true u
  by_cases hL : activeSide c T₁ T₂ false (sideWanted wantNeg c) = true
  · let T₁' := pivotBasisRows c.rows (c.rows + c.cols) (allRowsP c) (allRhsP c) T₁
      (leaveLabelExec T₁ T₂)
    have hv_eq : v = encodeNodes c T₁' T₂ := by simp [v, stepGraph, pivotSide, hu, T₁, T₂, T₁', hL]
    obtain ⟨h02, hidxL⟩ := (activeSide_eq_true c T₁ T₂ false _).1 hL
    obtain ⟨hT₁', hfb₁', hT₁'_ne, hacl_q, hqx_ne, hadj_x, hT₁b_eq⟩ :=
      pivotBasisRows_acl_roundTrip hc.1 rfl (sysPertP hc) (pertP_nondegenerate hc)
        (recession_intMatP hc.2.1 fun i j => (clearDenomPos_bounds _ _ i j).2.2.1)
        hp.hT₁ hp.hT₂.card hp.hfb₁ hp.hacl (by simpa using h02)
        (fun _ h => leaveLabelExec_eq hc.1 h.sorted h.lt)
    have hq : ValidPair hc T₁' T₂ := ⟨hT₁', hp.hT₂, hacl_q, hfb₁', hp.hfb₂⟩
    have hidxL_v : halfEdgeIndexExec c T₁' T₂ false = sideWanted (!wantNeg) c := by
      rw [hq.halfEdgeIndexExec_eq false h02,
        LemkeHowson.halfEdgeIndex_pivot_left_eq_neg (pertP_nondegenerate hc) (Equiv.refl _)
          (Equiv.refl _) (Equiv.refl _) hsum (p := hp.node) (q := hq.node)
          (hT₁p := hp.htx ▸ hp.hT₁.card) (hT₁q := hq.htx ▸ hq.hT₁.card)
          (hT₂p := hp.hty ▸ hp.hT₂.card) (hT₂q := hq.hty ▸ hq.hT₂.card)
          rfl hqx_ne.symm (LemkeHowson.graph_adj.2 (.inr ⟨rfl, hadj_x⟩)),
        ← hp.halfEdgeIndexExec_eq false h02, hidxL, sideWanted_not]
    exact hv_eq.symm ▸ hq.stepGraph_back wantNeg false hlen h02 hidxL_v hT₁'_ne
      (by simpa [pivotSide] using congrArg (encodeNodes c · T₂) hT₁b_eq)
  · have hR := hact.resolve_left hL
    let T₂' := pivotBasisRows c.cols (c.rows + c.cols) (allRowsQ c) (allRhsQ c) T₂
      (leaveLabelExec T₁ T₂)
    have hv_eq : v = encodeNodes c T₁ T₂' := by
      simp [v, stepGraph, pivotSide, hu, T₁, T₂, T₂', hL, hR]
    obtain ⟨h01, hidxR⟩ := (activeSide_eq_true c T₁ T₂ true _).1 hR
    obtain ⟨hT₂', hfb₂', hT₂'_ne, hacl_q_s, hqy_ne, hadj_y, hT₂b_eq⟩ :=
      pivotBasisRows_acl_roundTrip hc.1 (Nat.add_comm _ _) (sysPertQ hc) (pertQ_nondegenerate hc)
        (recession_intMatQ hc.1 fun i j => (clearDenomPos_bounds _ _ i j).1)
        hp.hT₂ hp.hT₁.card hp.hfb₂ (fun r hr => (hp.hacl r hr).symm) (by simpa using h01)
        (l_fn := leaveLabelExec T₁) fun L _ =>
          (congrArg (fun z => (finSumFinEquiv z).val) (leaveLabel_comm ..)).trans
            (leaveLabelExec_eq hc.1 hp.hT₁.sorted hp.hT₁.lt)
    have hq : ValidPair hc T₁ T₂' :=
      ⟨hp.hT₁, hT₂', fun r hr => (hacl_q_s r hr).symm, hp.hfb₁, hfb₂'⟩
    have hidxR_v : halfEdgeIndexExec c T₁ T₂' true = sideWanted (!wantNeg) c := by
      rw [hq.halfEdgeIndexExec_eq true h01,
        LemkeHowson.halfEdgeIndex_pivot_right_eq_neg (pertQ_nondegenerate hc) (Equiv.refl _)
          (Equiv.refl _) (Equiv.refl _) hsum (p := hp.node) (q := hq.node)
          (hT₁p := hp.htx ▸ hp.hT₁.card) (hT₁q := hq.htx ▸ hq.hT₁.card)
          (hT₂p := hp.hty ▸ hp.hT₂.card) (hT₂q := hq.hty ▸ hq.hT₂.card)
          rfl hqy_ne.symm (LemkeHowson.graph_adj.2 (.inl ⟨rfl, hadj_y⟩)),
        ← hp.halfEdgeIndexExec_eq true h01, hidxR, sideWanted_not]
    exact hv_eq.symm ▸ hq.stepGraph_back wantNeg true hlen h01 hidxR_v hT₂'_ne
      (by simpa [pivotSide] using congrArg (encodeNodes c T₁) hT₂b_eq)

private lemma origin_step_props {c : BimatrixCode} (hc : c.WellFormed) :
    let u0 := zeroVertex (if c.wellFormedB then 2 * (c.rows + c.cols) else 0)
    isValidNodeExec c u0 = true ∧
      activeSide c (decodeBasis c false u0) (decodeBasis c true u0) false (sideWanted false c)
        = true ∧
      stepGraph true c u0 = u0 := by
  intro u0
  have h0 := validPair_origin hc
  obtain ⟨hd₁, hd₂, hval⟩ := h0.isValid_encode
  have hu0 : u0 = encodeNodes c (List.range c.rows) ((List.range c.cols).map (· + c.rows)) := by
    simp only [u0, (wellFormed_iff_wellFormedB c).1 hc, ↓reduceIte, encodeNodes_origin]
  have h02_0 : 0 ∉ (List.range c.cols).map (· + c.rows) := fun h =>
    match List.mem_map.1 h with | ⟨_, _, hj⟩ => Nat.not_lt_zero _ (hj ▸ Nat.lt_add_left _ hc.1)
  have hidx0 : halfEdgeIndexExec c (List.range c.rows) ((List.range c.cols).map (· + c.rows)) false
      = targetSign c := by
    have hdiag {α β : Type} [DecidableEq β] {M : Matrix α β ℤ} {f : β → α}
        (hM : ∀ i j, M (f i) j = if i = j then -1 else 0) :
        (M.map (Int.cast : ℤ → ℚ)).submatrix (Equiv.refl _ ∘ f) (Equiv.refl _) = -1 :=
      Matrix.ext fun i j => by by_cases hij : i = j <;> simp [hM, hij]
    rw [h0.halfEdgeIndexExec_eq false h02_0,
      LemkeHowson.halfEdgeIndex_zero_zero _ _ _ _ _ _ _ (h0.htx.trans (finsetOfList_range_rows _ _))
        (h0.hty.trans (finsetOfList_map_add_rows _ _)) (hdiag (intMatP_inl _))
        (hdiag (intMatQ_inr _)),
      ← targetSign_eq]
  have hts := targetSign_eq_one_or_neg_one c
  refine ⟨hu0 ▸ hval, hu0 ▸ hd₁.symm ▸ hd₂.symm ▸ (activeSide_eq_true _ _ _ _ _).2 ⟨h02_0, hidx0⟩,
    ?_⟩
  rw [hu0]
  simp only [stepGraph, hval, hd₁, hd₂, activeSide, sideWanted, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hidx0, (hts.elim (by omega) (by omega) : targetSign c ≠ -targetSign c),
    decide_false, Bool.false_and, List.mem_range.2 hc.1, decide_true, Bool.and_false]

private lemma ValidPair.halfEdgeIndexExec_eq_targetSign_or_neg {c : BimatrixCode}
    {hc : c.WellFormed} {T₁ T₂ : List ℕ} (h : ValidPair hc T₁ T₂) (h02 : 0 ∉ T₂) :
    halfEdgeIndexExec c T₁ T₂ false = targetSign c ∨
      halfEdgeIndexExec c T₁ T₂ false = -targetSign c := by
  rw [h.halfEdgeIndexExec_eq false h02]
  have hne := LemkeHowson.halfEdgeIndex_ne_zero (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Fintype.card_sum.trans (by simp)) h.node (hT₁ := h.htx ▸ h.hT₁.card)
    (hT₂ := h.hty ▸ h.hT₂.card) (side := false) (by simpa [h.hty] using h02)
  generalize hk : LemkeHowson.halfEdgeIndex (sysPertP hc).matQ (sysPertQ hc).matQ
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) _ _ _ _ _ _ = k at hne ⊢
  have hprod (z : ℤˣ) (s₁ s₂ : SignType) : -1 ≤ (z : ℤ) * s₁ * s₂ ∧ (z : ℤ) * s₁ * s₂ ≤ 1 := by
    rcases Int.units_eq_one_or z with rfl | rfl <;> cases s₁ <;> cases s₂ <;> decide
  have hbd : -1 ≤ k ∧ k ≤ 1 := by
    rw [← hk, LemkeHowson.halfEdgeIndex]
    split_ifs <;> first | exact hprod _ _ _ | decide
  rcases targetSign_eq_one_or_neg_one c with hts | hts <;> omega

/-- Every end-of-line witness of the Shapley-oriented Lemke–Howson graph on a well-formed game
decodes to a non-origin completely labelled feasible basis pair of `(P_ε, Q_ε)`. -/
theorem endOfLineRel_stepGraph_complete_basis {c : BimatrixCode} (hc : c.WellFormed)
    {u : List Bool}
    (hu : endOfLineRel (fun c => if c.wellFormedB then 2 * (c.rows + c.cols) else 0)
      (fun p => stepGraph true p.1 p.2) (fun p => stepGraph false p.1 p.2) c u) :
    ∃ (hT₁ : IsBasisList c.rows c.cols c.rows (decodeBasis c false u))
      (hT₂ : IsBasisList c.rows c.cols c.cols (decodeBasis c true u)),
      IsFeasibleBasis (intMatP (clearDenomPosB c.toMatA c.toMatB))
        (pertRhsPInt c.rows c.cols
          ((2 : ℤ) ^ bitBound c.rows c.cols (clearDenomBound c.toMatA c.toMatB)))
        (finsetOfList c.rows c.cols (decodeBasis c false u)) hT₁.card ∧
      IsFeasibleBasis (intMatQ (clearDenomPosA c.toMatA c.toMatB))
        (pertRhsQInt c.rows c.cols
          ((2 : ℤ) ^ bitBound c.rows c.cols (clearDenomBound c.toMatA c.toMatB)))
        (finsetOfList c.rows c.cols (decodeBasis c true u)) hT₂.card ∧
      finsetOfList c.rows c.cols (decodeBasis c false u) ∪
        finsetOfList c.rows c.cols (decodeBasis c true u) = Finset.univ ∧
      (finsetOfList c.rows c.cols (decodeBasis c false u),
        finsetOfList c.rows c.cols (decodeBasis c true u)) ≠
        (Finset.univ.image Sum.inl, Finset.univ.image Sum.inr) := by
  let vlen : BimatrixCode → ℕ := fun c => if c.wellFormedB then 2 * (c.rows + c.cols) else 0
  let pF : BimatrixCode × List Bool → List Bool := fun p => stepGraph true p.1 p.2
  let sF : BimatrixCode × List Bool → List Bool := fun p => stepGraph false p.1 p.2
  change endOfLineRel vlen pF sF c u at hu
  let u0 := zeroVertex (vlen c)
  obtain ⟨hvalid_zero, hact0, hpred0⟩ := origin_step_props hc
  have hu_valid : isValidNodeExec c u = true := by_contra fun hnot => by
    have hst (w : Bool) : stepGraph w c u = u := by
      simp only [stepGraph, Bool.eq_false_iff.2 hnot, Bool.not_false, ↓reduceIte]
    simpa [hasIn, hasOut, pF, sF, hst, u0, show u ≠ u0 from fun h => hnot (h ▸ hvalid_zero)]
      using hu.2
  have hu_ne_zero : u ≠ u0 := by
    rintro rfl
    obtain ⟨-, hne, hrt⟩ := stepGraph_roundTrip hc false hvalid_zero (.inl hact0)
    simpa [u0, hasIn, show hasOut vlen pF sF c u0 = true from decide_eq_true ⟨hrt, hne, hne⟩]
      using hu.2
  obtain ⟨hlen_u, hp⟩ := validPair_of_exec hc hu_valid
  have hcl0 : 0 ∈ decodeBasis c false u ∨ 0 ∈ decodeBasis c true u := by_contra fun h => by
    obtain ⟨h01, h02⟩ := not_or.mp h
    have hopp := hp.halfEdgeIndexExec_true_eq_neg_false h01 h02
    have hidx_sq := hp.halfEdgeIndexExec_eq_targetSign_or_neg h02
    obtain ⟨-, hne_o, hrt_o⟩ := stepGraph_roundTrip hc false hu_valid
      (hidx_sq.imp (fun h => by simp [sideWanted, h02, h])
        fun h => by simp [sideWanted, h01, hopp, h])
    obtain ⟨-, hne_i, hrt_i⟩ := stepGraph_roundTrip hc true hu_valid
      (hidx_sq.symm.imp (fun h => by simp [sideWanted, h02, h])
        fun h => by simp [sideWanted, h01, hopp, h])
    simpa [hu_ne_zero, u0, show hasIn vlen pF sF c u = true from
        decide_eq_true ⟨hrt_i, hne_i, hu_ne_zero⟩,
      show hasOut vlen pF sF c u = true from decide_eq_true ⟨hrt_o, hne_o, fun h =>
        hu_ne_zero ((hrt_o.symm.trans (congrArg (pF ⟨c, ·⟩) h)).trans hpred0)⟩] using hu.2
  refine ⟨hp.hT₁, hp.hT₂, hp.hfb₁, hp.hfb₂, ?_, fun heq => hu_ne_zero ?_⟩
  · ext k
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hk : k = .inl ⟨0, hc.1⟩
    · exact hk ▸ hcl0.imp Finset.mem_decodeFinEquiv.2 Finset.mem_decodeFinEquiv.2
    · exact hp.hacl k hk
  · have hT₁_eq := hp.hT₁.eq_of_finset_eq (isBasisList_range_rows c.rows c.cols)
      ((congrArg Prod.fst heq).trans (finsetOfList_range_rows c.rows c.cols).symm)
    have hT₂_eq := hp.hT₂.eq_of_finset_eq (isBasisList_map_add_rows c.rows c.cols)
      ((congrArg Prod.snd heq).trans (finsetOfList_map_add_rows c.rows c.cols).symm)
    simp only [u0, vlen, (wellFormed_iff_wellFormedB c).1 hc, ↓reduceIte, ← encodeNodes_origin c,
      ← hT₁_eq, ← hT₂_eq]
    exact (encodeNodes_decode hlen_u).symm

end Cslib.GameTheory.BimatrixCode.PPADInternal
