/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Table
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Composition

/-!
# Even delta-matroid table relations

The relations here are exactly `CSP.booleanRelation Table.arity Table.sem`, including the
existing declared-width and well-formedness guards. Exactly-one has odd common parity and
requires a nonempty scope. Local contraction follows Section 5.3, printed pp. 12–13 of
[KazdaKolmogorovRolinek2018], arXiv v6: a feasible reference and distinct in-range internal
positions suffice for the local closure. The star composition is transported back to the actual
outside-coordinate order with the connector last, using `Table.sem_contract_cases` rather than
reproving the operation semantics. No blossom invariant or solver is assumed. The generic
exactly-one result corresponds to Example 17, printed p. 7; the empty scope is excluded as
required by the nonempty convention in Definition 5.

## Main results

* `booleanRelation_exactlyOne`: identifies the actual table relation with exactly-one.
* `isEvenDeltaMatroid_exactlyOne`: arbitrary nonempty connector scope.
* `not_isDeltaMatroid_exactlyOne_nil`: zero connectors are rejected.
* `isEvenDeltaMatroid_contract`: closure of the actual guarded local contraction.
-/

public section

namespace Cslib.Logic.PL.CSP.Table

open Cslib.BitString

private theorem count_eq_one_iff {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = 1 ↔ ∃ k, ∀ j, x j = decide (j = k) :=
  ⟨fun h => (exists_listSingle_of_count_true h).elim fun k ⟨hk, he⟩ =>
      ⟨⟨k, by simpa using hk⟩, fun j => (congrFun (List.ofFn_injective
        ((listSingle_eq_ofFn ⟨k, by simpa using hk⟩).symm.trans (by simpa using he))) j).symm⟩,
    fun ⟨k, hk⟩ => funext hk ▸ listSingle_eq_ofFn k ▸ count_true_listSingle k.isLt⟩

/-- The guarded table relation is precisely the usual exactly-one relation. -/
theorem booleanRelation_exactlyOne {V : Type*} (scope : List V) :
    booleanRelation arity sem (exactlyOne scope) = oneHotRelation (Fin scope.length) := by
  change {x : Fin scope.length → Bool | (exactlyOne scope).sem (List.ofFn x) = true} = _
  ext x
  simp only [Set.mem_ofPred_eq, sem_exactlyOne_eq_true, List.length_ofFn, true_and,
    count_eq_one_iff, oneHotRelation, Set.mem_range, funext_iff]
  exact exists_congr fun _ => forall_congr' fun _ => eq_comm

/-- The new connector table is an even delta-matroid for every nonempty scope.
Repeated names in the supplied scope do not change this local relation claim. -/
theorem isEvenDeltaMatroid_exactlyOne {V : Type*} (scope : List V) (hne : scope ≠ []) :
    IsEvenDeltaMatroid (booleanRelation arity sem (exactlyOne scope)) :=
  booleanRelation_exactlyOne scope ▸
    @isEvenDeltaMatroid_oneHotRelation (Fin scope.length) _ _ ⟨⟨0, List.length_pos_iff.mpr hne⟩⟩

/-- Zero connectors give the empty relation, excluded by the nonempty delta-matroid convention. -/
theorem not_isDeltaMatroid_exactlyOne_nil {V : Type*} :
    ¬ IsDeltaMatroid (booleanRelation arity sem (exactlyOne ([] : List V))) :=
  fun h => (booleanRelation_exactlyOne ([] : List V) ▸ h.nonempty).elim fun _ ⟨i, _⟩ => Fin.elim0 i

private theorem outside_mem {width : ℕ} {positions : List ℕ} {i : ℕ} :
    i ∈ outsidePositions width positions ↔ i < width ∧ i ∉ positions := by
  simp [outsidePositions]

private def outsideCoord {width : ℕ} (positions : List ℕ)
    (j : Fin (outsidePositions width positions).length) : Fin width :=
  ⟨(outsidePositions width positions)[j], (outside_mem.mp (List.getElem_mem j.isLt)).1⟩

private def insideCoord {width : ℕ} {positions : List ℕ}
    (h : validPositions width positions = true) (j : Fin positions.length) : Fin width :=
  ⟨positions[j], (validPositions_eq_true.mp h).2 _ (List.getElem_mem j.isLt)⟩

private noncomputable def splitEquiv {width : ℕ} {positions : List ℕ}
    (h : validPositions width positions = true) :
    Fin (outsidePositions width positions).length ⊕ Fin positions.length ≃ Fin width :=
  Equiv.ofBijective (Sum.elim (outsideCoord positions) (insideCoord h)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j he => by
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [Sum.elim_inl, Sum.elim_inr, outsideCoord, insideCoord, Fin.mk.injEq] at he
      · exact congrArg Sum.inl ((List.nodup_range.filter _).injective_get he)
      · exact ((outside_mem.mp (List.getElem_mem i.isLt)).2 (he ▸ List.getElem_mem j.isLt)).elim
      · exact ((outside_mem.mp (List.getElem_mem j.isLt)).2
          (he.symm ▸ List.getElem_mem i.isLt)).elim
      · exact congrArg Sum.inr ((validPositions_eq_true.mp h).1.injective_get he),
    by simp [length_outsidePositions_add h]⟩

private def outputEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

private theorem ofFn_getD {α : Type*} {n : ℕ} {l : List Bool} (e : α ≃ Fin n) (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD (e (e.symm i)) false) = l :=
  List.ext_getElem (by simp [h]) fun _ _ _ => by
    rw [List.getElem_ofFn, e.apply_symm_apply, ← List.getElem_eq_getD]

/-- Local contraction preserves the actual guarded declared-arity even delta-matroid relation.
A feasible reference supplies compatibility with the star gadget. The selected positions must
be distinct and in range, exactly as required by `canContract`; no blossom condition is used. -/
theorem isEvenDeltaMatroid_contract {table : Table} {reference : List Bool}
    {positions : List ℕ} (hR : IsEvenDeltaMatroid (booleanRelation arity sem table))
    (hc : canContract table reference positions = true) :
    IsEvenDeltaMatroid (booleanRelation arity sem (contract table reference positions)) := by
  obtain ⟨hw, hr, hd, hb⟩ := canContract_eq_true.mp hc
  have href : reference.length = table.arity := wellFormed_eq_true.mp hw _ hr
  let E := splitEquiv (validPositions_eq_true.mpr ⟨hd, hb⟩)
  let R := {x | x ∘ E.symm ∈ booleanRelation arity sem table}
  let r : Fin positions.length → Bool := fun j => reference.getD positions[j] false
  have hnew : _ = (outsidePositions table.arity positions).length + 1 :=
    (arity_contract hc).trans (href ▸ rfl)
  let F := (outputEquiv _).trans (finCongr hnew.symm)
  have hget (x : _ → Bool) j : (List.ofFn (x ∘ E.symm)).getD (E j : ℕ) false = x j := by
    simp [List.getD_eq_getElem?_getD, (E j).isLt]
  have hrows (P : List Bool → Prop) : (∃ old ∈ table.rows, P old) ↔
      ∃ x ∈ R, P (List.ofFn (x ∘ E.symm)) :=
    ⟨fun ⟨old, hold, hP⟩ => have ha := ofFn_getD E (wellFormed_eq_true.mp hw _ hold)
      ⟨fun j => old.getD (E j) false, mem_relation_iff.mpr (ha.symm ▸ sem_eq_true.mpr ⟨hw, hold⟩),
        ha.symm ▸ hP⟩,
     fun ⟨_, hx, hP⟩ => ⟨_, (sem_eq_true.mp hx).2, hP⟩⟩
  have hproj (x : _ → Bool) : project (List.ofFn (x ∘ E.symm))
      (outsidePositions table.arity positions) = List.ofFn (x ∘ .inl) :=
    (List.ofFn_getElem_eq_map ..).symm.trans (congrArg List.ofFn (funext fun j => hget x (.inl j)))
  have hdv (x : _ → Bool) : deviations reference (List.ofFn (x ∘ E.symm)) positions =
      (List.ofFn fun j => x (.inr j) != r j).count true := by
    simpa only [deviations, List.count_eq_countP, List.countP_map, Function.comp_def,
      beq_true] using
      congrArg (List.count true) <| (List.ofFn_getElem_eq_map (l := positions) ..).symm.trans
        (congrArg List.ofFn (funext fun j => congrArg (· != r j) (hget x (.inr j))))
  have he : {y | (fun i => y (F i)) ∈ comp R (starAt r)} =
      booleanRelation arity sem (contract table reference positions) := Set.ext fun y => by
    have hrow : List.ofFn y = List.ofFn (fun j => y (F (.inl j))) ++ [y (F (.inr ()))] :=
      (List.ofFn_congr hnew y).trans List.ofFn_succ_last
    simp only [Set.mem_ofPred_eq, mem_relation_iff, sem_contract_cases hc, href, hrows, hrow,
      hproj, hdv, List.append_singleton_inj, List.ofFn_inj, comp, mem_starAt_iff, Sum.elim_inl,
      Sum.elim_inr, exists_and_right, ← count_eq_one_iff, List.count_eq_zero, List.mem_ofFn,
      not_exists, Bool.not_eq_true]
    exact ⟨fun ⟨z, hz, hs⟩ => ⟨Sum.elim (fun j => y (F (.inl j))) z, hz,
        hs.imp (fun ⟨a, c⟩ => ⟨a, rfl, c.symm⟩) (fun ⟨a, c⟩ => ⟨a, rfl, c.symm⟩)⟩,
      fun ⟨x, hx, hs⟩ => ⟨x ∘ .inr,
        by rcases hs with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rwa [← h, Sum.elim_comp_inl_inr],
        hs.imp (fun ⟨a, _, c⟩ => ⟨a, c.symm⟩) (fun ⟨a, _, c⟩ => ⟨a, c.symm⟩)⟩⟩
  have hy := ofFn_getD (.refl _) (by simpa [project] using (arity_contract hc).symm :
    (project reference (outsidePositions reference.length positions) ++ [false]).length = _)
  exact he ▸ ((hR.reindex E.symm).comp (isEvenDeltaMatroid_starAt r) ⟨_, Set.mem_ofPred_eq.mp <|
    (Set.ext_iff.mp he _).mpr
      (mem_relation_iff.mpr (hy.symm ▸ sem_contract_reference hc))⟩).reindex F

end Cslib.Logic.PL.CSP.Table
