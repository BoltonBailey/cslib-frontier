/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Occurrence
public import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Basic
public import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Operations
import CslibFrontier.Foundations.Data.Finset.SymmDiff

/-!
# Defects of Boolean occurrence labelings

Defects are distinct occurring variables, rather than incidences. All indices retain constraint
positions, including repeated identical constraints. These definitions specialize Definition 20
of [KazdaKolmogorovRolinek2018], arXiv v6, printed p. 8. Nullary constraints remain subject to
`ValidLabeling`; variables absent from the CSP never contribute defects.

## Main definitions

* `Inconsistent`, `defects`: distinct defective variables of an occurrence labeling.
* `IsOptimalLabeling`: minimum defect count among valid labelings.
* `EdgeInstance.EvenConstraints`: an even delta-matroid on each constraint's argument positions.

## Main results

* `satisfiable_iff_exists_zero_defects`: exact agreement with the existing CSP semantics.
* `EdgeInstance.exists_valid_exchange`: a local exchange lifted to the occurrence labeling.
* `EdgeInstance.card_defects_mod_two_eq`: Observation 30, allowing odd local parity.
-/

public section

namespace Cslib.Logic.PL.CSP

open Finset BitString
open scoped symmDiff

variable {Rel V : Type*} {F : CSP Rel V} [DecidableEq V]

/-- A variable has two occurrences carrying unequal Boolean labels. -/
@[expose] def Inconsistent (f : OccurrenceLabeling F Bool) (v : V) : Prop :=
  ∃ o p : Occurrence F, o.var = v ∧ p.var = v ∧ f o ≠ f p

instance (f : OccurrenceLabeling F Bool) (v : V) : Decidable (Inconsistent f v) :=
  inferInstanceAs (Decidable (∃ o p : Occurrence F,
    o.var = v ∧ p.var = v ∧ f o ≠ f p))

/-- The finite set of inconsistent variables, with each variable counted once. -/
@[expose] def defects (f : OccurrenceLabeling F Bool) : Finset V :=
  (univ.image (Occurrence.var (F := F))).filter (Inconsistent f)

/-- Defect membership has no additional occurrence hypothesis. -/
@[simp] theorem mem_defects {f : OccurrenceLabeling F Bool} {v : V} :
    v ∈ defects f ↔ Inconsistent f v := by
  simp only [defects, mem_filter, mem_image, mem_univ, true_and]
  exact and_iff_right_of_imp fun ⟨o, _, ho, _, _⟩ => ⟨o, ho⟩

/-- Zero defects is exactly consistency, for arbitrary CSP instances. -/
theorem defects_eq_empty_iff (f : OccurrenceLabeling F Bool) :
    defects f = ∅ ↔ ConsistentLabeling f := by
  simp only [eq_empty_iff_forall_notMem, mem_defects, Inconsistent, ConsistentLabeling]
  exact ⟨fun h o p hp => by_contra fun hn => h o.var ⟨o, p, rfl, hp.symm, hn⟩,
    fun h _ ⟨o, p, ho, hp, hn⟩ => hn (h o p (ho.trans hp.symm))⟩

/-- Valid occurrence labels with no defects are exactly models of the original CSP. -/
theorem satisfiable_iff_exists_zero_defects (sem : Rel → List Bool → Bool) :
    F.Satisfiable sem ↔ ∃ f : OccurrenceLabeling F Bool,
      ValidLabeling sem f ∧ (defects f).card = 0 := by
  simpa only [card_eq_zero, defects_eq_empty_iff] using satisfiable_iff_exists_labeling sem false

/-- A valid labeling is optimal when no valid labeling has fewer inconsistent variables.
This is Definition 20 of [KazdaKolmogorovRolinek2018], arXiv v6, printed p. 8. -/
@[expose] def IsOptimalLabeling (sem : Rel → List Bool → Bool)
    (f : OccurrenceLabeling F Bool) : Prop :=
  ValidLabeling sem f ∧ ∀ g : OccurrenceLabeling F Bool,
    ValidLabeling sem g → (defects f).card ≤ (defects g).card

namespace EdgeInstance

omit [DecidableEq V] in
/-- At an edge occurrence, inconsistency compares exactly its two endpoint labels. -/
theorem inconsistent_iff (h : EdgeInstance F) (f : OccurrenceLabeling F Bool) (o : Occurrence F) :
    Inconsistent f o.var ↔ f o ≠ f (h.partner o) :=
  ⟨fun ⟨_, _, ha, hb, hab⟩ hf => hab (by
      rcases h.eq_or_eq_partner ha with rfl | rfl <;>
        rcases h.eq_or_eq_partner hb with rfl | rfl <;> simp_all),
    fun hf => ⟨o, h.partner o, rfl, (h.partner_variable o).symm, hf⟩⟩

omit [DecidableEq V] in
/-- Distinct argument positions of one constraint name distinct variables. -/
theorem var_ne_of_constraint_eq (h : EdgeInstance F) {o p : Occurrence F}
    (hc : o.constraint = p.constraint) (hne : o ≠ p) :
    o.var ≠ p.var := fun hv => hne (h.eq_of_constraint_eq hv hc)

omit [DecidableEq V] in
/-- A flip toggles a defect precisely when it flips exactly one endpoint. -/
theorem inconsistent_flipOn_iff (h : EdgeInstance F) (f : OccurrenceLabeling F Bool)
    (s : Finset (Occurrence F)) (o : Occurrence F) :
    Inconsistent (flipOn s f) o.var ↔
      if (o ∈ s ↔ h.partner o ∈ s) then Inconsistent f o.var
      else ¬ Inconsistent f o.var := by
  simp only [h.inconsistent_iff, flipOn_apply]
  split_ifs <;> cases f o <;> cases f (h.partner o) <;> simp_all

/-- Flipping one occurrence toggles just its variable's defect status. -/
theorem defects_flipOn_singleton (h : EdgeInstance F) (f : OccurrenceLabeling F Bool)
    (o : Occurrence F) :
    defects (flipOn {o} f) = defects f ∆ {o.var} := by
  ext v
  obtain rfl | hv := eq_or_ne v o.var
  · simp [h.inconsistent_flipOn_iff, (h.partner_ne o).symm, mem_symmDiff_singleton]
  · obtain ⟨p, rfl⟩ | hi := em (∃ p : Occurrence F, p.var = v)
    · have := h.partner_variable p
      simp [h.inconsistent_flipOn_iff, show p ≠ o from by grind,
        show h.partner p ≠ o from by grind, hv, mem_symmDiff_singleton]
    · grind [mem_defects, mem_symmDiff_singleton, Inconsistent]

/-- A same-constraint two-coordinate flip toggles two different variable defects. -/
theorem defects_flipOn_pair (h : EdgeInstance F) (f : OccurrenceLabeling F Bool)
    {o p : Occurrence F}
    (hc : o.constraint = p.constraint) (hne : o ≠ p) :
    defects (flipOn {o, p} f) = defects f ∆ {o.var, p.var} := by
  rw [flipOn_insert (by simpa using hne), h.defects_flipOn_singleton, h.defects_flipOn_singleton]
  ext v
  grind [h.var_ne_of_constraint_eq hc hne, mem_symmDiff_singleton, mem_symmDiff]

/-- Two-coordinate exchanges preserve the number of defects modulo two. -/
theorem card_defects_flipOn_pair_mod_two (h : EdgeInstance F) (f : OccurrenceLabeling F Bool)
    {o p : Occurrence F} (hne : o ≠ p) :
    (defects (flipOn {o, p} f)).card % 2 = (defects f).card % 2 := by
  have ht (s : Finset V) (v : V) : (s ∆ {v}).card % 2 = (s.card + 1) % 2 := by
    by_cases hv : v ∈ s <;> grind [symmDiff_singleton_eq, card_erase_add_one, card_insert_of_notMem]
  rw [flipOn_insert (by simpa using hne), h.defects_flipOn_singleton, h.defects_flipOn_singleton,
    ht, ← Nat.mod_add_mod, ht, Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right]

/-- Repairing a defect by a two-coordinate move cannot increase the defect count. -/
theorem card_defects_flipOn_pair_le (h : EdgeInstance F) (f : OccurrenceLabeling F Bool)
    {o p : Occurrence F} (hne : o ≠ p)
    (ho : Inconsistent f o.var) :
    (defects (flipOn {o, p} f)).card ≤ (defects f).card := by
  rw [flipOn_insert (by simpa using hne), h.defects_flipOn_singleton, h.defects_flipOn_singleton,
    symmDiff_right_comm, symmDiff_singleton_eq (defects f), ite_eq_left (mem_defects.mpr ho)]
  grind [card_erase_add_one (mem_defects.mpr ho),
    card_symmDiff_singleton_le ((defects f).erase o.var) p.var]

/-- Each constraint relation, on its actual ordered argument positions, is an even delta-matroid.
Common parity may be odd and may differ between constraints. -/
@[expose] def EvenConstraints (sem : Rel → List Bool → Bool) (F : CSP Rel V) : Prop :=
  ∀ i : Fin F.length,
    IsEvenDeltaMatroid {t : Fin F[i].scope.length → Bool | sem F[i].rel (List.ofFn t) = true}

omit [DecidableEq V] in
/-- A two-coordinate move in one constraint preserves validity exactly when its new tuple does. -/
theorem validLabeling_flipOn_pair {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} (hf : ValidLabeling sem f)
    (i : Fin F.length) (a b : Fin F[i].scope.length)
    (hab : sem F[i].rel (List.ofFn (flipOn {a, b} (fun j => f ⟨i, j⟩))) = true) :
    ValidLabeling sem (flipOn {⟨i, a⟩, ⟨i, b⟩} f) := fun k => by
  obtain rfl | hk := eq_or_ne k i
  · rwa [localTuple, show (fun j => flipOn {⟨k, a⟩, ⟨k, b⟩} f ⟨k, j⟩) =
      flipOn {a, b} (fun j => f ⟨k, j⟩) from funext fun j => by simp [flipOn_apply]]
  · simpa [localTuple, flipOn, hk] using hf k

omit [DecidableEq V] in
/-- Symmetric exchange at the actual constraint position gives a valid global two-bit move. -/
theorem exists_valid_exchange {sem : Rel → List Bool → Bool}
    (hM : EvenConstraints sem F) {f g : OccurrenceLabeling F Bool}
    (hf : ValidLabeling sem f) (hg : ValidLabeling sem g)
    (o : Occurrence F) (ho : f o ≠ g o) :
    ∃ p : Occurrence F, o.constraint = p.constraint ∧ o ≠ p ∧ f p ≠ g p ∧
      ValidLabeling sem (flipOn {o, p} f) := by
  obtain ⟨j, hj, hd, hv⟩ := (hM o.constraint).exchange (hf o.constraint) (hg o.constraint) ho
  exact ⟨⟨o.constraint, j⟩, rfl, by grind, hd, validLabeling_flipOn_pair hf o.constraint o.pos j hv⟩

/-- Observation 30 of [KazdaKolmogorovRolinek2018], printed p. 14: valid labelings have
congruent defect counts modulo two. Local common parities need not be zero. -/
theorem card_defects_mod_two_eq (h : EdgeInstance F) {sem : Rel → List Bool → Bool}
    (hM : EvenConstraints sem F) {f g : OccurrenceLabeling F Bool}
    (hf : ValidLabeling sem f) (hg : ValidLabeling sem g) :
    (defects f).card % 2 = (defects g).card % 2 := by
  obtain rfl | he := eq_or_ne f g
  · rfl
  · obtain ⟨o, ho⟩ := Function.ne_iff.mp he
    obtain ⟨p, _, hne, hp, hv⟩ := exists_valid_exchange hM hf hg o ho
    have := hammingDist_flipOn_pair_add_two hne ho hp
    exact (h.card_defects_flipOn_pair_mod_two f hne).symm.trans (h.card_defects_mod_two_eq hM hv hg)
termination_by hammingDist f g

end EdgeInstance

end Cslib.Logic.PL.CSP
