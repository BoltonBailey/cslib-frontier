/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.MachineLearning.InductiveInference.Effective
import CslibFrontier.MachineLearning.InductiveInference.FormalLanguages
import CslibFrontier.MachineLearning.InductiveInference.Informant
import CslibFrontier.MachineLearning.InductiveInference.Patterns
import Mathlib.Order.Interval.Finset.Nat

/-! Boundary and concrete checks for inductive inference: telltales, locking sequences, informant
non-vacuity and diagonalization, effective identification with repeated indices vs initial segments,
and pattern-language boundary witnesses (nonerasing, consistency, empty alphabet, canonical
renaming). -/

set_option linter.privateModule false

namespace CslibFrontierTests.InductiveInference

open Set Cslib Cslib.MachineLearning.InductiveInference Pattern

/-! ### Telltales, locking sequences, and informants -/

example : IsTelltale ({{0}, univ} : Set (Set ℕ)) univ {1} :=
  ⟨finite_singleton 1, subset_univ _, fun L' hL' hsub hss => by
    rcases hL' with rfl | rfl
    · have : (1 : ℕ) ∈ ({0} : Set ℕ) := hsub rfl
      simp at this
    · exact hss.ne rfl⟩

example : IsLockingSequence (fun _ : List (Option ℕ) ↦ (univ : Set ℕ)) univ [] :=
  ⟨subset_univ _, fun _ _ ↦ rfl⟩

example : ¬IsLockingSequence (fun _ : List (Option ℕ) ↦ (∅ : Set ℕ)) univ [] := by
  intro ⟨_, hlock⟩
  have h := hlock [] (subset_univ _)
  exact empty_ne_univ h

/-- Every language over `ℕ` has an informant, so informant identification is not vacuous. -/
example (L : Set ℕ) : ∃ i : Informant ℕ, i.IsFor L := by
  classical
  exact ⟨⟨fun n ↦ (n, decide (n ∈ L))⟩, fun x ↦ ⟨x, rfl⟩, fun n ↦ by simp [ωSequence.get_fun]⟩

/-- The uncountable class of all languages over `ℕ` is not identifiable from informant. -/
example : ¬IdentifiableFromInformant (univ : Set (Set ℕ)) := by
  classical
  rintro ⟨φ, hφ⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (List (ℕ × Bool))
  let D : Set ℕ := {n | n ∉ φ (e n)}
  let i : Informant ℕ := ⟨fun n ↦ (n, decide (n ∈ D))⟩
  have hi : i.IsFor D := ⟨fun x ↦ ⟨x, rfl⟩, fun n ↦ by simp [i, ωSequence.get_fun]⟩
  obtain ⟨n, hn⟩ := ((hφ D (mem_univ D)).2 i hi).exists
  obtain ⟨k, hk⟩ := he (i.take n)
  have hmem : k ∈ D ↔ k ∉ φ (e k) := Iff.rfl
  rw [hk, hn] at hmem
  exact iff_not_self hmem

/-! ### Effective identification of indexed families -/

/-- `ℕ` at every even index and `{n | i / 2 ≤ n}` at odd `i`: finite thickness counted by
languages (not indices), so effectively identifiable. -/
example : EffectivelyIdentifiable fun i : ℕ ↦ {n : ℕ | i % 2 = 0 ∨ i / 2 ≤ n} :=
  have hdec : UniformlyDecidable fun i : ℕ ↦ {n : ℕ | i % 2 = 0 ∨ i / 2 ≤ n} :=
    ((ComputablePred.nat_le (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)).to_comp
      (Computable.const 0)).or (ComputablePred.nat_le
        (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).to_comp Computable.snd)).of_eq
      fun _ ↦ by simp
  let ⟨_, hM, h⟩ := exists_computable_identifiesIndex_of_finiteThickness hdec
    fun x ↦ (((finite_Iic x).image fun m : ℕ ↦ {n : ℕ | m ≤ n}).insert univ).subset
      fun _ ⟨⟨i, hi⟩, hx⟩ ↦ by
        subst hi
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · exact .inl (by ext n; simp [h])
        · have hx : i / 2 ≤ x := by simpa [h] using hx
          exact .inr ⟨i / 2, hx, by ext n; simp [h]⟩
  ⟨_, hM.partrec, h⟩

example : {i : ℕ | {n : ℕ | i % 2 = 0 ∨ i / 2 ≤ n} = univ}.Infinite :=
  infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun _ _ h ↦ by simpa using h) fun k ↦ by ext n; simp

/-- `ℕ` together with its initial segments is uniformly decidable but not effectively
identifiable. -/
example : UniformlyDecidable fun i : ℕ ↦ {n : ℕ | i = 0 ∨ n + 1 < i} :=
  ((ComputablePred.nat_le Computable.fst (Computable.const 0)).or
    (ComputablePred.nat_lt (Computable.succ.comp Computable.snd) Computable.fst)).of_eq fun _ ↦ by
      simp

example : ¬EffectivelyIdentifiable fun i : ℕ ↦ {n : ℕ | i = 0 ∨ n + 1 < i} := fun h ↦
  not_identifiable_of_strictMono_iUnion
    (𝓛 := range fun i : ℕ ↦ {n : ℕ | i = 0 ∨ n + 1 < i}) (A := Iio)
    (fun _ _ hab ↦ Iio_ssubset_Iio_iff.mpr hab)
    (fun k ↦ ⟨k + 1, by ext n; simp⟩) ⟨0, by ext n; simp⟩ h.identifiable

/-! ### Pattern languages -/

example : [0] ∉ language ([.inl 0, .inr 0] : Pattern ℕ) := fun h ↦
  absurd (length_le_of_mem_language h) (by decide)

example : [0, 1, 0, 1] ∈ language ([.inr 0, .inr 0] : Pattern ℕ) :=
  ⟨fun _ ↦ [0, 1], by simp, rfl⟩

example : [0, 1] ∉ language ([.inr 0, .inr 0] : Pattern ℕ) := by
  rintro ⟨f, -, hf⟩
  simp only [subst_cons, Sum.elim_inr, subst_nil, List.append_nil] at hf
  rcases h : f 0 with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp only [h] at hf <;> simp at hf
  omega

example (β : Type) : language ([] : Pattern β) = {[]} := by
  ext w
  simp [language, eq_comm]

example : language ([.inr 0] : Pattern Empty) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun w ⟨f, hf, _⟩ ↦ hf 0 List.mem_cons_self ?_
  cases h : f 0 with
  | nil => rfl
  | cons a _ => exact a.elim

example : canonical ([.inr 5, .inl 3, .inr 7, .inr 5] : Pattern ℕ) =
    [.inr 0, .inl 3, .inr 1, .inr 0] := by
  decide

end CslibFrontierTests.InductiveInference
