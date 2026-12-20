/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Dependence
public import CslibFrontier.Computability.Languages.Code.Semaphore

/-!
# Reflective codes and classes that no dependence system defines

A language `K` is *reflective* if `uv ∈ K` implies `vu ∈ K`, that is, if `K` is closed under
rotating its words. A *reflective code* is a reflective language that is a code.

The chapter assumes an alphabet with at least two letters (p. 522). The separations here take
two distinct letters `a ≠ b`; for languages of nonempty words over a one-letter alphabet each
of them fails (on all of `List α`, `{[]}` is p-infix and s-infix but not a semaphore code).

The chapter states the bifix incomparability without witnesses and cites [50] for it; the
witnesses `{a, bab}`, `{a, ba}` and `{a, ab}` are chosen here. The chapter shows that no
dependence system defines the right semaphore codes by noting that a proper subset of a right
semaphore code is not a maximal prefix code; the proof here uses the concrete pair `{a} ⊂ X`
(the one-letter words) instead. For reflective codes the chapter notes that a subset of a
reflective code need not be reflective; the pair `{ab} ⊂ {ab, ba}` witnesses this.

## Main definitions

* `Cslib.Language.IsReflective`: languages closed under `uv ↦ vu`.

## Main results

Following Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 556–558]:

* every reflective code is an infix code (`IsReflective.isInfixFree`), and the inclusion is
  proper (`isInfixFree_not_isReflective`);
* no dependence system defines the reflective codes
  (`setOf_notMem_ne_setOf_isReflective_and_isUniquelyDecodable`), the right semaphore codes
  (`setOf_notMem_ne_setOf_isRightSemaphore`) or the left semaphore codes
  (`setOf_notMem_ne_setOf_isLeftSemaphore`);
* the right semaphore codes are properly contained in the p-infix codes
  (`isPInfix_not_isRightSemaphore`), and dually (`isSInfix_not_isLeftSemaphore`);
* the bifix codes are incomparable with the p-infix and with the s-infix codes
  (`isBiprefix_not_isPInfix_not_isSInfix`, `isPInfix_not_isBiprefix`,
  `isSInfix_not_isBiprefix`).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*} {K : Set (List α)} {a b : α}

/-- A language `K` is *reflective* if `uv ∈ K` implies `vu ∈ K`
[JurgensenKonstantinidis1997, §6, p. 558]. -/
def IsReflective (K : Set (List α)) : Prop :=
  ∀ u v : List α, u ++ v ∈ K → v ++ u ∈ K

/-- Every reflective code is an infix code [JurgensenKonstantinidis1997, §6, p. 558]: if `x` and
`sxt` are codewords, then so are `xts` and `tsx`, and `x · tsx = xts · x` forces `ts = []`. -/
theorem IsReflective.isInfixFree (hK : IsReflective K) (hcode : IsUniquelyDecodable K) :
    IsInfixFree K := by
  rintro x hx _ hy ⟨s, t, rfl⟩
  have h₁ : x ++ (t ++ s) ∈ K := by simpa using hK s (x ++ t) (by simpa using hy)
  have h₂ : t ++ (s ++ x) ∈ K := hK (s ++ x) t hy
  have h := hcode [x, t ++ (s ++ x)] [x ++ (t ++ s), x] (by simp [hx, h₂]) (by simp [hx, h₁])
    (by simp)
  simp_all

/-- The pair `{ab, ba}` is reflective. -/
private theorem isReflective_pair (a b : α) : IsReflective ({[a, b], [b, a]} : Set (List α)) := by
  intro u v h
  have hr : v ++ u ∈ (u ++ v).cyclicPermutations :=
    List.mem_cyclicPermutations_iff.mpr List.isRotated_append.symm
  rcases h with h | h <;> rw [h] at hr <;> simp [List.cyclicPermutations_cons] at hr <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

/-- The reflective codes are properly contained in the infix codes
[JurgensenKonstantinidis1997, §6, p. 558]: `{ab}` is an infix code but not reflective. -/
theorem isInfixFree_not_isReflective (hab : a ≠ b) :
    IsInfixFree ({[a, b]} : Set (List α)) ∧ ¬ IsReflective ({[a, b]} : Set (List α)) := by
  refine ⟨fun x hx y hy _ => hx.trans hy.symm, fun h => ?_⟩
  simpa [hab] using h [a] [b] rfl

/-- No dependence system defines the reflective codes [JurgensenKonstantinidis1997, §6, p. 558]:
the reflective code `{ab, ba}` has the subset `{ab}`, which is not reflective. -/
theorem setOf_notMem_ne_setOf_isReflective_and_isUniquelyDecodable (hab : a ≠ b)
    {D : Set (Set (List α))} (hD : IsDependenceSystem D) :
    {L | L ∉ D} ≠ {L | IsReflective L ∧ IsUniquelyDecodable L} := by
  intro hDL
  have hmem (L : Set (List α)) : L ∉ D ↔ IsReflective L ∧ IsUniquelyDecodable L :=
    Set.ext_iff.mp hDL L
  have hK : ({[a, b], [b, a]} : Set (List α)) ∉ D :=
    (hmem _).mpr ⟨isReflective_pair a b, isUniquelyDecodable_of_length_eq two_pos (by simp)⟩
  have h : ({[a, b]} : Set (List α)) ∉ D := fun h => hK (hD.mem_of_subset h (by simp))
  exact (isInfixFree_not_isReflective hab).2 ((hmem _).mp h).1

/-- The words of length one form a right semaphore code. -/
private theorem isRightSemaphore_length_eq_one : IsRightSemaphore {w : List α | w.length = 1} := by
  refine ⟨by simp, fun x hx y hy hxy => hxy.eq_of_length (hx.trans hy.symm), fun u k hk => ?_⟩
  obtain ⟨c, t, h⟩ := List.exists_cons_of_ne_nil (l := u ++ k) (by
    rintro h
    simp_all)
  exact ⟨[c], rfl, t, h⟩

/-- The words of length one form a left semaphore code. -/
private theorem isLeftSemaphore_length_eq_one : IsLeftSemaphore {w : List α | w.length = 1} := by
  refine ⟨by simp, fun x hx y hy hxy => hxy.eq_of_length (hx.trans hy.symm), fun k u hk => ?_⟩
  obtain ⟨t, c, h⟩ := List.eq_nil_or_concat (k ++ u) |>.resolve_left (by
    rintro h
    simp_all)
  exact ⟨[c], rfl, t, by simpa using h⟩

/-- The right semaphore codes are properly contained in the p-infix codes
[JurgensenKonstantinidis1997, §6, p. 557]: `{a}` is p-infix but not a right semaphore code,
since `ba` ends with a codeword but does not start with one. -/
theorem isPInfix_not_isRightSemaphore (hab : a ≠ b) :
    IsPInfix ({[a]} : Set (List α)) ∧ ¬ IsRightSemaphore ({[a]} : Set (List α)) := by
  refine ⟨fun v hv u₁ u₂ h => ?_, fun ⟨_, _, h⟩ => ?_⟩
  · simp_all [List.append_eq_singleton_iff]
  · obtain ⟨k, hk, x, hx⟩ := h [b] [a] rfl
    rw [Set.mem_singleton_iff.mp hk] at hx
    simp_all

/-- The left semaphore codes are properly contained in the s-infix codes
[JurgensenKonstantinidis1997, §6, p. 557]: `{a}` is s-infix but not a left semaphore code,
since `ab` starts with a codeword but does not end with one. -/
theorem isSInfix_not_isLeftSemaphore (hab : a ≠ b) :
    IsSInfix ({[a]} : Set (List α)) ∧ ¬ IsLeftSemaphore ({[a]} : Set (List α)) := by
  refine ⟨fun v hv u₁ u₂ h => ?_, fun ⟨_, _, h⟩ => ?_⟩
  · simp_all [List.append_eq_singleton_iff]
  · obtain ⟨k, hk, x, hx⟩ := h [a] [b] rfl
    rw [Set.mem_singleton_iff.mp hk] at hx
    have := congrArg List.getLast? hx
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at this
    simp_all

/-- No dependence system defines the right semaphore codes [JurgensenKonstantinidis1997, §6,
p. 557]: the right semaphore code of all one-letter words has the subset `{a}`, which is not a
right semaphore code. -/
theorem setOf_notMem_ne_setOf_isRightSemaphore (hab : a ≠ b) {D : Set (Set (List α))}
    (hD : IsDependenceSystem D) : {L | L ∉ D} ≠ {L | IsRightSemaphore L} := by
  intro hDL
  have hmem (L : Set (List α)) : L ∉ D ↔ IsRightSemaphore L := Set.ext_iff.mp hDL L
  have hK := (hmem _).mpr (isRightSemaphore_length_eq_one (α := α))
  have h : ({[a]} : Set (List α)) ∉ D := fun h => hK (hD.mem_of_subset h (by simp))
  exact (isPInfix_not_isRightSemaphore hab).2 ((hmem _).mp h)

/-- No dependence system defines the left semaphore codes [JurgensenKonstantinidis1997, §6,
p. 557]: the left semaphore code of all one-letter words has the subset `{a}`, which is not a
left semaphore code. -/
theorem setOf_notMem_ne_setOf_isLeftSemaphore (hab : a ≠ b) {D : Set (Set (List α))}
    (hD : IsDependenceSystem D) : {L | L ∉ D} ≠ {L | IsLeftSemaphore L} := by
  intro hDL
  have hmem (L : Set (List α)) : L ∉ D ↔ IsLeftSemaphore L := Set.ext_iff.mp hDL L
  have hK := (hmem _).mpr (isLeftSemaphore_length_eq_one (α := α))
  have h : ({[a]} : Set (List α)) ∉ D := fun h => hK (hD.mem_of_subset h (by simp))
  exact (isSInfix_not_isLeftSemaphore hab).2 ((hmem _).mp h)

/-- The bifix code `{a, bab}` is neither p-infix nor s-infix [JurgensenKonstantinidis1997, §6,
p. 556]. -/
theorem isBiprefix_not_isPInfix_not_isSInfix (hab : a ≠ b) :
    let L : Set (List α) := {[a], [b, a, b]}
    IsBiprefix L ∧ ¬ IsPInfix L ∧ ¬ IsSInfix L := by
  intro L
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) hxy <;> simp_all [List.cons_prefix_cons]
  · rintro x (rfl | rfl) y (rfl | rfl) hxy <;> simp_all [List.suffix_cons_iff]
  · simpa using h [a] (by simp [L]) [b] [b] (by simp [L])
  · simpa using h [a] (by simp [L]) [b] [b] (by simp [L])

/-- The p-infix code `{a, ba}` is not a bifix code [JurgensenKonstantinidis1997, §6, p. 556]. -/
theorem isPInfix_not_isBiprefix (hab : a ≠ b) :
    let L : Set (List α) := {[a], [b, a]}
    IsPInfix L ∧ ¬ IsBiprefix L := by
  intro L
  refine ⟨?_, fun h => ?_⟩
  · rintro v (rfl | rfl) u₁ u₂ (h | h) <;>
      rcases u₁ with _ | ⟨c, u₁⟩ <;> rcases u₂ with _ | ⟨d, u₂⟩ <;>
      simp_all [List.append_eq_singleton_iff]
  · simpa [hab] using h.2 [a] (by simp [L]) [b, a] (by simp [L]) ⟨[b], rfl⟩

/-- The s-infix code `{a, ab}` is not a bifix code [JurgensenKonstantinidis1997, §6, p. 556]. -/
theorem isSInfix_not_isBiprefix (hab : a ≠ b) :
    let L : Set (List α) := {[a], [a, b]}
    IsSInfix L ∧ ¬ IsBiprefix L := by
  intro L
  refine ⟨?_, fun h => ?_⟩
  · rintro v (rfl | rfl) u₁ u₂ (h | h) <;>
      rcases u₁ with _ | ⟨c, u₁⟩ <;> rcases u₂ with _ | ⟨d, u₂⟩ <;>
      simp_all [List.append_eq_singleton_iff]
  · simpa [hab] using h.1 [a] (by simp [L]) [a, b] (by simp [L]) ⟨[b], rfl⟩

end Cslib.Language
