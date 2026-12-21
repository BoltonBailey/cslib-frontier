/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.Morphism
public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Computability.MyhillNerode

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Set.Finite.List

/-!
# Regularity and effective construction of equality sets

Canonical overflow automata, regularity characterizations, bounded-delay regularity, and the
executable finite-automaton construction (relative to Boolean solvability oracles) for regular
equality sets and generalized equality sets from Harju and Karhumäki
[HarjuKarhumaki1997, Chapter 7, §§5.3–5.4, pp. 471–477].

## Main definitions

* `Cslib.Language.Overflow`, `Cslib.Language.Overflow.ofPair`, `Cslib.Language.Overflow.step`:
  canonical signed overflow words `β(w) = g(w)⁻¹ h(w)` and their partial transition action.
* `Cslib.Language.overflowLanguage`: the language of suffixes completing an overflow state to
  equality with right boundary `(u₂, v₂)`.
* `Cslib.Language.overflowDA`: the (possibly infinite-state) deterministic overflow automaton
  accepting a generalized equality set `E(h, g, u₁, u₂, v₁, v₂)` [HarjuKarhumaki1997, §5.3].
* `Cslib.Language.ActiveOverflow`: the reachable and co-accessible overflow states.
* `Cslib.Language.activeOverflowEquivNonemptyLeftQuotient`: bijection between active overflow
  states and nonempty left quotients of a generalized equality set (a structural proof route
  unifying Harju and Karhumäki's quotient and regularity theorems via Mathlib's Myhill–Nerode
  theorem, rather than the direct DFA-injection argument in [HarjuKarhumaki1997]).
* `Cslib.Language.boundedEqualitySet`: the overflow-bounded equality set `E_k(h, g)`
  [HarjuKarhumaki1997, §5.3, p. 473].
* `Cslib.Language.SolvabilityCondition`, `Cslib.Language.StrongSolvabilityCondition`: Boolean
  oracle structures (`decideLeft`, `decideRight`, `decideGPCP : ... → Bool`, without a Mathlib
  `Computable` constraint) witnessing Harju and Karhumäki's solvability and strong solvability
  (GPCP) conditions [HarjuKarhumaki1997, §5.4, pp. 474–477].
* `Cslib.Language.effectiveGenEqualityDA`, `Cslib.Language.effectiveEqualityZeroDA`,
  `Cslib.Language.effectiveEqualityDA`, `Cslib.Language.effectiveEqualityDAOfStrong`: executable
  Lean finite deterministic automata constructed by breadth-first state discovery relative to the
  supplied Boolean oracle when the equality set is regular [HarjuKarhumaki1997, Theorems 5.8 and
  5.9, Corollary 5.2, pp. 476–477].

## Main results

* `Cslib.Language.language_overflowDA`: `overflowDA` accepts `genEqualitySet h g u₁ u₂ v₁ v₂`.
* `Cslib.Language.leftQuotient_genEqualitySet`,
  `Cslib.Language.leftQuotient_genEqualitySet_disjoint_or_eq`: left quotients of generalized
  equality sets are generalized equality sets and are pairwise disjoint or equal
  [HarjuKarhumaki1997, Lemmas 5.3 and 5.4, p. 475].
* `Cslib.Language.activeOverflowEquivNonemptyLeftQuotient`,
  `Cslib.Language.encard_range_leftQuotient_genEqualitySet`: active overflow states are in
  bijection with nonempty left quotients, and the minimal complete DFA (`Language.toDFA`) has one
  additional state (the empty quotient) if and only if some prefix has no accepting continuation.
* `Cslib.Language.isRegular_genEqualitySet_iff_finite_activeOverflow`,
  `Cslib.Language.isRegular_equalitySet_iff_finite_activeOverflow`: regularity equals finiteness of
  the minimal overflow automaton [HarjuKarhumaki1997, Theorems 5.4 and 5.7, pp. 472, 475], deduced
  here from `encard_range_leftQuotient_genEqualitySet` and Mathlib's Myhill–Nerode theorem.
* `Cslib.Language.isRegular_equalitySet_iff_exists_boundedEqualitySet`: `E(h, g)` is regular iff
  `E(h, g) = E_k(h, g)` for some `k` [HarjuKarhumaki1997, Theorem 5.5, p. 473].
* `Cslib.Language.isRegular_equalitySet_of_hasBoundedDelay`: equality sets of bounded-delay
  morphisms are regular [HarjuKarhumaki1997, Theorem 5.6, p. 473].
* `Cslib.Language.effectiveEqualityDA_language`,
  `Cslib.Language.effectiveEqualityZeroDA_language`,
  `Cslib.Language.effectiveGenEqualityDA_language`,
  `Cslib.Language.effectiveEqualityDAOfStrong_language`: language correctness of the
  oracle-relative finite-automaton constructions [HarjuKarhumaki1997, Theorems 5.8 and 5.9,
  Corollary 5.2, pp. 476–477].

## References

* [T. Harju and J. Karhumäki, *Morphisms*, Handbook of Formal Languages, Vol. 1, Chapter 7,
  §§5.3–5.4, pp. 471–477][HarjuKarhumaki1997]
-/

public section

namespace Cslib.Language

open _root_.Language
open Cslib.ForMathlib.Language.Hom (HasBoundedDelay lift_apply_singleton mem_apply_iff)
open scoped Computability

variable {α β : Type*}

/-! ### Canonical overflow words -/

@[expose] public section OverflowDef

/-- A canonical reduced overflow word in the free group on `β`: either empty (`zero`), positive
nonempty (`left a t` representing `a :: t`), or negative nonempty (`right a t` representing
`(a :: t)⁻¹`) [HarjuKarhumaki1997, §5.3, p. 471]. -/
inductive Overflow (β : Type*) where
  /-- Empty overflow `1`. -/
  | zero : Overflow β
  /-- Positive nonempty overflow `head :: tail`, meaning the first word leads by `head :: tail`. -/
  | left (head : β) (tail : List β) : Overflow β
  /-- Negative nonempty overflow `(head :: tail)⁻¹`, meaning the second word leads by
  `head :: tail`. -/
  | right (head : β) (tail : List β) : Overflow β
  deriving DecidableEq

end OverflowDef

namespace Overflow

/-- The length of an overflow word. -/
@[expose] def length : Overflow β → ℕ
  | .zero => 0
  | .left _ t => t.length + 1
  | .right _ t => t.length + 1

/-- The underlying list of letters of an overflow word (forgetting its sign). -/
@[expose] def toWord : Overflow β → List β
  | .zero => []
  | .left a t => a :: t
  | .right a t => a :: t

@[simp] theorem length_toWord (s : Overflow β) : s.toWord.length = s.length := by
  cases s <;> rfl

/-- Compare two words by stripping their maximal common prefix; returns `none` when they diverge
at a letter. -/
@[expose] def ofPair [DecidableEq β] : List β → List β → Option (Overflow β)
  | [], [] => some .zero
  | a :: x, [] => some (.left a x)
  | [], b :: y => some (.right b y)
  | a :: x, b :: y => if a = b then ofPair x y else none

/-- Advance an overflow state by appending `x` to the first word and `y` to the second word. -/
@[expose] def step [DecidableEq β] : Overflow β → List β → List β → Option (Overflow β)
  | .zero, x, y => ofPair x y
  | .left a t, x, y => ofPair ((a :: t) ++ x) y
  | .right a t, x, y => ofPair x ((a :: t) ++ y)

@[simp] theorem ofPair_append_left [DecidableEq β] (p x y : List β) :
    ofPair (p ++ x) (p ++ y) = ofPair x y := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ofPair, ih]

@[simp] theorem ofPair_self [DecidableEq β] (x : List β) : ofPair x x = some .zero := by
  have h := ofPair_append_left x [] []
  simpa [ofPair] using h

/-- Simultaneous characterization of all four outcomes of `ofPair x y` (equal words, left
residual, right residual, or incomparable prefixes). -/
theorem ofPair_eq_iff [DecidableEq β] {x y : List β} {os : Option (Overflow β)} :
    ofPair x y = os ↔
      match os with
      | none => ¬(x <+: y) ∧ ¬(y <+: x)
      | some .zero => x = y
      | some (.left a t) => x = y ++ (a :: t)
      | some (.right a t) => y = x ++ (a :: t) := by
  induction x generalizing y with
  | nil => cases y <;> rcases os with _ | (_ | ⟨a, t⟩ | ⟨a, t⟩) <;> simp [ofPair]
  | cons c x ih =>
    cases y with
    | nil => rcases os with _ | (_ | ⟨a, t⟩ | ⟨a, t⟩) <;> simp [ofPair]
    | cons b y =>
      by_cases hcb : c = b
      · subst hcb
        rcases os with _ | (_ | ⟨a, t⟩ | ⟨a, t⟩) <;> simpa [ofPair] using ih
      · rcases os with _ | (_ | ⟨a, t⟩ | ⟨a, t⟩) <;> simp [ofPair, hcb, Ne.symm hcb]

theorem ofPair_eq_some_zero_iff [DecidableEq β] {x y : List β} :
    ofPair x y = some .zero ↔ x = y :=
  ofPair_eq_iff

theorem ofPair_eq_some_left_iff [DecidableEq β] {x y : List β} {a : β} {t : List β} :
    ofPair x y = some (.left a t) ↔ x = y ++ (a :: t) :=
  ofPair_eq_iff

theorem ofPair_eq_some_right_iff [DecidableEq β] {x y : List β} {a : β} {t : List β} :
    ofPair x y = some (.right a t) ↔ y = x ++ (a :: t) :=
  ofPair_eq_iff

theorem ofPair_eq_none_iff [DecidableEq β] {x y : List β} :
    ofPair x y = none ↔ ¬(x <+: y) ∧ ¬(y <+: x) :=
  ofPair_eq_iff

theorem ofPair_append [DecidableEq β] (x₀ x₁ y₀ y₁ : List β) :
    ofPair (x₀ ++ x₁) (y₀ ++ y₁) = (ofPair x₀ y₀).bind fun s => step s x₁ y₁ := by
  induction x₀ generalizing y₀ with
  | nil =>
    cases y₀ <;> simp only [ofPair, step, List.nil_append, List.cons_append, Option.bind_some]
  | cons a x₀ ih =>
    cases y₀ with
    | nil => simp only [ofPair, step, List.nil_append, List.cons_append, Option.bind_some]
    | cons b y₀ =>
      by_cases hab : a = b
      · subst hab; simp only [ofPair, List.cons_append, ↓reduceIte, ih]
      · simp only [ofPair, List.cons_append, hab, ↓reduceIte, Option.bind_none]

@[simp] theorem step_nil [DecidableEq β] (s : Overflow β) : step s [] [] = some s := by
  cases s <;> simp [step, ofPair]

theorem step_append [DecidableEq β] (s : Overflow β) (x₀ x₁ y₀ y₁ : List β) :
    step s (x₀ ++ x₁) (y₀ ++ y₁) = (step s x₀ y₀).bind fun s' => step s' x₁ y₁ := by
  cases s with
  | zero => exact ofPair_append x₀ x₁ y₀ y₁
  | left a t =>
    simp only [step, ← List.append_assoc]
    exact ofPair_append ((a :: t) ++ x₀) x₁ y₀ y₁
  | right a t =>
    simp only [step, ← List.append_assoc]
    exact ofPair_append x₀ x₁ ((a :: t) ++ y₀) y₁

theorem step_eq_some_zero_iff [DecidableEq β] {s : Overflow β} {x y : List β} :
    step s x y = some .zero ↔
      match s with
      | .zero => x = y
      | .left a t => (a :: t) ++ x = y
      | .right a t => x = (a :: t) ++ y := by
  cases s <;> simp [step, ofPair_eq_some_zero_iff]

/-- If two overflow states reach `.zero` on the same suffix pair `(x, y)`, they are equal. -/
theorem eq_of_step_eq_some_zero [DecidableEq β] {s₁ s₂ : Overflow β} {x y : List β}
    (h₁ : step s₁ x y = some .zero) (h₂ : step s₂ x y = some .zero) : s₁ = s₂ := by
  have hne : ∀ {a : β} {t u : List β}, (a :: t) ++ u ≠ u := fun h => by
    have := congrArg List.length h
    rw [List.length_append, List.length_cons] at this
    omega
  rw [step_eq_some_zero_iff] at h₁ h₂
  cases s₁ <;> cases s₂ <;> simp only at h₁ h₂
  · rfl
  · exact (hne (h₂.trans h₁.symm)).elim
  · exact (hne (h₂.symm.trans h₁)).elim
  · exact (hne (h₁.trans h₂.symm)).elim
  · cases List.append_cancel_right (h₁.trans h₂.symm); rfl
  · rw [h₂, ← List.append_assoc, List.cons_append] at h₁
    exact (hne h₁).elim
  · exact (hne (h₁.symm.trans h₂)).elim
  · rw [h₁, ← List.append_assoc, List.cons_append] at h₂
    exact (hne h₂).elim
  · cases List.append_cancel_right (h₁.symm.trans h₂); rfl

end Overflow

/-! ### The infinite-state overflow automaton and left quotients (§5.3–§5.4) -/

/-- The (possibly infinite-state) deterministic overflow automaton `A'(h, g)` for a generalized
equality set `E(h, g, u₁, u₂, v₁, v₂)` [HarjuKarhumaki1997, §5.3, pp. 471–472]. -/
@[expose] def overflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    Cslib.Automata.DA.FinAcc (Option (Overflow β)) α where
  tr os a := os.bind fun s => Overflow.step s (h [a]) (g [a])
  start := Overflow.ofPair u₁ v₁
  accept := {os | os.bind (fun s => Overflow.step s u₂ v₂) = some .zero}

theorem mtr_overflowDA_from [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (os : Option (Overflow β)) (w : List α) :
    (overflowDA h g u₁ u₂ v₁ v₂).mtr os w =
      os.bind fun s => Overflow.step s (h w) (g w) := by
  induction w generalizing os with
  | nil =>
    rw [Hom.map_nil, Hom.map_nil]
    change os = os.bind fun s => Overflow.step s [] []
    cases os <;> simp
  | cons a w ih =>
    change (overflowDA h g u₁ u₂ v₁ v₂).mtr
        (os.bind fun s => Overflow.step s (h [a]) (g [a])) w = _
    rw [ih, Option.bind_assoc]
    congr 1; funext s
    rw [Hom.map_cons h a w, Hom.map_cons g a w, Overflow.step_append]

theorem mtr_overflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) (w : List α) :
    (overflowDA h g u₁ u₂ v₁ v₂).mtr (overflowDA h g u₁ u₂ v₁ v₂).start w =
      Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w) := by
  rw [mtr_overflowDA_from, overflowDA]
  exact (Overflow.ofPair_append u₁ (h w) v₁ (g w)).symm

/-- `overflowDA h g u₁ u₂ v₁ v₂` accepts `genEqualitySet h g u₁ u₂ v₁ v₂`
[HarjuKarhumaki1997, §5.3, p. 472]. -/
theorem language_overflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    Cslib.Automata.Acceptor.language (overflowDA h g u₁ u₂ v₁ v₂) =
      genEqualitySet h g u₁ u₂ v₁ v₂ := by
  ext w
  change (overflowDA h g u₁ u₂ v₁ v₂).mtr (overflowDA h g u₁ u₂ v₁ v₂).start w ∈
      (overflowDA h g u₁ u₂ v₁ v₂).accept ↔ _
  rw [mtr_overflowDA]
  change (Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w)).bind
      (fun s => Overflow.step s u₂ v₂) = some .zero ↔ _
  rw [← Overflow.ofPair_append, Overflow.ofPair_eq_some_zero_iff]
  rfl

/-- The language of suffixes `w` that complete an overflow state `s` to equality with right
boundary `(u₂, v₂)` under `(h, g)`. -/
@[expose] def overflowLanguage (h g : Hom α β) (u₂ v₂ : List β) : Overflow β → _root_.Language α
  | .zero => genEqualitySet h g [] u₂ [] v₂
  | .left a t => genEqualitySet h g (a :: t) u₂ [] v₂
  | .right a t => genEqualitySet h g [] u₂ (a :: t) v₂

/-- A suffix `w` belongs to `overflowLanguage h g u₂ v₂ s` iff stepping `s` by
`(h w ++ u₂, g w ++ v₂)` reaches `.zero`. -/
theorem mem_overflowLanguage_iff_step [DecidableEq β] {h g : Hom α β} {u₂ v₂ : List β}
    {s : Overflow β} {w : List α} :
    w ∈ overflowLanguage h g u₂ v₂ s ↔
      Overflow.step s (h w ++ u₂) (g w ++ v₂) = some .zero := by
  cases s <;> simp [overflowLanguage, Overflow.step_eq_some_zero_iff, List.append_assoc]

/-- A common completing suffix forces two overflow states to agree. -/
theorem eq_of_mem_overflowLanguage {h g : Hom α β} {u₂ v₂ : List β}
    {s₁ s₂ : Overflow β} {w : List α}
    (h₁ : w ∈ overflowLanguage h g u₂ v₂ s₁) (h₂ : w ∈ overflowLanguage h g u₂ v₂ s₂) :
    s₁ = s₂ := by
  classical
  exact Overflow.eq_of_step_eq_some_zero
    (mem_overflowLanguage_iff_step.mp h₁) (mem_overflowLanguage_iff_step.mp h₂)

private theorem leftQuotient_genEqualitySet_eq_elim [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (u : List α) :
    (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u =
      (Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u)).elim 0 (overflowLanguage h g u₂ v₂) := by
  ext w
  rw [Language.mem_leftQuotient, mem_genEqualitySet, ← Overflow.ofPair_eq_some_zero_iff]
  have hL : u₁ ++ h (u ++ w) ++ u₂ = (u₁ ++ h u) ++ (h w ++ u₂) := by
    simp [Hom.map_append, List.append_assoc]
  have hR : v₁ ++ g (u ++ w) ++ v₂ = (v₁ ++ g u) ++ (g w ++ v₂) := by
    simp [Hom.map_append, List.append_assoc]
  rw [hL, hR, Overflow.ofPair_append]
  cases Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with
  | none => simp [Language.notMem_zero]
  | some s => simp [mem_overflowLanguage_iff_step]

/-- Every left quotient of a generalized equality set is empty or a generalized equality set
determined by its overflow [HarjuKarhumaki1997, Lemma 5.3, p. 475]. -/
theorem leftQuotient_genEqualitySet [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (u : List α) :
    (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u =
      match Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with
      | none => 0
      | some .zero => genEqualitySet h g [] u₂ [] v₂
      | some (.left a t) => genEqualitySet h g (a :: t) u₂ [] v₂
      | some (.right a t) => genEqualitySet h g [] u₂ (a :: t) v₂ := by
  rw [leftQuotient_genEqualitySet_eq_elim]
  rcases Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | (_ | ⟨a, t⟩ | ⟨a, t⟩) <;> rfl

/-- Two left quotients of a generalized equality set are either disjoint or equal
[HarjuKarhumaki1997, Lemma 5.4, p. 475]. -/
theorem leftQuotient_genEqualitySet_disjoint_or_eq (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (u v : List α) :
    Disjoint ((genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u)
      ((genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient v) ∨
    (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u =
      (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient v := by
  classical
  rw [leftQuotient_genEqualitySet_eq_elim, leftQuotient_genEqualitySet_eq_elim]
  rcases Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | su
  · exact Or.inl disjoint_bot_left
  rcases Overflow.ofPair (u₁ ++ h v) (v₁ ++ g v) with _ | sv
  · exact Or.inl disjoint_bot_right
  simp only [Option.elim_some]
  by_cases hdisj : Disjoint (overflowLanguage h g u₂ v₂ su) (overflowLanguage h g u₂ v₂ sv)
  · exact Or.inl hdisj
  · right
    obtain ⟨w, hwu, hwv⟩ := Set.not_disjoint_iff.mp hdisj
    exact congrArg (overflowLanguage h g u₂ v₂) (eq_of_mem_overflowLanguage hwu hwv)

/-! ### Reachable co-accessible overflows and regularity (Theorems 5.4, 5.5, 5.7) -/

/-- An overflow state is *reachable* from `(u₁, v₁)` if some prefix word `u` produces it. -/
@[expose] def ReachableOverflow [DecidableEq β] (h g : Hom α β) (u₁ v₁ : List β)
    (s : Overflow β) : Prop :=
  ∃ u : List α, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some s

/-- An overflow state is *co-accessible* for `(u₂, v₂)` if some suffix word `w` completes it to
`.zero`. -/
@[expose] def CoaccessibleOverflow [DecidableEq β] (h g : Hom α β) (u₂ v₂ : List β)
    (s : Overflow β) : Prop :=
  ∃ w : List α, Overflow.step s (h w ++ u₂) (g w ++ v₂) = some .zero

/-- The set of reachable and co-accessible overflow states — the states of the trimmed minimal
automaton `A(h, g)` [HarjuKarhumaki1997, §5.3, p. 472]. -/
@[expose] def ActiveOverflow [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    Set (Overflow β) :=
  {s | ReachableOverflow h g u₁ v₁ s ∧ CoaccessibleOverflow h g u₂ v₂ s}

/-- An overflow state is co-accessible iff its completing-suffix language is nonempty. -/
theorem coaccessibleOverflow_iff_nonempty_overflowLanguage [DecidableEq β]
    {h g : Hom α β} {u₂ v₂ : List β} {s : Overflow β} :
    CoaccessibleOverflow h g u₂ v₂ s ↔ (overflowLanguage h g u₂ v₂ s : Set (List α)).Nonempty :=
  exists_congr fun _ => mem_overflowLanguage_iff_step.symm

private theorem coaccessibleOverflow_of_step [DecidableEq β] {h g : Hom α β}
    {u₂ v₂ : List β} {t₀ t : Overflow β} {a : α}
    (hstep : Overflow.step t₀ (h [a]) (g [a]) = some t)
    (hco : CoaccessibleOverflow h g u₂ v₂ t) :
    CoaccessibleOverflow h g u₂ v₂ t₀ := by
  obtain ⟨w, hw⟩ := hco
  refine ⟨a :: w, ?_⟩
  rw [Hom.map_cons h a w, Hom.map_cons g a w, List.append_assoc, List.append_assoc,
    Overflow.step_append, hstep, Option.bind_some]
  exact hw

/-- Every prefix of a word reaching a co-accessible overflow state passes through an active
overflow state. -/
theorem activeOverflow_of_prefix [DecidableEq β] {h g : Hom α β} {u₁ u₂ v₁ v₂ : List β}
    {w u : List α} {s : Overflow β} (hu : u <+: w)
    (hw : Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w) = some s)
    (hco : CoaccessibleOverflow h g u₂ v₂ s) :
    ∃ t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t := by
  obtain ⟨v, rfl⟩ := hu
  rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
    Overflow.ofPair_append] at hw
  rcases hu' : Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | t
  · simp [hu'] at hw
  · rw [hu', Option.bind_some] at hw
    obtain ⟨z, hz⟩ := hco
    refine ⟨t, ⟨⟨u, hu'⟩, ⟨v ++ z, ?_⟩⟩, rfl⟩
    rw [Hom.map_append, Hom.map_append, List.append_assoc, List.append_assoc,
      Overflow.step_append, hw, Option.bind_some]
    exact hz

private theorem activeOverflow_of_mem_leftQuotient [DecidableEq β] {h g : Hom α β}
    {u₁ u₂ v₁ v₂ : List β} {u v : List α}
    (hv : v ∈ (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u) :
    ∃ t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t := by
  rcases hu : Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | t
  · rw [leftQuotient_genEqualitySet_eq_elim, hu] at hv
    exact (Language.notMem_zero v hv).elim
  · rw [leftQuotient_genEqualitySet_eq_elim, hu] at hv
    exact ⟨t, ⟨⟨u, hu⟩, ⟨v, mem_overflowLanguage_iff_step.mp hv⟩⟩, rfl⟩

private theorem activeOverflow_of_prefix_mem_genEqualitySet [DecidableEq β] {h g : Hom α β}
    {u₁ u₂ v₁ v₂ : List β} {w u : List α}
    (hw : w ∈ genEqualitySet h g u₁ u₂ v₁ v₂) (hu : u <+: w) :
    ∃ t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t :=
  let ⟨_, hv⟩ := hu
  activeOverflow_of_mem_leftQuotient (hv ▸ hw)

theorem isRegular_equalitySet_iff_equalitySetZero (h g : Hom α β) :
    (equalitySet h g).IsRegular ↔ (equalitySetZero h g).IsRegular := by
  constructor
  · intro hreg
    rw [equalitySetZero_eq_add_one]
    exact hreg.add IsRegular.one
  · intro hreg
    have hEq : equalitySet h g = equalitySetZero h g ⊓ (1 : _root_.Language α)ᶜ := by
      ext w
      change (w ≠ [] ∧ h w = g w) ↔ h w = g w ∧ w ≠ []
      exact and_comm
    rw [hEq]
    exact hreg.inf IsRegular.one.compl

/-- The trimmed overflow automaton on a set `Q` of overflow states (sending transitions outside `Q`
to the dead state `none`). -/
@[expose] def trimmedOverflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)] :
    Cslib.Automata.DA.FinAcc (Option {s // s ∈ Q}) α where
  tr os a := os.bind fun s =>
    match Overflow.step s.val (h [a]) (g [a]) with
    | some s' => if hs' : s' ∈ Q then some ⟨s', hs'⟩ else none
    | none => none
  start :=
    match Overflow.ofPair u₁ v₁ with
    | some s₀ => if hs₀ : s₀ ∈ Q then some ⟨s₀, hs₀⟩ else none
    | none => none
  accept := {os | ∃ s, os = some s ∧ Overflow.step s.val u₂ v₂ = some .zero}

private theorem trimmedOverflowDA_mtr_eq_some_iff [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)] (w : List α)
    (s : Overflow β) :
    ((trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w).map
        Subtype.val = some s ↔
      Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w) = some s ∧
        ∀ u, u <+: w → ∃ t ∈ Q, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    simp only [trimmedOverflowDA, Cslib.FLTS.mtr, List.foldl_nil, Hom.map_nil, List.append_nil]
    rcases h0 : Overflow.ofPair u₁ v₁ with _ | s₀
    · simp
    · by_cases hs₀ : s₀ ∈ Q
      · simp only [hs₀, ↓reduceDIte, Option.map_some, Option.some.injEq]
        refine ⟨fun heq => ⟨heq, fun u hu => ?_⟩, fun ⟨heq, _⟩ => heq⟩
        rw [List.prefix_nil.mp hu]
        exact ⟨s₀, hs₀, by simpa using h0⟩
      · simp only [hs₀, ↓reduceDIte, Option.map_none, reduceCtorEq, false_iff, not_and]
        intro _ hall
        obtain ⟨t, htQ, ht⟩ := hall [] List.nil_prefix
        simp only [Hom.map_nil, List.append_nil, h0, Option.some.injEq] at ht
        exact hs₀ (ht ▸ htQ)
  | append_singleton w a ih =>
    have hstep_mtr :
        (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start (w ++ [a]) =
        (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).tr
          ((trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
            (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w) a := by
      simp [Cslib.FLTS.mtr]
    rw [hstep_mtr]
    constructor
    · intro hmap
      rcases hmtr : (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w with _ | ⟨s₀, hs₀Q⟩
      · rw [hmtr] at hmap
        simp [trimmedOverflowDA] at hmap
      · have ih0 := (ih s₀).mp (by simp [hmtr])
        rw [hmtr] at hmap
        simp only [trimmedOverflowDA, Option.bind_some] at hmap
        rcases hst : Overflow.step s₀ (h [a]) (g [a]) with _ | s₁
        · simp [hst] at hmap
        · rw [hst] at hmap
          by_cases hs₁Q : s₁ ∈ Q
          · simp only [hs₁Q, ↓reduceDIte, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            have hwa : Overflow.ofPair (u₁ ++ h (w ++ [a])) (v₁ ++ g (w ++ [a])) = some s₁ := by
              rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
                Overflow.ofPair_append, ih0.1, Option.bind_some]
              exact hst
            refine ⟨hwa, fun u hu => ?_⟩
            obtain ⟨r, hr⟩ := hu
            cases r using List.reverseRecOn with
            | nil =>
              rw [List.append_nil] at hr
              subst hr
              exact ⟨s₁, hs₁Q, hwa⟩
            | append_singleton r b =>
              rw [← List.append_assoc] at hr
              have hup : u <+: w := ⟨r, (List.append_inj_left' hr rfl).symm ▸ rfl⟩
              exact ih0.2 u hup
          · simp [hs₁Q] at hmap
    · rintro ⟨hwa, hall⟩
      obtain ⟨s₀, hs₀Q, hs₀⟩ := hall w (List.prefix_append _ _)
      have hmtr_some : ((trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w).map Subtype.val = some s₀ :=
        (ih s₀).mpr ⟨hs₀, fun u hu => hall u (hu.trans (List.prefix_append _ _))⟩
      rcases hmtr : (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w with _ | ⟨s', hs'Q⟩
      · simp [hmtr] at hmtr_some
      · simp only [hmtr, Option.map_some, Option.some.injEq] at hmtr_some
        subst hmtr_some
        have hst : Overflow.step s' (h [a]) (g [a]) = some s := by
          rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
            Overflow.ofPair_append, hs₀, Option.bind_some] at hwa
          exact hwa
        obtain ⟨t, htQ, ht⟩ := hall (w ++ [a]) List.prefix_rfl
        rw [hwa, Option.some.injEq] at ht
        have hsQ : s ∈ Q := ht ▸ htQ
        simp [trimmedOverflowDA, hst, hsQ]

theorem language_trimmedOverflowDA_of_subset [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)] :
    Cslib.Automata.Acceptor.language (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q) =
      {w | w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ ∧
        ∀ u, u <+: w → ∃ t ∈ Q, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t} := by
  ext w
  change (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
      (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w ∈
      (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).accept ↔ _
  constructor
  · rintro ⟨s, hs, hacc⟩
    have hm := (trimmedOverflowDA_mtr_eq_some_iff h g u₁ u₂ v₁ v₂ Q w s.val).mp (by simp [hs])
    refine ⟨?_, hm.2⟩
    rw [mem_genEqualitySet, ← Overflow.ofPair_eq_some_zero_iff, Overflow.ofPair_append, hm.1,
      Option.bind_some]
    exact hacc
  · rintro ⟨hw, hall⟩
    obtain ⟨s, -, hs⟩ := hall w List.prefix_rfl
    have hm := (trimmedOverflowDA_mtr_eq_some_iff h g u₁ u₂ v₁ v₂ Q w s).mpr ⟨hs, hall⟩
    rcases hmtr : (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
        (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w with _ | s'
    · simp [hmtr] at hm
    · simp only [hmtr, Option.map_some, Option.some.injEq] at hm
      refine ⟨s', rfl, ?_⟩
      rw [hm]
      have hzero : Overflow.ofPair (u₁ ++ h w ++ u₂) (v₁ ++ g w ++ v₂) = some .zero :=
        Overflow.ofPair_eq_some_zero_iff.mpr hw
      rw [Overflow.ofPair_append, hs, Option.bind_some] at hzero
      exact hzero

theorem language_trimmedOverflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)]
    (hQ : ActiveOverflow h g u₁ u₂ v₁ v₂ ⊆ Q) :
    Cslib.Automata.Acceptor.language (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q) =
      genEqualitySet h g u₁ u₂ v₁ v₂ := by
  rw [language_trimmedOverflowDA_of_subset]
  ext w
  refine ⟨fun h => h.1, fun hw => ⟨hw, fun u hu => ?_⟩⟩
  obtain ⟨t, htAct, ht⟩ := activeOverflow_of_prefix_mem_genEqualitySet hw hu
  exact ⟨t, hQ htAct, ht⟩

private theorem overflowLanguage_mem_nonemptyLeftQuotient [DecidableEq β]
    {h g : Hom α β} {u₁ u₂ v₁ v₂ : List β} {s : Overflow β}
    (hs : s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂) :
    overflowLanguage h g u₂ v₂ s ∈
      Set.range (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient \ {0} := by
  obtain ⟨⟨u, hu⟩, hco⟩ := hs
  refine ⟨⟨u, ?_⟩, (coaccessibleOverflow_iff_nonempty_overflowLanguage.mp hco).ne_empty⟩
  rw [leftQuotient_genEqualitySet_eq_elim, hu]
  rfl

private theorem bijective_overflowLanguage_activeOverflow [DecidableEq β]
    (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    Function.Bijective
      (fun s : ActiveOverflow h g u₁ u₂ v₁ v₂ =>
        (⟨overflowLanguage h g u₂ v₂ s.val,
          overflowLanguage_mem_nonemptyLeftQuotient s.property⟩ :
          ↑(Set.range (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient \ {0}))) := by
  constructor
  · intro s₁ s₂ hEq
    apply Subtype.ext
    have hlang : overflowLanguage h g u₂ v₂ s₁.val = overflowLanguage h g u₂ v₂ s₂.val :=
      congrArg Subtype.val hEq
    obtain ⟨w, hw⟩ := coaccessibleOverflow_iff_nonempty_overflowLanguage.mp s₁.property.2
    exact eq_of_mem_overflowLanguage hw (hlang ▸ hw)
  · rintro ⟨K, ⟨u, rfl⟩, hne⟩
    have hne' : ((genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u : Set (List α)) ≠
        (∅ : Set (List α)) :=
      Set.mem_singleton_iff.not.mp hne
    obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp hne'
    obtain ⟨s, hsAct, hu⟩ := activeOverflow_of_mem_leftQuotient hw
    refine ⟨⟨s, hsAct⟩, Subtype.ext ?_⟩
    dsimp only
    rw [leftQuotient_genEqualitySet_eq_elim, hu]
    rfl

/-- Active overflow states of a generalized equality set `L = E(h, g, u₁, u₂, v₁, v₂)` are in
bijection with its nonempty left quotients `Set.range L.leftQuotient \ {0}`, sending each active
state `s` to its completing-suffix language `overflowLanguage h g u₂ v₂ s`.

This structural identification is a Myhill–Nerode proof route rather than the direct DFA-injection
argument of [HarjuKarhumaki1997, §§5.3–5.4]. -/
noncomputable def activeOverflowEquivNonemptyLeftQuotient [DecidableEq β]
    (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    ActiveOverflow h g u₁ u₂ v₁ v₂ ≃
      ↑(Set.range (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient \ {0}) :=
  Equiv.ofBijective _ (bijective_overflowLanguage_activeOverflow h g u₁ u₂ v₁ v₂)

/-- `activeOverflowEquivNonemptyLeftQuotient` sends an active overflow state `s` to its
completing-suffix language `overflowLanguage h g u₂ v₂ s`. -/
@[simp] theorem activeOverflowEquivNonemptyLeftQuotient_apply [DecidableEq β]
    (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) (s : ActiveOverflow h g u₁ u₂ v₁ v₂) :
    (activeOverflowEquivNonemptyLeftQuotient h g u₁ u₂ v₁ v₂ s).val =
      overflowLanguage h g u₂ v₂ s.val := by
  rfl

private theorem zero_mem_range_leftQuotient_iff {L : _root_.Language α} :
    (0 : _root_.Language α) ∈ Set.range L.leftQuotient ↔
      ∃ u : List α, ∀ w : List α, u ++ w ∉ L := by
  refine ⟨fun ⟨u, hu⟩ => ⟨u, fun w hw => Language.notMem_zero w (hu ▸ hw)⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩
  ext w
  exact ⟨fun hw => (hu w hw).elim, fun hw => (Language.notMem_zero w hw).elim⟩

open Classical in
/-- The minimal complete DFA (`Language.toDFA`) of a generalized equality set has one state per
active overflow state, plus one additional state (the empty left quotient) if and only if some
prefix has no accepting continuation. -/
theorem encard_range_leftQuotient_genEqualitySet [DecidableEq β]
    (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    (Set.range (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient).encard =
      (ActiveOverflow h g u₁ u₂ v₁ v₂).encard +
        if ∃ u : List α, ∀ w : List α, u ++ w ∉ genEqualitySet h g u₁ u₂ v₁ v₂ then 1 else 0 := by
  have hbij : (ActiveOverflow h g u₁ u₂ v₁ v₂).encard =
      (Set.range (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient \ {0}).encard :=
    Set.encard_congr (activeOverflowEquivNonemptyLeftQuotient h g u₁ u₂ v₁ v₂)
  rw [hbij]
  split_ifs with hdead
  · have h0 : (0 : _root_.Language α) ∈
        Set.range (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient :=
      zero_mem_range_leftQuotient_iff.mpr hdead
    rw [← Set.encard_insert_of_notMem (a := 0) (by intro h; exact h.2 rfl),
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0]
  · have h0 : (0 : _root_.Language α) ∉
        Set.range (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient :=
      mt zero_mem_range_leftQuotient_iff.mp hdead
    rw [Set.sdiff_singleton_eq_self h0, add_zero]

private theorem isRegular_of_da_finite {S : Type*} [Finite S]
    (M : Cslib.Automata.DA.FinAcc S α) :
    (Cslib.Automata.Acceptor.language M).IsRegular := by
  let D : DFA α S := ⟨M.tr, M.start, M.accept⟩
  change D.accepts.IsRegular
  rw [Language.isRegular_iff_finite_range_leftQuotient, Language.leftQuotient_accepts]
  exact (Set.finite_range D.acceptsFrom).subset (Set.range_comp_subset_range D.eval D.acceptsFrom)

/-- Regularity of a generalized equality set is equivalent to finiteness of its active overflow
states [HarjuKarhumaki1997, Theorem 5.4, p. 472; Theorem 5.7, p. 475].

Deduced here from `encard_range_leftQuotient_genEqualitySet` (via
`activeOverflowEquivNonemptyLeftQuotient`) and Mathlib's Myhill–Nerode theorem
`Language.isRegular_iff_finite_range_leftQuotient`, avoiding a separate injection into an arbitrary
DFA. -/
theorem isRegular_genEqualitySet_iff_finite_activeOverflow [DecidableEq β]
    (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular ↔
      (ActiveOverflow h g u₁ u₂ v₁ v₂).Finite := by
  rw [Language.isRegular_iff_finite_range_leftQuotient, ← Set.encard_lt_top_iff,
    encard_range_leftQuotient_genEqualitySet, ← Set.encard_lt_top_iff]
  split_ifs
  · rw [ENat.add_lt_top, and_iff_left ENat.one_lt_top]
  · rw [add_zero]

/-- Regularity of `E(h, g)` is equivalent to finiteness of its active overflow states
[HarjuKarhumaki1997, Theorem 5.4, p. 472; Theorem 5.7, p. 475]. -/
theorem isRegular_equalitySet_iff_finite_activeOverflow [DecidableEq β] (h g : Hom α β) :
    (equalitySet h g).IsRegular ↔ (ActiveOverflow h g [] [] [] []).Finite := by
  rw [isRegular_equalitySet_iff_equalitySetZero, ← genEqualitySet_nil,
    isRegular_genEqualitySet_iff_finite_activeOverflow]

/-! ### Overflow-bounded equality sets (Theorem 5.5) -/

/-- The overflow-bounded equality set `E_k(h, g)` consisting of nonempty solutions whose prefix
overflows all have length at most `k` [HarjuKarhumaki1997, §5.3, p. 473]. -/
@[expose] def boundedEqualitySet [DecidableEq β] (h g : Hom α β) (k : ℕ) : _root_.Language α :=
  {w | w ∈ equalitySet h g ∧
    ∀ u, u <+: w → ∃ s, Overflow.ofPair (h u) (g u) = some s ∧ s.length ≤ k}

private theorem finite_overflows_on_finite_alphabet {S : Set β} (hS : S.Finite) (k : ℕ) :
    {s : Overflow β | s.length ≤ k ∧ ∀ b ∈ s.toWord, b ∈ S}.Finite := by
  have : Finite S := hS.to_subtype
  let f : Bool × List S → Overflow β := fun (side, l) =>
    match l with
    | [] => .zero
    | a :: t => if side then .left a.val (t.map Subtype.val) else .right a.val (t.map Subtype.val)
  refine (((Set.finite_univ (α := Bool)).prod (List.finite_length_le S k)).image f).subset ?_
  rintro s ⟨hlen, hmem⟩
  cases s with
  | zero => exact ⟨(false, []), ⟨trivial, Nat.zero_le k⟩, rfl⟩
  | left a t =>
    refine ⟨(true, ⟨a, hmem a List.mem_cons_self⟩ ::
        t.pmap Subtype.mk fun b hb => hmem b (List.mem_cons_of_mem a hb)),
      ⟨trivial, by rw [Set.mem_ofPred_eq, List.length_cons, List.length_pmap]; exact hlen⟩, ?_⟩
    simp only [f, ↓reduceIte, List.map_pmap, List.pmap_eq_map, List.map_id']
  | right a t =>
    refine ⟨(false, ⟨a, hmem a List.mem_cons_self⟩ ::
        t.pmap Subtype.mk fun b hb => hmem b (List.mem_cons_of_mem a hb)),
      ⟨trivial, by rw [Set.mem_ofPred_eq, List.length_cons, List.length_pmap]; exact hlen⟩, ?_⟩
    simp only [f, Bool.false_eq_true, ↓reduceIte, List.map_pmap, List.pmap_eq_map, List.map_id']

private theorem mem_usedLetters_of_ofPair {h g : Hom α β} [DecidableEq β] {u : List α}
    {s : Overflow β} (hs : Overflow.ofPair (h u) (g u) = some s) :
    ∀ b ∈ s.toWord, ∃ a : α, b ∈ h [a] ∨ b ∈ g [a] := by
  intro b hb
  cases s with
  | zero => simp [Overflow.toWord] at hb
  | left c t =>
    rw [Overflow.ofPair_eq_some_left_iff] at hs
    obtain ⟨a, -, ha⟩ := (mem_apply_iff h u b).mp (hs ▸ List.mem_append_right _ hb)
    exact ⟨a, Or.inl ha⟩
  | right c t =>
    rw [Overflow.ofPair_eq_some_right_iff] at hs
    obtain ⟨a, -, ha⟩ := (mem_apply_iff g u b).mp (hs ▸ List.mem_append_right _ hb)
    exact ⟨a, Or.inr ha⟩

/-- For a finite domain alphabet, every overflow-bounded equality set `E_k(h, g)` is regular
[HarjuKarhumaki1997, §5.3, p. 473]. -/
theorem isRegular_boundedEqualitySet [Finite α] [DecidableEq β] (h g : Hom α β) (k : ℕ) :
    (boundedEqualitySet h g k).IsRegular := by
  classical
  let used : Set β := {b | ∃ a : α, b ∈ h [a] ∨ b ∈ g [a]}
  let Q : Set (Overflow β) := {s | s.length ≤ k ∧ ∀ b ∈ s.toWord, b ∈ used}
  have hQfin : Q.Finite := finite_overflows_on_finite_alphabet (finite_usedLetters h g) k
  have : Finite Q := hQfin.to_subtype
  have hreg0 : (Cslib.Automata.Acceptor.language (trimmedOverflowDA h g [] [] [] [] Q)).IsRegular :=
    isRegular_of_da_finite _
  have hEq : boundedEqualitySet h g k =
      Cslib.Automata.Acceptor.language (trimmedOverflowDA h g [] [] [] [] Q) ⊓
        (1 : _root_.Language α)ᶜ := by
    rw [language_trimmedOverflowDA_of_subset]
    ext w
    change (w ≠ [] ∧ h w = g w) ∧
        (∀ u, u <+: w → ∃ s, Overflow.ofPair (h u) (g u) = some s ∧ s.length ≤ k) ↔
      (([] ++ h w ++ [] = [] ++ g w ++ []) ∧
        ∀ u, u <+: w → ∃ t ∈ Q, Overflow.ofPair ([] ++ h u) ([] ++ g u) = some t) ∧ w ≠ []
    simp only [List.nil_append, List.append_nil]
    constructor
    · rintro ⟨⟨hne, heq⟩, hall⟩
      refine ⟨⟨heq, fun u hu => ?_⟩, hne⟩
      obtain ⟨s, hs, hlen⟩ := hall u hu
      exact ⟨s, ⟨hlen, mem_usedLetters_of_ofPair hs⟩, hs⟩
    · rintro ⟨⟨heq, hall⟩, hne⟩
      refine ⟨⟨hne, heq⟩, fun u hu => ?_⟩
      obtain ⟨s, ⟨hlen, -⟩, hs⟩ := hall u hu
      exact ⟨s, hs, hlen⟩
  rw [hEq]
  exact hreg0.inf IsRegular.one.compl

/-- `E(h, g)` is regular if and only if `E(h, g) = E_k(h, g)` for some `k`
[HarjuKarhumaki1997, Theorem 5.5, p. 473]. -/
theorem isRegular_equalitySet_iff_exists_boundedEqualitySet [Finite α] [DecidableEq β]
    (h g : Hom α β) :
    (equalitySet h g).IsRegular ↔ ∃ k : ℕ, equalitySet h g = boundedEqualitySet h g k := by
  constructor
  · intro hreg
    have hfin : (ActiveOverflow h g [] [] [] []).Finite :=
      (isRegular_equalitySet_iff_finite_activeOverflow h g).mp hreg
    let k : ℕ := hfin.toFinset.sup Overflow.length
    refine ⟨k, ?_⟩
    ext w
    refine ⟨fun hw => ⟨hw, fun u hu => ?_⟩, fun hw => hw.1⟩
    obtain ⟨s, hsAct, hs⟩ := activeOverflow_of_prefix_mem_genEqualitySet
      (u₁ := []) (u₂ := []) (v₁ := []) (v₂ := []) (by simpa using hw.2) hu
    exact ⟨s, by simpa using hs, Finset.le_sup (f := Overflow.length) (hfin.mem_toFinset.mpr hsAct)⟩
  · rintro ⟨k, hk⟩
    rw [hk]
    exact isRegular_boundedEqualitySet h g k

/-- Boundary witness: when both domain and target alphabets are infinite, `E(h, g) = E_1(h, g)`
need not be regular, showing `[Finite α]` in Theorem 5.5 is essential. -/
private example :
    ∃ (h g : Hom (ℕ × Bool) (ℕ ⊕ Bool)),
      equalitySet h g = boundedEqualitySet h g 1 ∧ ¬(equalitySet h g).IsRegular := by
  let h : Hom (ℕ × Bool) (ℕ ⊕ Bool) := Hom.lift fun p =>
    if p.snd then [Sum.inr true] else [Sum.inr false, Sum.inl p.fst]
  let g : Hom (ℕ × Bool) (ℕ ⊕ Bool) := Hom.lift fun p =>
    if p.snd then [Sum.inl p.fst, Sum.inr true] else [Sum.inr false]
  have hnotreg : ¬(equalitySet h g).IsRegular := fun hreg => by
    have hfin := (isRegular_equalitySet_iff_finite_activeOverflow h g).mp hreg
    have : Finite (ActiveOverflow h g [] [] [] []) := hfin.to_subtype
    let f : ℕ → ActiveOverflow h g [] [] [] [] := fun n =>
      ⟨.left (Sum.inl n) [],
        ⟨[(n, false)], by simp [h, g, Overflow.ofPair]⟩,
        ⟨[(n, true)], by simp [h, g, Overflow.step]⟩⟩
    have hinj : Function.Injective f := fun _ _ hmn => by
      simpa [f] using congrArg Subtype.val hmn
    have : Finite ℕ := Finite.of_injective f hinj
    exact not_finite ℕ
  have hh : ∀ p : ℕ × Bool, ∀ t, h (p :: t) =
      (if p.snd then [Sum.inr true] else [Sum.inr false, Sum.inl p.fst]) ++ h t := fun p t => by
    rw [Hom.map_cons, lift_apply_singleton]
  have hg : ∀ p : ℕ × Bool, ∀ t, g (p :: t) =
      (if p.snd then [Sum.inl p.fst, Sum.inr true] else [Sum.inr false]) ++ g t := fun p t => by
    rw [Hom.map_cons, lift_apply_singleton]
  have hbound : ∀ k (w : List (ℕ × Bool)), w.length ≤ k → h w = g w →
      ∀ u, u <+: w → ∃ s, Overflow.ofPair (h u) (g u) = some s ∧ s.length ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro w hlen _ u hu
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      rw [hw0, List.prefix_nil] at hu
      exact ⟨.zero, by simp [hu], Nat.zero_le 1⟩
    | succ k ih =>
      rintro (_ | ⟨⟨n, _ | _⟩, w⟩) hlen hw u hu
      · exact ⟨.zero, by simp [List.prefix_nil.mp hu], Nat.zero_le 1⟩
      · rcases w with _ | ⟨⟨m, _ | _⟩, w⟩
        · simp [hh, hg] at hw
        · simp [hh, hg] at hw
        · simp only [hh, hg, ↓reduceIte, Bool.false_eq_true, List.cons_append,
            List.nil_append, List.cons.injEq, Sum.inl.injEq, true_and] at hw
          rcases hw with ⟨rfl, hw'⟩
          rcases u with _ | ⟨p₁, _ | ⟨p₂, u₂⟩⟩
          · exact ⟨.zero, by simp, Nat.zero_le 1⟩
          · rcases List.cons_prefix_cons.mp hu with ⟨rfl, -⟩
            exact ⟨.left (Sum.inl n) [], by simp [hh, hg, Overflow.ofPair], le_rfl⟩
          · rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu₁⟩
            rcases List.cons_prefix_cons.mp hu₁ with ⟨rfl, hu₂⟩
            have hdrop : Overflow.ofPair (h ((n, false) :: (n, true) :: u₂))
                (g ((n, false) :: (n, true) :: u₂)) = Overflow.ofPair (h u₂) (g u₂) := by
              simp [hh, hg, Overflow.ofPair]
            rw [hdrop]
            exact ih w (by simp at hlen; omega) hw' u₂ hu₂
      · simp [hh, hg] at hw
  refine ⟨h, g, ?_, hnotreg⟩
  ext w
  exact ⟨fun hw => ⟨hw, hbound w.length w le_rfl hw.2⟩, fun hw => hw.1⟩

/-! ### Bounded-delay morphisms have regular equality sets (Theorem 5.6) -/

private def IsCritical [DecidableEq β] (h g : Hom α β) (s : Overflow β) : Prop :=
  s = .zero ∨
    ∃ a b : α, a ≠ b ∧
      (∃ s₁, Overflow.step s (h [a]) (g [a]) = some s₁ ∧ CoaccessibleOverflow h g [] [] s₁) ∧
      (∃ s₂, Overflow.step s (h [b]) (g [b]) = some s₂ ∧ CoaccessibleOverflow h g [] [] s₂)

private theorem critical_left_length_lt {h g : Hom α β} {p M : ℕ}
    (hg : HasBoundedDelay g p) (hM : ∀ a : α, (g [a]).length ≤ M)
    {z : List β} (hz_ne : z ≠ [])
    {a b : α} (hab : a ≠ b) {w₁ w₂ : List α}
    (h₁ : z ++ h (a :: w₁) = g (a :: w₁)) (h₂ : z ++ h (b :: w₂) = g (b :: w₂)) :
    z.length < (p + 2) * M := by
  classical
  by_contra hge
  push Not at hge
  have hMpos : 0 < M := by
    by_contra hM0
    have hMzero : M = 0 := by omega
    have hg0 : (g (a :: w₁)).length = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hMzero] using Hom.length_apply_le_mul hM (a :: w₁))
    have hlen1 := congrArg List.length h₁
    rw [List.length_append, hg0] at hlen1
    have := List.length_pos_iff.mpr hz_ne
    omega
  have extractPrefix : ∀ (c : α) (w : List α), z ++ h (c :: w) = g (c :: w) →
      ∃ u : List α, g (c :: u) <+: z ∧ p ≤ u.length := by
    intro c w hcw
    have hpref_all : ∀ k ≤ w.length, g (c :: w.take k) <+: g (c :: w) := fun k _ =>
      ⟨g (w.drop k), by rw [← Hom.map_append, List.cons_append, List.take_append_drop]⟩
    have hz_pref : z <+: g (c :: w) := ⟨h (c :: w), hcw⟩
    have h0 : g (c :: w.take 0) <+: z := by
      rcases List.prefix_or_prefix_of_prefix (hpref_all 0 (Nat.zero_le _)) hz_pref with hok | hbig
      · exact hok
      · have hle := hbig.length_le
        have hcM := hM c
        simp only [List.take_zero] at hle
        nlinarith
    let S : Finset ℕ := (Finset.range (w.length + 1)).filter fun k => g (c :: w.take k) <+: z
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), h0⟩⟩
    let k := S.max' hSne
    have hk_mem : k ∈ S := Finset.max'_mem S hSne
    have hk_le : k ≤ w.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
    have hk_pref : g (c :: w.take k) <+: z := (Finset.mem_filter.mp hk_mem).2
    have hglen : (p + 1) * M ≤ (g (c :: w.take k)).length := by
      by_cases hkend : k = w.length
      · rw [hkend, List.take_length] at hk_pref ⊢
        have hlen_ge : z.length ≤ (g (c :: w)).length := hz_pref.length_le
        nlinarith
      · have hk1_not : ¬(g (c :: w.take (k + 1)) <+: z) := fun hbad => by
          have := Finset.le_max' S (k + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad⟩)
          omega
        have hz_lt : z.length < (g (c :: w.take (k + 1))).length := by
          rcases List.prefix_or_prefix_of_prefix (hpref_all (k + 1) (by omega)) hz_pref with h1 | h2
          · exact absurd h1 hk1_not
          · by_contra hle
            exact hk1_not (by
              rw [List.prefix_iff_eq_take.mp h2, le_antisymm h2.length_le (by omega),
                List.take_length])
        have hstep : (g (c :: w.take (k + 1))).length ≤ (g (c :: w.take k)).length + M := by
          rw [List.take_succ_eq_append_getElem (by omega), ← List.cons_append, Hom.map_append,
            List.length_append]
          exact Nat.add_le_add_left (hM _) _
        nlinarith
    have hbound : (g (c :: w.take k)).length ≤ ((w.take k).length + 1) * M := by
      simpa [List.length_cons] using Hom.length_apply_le_mul hM (c :: w.take k)
    refine ⟨w.take k, hk_pref, ?_⟩
    have : p + 1 ≤ (w.take k).length + 1 := Nat.le_of_mul_le_mul_right (le_trans hglen hbound) hMpos
    omega
  obtain ⟨u₁, hu₁_pref, hu₁_len⟩ := extractPrefix a w₁ h₁
  obtain ⟨u₂, hu₂_pref, hu₂_len⟩ := extractPrefix b w₂ h₂
  rcases List.prefix_or_prefix_of_prefix hu₁_pref hu₂_pref with h12 | h21
  · exact hab (hg a b u₁ u₂ hu₁_len h12)
  · exact hab (hg b a u₂ u₁ hu₂_len h21).symm

/-- For bounded-delay morphisms over a finite alphabet, only finitely many active overflow states
are critical (branching or `.zero`). -/
private theorem finite_critical_activeOverflow [Finite α] [DecidableEq β]
    {h g : Hom α β} {p q : ℕ} (hh : HasBoundedDelay h p) (hg : HasBoundedDelay g q) :
    {s | s ∈ ActiveOverflow h g [] [] [] [] ∧ IsCritical h g s}.Finite := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let M : ℕ := Finset.univ.sup fun a : α => max (h [a]).length (g [a]).length
  have hM : ∀ a : α, (h [a]).length ≤ M ∧ (g [a]).length ≤ M := fun a =>
    max_le_iff.mp (Finset.le_sup (f := fun a : α => max (h [a]).length (g [a]).length)
      (Finset.mem_univ a))
  refine (finite_overflows_on_finite_alphabet (finite_usedLetters h g)
    ((max p q + 2) * M)).subset fun s ⟨⟨⟨u, hu⟩, _⟩, hcrit⟩ =>
    ⟨?_, mem_usedLetters_of_ofPair (by simpa using hu)⟩
  rcases hcrit with rfl | ⟨a, b, hab, ⟨s₁, hs₁, ⟨w₁, hw₁⟩⟩, ⟨s₂, hs₂, ⟨w₂, hw₂⟩⟩⟩
  · exact Nat.zero_le _
  · have h1 : Overflow.step s (h (a :: w₁)) (g (a :: w₁)) = some .zero := by
      rw [Hom.map_cons h, Hom.map_cons g, Overflow.step_append, hs₁, Option.bind_some]
      simpa using hw₁
    have h2 : Overflow.step s (h (b :: w₂)) (g (b :: w₂)) = some .zero := by
      rw [Hom.map_cons h, Hom.map_cons g, Overflow.step_append, hs₂, Option.bind_some]
      simpa using hw₂
    cases s with
    | zero => exact Nat.zero_le _
    | left c t =>
      rw [Overflow.step_eq_some_zero_iff] at h1 h2
      exact Nat.le_of_lt (critical_left_length_lt (hg.mono (le_max_right p q))
        (fun x => (hM x).2) (List.cons_ne_nil c t) hab h1 h2)
    | right c t =>
      rw [Overflow.step_eq_some_zero_iff] at h1 h2
      exact Nat.le_of_lt (critical_left_length_lt (hh.mono (le_max_left p q))
        (fun x => (hM x).1) (List.cons_ne_nil c t) hab h1.symm h2.symm)

/-- Along a non-critical active path from `s₁`, every word `y` must be a strict prefix of any
completing suffix `w₀` of `s₁`. -/
private theorem prefix_of_noncritical_path [DecidableEq β] {h g : Hom α β} :
    ∀ {y w₀ : List α} {s₁ : Overflow β},
      Overflow.step s₁ (h w₀) (g w₀) = some .zero →
      (∀ u, u <+: y → ∃ t, Overflow.step s₁ (h u) (g u) = some t ∧
        CoaccessibleOverflow h g [] [] t ∧ ¬IsCritical h g t) →
      y.length < w₀.length ∧ y = w₀.take y.length
  | [], w₀, s₁, hw₀, hy => by
    obtain ⟨t, ht, -, hnc⟩ := hy [] List.nil_prefix
    rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at ht
    subst ht
    cases w₀ with
    | nil =>
      rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at hw₀
      exact absurd (Or.inl hw₀) hnc
    | cons _ _ => exact ⟨Nat.succ_pos _, rfl⟩
  | a :: y, w₀, s₁, hw₀, hy => by
    obtain ⟨t₀, ht₀, -, hnc₀⟩ := hy [] List.nil_prefix
    rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at ht₀
    subst ht₀
    cases w₀ with
    | nil =>
      rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at hw₀
      exact absurd (Or.inl hw₀) hnc₀
    | cons b w' =>
      obtain ⟨t₁, ht₁, ht₁_co, -⟩ := hy [a] ⟨y, rfl⟩
      rw [Hom.map_cons h b w', Hom.map_cons g b w', Overflow.step_append] at hw₀
      rcases hb : Overflow.step s₁ (h [b]) (g [b]) with _ | t₂
      · simp [hb] at hw₀
      · rw [hb, Option.bind_some] at hw₀
        have hab : a = b := by
          by_contra hne
          exact hnc₀ (Or.inr ⟨a, b, hne, ⟨t₁, ht₁, ht₁_co⟩, ⟨t₂, hb, w', by simpa using hw₀⟩⟩)
        subst hab
        have ht12 : t₁ = t₂ := Option.some.inj (ht₁.symm.trans hb)
        subst ht12
        obtain ⟨hlt, htake⟩ := prefix_of_noncritical_path hw₀ fun u hu => by
          obtain ⟨t, ht, hco, hnc⟩ := hy (a :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
          rw [Hom.map_cons h a u, Hom.map_cons g a u, Overflow.step_append, ht₁,
            Option.bind_some] at ht
          exact ⟨t, ht, hco, hnc⟩
        exact ⟨Nat.succ_lt_succ hlt, by rw [List.length_cons, List.take_succ_cons, ← htake]⟩

/-- Equality sets of bounded-delay morphisms are regular
[HarjuKarhumaki1997, Theorem 5.6, p. 473]. -/
theorem isRegular_equalitySet_of_hasBoundedDelay [Finite α] {h g : Hom α β} {p q : ℕ}
    (hh : HasBoundedDelay h p) (hg : HasBoundedDelay g q) :
    (equalitySet h g).IsRegular := by
  classical
  rw [isRegular_equalitySet_iff_finite_activeOverflow]
  let Crit : Set (Overflow β) := {s | s ∈ ActiveOverflow h g [] [] [] [] ∧ IsCritical h g s}
  have hCrit_fin : Crit.Finite := finite_critical_activeOverflow hh hg
  let trace (p : Crit × α) : Set (Overflow β) :=
    match Overflow.step p.fst.val (h [p.snd]) (g [p.snd]) with
    | none => ∅
    | some s₁ =>
      if hco : CoaccessibleOverflow h g [] [] s₁ then
        {t | ∃ k ≤ (Classical.choose hco).length,
          Overflow.step s₁ (h ((Classical.choose hco).take k))
            (g ((Classical.choose hco).take k)) = some t}
      else ∅
  have htrace_fin : ∀ p : Crit × α, (trace p).Finite := fun ⟨u, a⟩ => by
    dsimp only [trace]
    cases Overflow.step u.val (h [a]) (g [a]) with
    | none => exact Set.finite_empty
    | some s₁ =>
      dsimp only
      split_ifs with hco
      · exact ((Set.finite_Iic (Classical.choose hco).length).image
          (fun k => Overflow.step s₁ (h ((Classical.choose hco).take k))
            (g ((Classical.choose hco).take k)))).preimage (Option.some_injective _).injOn
      · exact Set.finite_empty
  have : Finite Crit := hCrit_fin.to_subtype
  refine (hCrit_fin.union (Set.finite_iUnion htrace_fin)).subset fun s ⟨⟨x, hx⟩, hsco⟩ => ?_
  have hpref : ∀ i ≤ x.length, ∃ t ∈ ActiveOverflow h g [] [] [] [],
      Overflow.ofPair (h (x.take i)) (g (x.take i)) = some t := fun i _ => by
    simpa using activeOverflow_of_prefix (List.take_prefix i x) hx hsco
  let I : Finset ℕ := (Finset.range (x.length + 1)).filter fun i =>
    ∃ t, Overflow.ofPair (h (x.take i)) (g (x.take i)) = some t ∧ IsCritical h g t
  have hIne : I.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), .zero, by simp, Or.inl rfl⟩⟩
  set i := I.max' hIne
  have hi_mem := Finset.max'_mem I hIne
  have hi_le : i ≤ x.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  obtain ⟨u, hu_act, hu_ofPair⟩ := hpref i hi_le
  have hu_crit : IsCritical h g u := by
    obtain ⟨u', hu', hcr⟩ := (Finset.mem_filter.mp hi_mem).2
    exact Option.some.inj (hu'.symm.trans hu_ofPair) ▸ hcr
  by_cases hi_end : i = x.length
  · rw [hi_end, List.take_length] at hu_ofPair
    exact Or.inl (Option.some.inj (hu_ofPair.symm.trans (by simpa using hx)) ▸ ⟨hu_act, hu_crit⟩)
  · right
    have hi_lt : i < x.length := by omega
    let y : List α := x.drop (i + 1)
    obtain ⟨s₁, hs₁_act, hs₁_ofPair⟩ := hpref (i + 1) (by omega)
    have hs₁_step : Overflow.step u (h [x[i]'hi_lt]) (g [x[i]'hi_lt]) = some s₁ := by
      rwa [List.take_succ_eq_append_getElem hi_lt, Hom.map_append, Hom.map_append,
        Overflow.ofPair_append, hu_ofPair, Option.bind_some] at hs₁_ofPair
    have hs₁_y : Overflow.step s₁ (h y) (g y) = some s := by
      have hx' : Overflow.ofPair (h (x.take (i + 1)) ++ h y) (g (x.take (i + 1)) ++ g y) =
          some s := by
        rw [← Hom.map_append, ← Hom.map_append, List.take_append_drop]; simpa using hx
      rwa [Overflow.ofPair_append, hs₁_ofPair, Option.bind_some] at hx'
    refine Set.mem_iUnion.mpr ⟨(⟨u, hu_act, hu_crit⟩, x[i]'hi_lt), ?_⟩
    simp only [trace, hs₁_step, hs₁_act.2, ↓reduceDIte]
    have hw₀ : Overflow.step s₁ (h (Classical.choose hs₁_act.2))
        (g (Classical.choose hs₁_act.2)) = some .zero := by
      simpa using Classical.choose_spec hs₁_act.2
    obtain ⟨hy_lt, hy_take⟩ := prefix_of_noncritical_path (y := y) hw₀ fun v hv => by
      have hlen : i + 1 + v.length ≤ x.length := by
        have := hv.length_le; simp only [y, List.length_drop] at this; omega
      obtain ⟨t, ht_act, ht_ofPair⟩ := hpref (i + 1 + v.length) hlen
      have ht_step : Overflow.step s₁ (h v) (g v) = some t := by
        rwa [List.take_add, ← List.prefix_iff_eq_take.mp hv, Hom.map_append, Hom.map_append,
          Overflow.ofPair_append, hs₁_ofPair, Option.bind_some] at ht_ofPair
      refine ⟨t, ht_step, ht_act.2, fun hcr => ?_⟩
      have := Finset.le_max' I (i + 1 + v.length)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), t, ht_ofPair, hcr⟩)
      omega
    exact ⟨y.length, Nat.le_of_lt hy_lt, hy_take ▸ hs₁_y⟩

/-! ### Effective construction of regular equality sets (§5.4) -/

/-- A Boolean oracle structure witnessing Harju and Karhumäki's *solvability condition* for a pair
of morphisms `(h, g)` (in a symmetric family `ℱ`, so both `(h, g)` and `(g, h)` satisfy the
condition) [HarjuKarhumaki1997, §5.4, pp. 474–475]. The fields `decideLeft` and `decideRight` are
caller-supplied Boolean decision functions without a Mathlib `Computable` constraint; the
automaton constructions below are executable Lean terms relative to this oracle. -/
structure SolvabilityCondition (h g : Hom α β) where
  /-- Decides whether `∃ w ≠ [], u ++ h w = g w`. -/
  decideLeft : List β → Bool
  /-- Soundness and completeness of `decideLeft`. -/
  decideLeft_iff : ∀ u : List β, decideLeft u = true ↔ ∃ w : List α, w ≠ [] ∧ u ++ h w = g w
  /-- Decides whether `∃ w ≠ [], u ++ g w = h w`. -/
  decideRight : List β → Bool
  /-- Soundness and completeness of `decideRight`. -/
  decideRight_iff : ∀ u : List β, decideRight u = true ↔ ∃ w : List α, w ≠ [] ∧ u ++ g w = h w

/-- A Boolean oracle structure witnessing Harju and Karhumäki's *strong solvability condition* (GPCP
solvability for `(h, g)`) [HarjuKarhumaki1997, §5.4, p. 477]. The field `decideGPCP` is a
caller-supplied Boolean decision function without a Mathlib `Computable` constraint; the
automaton constructions below are executable Lean terms relative to this oracle. -/
structure StrongSolvabilityCondition (h g : Hom α β) where
  /-- Decides whether the generalized equality set `genEqualitySet h g u₁ u₂ v₁ v₂` is nonempty. -/
  decideGPCP : List β → List β → List β → List β → Bool
  /-- Soundness and completeness of `decideGPCP`. -/
  decideGPCP_iff : ∀ u₁ u₂ v₁ v₂ : List β,
    decideGPCP u₁ u₂ v₁ v₂ = true ↔ ∃ w : List α, w ∈ genEqualitySet h g u₁ u₂ v₁ v₂

/-- Strong solvability implies the solvability condition over a finite alphabet
[HarjuKarhumaki1997, Corollary 5.2, p. 476]. -/
@[expose] def StrongSolvabilityCondition.toSolvabilityCondition [Fintype α] {h g : Hom α β}
    (ssc : StrongSolvabilityCondition h g) : SolvabilityCondition h g where
  decideLeft u := decide (∃ a : α, ssc.decideGPCP (u ++ h [a]) [] (g [a]) [] = true)
  decideLeft_iff u := by
    simp only [decide_eq_true_eq, ssc.decideGPCP_iff, mem_genEqualitySet, List.append_nil]
    constructor
    · rintro ⟨a, w, hw⟩
      exact ⟨a :: w, List.cons_ne_nil _ _, by
        rw [Hom.map_cons h a w, Hom.map_cons g a w, ← List.append_assoc]; exact hw⟩
    · rintro ⟨w, hne, hw⟩
      rcases List.exists_cons_of_ne_nil hne with ⟨a, w', rfl⟩
      exact ⟨a, w', by
        rw [Hom.map_cons h a w', Hom.map_cons g a w', ← List.append_assoc] at hw; exact hw⟩
  decideRight u := decide (∃ a : α, ssc.decideGPCP (h [a]) [] (u ++ g [a]) [] = true)
  decideRight_iff u := by
    simp only [decide_eq_true_eq, ssc.decideGPCP_iff, mem_genEqualitySet, List.append_nil]
    constructor
    · rintro ⟨a, w, hw⟩
      exact ⟨a :: w, List.cons_ne_nil _ _, by
        rw [Hom.map_cons g a w, Hom.map_cons h a w, ← List.append_assoc]; exact hw.symm⟩
    · rintro ⟨w, hne, hw⟩
      rcases List.exists_cons_of_ne_nil hne with ⟨a, w', rfl⟩
      exact ⟨a, w', by
        rw [Hom.map_cons g a w', Hom.map_cons h a w', ← List.append_assoc] at hw; exact hw.symm⟩

/-- One breadth-first expansion step of active overflow states [HarjuKarhumaki1997, Theorem 5.8,
Step (2), p. 476]. -/
private def bfsStep [Fintype α] [DecidableEq β] (h g : Hom α β) (coacc : Overflow β → Bool)
    (Q : Finset (Overflow β)) : Finset (Overflow β) :=
  Q ∪ Q.biUnion fun s => Finset.univ.biUnion fun a : α =>
    match Overflow.step s (h [a]) (g [a]) with
    | some s' => if coacc s' then {s'} else ∅
    | none => ∅

private theorem subset_bfsStep [Fintype α] [DecidableEq β] (h g : Hom α β)
    (coacc : Overflow β → Bool) (Q : Finset (Overflow β)) :
    Q ⊆ bfsStep h g coacc Q := Finset.subset_union_left

private theorem bfsStep_subset_active [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    {Q : Finset (Overflow β)} (hQ : ∀ s ∈ Q, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂) :
    ∀ s ∈ bfsStep h g coacc Q, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
  intro s hs
  rw [bfsStep, Finset.mem_union] at hs
  rcases hs with hs | hs
  · exact hQ s hs
  · rw [Finset.mem_biUnion] at hs
    obtain ⟨t, htQ, hs⟩ := hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨a, -, hs⟩ := hs
    rcases hst : Overflow.step t (h [a]) (g [a]) with _ | s'
    · simp [hst] at hs
    · rw [hst] at hs
      by_cases hc : coacc s' = true
      · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hs
        subst hs
        obtain ⟨⟨u, hu⟩, -⟩ := hQ t htQ
        refine ⟨⟨u ++ [a], ?_⟩, (hcoacc s).mp hc⟩
        rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
          Overflow.ofPair_append, hu, Option.bind_some]
        exact hst
      · simp [hc] at hs

private theorem exists_bfs_fixpoint [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    (Q₀ : Finset (Overflow β)) (hQ₀ : ∀ s ∈ Q₀, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) :
    ∃ n : ℕ, ((bfsStep h g coacc)^[n + 1] Q₀).card = ((bfsStep h g coacc)^[n] Q₀).card := by
  have hfin : (ActiveOverflow h g u₁ u₂ v₁ v₂).Finite :=
    (isRegular_genEqualitySet_iff_finite_activeOverflow h g u₁ u₂ v₁ v₂).mp hreg
  have hsub : ∀ n : ℕ, (bfsStep h g coacc)^[n] Q₀ ⊆ hfin.toFinset := by
    intro n
    induction n with
    | zero => intro s hs; exact hfin.mem_toFinset.mpr (hQ₀ s hs)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro s hs
      exact hfin.mem_toFinset.mpr
        (bfsStep_subset_active h g u₁ u₂ v₁ v₂ coacc hcoacc
          (fun t ht => hfin.mem_toFinset.mp (ih ht)) s hs)
  have hmono : ∀ n : ℕ, ((bfsStep h g coacc)^[n] Q₀).card ≤
      ((bfsStep h g coacc)^[n + 1] Q₀).card := fun n => by
    rw [Function.iterate_succ_apply']
    exact Finset.card_le_card (subset_bfsStep h g coacc _)
  have hstrict : ∀ n : ℕ, (∀ m < n, ((bfsStep h g coacc)^[m + 1] Q₀).card ≠
      ((bfsStep h g coacc)^[m] Q₀).card) →
      n ≤ ((bfsStep h g coacc)^[n] Q₀).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hne
      have h1 := ih fun m hm => hne m (Nat.lt_succ_of_lt hm)
      have h2 := hmono n
      have h3 := hne n (Nat.lt_succ_self n)
      omega
  by_contra hall
  push Not at hall
  have hbig := hstrict (hfin.toFinset.card + 1) fun m _ => hall m
  have hle := Finset.card_le_card (hsub (hfin.toFinset.card + 1))
  omega

/-- Executable breadth-first enumeration of all active overflow states of a regular generalized
equality set relative to a Boolean co-accessibility oracle [HarjuKarhumaki1997, §5.4,
pp. 476–477]. -/
private def activeStatesBFS [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) : Finset (Overflow β) :=
  match h0 : Overflow.ofPair u₁ v₁ with
  | none => ∅
  | some s₀ =>
    if hc : coacc s₀ = true then
      let Q₀ : Finset (Overflow β) := {s₀}
      have hQ₀ : ∀ s ∈ Q₀, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := fun s hs => by
        rw [Finset.mem_singleton] at hs
        subst hs
        exact ⟨⟨[], by simpa using h0⟩, (hcoacc s).mp hc⟩
      (bfsStep h g coacc)^[Nat.find (exists_bfs_fixpoint h g u₁ u₂ v₁ v₂ coacc hcoacc Q₀ hQ₀ hreg)]
        Q₀
    else ∅

private theorem mem_activeStatesBFS_iff [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) (s : Overflow β) :
    s ∈ activeStatesBFS h g u₁ u₂ v₁ v₂ coacc hcoacc hreg ↔
      s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
  unfold activeStatesBFS
  split
  · rename_i h0
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨⟨u, hu⟩, -⟩
    rw [Overflow.ofPair_append, h0, Option.bind_none] at hu
    cases hu
  · rename_i s₀ h0
    split_ifs with hc
    · set Q₀ : Finset (Overflow β) := {s₀}
      have hQ₀ : ∀ t ∈ Q₀, t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := fun t ht => by
        rw [Finset.mem_singleton] at ht; subst ht
        exact ⟨⟨[], by simpa using h0⟩, (hcoacc t).mp hc⟩
      set n := Nat.find (exists_bfs_fixpoint h g u₁ u₂ v₁ v₂ coacc hcoacc Q₀ hQ₀ hreg)
      set Q := (bfsStep h g coacc)^[n] Q₀
      have hQ_sub : ∀ t ∈ Q, t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
        have hiter : ∀ k, ∀ t ∈ (bfsStep h g coacc)^[k] Q₀, t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
          intro k
          induction k with
          | zero => exact hQ₀
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact bfsStep_subset_active h g u₁ u₂ v₁ v₂ coacc hcoacc ih
        exact hiter n
      have hfix_card : (bfsStep h g coacc Q).card = Q.card := by
        simpa [Q, n, Function.iterate_succ_apply'] using
          Nat.find_spec (exists_bfs_fixpoint h g u₁ u₂ v₁ v₂ coacc hcoacc Q₀ hQ₀ hreg)
      have hfix : bfsStep h g coacc Q = Q :=
        (Finset.eq_of_subset_of_card_le (subset_bfsStep h g coacc Q) (le_of_eq hfix_card)).symm
      have hs₀Q : s₀ ∈ Q := by
        have hinc : ∀ k, Q₀ ⊆ (bfsStep h g coacc)^[k] Q₀ := fun k => by
          induction k with
          | zero => exact Finset.Subset.rfl
          | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_bfsStep _ _ _ _)
        exact hinc n (Finset.mem_singleton_self s₀)
      have hclosed : ∀ t ∈ Q, ∀ a : α, ∀ t', Overflow.step t (h [a]) (g [a]) = some t' →
          CoaccessibleOverflow h g u₂ v₂ t' → t' ∈ Q := by
        intro t htQ a t' hstep hco
        rw [← hfix, bfsStep, Finset.mem_union]
        right
        refine Finset.mem_biUnion.mpr ⟨t, htQ, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩⟩
        simp [hstep, (hcoacc t').mpr hco]
      refine ⟨hQ_sub s, fun ⟨⟨u, hu⟩, hco⟩ => ?_⟩
      suffices ∀ (u : List α) (t : Overflow β),
          Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t →
          CoaccessibleOverflow h g u₂ v₂ t → t ∈ Q from this u s hu hco
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro t ht _
        simp only [Hom.map_nil, List.append_nil, h0, Option.some.injEq] at ht
        exact ht ▸ hs₀Q
      | append_singleton u a ih =>
        intro t ht htco
        rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
          Overflow.ofPair_append] at ht
        rcases hu' : Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | t₀
        · simp [hu'] at ht
        · rw [hu', Option.bind_some] at ht
          exact hclosed t₀ (ih t₀ hu' (coaccessibleOverflow_of_step ht htco)) a t ht htco
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨⟨u, hu⟩, hco⟩
      obtain ⟨t, ⟨-, ht_co⟩, ht⟩ := activeOverflow_of_prefix (u := []) (List.nil_prefix) hu hco
      simp only [Hom.map_nil, List.append_nil, h0, Option.some.injEq] at ht
      exact hc ((hcoacc s₀).mpr (ht ▸ ht_co))

/-! #### Theorem 5.9: Effective construction for generalized equality sets -/

private def coaccOfStrong {h g : Hom α β} (ssc : StrongSolvabilityCondition h g)
    (u₂ v₂ : List β) : Overflow β → Bool
  | .zero => ssc.decideGPCP [] u₂ [] v₂
  | .left a t => ssc.decideGPCP (a :: t) u₂ [] v₂
  | .right a t => ssc.decideGPCP [] u₂ (a :: t) v₂

private theorem coaccOfStrong_iff [DecidableEq β] {h g : Hom α β}
    (ssc : StrongSolvabilityCondition h g) (u₂ v₂ : List β) (s : Overflow β) :
    coaccOfStrong ssc u₂ v₂ s = true ↔ CoaccessibleOverflow h g u₂ v₂ s := by
  rw [coaccessibleOverflow_iff_nonempty_overflowLanguage]
  cases s <;> exact ssc.decideGPCP_iff _ _ _ _

/-- Finite set of active overflow states for a regular generalized equality set, constructed
executably relative to a `StrongSolvabilityCondition` Boolean oracle [HarjuKarhumaki1997,
Theorem 5.9, p. 477]. -/
def effectiveGenStates [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) : Finset (Overflow β) :=
  activeStatesBFS h g u₁ u₂ v₁ v₂ (coaccOfStrong ssc u₂ v₂) (coaccOfStrong_iff ssc u₂ v₂) hreg

theorem mem_effectiveGenStates_iff [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) (s : Overflow β) :
    s ∈ effectiveGenStates h g ssc u₁ u₂ v₁ v₂ hreg ↔
      s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ :=
  mem_activeStatesBFS_iff h g u₁ u₂ v₁ v₂ (coaccOfStrong ssc u₂ v₂)
    (coaccOfStrong_iff ssc u₂ v₂) hreg s

/-- Finite deterministic automaton accepting a regular generalized equality set
`E(h, g, u₁, u₂, v₁, v₂)`, constructed executably relative to a `StrongSolvabilityCondition`
Boolean oracle [HarjuKarhumaki1997, Theorem 5.9, p. 477]. -/
def effectiveGenEqualityDA [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) :
    Cslib.Automata.DA.FinAcc
      (Option {s // s ∈ (effectiveGenStates h g ssc u₁ u₂ v₁ v₂ hreg : Set (Overflow β))}) α :=
  trimmedOverflowDA h g u₁ u₂ v₁ v₂ (effectiveGenStates h g ssc u₁ u₂ v₁ v₂ hreg : Set (Overflow β))

/-- **Effective construction of regular generalized equality sets** (relative to a Boolean GPCP
oracle) [HarjuKarhumaki1997, Theorem 5.9, p. 477]. -/
theorem effectiveGenEqualityDA_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveGenEqualityDA h g ssc u₁ u₂ v₁ v₂ hreg) =
      genEqualitySet h g u₁ u₂ v₁ v₂ := by
  refine language_trimmedOverflowDA h g u₁ u₂ v₁ v₂ _ fun s hs => ?_
  exact (mem_effectiveGenStates_iff h g ssc u₁ u₂ v₁ v₂ hreg s).mpr hs

/-! #### Theorem 5.8 and Corollary 5.2: Effective construction for equality sets -/

private def coaccOfSolvability {h g : Hom α β} (sc : SolvabilityCondition h g) : Overflow β → Bool
  | .zero => true
  | .left a t => sc.decideLeft (a :: t)
  | .right a t => sc.decideRight (a :: t)

private theorem coaccOfSolvability_iff [DecidableEq β] {h g : Hom α β}
    (sc : SolvabilityCondition h g) (s : Overflow β) :
    coaccOfSolvability sc s = true ↔ CoaccessibleOverflow h g [] [] s := by
  cases s with
  | zero =>
    simp only [coaccOfSolvability, true_iff, CoaccessibleOverflow, Overflow.step_eq_some_zero_iff,
      List.append_nil]
    exact ⟨[], by simp⟩
  | left a t =>
    simp only [coaccOfSolvability, sc.decideLeft_iff, CoaccessibleOverflow,
      Overflow.step_eq_some_zero_iff, List.append_nil]
    refine ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨w, ?_, hw⟩⟩
    rintro rfl
    simp at hw
  | right a t =>
    simp only [coaccOfSolvability, sc.decideRight_iff, CoaccessibleOverflow,
      Overflow.step_eq_some_zero_iff, List.append_nil]
    refine ⟨fun ⟨w, _, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, ?_, hw.symm⟩⟩
    rintro rfl
    simp at hw

/-- Finite set of active overflow states for a regular equality set, constructed executably
relative to a `SolvabilityCondition` Boolean oracle [HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
def effectiveEqualityStates [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) : Finset (Overflow β) :=
  activeStatesBFS h g [] [] [] [] (coaccOfSolvability sc) (coaccOfSolvability_iff sc)
    (by rw [genEqualitySet_nil]; exact (isRegular_equalitySet_iff_equalitySetZero h g).mp hreg)

theorem mem_effectiveEqualityStates_iff [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) (s : Overflow β) :
    s ∈ effectiveEqualityStates h g sc hreg ↔ s ∈ ActiveOverflow h g [] [] [] [] :=
  mem_activeStatesBFS_iff h g [] [] [] [] (coaccOfSolvability sc) (coaccOfSolvability_iff sc) _ s

/-- Finite deterministic automaton accepting `E(h, g) ∪ {1}`, constructed executably relative to a
`SolvabilityCondition` Boolean oracle [HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
def effectiveEqualityZeroDA [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.DA.FinAcc
      (Option {s // s ∈ (effectiveEqualityStates h g sc hreg : Set (Overflow β))}) α :=
  trimmedOverflowDA h g [] [] [] [] (effectiveEqualityStates h g sc hreg : Set (Overflow β))

/-- Correctness of `effectiveEqualityZeroDA`: accepts `E(h, g) ∪ {1}`
[HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
theorem effectiveEqualityZeroDA_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveEqualityZeroDA h g sc hreg) =
      equalitySetZero h g := by
  rw [← genEqualitySet_nil]
  refine language_trimmedOverflowDA h g [] [] [] [] _ fun s hs => ?_
  exact (mem_effectiveEqualityStates_iff h g sc hreg s).mpr hs

/-- Finite deterministic automaton accepting `E(h, g)` (excluding the empty word), constructed
executably relative to a `SolvabilityCondition` Boolean oracle
[HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
def effectiveEqualityDA [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.DA.FinAcc
      (Unit ⊕ Option {s // s ∈ (effectiveEqualityStates h g sc hreg : Set (Overflow β))}) α where
  tr q a :=
    match q with
    | Sum.inl () => Sum.inr ((effectiveEqualityZeroDA h g sc hreg).tr
        (effectiveEqualityZeroDA h g sc hreg).start a)
    | Sum.inr os => Sum.inr ((effectiveEqualityZeroDA h g sc hreg).tr os a)
  start := Sum.inl ()
  accept := {q | ∃ os, q = Sum.inr os ∧ os ∈ (effectiveEqualityZeroDA h g sc hreg).accept}

/-- **Effective construction of regular equality sets** (relative to a Boolean solvability oracle)
[HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
theorem effectiveEqualityDA_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveEqualityDA h g sc hreg) = equalitySet h g := by
  have hmtr_inr :
      ∀ (os : Option {s // s ∈ (effectiveEqualityStates h g sc hreg : Set (Overflow β))})
        (w : List α),
      (effectiveEqualityDA h g sc hreg).mtr (Sum.inr os) w =
        Sum.inr ((effectiveEqualityZeroDA h g sc hreg).mtr os w) := by
    intro os w
    induction w generalizing os with
    | nil => rfl
    | cons a w ih => exact ih _
  ext w
  cases w with
  | nil =>
    simp only [Cslib.Automata.Acceptor.mem_language, mem_equalitySet, ne_eq, not_true_eq_false,
      false_and, iff_false]
    rintro ⟨os, hbad, -⟩
    cases hbad
  | cons a w =>
    have hstep : (effectiveEqualityDA h g sc hreg).mtr (Sum.inl ()) (a :: w) =
        Sum.inr ((effectiveEqualityZeroDA h g sc hreg).mtr
          (effectiveEqualityZeroDA h g sc hreg).start (a :: w)) := by
      change (effectiveEqualityDA h g sc hreg).mtr
          (Sum.inr ((effectiveEqualityZeroDA h g sc hreg).tr
            (effectiveEqualityZeroDA h g sc hreg).start a)) w = _
      exact hmtr_inr _ w
    change (effectiveEqualityDA h g sc hreg).mtr (Sum.inl ()) (a :: w) ∈
        (effectiveEqualityDA h g sc hreg).accept ↔ _
    rw [hstep]
    simp only [effectiveEqualityDA, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_left']
    change (a :: w) ∈ Cslib.Automata.Acceptor.language (effectiveEqualityZeroDA h g sc hreg) ↔ _
    rw [effectiveEqualityZeroDA_language]
    simp [mem_equalitySet, mem_equalitySetZero]

/-- **Corollary 5.2**: relative to a `StrongSolvabilityCondition` Boolean oracle, every regular
equality set `E(h, g)` is recognized by the finite deterministic automaton
`effectiveEqualityDA h g ssc.toSolvabilityCondition hreg`
[HarjuKarhumaki1997, Corollary 5.2, p. 476]. -/
abbrev effectiveEqualityDAOfStrong [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :=
  effectiveEqualityDA h g ssc.toSolvabilityCondition hreg

/-- The automaton produced by `effectiveEqualityDAOfStrong` accepts `equalitySet h g`. -/
theorem effectiveEqualityDAOfStrong_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveEqualityDAOfStrong h g ssc hreg) =
      equalitySet h g :=
  effectiveEqualityDA_language h g ssc.toSolvabilityCondition hreg

/-! ### Checked witnesses -/

/-- Non-vacuity witness for `StrongSolvabilityCondition` and `effectiveEqualityDAOfStrong`:
for the pair of erasing morphisms sending every `Bool` letter to `[]`, generalized equality
nonemptiness reduces to `u₁ ++ u₂ = v₁ ++ v₂`, and the effective DFA accepts `Bool⁺`. -/
private example :
    let h : Hom Bool Bool := Hom.lift fun _ => []
    let ssc : StrongSolvabilityCondition h h :=
      { decideGPCP := fun u₁ u₂ v₁ v₂ => decide (u₁ ++ u₂ = v₁ ++ v₂)
        decideGPCP_iff := fun u₁ u₂ v₁ v₂ => by
          have hh : ∀ w : List Bool, h w = [] := fun w => by
            rw [Hom.apply_eq_flatMap]; simp [h]
          simp [hh] }
    ∃ hreg : (equalitySet h h).IsRegular,
      Cslib.Automata.Acceptor.language (effectiveEqualityDAOfStrong h h ssc hreg) =
        equalitySet h h := by
  intro h ssc
  have hh : ∀ w : List Bool, h w = [] := fun w => by
    rw [Hom.apply_eq_flatMap]; simp [h]
  have hreg : (equalitySet h h).IsRegular := by
    rw [isRegular_equalitySet_iff_finite_activeOverflow]
    refine (Set.finite_singleton Overflow.zero).subset ?_
    rintro s ⟨⟨w, hw⟩, -⟩
    simp only [List.nil_append, hh, Overflow.ofPair, Option.some.injEq] at hw
    exact hw.symm
  exact ⟨hreg, effectiveEqualityDAOfStrong_language h h ssc hreg⟩

/-- Checked instance of [HarjuKarhumaki1997, Example 5.3, p. 472]:
`h(a) = aba, g(a) = a; h(b) = ba, g(b) = bab; h(c) = b, g(c) = ab` has `E(h, g) = (abc ∪ bca)⁺`
with active overflow states `{1, ba, a, b⁻¹, (ab)⁻¹}`. -/
private example :
    let h : Hom (Fin 3) Bool := Hom.lift fun
      | 0 => [false, true, false]
      | 1 => [true, false]
      | 2 => [true]
    let g : Hom (Fin 3) Bool := Hom.lift fun
      | 0 => [false]
      | 1 => [true, false, true]
      | 2 => [false, true]
    ([0, 1, 2] : List (Fin 3)) ∈ equalitySet h g ∧
      ([1, 2, 0] : List (Fin 3)) ∈ equalitySet h g ∧
      ([0, 1] : List (Fin 3)) ∉ equalitySet h g ∧
      Overflow.ofPair (h [0]) (g [0]) = some (.left true [false]) ∧
      Overflow.ofPair (h [0, 1]) (g [0, 1]) = some (.left false []) ∧
      Overflow.ofPair (h [1]) (g [1]) = some (.right true []) ∧
      Overflow.ofPair (h [1, 2]) (g [1, 2]) = some (.right false [true]) := by
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, (fun h => by cases h.2), rfl, rfl, rfl, rfl⟩

/-- Boundary witness (empty language): with mismatched left boundaries `u₁ = [false]` and
`v₁ = [true]`, `ActiveOverflow` is empty (`0` states) while the empty left quotient contributes
one additional state to the minimal complete DFA `Language.toDFA` (`1` state total). -/
private example :
    let h : Hom Bool Bool := Hom.lift fun b => [b]
    genEqualitySet h h [false] [] [true] [] = 0 ∧
      ActiveOverflow h h [false] [] [true] [] = ∅ ∧
      (Set.range (genEqualitySet h h [false] [] [true] []).leftQuotient).encard = 1 := by
  intro h
  have hL : genEqualitySet h h [false] [] [true] [] = 0 := by
    ext w
    simp [mem_genEqualitySet, Language.notMem_zero]
  have hAct : ActiveOverflow h h [false] [] [true] [] = ∅ := by
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨u, hu⟩, -⟩
    simp [Overflow.ofPair] at hu
  refine ⟨hL, hAct, ?_⟩
  rw [encard_range_leftQuotient_genEqualitySet, hAct, Set.encard_empty, zero_add]
  have hdead : ∃ u : List Bool, ∀ w : List Bool, u ++ w ∉ genEqualitySet h h [false] [] [true] [] :=
    ⟨[], fun w => by simp [hL, Language.notMem_zero]⟩
  simp only [hdead, ↓reduceIte]

/-- Boundary witness (universal language): with identical morphisms and empty boundaries,
`ActiveOverflow` is `{.zero}` (`1` state), every prefix has an accepting continuation, and the
minimal complete DFA `Language.toDFA` has no empty quotient (`1` state total). -/
private example :
    let h : Hom Bool Bool := Hom.lift fun b => [b]
    genEqualitySet h h [] [] [] [] = ⊤ ∧
      ActiveOverflow h h [] [] [] [] = {.zero} ∧
      (∃ hs : Overflow.zero ∈ ActiveOverflow h h [] [] [] [],
        (activeOverflowEquivNonemptyLeftQuotient h h [] [] [] [] ⟨.zero, hs⟩).val = ⊤) ∧
      (Set.range (genEqualitySet h h [] [] [] []).leftQuotient).encard = 1 := by
  intro h
  have hL : genEqualitySet h h [] [] [] [] = ⊤ := by
    ext w
    exact ⟨fun _ => trivial, fun _ => by simp⟩
  have hAct : ActiveOverflow h h [] [] [] [] = {.zero} := by
    ext s
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu⟩, -⟩
      simpa using hu.symm
    · rintro rfl
      exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  refine ⟨hL, hAct, ⟨hAct ▸ Set.mem_singleton (Overflow.zero : Overflow Bool), ?_⟩, ?_⟩
  · simp [overflowLanguage, hL]
  · rw [encard_range_leftQuotient_genEqualitySet, hAct, Set.encard_singleton]
    have hlive : ¬∃ u : List Bool, ∀ w : List Bool, u ++ w ∉ genEqualitySet h h [] [] [] [] := by
      push Not
      intro u
      exact ⟨[], by simp⟩
    simp only [hlive, ↓reduceIte, add_zero]

/-- Boundary witness (dead prefix with active state): when `h` maps `true ↦ [false], false ↦ []`
and `g` maps `true ↦ [true], false ↦ []`, `E(h, g, [], [], [], []) = {false}*` has one active
overflow state `{.zero}` and a dead prefix `[true]`, so the empty quotient adds a second state
(`2` states total). -/
private example :
    let h : Hom Bool Bool := Hom.lift fun b => if b then [false] else []
    let g : Hom Bool Bool := Hom.lift fun b => if b then [true] else []
    ActiveOverflow h g [] [] [] [] = {.zero} ∧
      (Set.range (genEqualitySet h g [] [] [] []).leftQuotient).encard = 2 := by
  intro h g
  have hof : ∀ u : List Bool,
      Overflow.ofPair (h u) (g u) = some .zero ∨ Overflow.ofPair (h u) (g u) = none := by
    intro u
    induction u with
    | nil => exact Or.inl rfl
    | cons b u ih =>
      rw [Hom.map_cons h, Hom.map_cons g, lift_apply_singleton, lift_apply_singleton]
      cases b with
      | false => simpa using ih
      | true => exact Or.inr (by simp [Overflow.ofPair])
  have hAct : ActiveOverflow h g [] [] [] [] = {.zero} := by
    ext s
    simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨u, hu⟩, _⟩ => ?_, fun hs => hs ▸ ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩⟩
    rw [List.nil_append, List.nil_append] at hu
    rcases hof u with h0 | hn
    · exact Option.some.inj (hu.symm.trans h0)
    · cases hu.symm.trans hn
  refine ⟨hAct, ?_⟩
  rw [encard_range_leftQuotient_genEqualitySet, hAct, Set.encard_singleton]
  have hdead : ∃ u : List Bool, ∀ w : List Bool, u ++ w ∉ genEqualitySet h g [] [] [] [] :=
    ⟨[true], fun w hw => by
      rw [mem_genEqualitySet, List.nil_append, List.append_nil, List.cons_append,
        Hom.map_cons h, Hom.map_cons g, lift_apply_singleton, lift_apply_singleton] at hw
      exact Bool.false_ne_true (List.cons.inj hw).1⟩
  simp only [hdead, ↓reduceIte]
  norm_num

end Cslib.Language
