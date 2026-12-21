/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Computability.Languages.LanguageHom
public import Cslib.Computability.Automata.DA.Transducer

import CslibFrontier.Computability.PostCorrespondence.Substitution

/-!
# Free-monoid morphisms and equality sets

Foundational morphism classes, bridges between `Language.Hom` (building on
`CslibFrontier.Computability.Languages.LanguageHom`) and `Cslib.Automata.SequentialTransducer`,
and combinatorial properties of equality sets following Harju and Karhumäki
[HarjuKarhumaki1997, Chapter 7, §§2.1, 3.1, 5.1, 5.4].

## Main definitions

* `Cslib.ForMathlib.Language.Hom.reverse`: reversal of a word morphism.
* `Cslib.ForMathlib.Language.Hom.toSequentialTransducer`: every morphism as a one-state CSLib
  `SequentialTransducer`.
* `Cslib.ForMathlib.Language.Hom.IsPeriodic`, `Cslib.ForMathlib.Language.Hom.HasBoundedDelay`:
  periodic and bounded-delay morphisms
  (alongside `Language.Hom.IsPropagating` from `CslibFrontier.Computability.Languages.LanguageHom`)
  [HarjuKarhumaki1997, §2.1, p. 442].
* `Cslib.Language.equalitySet`, `Cslib.Language.equalitySetZero`,
  `Cslib.Language.genEqualitySet`, `Cslib.Language.equalityBase`: the equality set
  `E(h, g) = {w ≠ [] | h w = g w}`, `E(h, g) ∪ {1}`, the generalized equality set
  `E(h, g, u₁, u₂, v₁, v₂)`, and the minimal-solution base `e(h, g) = E(h, g) \ E(h, g)²`
  [HarjuKarhumaki1997, §§3.1, 5.1, 5.4].

## Main results

* `Cslib.ForMathlib.Language.Hom.HasBoundedDelay.injective`,
  `Cslib.ForMathlib.Language.Hom.HasBoundedDelay.injective_of_isPropagating`,
  `Cslib.ForMathlib.Language.Hom.hasBoundedDelay_zero_iff`: every bounded-delay morphism (over a
  nontrivial alphabet, or when propagating/nonerasing) is injective, and bounded delay `0`
  characterizes prefix morphisms [HarjuKarhumaki1997, §2.1, p. 442].
* `Cslib.Language.exists_binary_equalitySet`,
  `Cslib.Language.exists_binary_equalitySet_of_encodable`: every equality set over a finite domain
  or encodable target alphabet is realized by morphisms into `Bool`
  [HarjuKarhumaki1997, Lemma 3.1, p. 448; Lemma 5.1, p. 468].
* `Cslib.Language.equalitySet_right_cancel`, `Cslib.Language.equalitySet_append_replicate`,
  `Cslib.Language.equalitySet_append_mul`: combinatorial closure laws of equality sets
  [HarjuKarhumaki1997, Lemma 5.2, p. 468].
* `Cslib.Language.isBiprefix_equalityBase`, `Cslib.Language.equalitySetZero_eq_kstar_base`,
  `Cslib.Language.equalityBase_unique_factorization`: the base `e(h, g)` is a biprefix code freely
  generating `E(h, g)` [HarjuKarhumaki1997, Corollary 5.1, p. 468].
* `Cslib.Language.preimage_equalitySet_of_isPropagating`, `Cslib.Language.reverse_equalitySet`,
  and the five non-closure witnesses (`not_equalitySet_union_bool`, `not_equalitySet_mul_bool`,
  `not_equalitySet_compl_nonempty_bool`, `not_equalitySet_image_isPropagating`,
  `not_equalitySet_inter_equalCounts`): closure and non-closure properties of equality sets
  [HarjuKarhumaki1997, Theorem 5.3, p. 470].

## References

* [T. Harju and J. Karhumäki, *Morphisms*, Handbook of Formal Languages, Vol. 1, Chapter 7,
  pp. 439–510][HarjuKarhumaki1997]
-/

public section

open scoped Computability

open _root_.Language (Hom)
open _root_.Language.Hom

namespace Cslib.ForMathlib.Language.Hom

universe v

variable {α β γ : Type*}

@[simp] theorem lift_apply_singleton (f : α → List β) (a : α) : lift f [a] = f a := by
  simp [lift_eq_flatMap]

theorem map_replicate (h : Hom α β) (n : ℕ) (a : α) :
    h (List.replicate n a) = (List.replicate n (h [a])).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, map_cons h a _, ih, List.replicate_succ, List.flatten_cons]

theorem mem_apply_iff (h : Hom α β) (w : List α) (b : β) :
    b ∈ h w ↔ ∃ a ∈ w, b ∈ h [a] := by
  rw [apply_eq_flatMap, List.mem_flatMap]

/-- Reversal of a language homomorphism: sends each letter `a` to `(h [a]).reverse`. -/
@[expose] def reverse (h : Hom α β) : Hom α β :=
  lift fun a => (h [a]).reverse

@[simp] theorem reverse_apply_singleton (h : Hom α β) (a : α) :
    reverse h [a] = (h [a]).reverse :=
  lift_apply_singleton _ a

theorem reverse_apply_reverse (h : Hom α β) (w : List α) :
    reverse h w.reverse = (h w).reverse := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.reverse_cons, map_append, reverse_apply_singleton, ih, map_cons h a w,
      List.reverse_append]

theorem apply_reverse (h : Hom α β) (w : List α) :
    h w.reverse = (reverse h w).reverse := by
  simpa using congrArg List.reverse (reverse_apply_reverse h w.reverse).symm

/-- Every language homomorphism is a one-state CSLib `SequentialTransducer`. -/
@[expose] def toSequentialTransducer (h : Hom α β) :
    Cslib.Automata.SequentialTransducer Unit α β where
  tr _ _ := ()
  start := ()
  emit _ a := h [a]

@[simp] theorem eval_toSequentialTransducer (h : Hom α β) (w : List α) :
    (toSequentialTransducer h).eval w = h w := by
  induction w with
  | nil => exact (map_nil h).symm
  | cons a w ih =>
    change h [a] ++ (toSequentialTransducer h).eval w = h (a :: w)
    rw [ih, map_cons h a w]

theorem translates_toSequentialTransducer_iff {α β : Type v} (h : Hom α β) (w : List α)
    (y : List β) :
    Cslib.Automata.Transducer.Translates (toSequentialTransducer h) w y ↔ h w = y :=
  eval_toSequentialTransducer h w ▸ Iff.rfl

/-! ### Morphism classes -/

/-- A morphism is *periodic* if there is a word `u` such that every letter image belongs to `u∗`
[HarjuKarhumaki1997, §2.1, p. 442]. -/
@[expose] def IsPeriodic (h : Hom α β) : Prop :=
  ∃ u : List β, ∀ a : α, h [a] ∈ ({u} : _root_.Language β)∗

theorem isPeriodic_iff_forall_words (h : Hom α β) :
    IsPeriodic h ↔ ∃ u : List β, ∀ w : List α, h w ∈ ({u} : _root_.Language β)∗ := by
  refine ⟨fun ⟨u, hu⟩ => ⟨u, fun w => ?_⟩, fun ⟨u, hu⟩ => ⟨u, fun a => hu [a]⟩⟩
  induction w with
  | nil => simp [_root_.Language.nil_mem_kstar]
  | cons a w ih =>
    exact map_cons h a w ▸
      (kstar_mul_kstar ({u} : _root_.Language β)).le (_root_.Language.append_mem_mul (hu a) ih)

/-- A morphism has *bounded delay `p`* (from left to right) if `h (a :: u) <+: h (b :: v)` with
`p ≤ u.length` implies `a = b` [HarjuKarhumaki1997, §2.1, p. 442]. -/
@[expose] def HasBoundedDelay (h : Hom α β) (p : ℕ) : Prop :=
  ∀ (a b : α) (u v : List α), p ≤ u.length → h (a :: u) <+: h (b :: v) → a = b

theorem HasBoundedDelay.mono {h : Hom α β} {p q : ℕ} (hp : HasBoundedDelay h p) (hpq : p ≤ q) :
    HasBoundedDelay h q :=
  fun a b u v hlen hpre => hp a b u v (le_trans hpq hlen) hpre

/-- Bounded delay `0` characterizes prefix morphisms [HarjuKarhumaki1997, §2.1, p. 442]. -/
theorem hasBoundedDelay_zero_iff (h : Hom α β) :
    HasBoundedDelay h 0 ↔ ∀ a b : α, h [a] <+: h [b] → a = b := by
  refine ⟨fun hp a b hab => hp a b [] [] (Nat.zero_le _) hab, fun hpref a b u v _ hpre => ?_⟩
  rw [map_cons h a u, map_cons h b v] at hpre
  rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hpre)
      (List.prefix_append _ _) with h1 | h2
  · exact hpref a b h1
  · exact (hpref b a h2).symm

/-- Over a nontrivial alphabet, every bounded-delay morphism is propagating (nonerasing). -/
theorem HasBoundedDelay.isPropagating [Nontrivial α] {h : Hom α β} {p : ℕ}
    (hp : HasBoundedDelay h p) : h.IsPropagating := by
  intro a ha
  obtain ⟨b, hab⟩ := exists_ne a
  have hnil : h (a :: List.replicate p a) = [] := by
    rw [map_cons h a _, map_replicate, ha]
    simp
  exact hab (hp a b (List.replicate p a) [] (by simp) (by simp [hnil])).symm

/-- Every propagating (nonerasing) bounded-delay morphism is injective
[HarjuKarhumaki1997, §2.1, p. 442]. -/
theorem HasBoundedDelay.injective_of_isPropagating {h : Hom α β} {p : ℕ}
    (hp : HasBoundedDelay h p) (hne : h.IsPropagating) : Function.Injective h := by
  intro u
  induction u with
  | nil => exact fun v hv => ((hne.eq_nil_iff v).mp (map_nil h ▸ hv).symm).symm
  | cons a u ih =>
    rintro (_ | ⟨b, v⟩) hv
    · exact absurd ((hne.eq_nil_iff _).mp (map_nil h ▸ hv)) (List.cons_ne_nil _ _)
    · have hext : h (a :: (u ++ List.replicate p a)) = h (b :: (v ++ List.replicate p a)) := by
        rw [← List.cons_append, ← List.cons_append, map_append, map_append, hv]
      obtain rfl := hp a b (u ++ List.replicate p a) (v ++ List.replicate p a) (by simp)
        (hext ▸ List.prefix_rfl)
      rw [map_cons h a u, map_cons h a v] at hv
      exact congrArg (a :: ·) (ih (List.append_cancel_left hv))

/-- Over a nontrivial alphabet, every bounded-delay morphism is injective
[HarjuKarhumaki1997, §2.1, p. 442]. -/
theorem HasBoundedDelay.injective [Nontrivial α] {h : Hom α β} {p : ℕ}
    (hp : HasBoundedDelay h p) : Function.Injective h :=
  hp.injective_of_isPropagating hp.isPropagating

/-- Boundary witness: on a singleton alphabet, the erasing morphism has bounded delay `0` yet is
not injective, showing the `[Nontrivial α]` (or `IsPropagating`) guard is necessary. -/
private example :
    let h : Hom Unit Unit := lift fun _ => []
    HasBoundedDelay h 0 ∧ ¬Function.Injective h := by
  refine ⟨fun a b _ _ _ _ => Subsingleton.elim a b, fun hinj => ?_⟩
  have : ([] : List Unit) = [()] := hinj rfl
  cases this

end Cslib.ForMathlib.Language.Hom

namespace Cslib.Language

open _root_.Language
open ForMathlib.Language.Hom (lift_apply_singleton map_replicate)
open scoped Computability

variable {α β γ : Type*}

/-! ### Equality sets and bases -/

/-- The equality set `E(h, g) = {w ≠ [] | h w = g w}` of two morphisms
[HarjuKarhumaki1997, §3.1, p. 447; §5.1, p. 468]. -/
@[expose] def equalitySet (h g : Hom α β) : _root_.Language α :=
  {w | w ≠ [] ∧ h w = g w}

/-- The equality set together with the empty word: `E(h, g) ∪ {1} = {w | h w = g w}`
[HarjuKarhumaki1997, §5.3, p. 471]. -/
@[expose] def equalitySetZero (h g : Hom α β) : _root_.Language α :=
  {w | h w = g w}

/-- The generalized equality set `E(h, g, u₁, u₂, v₁, v₂) = {w | u₁ h(w) u₂ = v₁ g(w) v₂}`
[HarjuKarhumaki1997, §5.4, p. 477]. -/
@[expose] def genEqualitySet (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) : _root_.Language α :=
  {w | u₁ ++ h w ++ u₂ = v₁ ++ g w ++ v₂}

/-- The base `e(h, g) = E(h, g) \ E(h, g)²` of minimal nonempty solutions
[HarjuKarhumaki1997, §3.1, p. 447; §5.1, p. 468]. -/
@[expose] def equalityBase (h g : Hom α β) : _root_.Language α :=
  equalitySet h g \ (equalitySet h g * equalitySet h g)

@[simp] theorem mem_equalitySet {h g : Hom α β} {w : List α} :
    w ∈ equalitySet h g ↔ w ≠ [] ∧ h w = g w := Iff.rfl

@[simp] theorem mem_equalitySetZero {h g : Hom α β} {w : List α} :
    w ∈ equalitySetZero h g ↔ h w = g w := Iff.rfl

@[simp] theorem mem_genEqualitySet {h g : Hom α β} {u₁ u₂ v₁ v₂ : List β} {w : List α} :
    w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ ↔ u₁ ++ h w ++ u₂ = v₁ ++ g w ++ v₂ := Iff.rfl

@[simp] theorem mem_equalityBase {h g : Hom α β} {w : List α} :
    w ∈ equalityBase h g ↔ w ∈ equalitySet h g ∧ w ∉ equalitySet h g * equalitySet h g := Iff.rfl

theorem equalitySet_comm (h g : Hom α β) : equalitySet h g = equalitySet g h := by
  ext w
  simp [eq_comm]

theorem equalitySetZero_eq_add_one (h g : Hom α β) :
    equalitySetZero h g = equalitySet h g + 1 := by
  ext w
  change h w = g w ↔ (w ≠ [] ∧ h w = g w) ∨ w = []
  cases w <;> simp

theorem equalitySet_eq_diff_one (h g : Hom α β) :
    equalitySet h g = equalitySetZero h g \ 1 :=
  Set.ext fun _ => and_comm

theorem genEqualitySet_nil (h g : Hom α β) :
    genEqualitySet h g [] [] [] [] = equalitySetZero h g := by
  ext w
  simp

theorem nil_mem_equalitySetZero (h g : Hom α β) : [] ∈ equalitySetZero h g := by
  simp

theorem equalitySetZero_append {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySetZero h g) (hv : v ∈ equalitySetZero h g) :
    u ++ v ∈ equalitySetZero h g := by
  simp_all

theorem equalitySet_append {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySet h g) (hv : v ∈ equalitySet h g) :
    u ++ v ∈ equalitySet h g :=
  ⟨fun hnil => hu.1 (List.append_eq_nil_iff.mp hnil).1,
   equalitySetZero_append hu.2 hv.2⟩

/-! ### Binary target reduction (Lemma 3.1 / Lemma 5.1) -/

/-- Every equality set into an encodable target alphabet is realized by morphisms into `Bool`
[HarjuKarhumaki1997, Lemma 3.1, p. 448; Lemma 5.1, p. 468]. -/
theorem exists_binary_equalitySet_of_encodable [Encodable β] (h g : Hom α β) :
    ∃ h' g' : Hom α Bool, equalitySet h' g' = equalitySet h g := by
  let c : Hom β Bool := Hom.lift PostCorrespondence.boolCode
  refine ⟨c.comp h, c.comp g, ?_⟩
  ext w
  simp [c, Hom.lift_eq_flatMap, (PostCorrespondence.flatMap_boolCode_injective (α := β)).eq_iff]

/-- The set of target letters occurring in the singleton images of `h` and `g` is finite when the
domain alphabet is finite. -/
theorem finite_usedLetters [Finite α] (h g : Hom α β) :
    {b : β | ∃ a : α, b ∈ h [a] ∨ b ∈ g [a]}.Finite :=
  (Set.finite_iUnion fun a : α => (h [a]).finite_toSet.union (g [a]).finite_toSet).subset
    fun _ ⟨a, hb⟩ => Set.mem_iUnion.mpr ⟨a, hb⟩

/-- Every equality set over a finite domain alphabet is realized by morphisms into `Bool`, for an
arbitrary target alphabet `β` [HarjuKarhumaki1997, Lemma 5.1, p. 468]. -/
theorem exists_binary_equalitySet [Finite α] (h g : Hom α β) :
    ∃ h' g' : Hom α Bool, equalitySet h' g' = equalitySet h g := by
  let used : Set β := {b | ∃ a : α, b ∈ h [a] ∨ b ∈ g [a]}
  have : Finite used := (finite_usedLetters h g).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin used
  let : Encodable used := Encodable.ofEquiv (Fin n) e
  let liftUsed (f : Hom α β) (hf : ∀ a b, b ∈ f [a] → b ∈ used) : Hom α used :=
    Hom.lift fun a => (f [a]).attach.map fun b => ⟨b.val, hf a b.val b.property⟩
  have hmap (f : Hom α β) (hf) (w : List α) : (liftUsed f hf w).map Subtype.val = f w := by
    rw [Hom.apply_eq_flatMap, Hom.apply_eq_flatMap, List.map_flatMap]
    simp [liftUsed]
  let hf : ∀ a b, b ∈ h [a] → b ∈ used := fun a _ hb => ⟨a, Or.inl hb⟩
  let hg : ∀ a b, b ∈ g [a] → b ∈ used := fun a _ hb => ⟨a, Or.inr hb⟩
  obtain ⟨h', g', heq⟩ := exists_binary_equalitySet_of_encodable (liftUsed h hf) (liftUsed g hg)
  refine ⟨h', g', heq.trans ?_⟩
  ext w
  simp only [mem_equalitySet, ← hmap h hf w, ← hmap g hg w,
    (List.map_injective_iff.mpr Subtype.val_injective).eq_iff]

/-! ### Combinatorial properties and biprefix base (Lemma 5.2, Corollary 5.1) -/

/-- Right cancellation in `E₀(h, g)` [HarjuKarhumaki1997, Lemma 5.2(1), p. 468]. -/
theorem equalitySetZero_right_cancel {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySetZero h g) (huv : u ++ v ∈ equalitySetZero h g) :
    v ∈ equalitySetZero h g := by
  simpa [mem_equalitySetZero.mp hu] using huv

/-- Left cancellation in `E₀(h, g)`. -/
theorem equalitySetZero_left_cancel {h g : Hom α β} {u v : List α}
    (hv : v ∈ equalitySetZero h g) (huv : u ++ v ∈ equalitySetZero h g) :
    u ∈ equalitySetZero h g := by
  simpa [mem_equalitySetZero.mp hv] using huv

/-- Right cancellation in `E(h, g)`: if `u, u ++ v ∈ E(h, g)` and `v ≠ []`, then `v ∈ E(h, g)`
[HarjuKarhumaki1997, Lemma 5.2(1), p. 468]. The `v ≠ []` guard is required since `[] ∉ E(h, g)`. -/
theorem equalitySet_right_cancel {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySet h g) (huv : u ++ v ∈ equalitySet h g) (hv : v ≠ []) :
    v ∈ equalitySet h g :=
  ⟨hv, equalitySetZero_right_cancel hu.2 huv.2⟩

/-- Left cancellation in `E(h, g)`: if `v, u ++ v ∈ E(h, g)` and `u ≠ []`, then `u ∈ E(h, g)`. -/
theorem equalitySet_left_cancel {h g : Hom α β} {u v : List α}
    (hv : v ∈ equalitySet h g) (huv : u ++ v ∈ equalitySet h g) (hu : u ≠ []) :
    u ∈ equalitySet h g :=
  ⟨hu, equalitySetZero_left_cancel hv.2 huv.2⟩

private theorem equalitySetZero_append_mul_of_prefix {h g : Hom α β} {u v w₁ w₂ : List α}
    {s : List β} (hu : h u = g u ++ s) (hv : g v = s ++ h v)
    (hw₁ : u ++ w₁ ++ v ∈ equalitySetZero h g) (hw₂ : u ++ w₂ ++ v ∈ equalitySetZero h g) :
    u ++ w₁ ++ w₂ ++ v ∈ equalitySetZero h g := by
  have hcomm (w : List α) (hw : u ++ w ++ v ∈ equalitySetZero h g) : s ++ h w = g w ++ s := by
    simp only [mem_equalitySetZero, Hom.map_append, hu, hv, List.append_assoc,
      List.append_right_inj] at hw
    simpa [← List.append_assoc] using hw
  simp only [mem_equalitySetZero, Hom.map_append, hu, hv, List.append_assoc]
  rw [← List.append_assoc s, hcomm w₁ hw₁, List.append_assoc, ← List.append_assoc s,
    hcomm w₂ hw₂, List.append_assoc]

/-- Insertion composition in `E₀(h, g)` [HarjuKarhumaki1997, Lemma 5.2(3), p. 468]. -/
theorem equalitySetZero_append_mul {h g : Hom α β} {u v w₁ w₂ : List α}
    (huv : u ++ v ∈ equalitySetZero h g)
    (hw₁ : u ++ w₁ ++ v ∈ equalitySetZero h g) (hw₂ : u ++ w₂ ++ v ∈ equalitySetZero h g) :
    u ++ w₁ ++ w₂ ++ v ∈ equalitySetZero h g := by
  rcases List.append_eq_append_iff.mp (by simpa using huv) with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · exact (equalitySetZero_append_mul_of_prefix (h := g) (g := h) hs1 hs2 hw₁.symm hw₂.symm).symm
  · exact equalitySetZero_append_mul_of_prefix hs1 hs2 hw₁ hw₂

/-- Insertion composition in `E(h, g)` [HarjuKarhumaki1997, Lemma 5.2(3), p. 468]. -/
theorem equalitySet_append_mul {h g : Hom α β} {u v w₁ w₂ : List α}
    (huv : u ++ v ∈ equalitySet h g)
    (hw₁ : u ++ w₁ ++ v ∈ equalitySet h g) (hw₂ : u ++ w₂ ++ v ∈ equalitySet h g) :
    u ++ w₁ ++ w₂ ++ v ∈ equalitySet h g :=
  ⟨fun hnil => huv.1 (by simp_all), equalitySetZero_append_mul huv.2 hw₁.2 hw₂.2⟩

/-- Pumping insertions in `E₀(h, g)` [HarjuKarhumaki1997, Lemma 5.2(2), p. 468]. -/
theorem equalitySetZero_append_replicate {h g : Hom α β} {u v w : List α}
    (huv : u ++ v ∈ equalitySetZero h g) (huwv : u ++ w ++ v ∈ equalitySetZero h g) (n : ℕ) :
    u ++ (List.replicate n w).flatten ++ v ∈ equalitySetZero h g := by
  induction n with
  | zero => simpa using huv
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc]
    exact equalitySetZero_append_mul huv huwv (by simpa [List.append_assoc] using ih)

/-- Pumping insertions in `E(h, g)` [HarjuKarhumaki1997, Lemma 5.2(2), p. 468]. -/
theorem equalitySet_append_replicate {h g : Hom α β} {u v w : List α}
    (huv : u ++ v ∈ equalitySet h g) (huwv : u ++ w ++ v ∈ equalitySet h g) (n : ℕ) :
    u ++ (List.replicate n w).flatten ++ v ∈ equalitySet h g :=
  ⟨fun hnil => huv.1 (by simp_all), equalitySetZero_append_replicate huv.2 huwv.2 n⟩

private def equalitySubmonoid (h g : Hom α β) : Submonoid (FreeMonoid α) where
  carrier := {x | x.toList ∈ equalitySetZero h g}
  one_mem' := nil_mem_equalitySetZero h g
  mul_mem' := fun hu hv => equalitySetZero_append hu hv

private theorem wordBase_equalitySubmonoid (h g : Hom α β) :
    wordBase (equalitySubmonoid h g) = equalityBase h g := by
  ext w
  change (w ≠ [] ∧ h w = g w ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → u ++ v = w →
      h u = g u → ¬ h v = g v) ↔ w ∈ equalityBase h g
  simp only [mem_equalityBase, mem_equalitySet, Language.mem_mul]
  grind

/-- The base `e(h, g) = E(h, g) \ E(h, g)²` is a biprefix code
[HarjuKarhumaki1997, Corollary 5.1, p. 468]. -/
theorem isBiprefix_equalityBase (h g : Hom α β) : IsBiprefix (equalityBase h g) := by
  rw [← wordBase_equalitySubmonoid h g]
  exact (isBiunitarySubmonoid_iff_isBiprefix_wordBase _).mp
    ⟨fun _ _ hu huv => equalitySetZero_right_cancel hu huv,
     fun _ _ hv huv => equalitySetZero_left_cancel hv huv⟩

/-- `E₀(h, g) = e(h, g)∗` [HarjuKarhumaki1997, Corollary 5.1, p. 468]. -/
theorem equalitySetZero_eq_kstar_base (h g : Hom α β) :
    equalitySetZero h g = (equalityBase h g)∗ := by
  ext w
  have hsub := SetLike.ext_iff.mp (submonoidOfLanguage_wordBase (equalitySubmonoid h g))
    (FreeMonoid.ofList w)
  rw [wordBase_equalitySubmonoid h g,
    mem_submonoidOfLanguage_iff_mem_kstar (C := equalityBase h g)] at hsub
  exact hsub.symm

/-- Unique factorization of words in `E₀(h, g)` into words of the biprefix base `e(h, g)`
[HarjuKarhumaki1997, Corollary 5.1, p. 468]. -/
theorem equalityBase_unique_factorization {h g : Hom α β} {ls₁ ls₂ : List (List α)}
    (h₁ : ∀ u ∈ ls₁, u ∈ equalityBase h g) (h₂ : ∀ u ∈ ls₂, u ∈ equalityBase h g)
    (hflat : ls₁.flatten = ls₂.flatten) : ls₁ = ls₂ :=
  (isBiprefix_equalityBase h g).isUniquelyDecodable (fun hε => hε.1.1 rfl) ls₁ ls₂ h₁ h₂ hflat

/-! ### Closure and non-closure properties (Theorem 5.3) -/

/-- Inverse morphic image of `E₀(h, g)` [HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem preimage_equalitySetZero (h g : Hom α β) (f : Hom γ α) :
    (equalitySetZero h g).preimage f = equalitySetZero (h.comp f) (g.comp f) := rfl

/-- Inverse morphic image of `E(h, g)` under a propagating (nonerasing) morphism
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem preimage_equalitySet_of_isPropagating (h g : Hom α β) {f : Hom γ α}
    (hf : f.IsPropagating) :
    (equalitySet h g).preimage f = equalitySet (h.comp f) (g.comp f) := by
  ext w
  simp [hf.eq_nil_iff]

/-- Boundary witness: an erasing morphism `f` does not satisfy `f⁻¹(E(h, g)) = E(h ∘ f, g ∘ f)`. -/
private example :
    let h : Hom Unit Unit := Hom.lift fun _ => [()]
    let g : Hom Unit Unit := Hom.lift fun _ => [(), ()]
    let f : Hom Unit Unit := Hom.lift fun _ => []
    (equalitySet h g).preimage f ≠ equalitySet (h.comp f) (g.comp f) := by
  intro h g f heq
  have hmem : [()] ∈ equalitySet (h.comp f) (g.comp f) := ⟨List.cons_ne_nil _ _, rfl⟩
  rw [← heq] at hmem
  exact hmem.1 rfl

/-- Equality sets are closed under reversal (mirror image)
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem reverse_equalitySet (h g : Hom α β) :
    (equalitySet h g).reverse =
      equalitySet (ForMathlib.Language.Hom.reverse h) (ForMathlib.Language.Hom.reverse g) := by
  ext w
  simp [ForMathlib.Language.Hom.apply_reverse h, ForMathlib.Language.Hom.apply_reverse g]

private def boolFilterHom (keep : Bool) : Hom Bool Bool :=
  Hom.lift fun b => if b = keep then [b] else []

private def eraseBoolHom : Hom Bool Bool :=
  Hom.lift fun _ => []

/-- Equality sets are not closed under union: `false⁺ ∪ true⁺` is a union of two equality sets
over `Bool` that is not an equality set [HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_union_bool :
    ∃ (h₁ g₁ h₂ g₂ : Hom Bool Bool),
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ equalitySet h₁ g₁ + equalitySet h₂ g₂ := by
  refine ⟨boolFilterHom true, eraseBoolHom, boolFilterHom false, eraseBoolHom, fun h g heq => ?_⟩
  have hf : [false] ∈ equalitySet h g := by
    rw [heq]
    exact Or.inl ⟨by decide, rfl⟩
  have ht : [true] ∈ equalitySet h g := by
    rw [heq]
    exact Or.inr ⟨by decide, rfl⟩
  rcases heq ▸ equalitySet_append hf ht with ⟨-, h1⟩ | ⟨-, h2⟩ <;> exact absurd ‹_› (by decide)

/-- Equality sets are not closed under concatenation: `false⁺ · true⁺` is a concatenation of two
equality sets over `Bool` that is not an equality set
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_mul_bool :
    ∃ (h₁ g₁ h₂ g₂ : Hom Bool Bool),
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ equalitySet h₁ g₁ * equalitySet h₂ g₂ := by
  refine ⟨boolFilterHom true, eraseBoolHom, boolFilterHom false, eraseBoolHom, fun h g heq => ?_⟩
  have hft : [false, true] ∈ equalitySet h g := heq ▸ Language.append_mem_mul
    (show [false] ∈ equalitySet (boolFilterHom true) eraseBoolHom from ⟨by decide, rfl⟩)
    (show [true] ∈ equalitySet (boolFilterHom false) eraseBoolHom from ⟨by decide, rfl⟩)
  obtain ⟨u, ⟨-, hu⟩, v, ⟨-, hv⟩, huv⟩ := Language.mem_mul.mp (heq ▸ equalitySet_append hft hft)
  have herase (w : List Bool) : eraseBoolHom w = [] :=
    (Hom.apply_eq_nil_iff eraseBoolHom w).mpr fun _ _ => rfl
  have hu' : ∀ b ∈ u, b ≠ true := by
    simpa [herase, boolFilterHom, Hom.apply_eq_nil_iff] using hu
  have hv' : ∀ b ∈ v, b ≠ false := by
    simpa [herase, boolFilterHom, Hom.apply_eq_nil_iff] using hv
  rcases u with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all

/-- Equality sets are not closed under complement in `Σ⁺`: `Bool⁺ \ false⁺` is not an equality set
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_compl_nonempty_bool :
    ∃ (h₁ g₁ : Hom Bool Bool),
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ {w : List Bool | w ≠ [] ∧ w ∉ equalitySet h₁ g₁} := by
  refine ⟨boolFilterHom true, eraseBoolHom, fun h g heq => ?_⟩
  have ht : [true] ∈ equalitySet h g := by
    rw [heq]
    exact ⟨by decide, fun h => absurd h.2 (by decide)⟩
  have htf : [true, false] ∈ equalitySet h g := by
    rw [heq]
    exact ⟨by decide, fun h => absurd h.2 (by decide)⟩
  exact (heq ▸ equalitySet_right_cancel ht htf (by decide)).2 ⟨by decide, rfl⟩

/-- Equality sets are not closed under propagating (nonerasing) morphic images: `(false, false)⁺`
is a propagating morphic image of the equality set `(false, true)⁺`, yet is not an equality set
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_image_isPropagating :
    ∃ (h₁ g₁ f : Hom Bool Bool), f.IsPropagating ∧
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ (equalitySet h₁ g₁).image f := by
  let h₁ : Hom Bool Bool := Hom.lift fun b => if b then [false] else [false, true]
  let g₁ : Hom Bool Bool := Hom.lift fun b => if b then [true, false] else [false]
  let f : Hom Bool Bool := Hom.lift fun _ => [false]
  have hf_cod : f.IsCoding := fun _ => rfl
  refine ⟨h₁, g₁, f, hf_cod.isPropagating, fun h g heq => ?_⟩
  have h2 : [false, false] ∈ equalitySet h g := heq ▸ ⟨[false, true], ⟨by decide, rfl⟩, rfl⟩
  have h2eq : h [false] ++ h [false] = g [false] ++ g [false] := by
    have := h2.2
    rwa [Hom.map_cons h, Hom.map_cons g] at this
  have hlen : (h [false]).length = (g [false]).length := by
    have := congrArg List.length h2eq
    grind
  obtain ⟨w, hw, hfw⟩ : [false] ∈ (equalitySet h₁ g₁).image f :=
    heq ▸ ⟨by decide, (List.append_inj h2eq hlen).1⟩
  rcases List.length_eq_one_iff.mp (by simpa [hf_cod.length_eq] using congrArg List.length hfw) with
    ⟨b, rfl⟩
  cases b <;> exact absurd hw.2 (by decide)

/-! #### Non-closure under intersection (Theorem 5.3) -/

private theorem commute_of_forall_replicate_prefix {δ : Type*} :
    ∀ {x y : List δ},
      (∀ k : ℕ, (List.replicate k x).flatten <+: (List.replicate k y).flatten) →
      x ++ y = y ++ x
  | [], _, _ => by simp
  | _, [], _ => by simp
  | a :: x', b :: y', hpref => by
    let k := y'.length + 1
    have hx_xk : a :: x' <+: (List.replicate k (a :: x')).flatten := by
      simp [k, List.replicate_succ]
    have hy_xk : b :: y' <+: (List.replicate k (a :: x')).flatten :=
      List.prefix_of_prefix_length_le (by simp [k, List.replicate_succ]) (hpref k) (by simp [k])
    have hxy : (a :: x') ++ (b :: y') <+: (List.replicate (k + 1) (b :: y')).flatten :=
      ((List.prefix_append_right_inj _).mpr hy_xk).trans
        (by simpa [List.replicate_succ] using hpref (k + 1))
    have hyx : (b :: y') ++ (a :: x') <+: (List.replicate (k + 1) (b :: y')).flatten := by
      simpa [List.replicate_succ] using
        (List.prefix_append_right_inj (b :: y')).mpr (hx_xk.trans (hpref k))
    rw [List.prefix_iff_eq_take.mp hxy, List.prefix_iff_eq_take.mp hyx,
      List.length_append, List.length_append, Nat.add_comm]

private theorem replicate_commute {δ : Type*} {x y : List δ} (h : x ++ y = y ++ x) (k : ℕ) :
    x ++ (List.replicate k y).flatten = (List.replicate k y).flatten ++ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc, h, List.append_assoc, ih,
      List.append_assoc]

private theorem eq_of_commute_of_length_eq {δ : Type*} {u x y : List δ} (hu : u ≠ [])
    (hx : x ++ u = u ++ x) (hy : y ++ u = u ++ y) (hlen : x.length = y.length) : x = y := by
  have hpref (z : List δ) (hz : z ++ u = u ++ z) : z <+: (List.replicate z.length u).flatten :=
    List.prefix_of_prefix_length_le (replicate_commute hz z.length ▸ List.prefix_append z _)
      (List.prefix_append _ _)
      (by simpa using Nat.le_mul_of_pos_right z.length (List.length_pos_iff.mpr hu))
  have hpy : y <+: (List.replicate x.length u).flatten := hlen ▸ hpref y hy
  rw [List.prefix_iff_eq_take.mp (hpref x hx), List.prefix_iff_eq_take.mp hpy, hlen]

private theorem commute_of_prefix_powers_diff {δ : Type*} {a b c : List δ}
    (ha_gt : b.length < a.length) (hab : a ++ b = b ++ a)
    (hpref : ∀ k : ℕ, (List.replicate k a).flatten <+:
      (List.replicate k b).flatten ++ (List.replicate k c).flatten) :
    a ++ c = c ++ a ∧ b ++ c = c ++ b := by
  obtain ⟨s, hs⟩ : ∃ s, a = b ++ s :=
    match List.prefix_or_prefix_of_prefix (by simpa using hpref 1) (List.prefix_append b c) with
    | Or.inl hba => absurd hba.length_le (by omega)
    | Or.inr ⟨s, hs⟩ => ⟨s, hs.symm⟩
  have hs_ne : s ≠ [] := fun h => ha_gt.ne (by simp [hs, h])
  have hbs : b ++ s = s ++ b :=
    (List.append_cancel_left (by rwa [hs, List.append_assoc] at hab)).symm
  have hpow (k : ℕ) : (List.replicate k a).flatten =
      (List.replicate k b).flatten ++ (List.replicate k s).flatten := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, ih]
      rw [hs]
      simp only [List.append_assoc]
      rw [← List.append_assoc s, replicate_commute hbs.symm k, List.append_assoc]
  have hsc : s ++ c = c ++ s := commute_of_forall_replicate_prefix fun k =>
    (List.prefix_append_right_inj _).mp (hpow k ▸ hpref k)
  have hbc : b ++ c = c ++ b := eq_of_commute_of_length_eq hs_ne
    (by rw [List.append_assoc, ← hsc, ← List.append_assoc, hbs, List.append_assoc])
    (by rw [List.append_assoc, hbs, ← List.append_assoc, ← hsc, List.append_assoc])
    (by rw [List.length_append, List.length_append, Nat.add_comm])
  exact ⟨by rw [hs, List.append_assoc, hsc, ← List.append_assoc, hbc, List.append_assoc], hbc⟩

private theorem not_equalCounts_equalitySet_ordered {β : Type*} (h' g' : Hom (Fin 3) β)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hiff : ∀ w, w ≠ [] → (h' w = g' w ↔ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2))
    (ha_lt : (g' [a]).length < (h' [a]).length) (hb_lt : (g' [b]).length < (h' [b]).length)
    (hc_lt : (h' [c]).length < (g' [c]).length) : False := by
  have hbal (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (k : ℕ) :
      h' (List.replicate k x ++ List.replicate k y ++ List.replicate k z) =
      g' (List.replicate k x ++ List.replicate k y ++ List.replicate k z) := by
    cases k with
    | zero => simp
    | succ k =>
      refine (hiff _ (by simp)).mpr ?_
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
  have hsum_len : (h' [a]).length + (h' [b]).length + (h' [c]).length =
      (g' [a]).length + (g' [b]).length + (g' [c]).length := by
    simpa only [List.replicate_one, Hom.map_append, List.length_append] using
      congrArg List.length (hbal a b c hab hac hbc 1)
  have hcomm_of_bal {f₁ f₂ : Hom (Fin 3) β} {x y z : Fin 3}
      (hb : ∀ k, f₁ (List.replicate k x ++ List.replicate k y ++ List.replicate k z) =
        f₂ (List.replicate k x ++ List.replicate k y ++ List.replicate k z))
      (hle : (f₁ [x]).length ≤ (f₂ [x]).length) : f₁ [x] ++ f₂ [x] = f₂ [x] ++ f₁ [x] :=
    commute_of_forall_replicate_prefix fun k =>
      List.prefix_of_prefix_length_le
        ⟨(List.replicate k (f₁ [y])).flatten ++ (List.replicate k (f₁ [z])).flatten, by
          simpa [Hom.map_append, map_replicate, List.append_assoc] using hb k⟩
        (List.prefix_append _ _) (by simpa using Nat.mul_le_mul_left k hle)
  have hcomm_a : h' [a] ++ g' [a] = g' [a] ++ h' [a] :=
    (hcomm_of_bal (fun k => (hbal a b c hab hac hbc k).symm) ha_lt.le).symm
  have hcomm_c : h' [c] ++ g' [c] = g' [c] ++ h' [c] :=
    hcomm_of_bal (hbal c a b hac.symm hbc.symm hab) hc_lt.le
  have ⟨hha_gc, hga_gc⟩ : h' [a] ++ g' [c] = g' [c] ++ h' [a] ∧
      g' [a] ++ g' [c] = g' [c] ++ g' [a] := commute_of_prefix_powers_diff ha_lt hcomm_a fun k =>
    List.prefix_of_prefix_length_le
      ⟨(List.replicate k (h' [c])).flatten ++ (List.replicate k (h' [b])).flatten, by
        simpa [Hom.map_append, map_replicate, List.append_assoc] using
          hbal a c b hac hab hbc.symm k⟩
      (List.prefix_append _ _) (by simp; nlinarith)
  let p := (h' [a]).length - (g' [a]).length
  let q := (g' [c]).length - (h' [c]).length
  let wbad := List.replicate q a ++ List.replicate p c
  have hcomm_rep {u v w : List β} (hu : u ++ w = w ++ u) (hv : v ++ w = w ++ v) (m n : ℕ) :
      (List.replicate m u).flatten ++ (List.replicate n v).flatten ++ w =
      w ++ ((List.replicate m u).flatten ++ (List.replicate n v).flatten) := by
    rw [List.append_assoc, ← replicate_commute hv.symm, ← List.append_assoc,
      ← replicate_commute hu.symm, List.append_assoc]
  have hbad_len : (h' wbad).length = (g' wbad).length := by
    simp only [wbad, Hom.map_append, map_replicate, List.length_append, List.length_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul]
    have : (h' [a]).length = (g' [a]).length + p := by omega
    have : (g' [c]).length = (h' [c]).length + q := by omega
    nlinarith
  have hbad_counts := (hiff wbad (by simp [wbad, q]; omega)).mp
    (eq_of_commute_of_length_eq (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hc_lt))
      (by simpa [wbad, map_replicate] using hcomm_rep hha_gc hcomm_c q p)
      (by simpa [wbad, map_replicate] using hcomm_rep hga_gc rfl q p)
      hbad_len)
  have hceq : wbad.count a = wbad.count b := by
    fin_cases a <;> fin_cases b <;> dsimp at * <;> omega
  simp only [wbad, List.count_append, List.count_replicate, hab, hac.symm, hbc.symm,
    beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hceq
  omega

private theorem not_equalCounts_equalitySet {β : Type*} (h g : Hom (Fin 3) β) :
    equalitySet h g ≠
      {w : List (Fin 3) | w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2} := by
  intro heq
  wlog hle0 : (g [0]).length ≤ (h [0]).length generalizing h g
  · exact this g h (equalitySet_comm h g ▸ heq) (by omega)
  have hmem_iff (w : List (Fin 3)) (hne : w ≠ []) :
      h w = g w ↔ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2 := by
    have h1 := Set.ext_iff.mp heq w
    change (w ≠ [] ∧ h w = g w) ↔ (w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2) at h1
    simpa [hne] using h1
  have hd_sum : (h [0]).length + (h [1]).length + (h [2]).length =
      (g [0]).length + (g [1]).length + (g [2]).length := by
    have h012 := congrArg List.length ((hmem_iff [0, 1, 2] (by decide)).mpr ⟨rfl, rfl⟩)
    rw [Hom.map_cons h 0 [1, 2], Hom.map_cons h 1 [2], Hom.map_cons g 0 [1, 2],
      Hom.map_cons g 1 [2]] at h012
    simp only [List.length_append] at h012
    omega
  have hd_ne (i : Fin 3) : (h [i]).length ≠ (g [i]).length := by
    intro hi_len
    have ⟨j, k, hjk⟩ : ∃ j k : Fin 3, h [i, j, k] = g [i, j, k] := by
      fin_cases i
      · exact ⟨1, 2, (hmem_iff [0, 1, 2] (by decide)).mpr ⟨rfl, rfl⟩⟩
      · exact ⟨0, 2, (hmem_iff [1, 0, 2] (by decide)).mpr ⟨rfl, rfl⟩⟩
      · exact ⟨0, 1, (hmem_iff [2, 0, 1] (by decide)).mpr ⟨rfl, rfl⟩⟩
    rw [Hom.map_cons h, Hom.map_cons g] at hjk
    have hbad := (hmem_iff [i] (List.cons_ne_nil _ _)).mp (List.append_inj hjk hi_len).1
    fin_cases i <;> simp at hbad
  have h0 : (g [0]).length < (h [0]).length := lt_of_le_of_ne hle0 (hd_ne 0).symm
  have h1 := hd_ne 1
  have h2 := hd_ne 2
  by_cases h1p : (g [1]).length < (h [1]).length
  · exact not_equalCounts_equalitySet_ordered h g 0 1 2 (by decide) (by decide) (by decide)
      hmem_iff h0 h1p (by omega)
  · by_cases h2p : (g [2]).length < (h [2]).length
    · exact not_equalCounts_equalitySet_ordered h g 0 2 1 (by decide) (by decide) (by decide)
        hmem_iff h0 h2p (by omega)
    · exact not_equalCounts_equalitySet_ordered g h 1 2 0 (by decide) (by decide) (by decide)
        (fun w hne => eq_comm.trans (hmem_iff w hne)) (by omega) (by omega) h0

/-- Equality sets are not closed under intersection: over `Fin 3`,
`{w ≠ [] | #₀(w) = #₁(w) = #₂(w)}` is the intersection of two equality sets yet is not an
equality set [HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_inter_equalCounts :
    ∃ (h₁ g₁ h₂ g₂ : Hom (Fin 3) Unit),
      ∀ {β : Type*} (h g : Hom (Fin 3) β),
        equalitySet h g ≠ equalitySet h₁ g₁ ⊓ equalitySet h₂ g₂ := by
  let ind (k : Fin 3) : Hom (Fin 3) Unit := Hom.lift fun i => if i = k then [()] else []
  have hlen_ind (k : Fin 3) (w : List (Fin 3)) : (ind k w).length = w.count k := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [Hom.map_cons (ind k) x w]
      simp only [List.length_append, ih, List.count_cons, ind, lift_apply_singleton]
      grind
  have hunit {u v : List Unit} : u = v ↔ u.length = v.length :=
    ⟨congrArg List.length, fun h => List.ext_getElem h fun _ _ _ => rfl⟩
  refine ⟨ind 0, ind 1, ind 1, ind 2, fun h g heq => not_equalCounts_equalitySet h g (heq.trans ?_)⟩
  ext w
  change (w ≠ [] ∧ ind 0 w = ind 1 w) ∧ (w ≠ [] ∧ ind 1 w = ind 2 w) ↔
    w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2
  simp only [hunit, hlen_ind]
  tauto

end Cslib.Language
