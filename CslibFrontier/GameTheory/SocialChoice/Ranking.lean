/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Basic
import CslibFrontier.Foundations.Relation.TopologicalOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.WellFounded

/-!
# Rankings of alternatives

The preference model of social choice. A voter's preference is a `Ranking A`, a strict linear
order on the alternatives `A`. A social ranking is a `WeakRanking A`, a complete preorder, so
society may be indifferent. A `Profile V A` assigns a ranking to every voter. Arrow's theorem
(`CslibFrontier.GameTheory.SocialChoice.Arrow`) and the Gibbard–Satterthwaite theorem
(`CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaite`) are stated on this model.

**Representation.** Rankings are bundled structures holding one relation, not instances of
Mathlib's `LinearOrder`. A profile assigns different orders on the same type `A` to different
voters, and the proofs build new rankings pointwise (`Ranking.toTop`, `Ranking.toBottom`,
`Ranking.toTopSet`, `Ranking.extend`). Typeclass-carried orders, which also hold decidability
and `min`/`max` data, would make both awkward. Bridge instances
(`IsStrictTotalOrder A r.Prefers`, `IsPreorder A R.AtLeast`, `Std.Total R.AtLeast`) give access
to Mathlib's unbundled order API.

## Main definitions

* `Ranking`: a strict linear order on the alternatives. `Ranking.reverse` reverses it,
  `Ranking.toTop` and `Ranking.toBottom` move one alternative to the top or the bottom, and
  `Ranking.toTopSet` moves a set of alternatives to the top ([Nisan2007], Definition 9.9).
* `Ranking.IsTop`, `Ranking.IsBottom`: an alternative is at the top or the bottom.
  `Ranking.top` is the top alternative of a ranking of a finite nonempty type.
* `Ranking.restrict`, `Ranking.extend`: restrict a ranking to a set of alternatives, and extend a
  ranking of a set to all alternatives by ranking the set above its complement.
* `Ranking.relabel`, `Ranking.ofPerm`: transport a ranking along an equivalence, and build a
  computable strict ranking on `Fin n` from a permutation.
* `Ranking.Adjacent`, `Ranking.aboveSet`, `Ranking.rankNat`, `Ranking.rankEquiv`: immediate
  adjacency, upper strict contour set, 0-based rank, and order-preserving bijection
  `Fin (Fintype.card A) ≃ A` on finite types.
* `WeakRanking`: a complete preorder, with strict part `WeakRanking.Prefers`, score constructor
  `WeakRanking.ofPreorder`, and set-prioritizing `WeakRanking.toTopSet`.
  `Ranking.toWeakRanking` views a ranking as a weak ranking with no ties.
* `Profile V A`: one ranking for each voter.

## Main results

* `Ranking.nonempty`: every type carries a ranking, by the Szpilrajn extension theorem.
* `Ranking.isTop_iff_eq_top`: the top alternative is unique.

## References

* [N. Nisan, *Introduction to mechanism design (for computer scientists)*][Nisan2007]
-/

public section

namespace Cslib.GameTheory.SocialChoice

/-- A **ranking** of the alternatives `A`: a strict linear order, read `r.Prefers a b` as
"`a` is ranked above `b`". -/
@[ext] structure Ranking (A : Type*) where
  /-- `Prefers a b`: the alternative `a` is ranked strictly above `b`. -/
  Prefers : A → A → Prop
  irrefl : ∀ a, ¬ Prefers a a
  trans : ∀ a b c, Prefers a b → Prefers b c → Prefers a c
  total : ∀ a b, a ≠ b → Prefers a b ∨ Prefers b a

/-- A **weak ranking** of the alternatives `A`: a complete preorder, read `R.AtLeast a b` as
"`a` is ranked at least as high as `b`". Ties are allowed. -/
@[ext] structure WeakRanking (A : Type*) where
  /-- `AtLeast a b`: the alternative `a` is ranked at least as high as `b`. -/
  AtLeast : A → A → Prop
  total : ∀ a b, AtLeast a b ∨ AtLeast b a
  trans : ∀ a b c, AtLeast a b → AtLeast b c → AtLeast a c

variable {A : Type*}

namespace Ranking

variable (r : Ranking A)

theorem asymm {a b : A} (h : r.Prefers a b) : ¬ r.Prefers b a :=
  fun h' => r.irrefl a (r.trans a b a h h')

theorem ne_of_prefers {a b : A} (h : r.Prefers a b) : a ≠ b := by
  rintro rfl
  exact r.irrefl a h

theorem prefers_of_not_prefers {a b : A} (hab : a ≠ b) (h : ¬ r.Prefers a b) : r.Prefers b a :=
  (r.total a b hab).resolve_left h

theorem not_prefers_iff {a b : A} (hab : a ≠ b) : ¬ r.Prefers a b ↔ r.Prefers b a :=
  ⟨r.prefers_of_not_prefers hab, r.asymm⟩

instance isStrictTotalOrder (r : Ranking A) : IsStrictTotalOrder A r.Prefers where
  irrefl := r.irrefl
  trans := r.trans
  trichotomous a b hab hba := by
    by_contra h
    exact (r.total a b h).elim hab hba

/-- The reverse ranking. -/
def reverse : Ranking A where
  Prefers a b := r.Prefers b a
  irrefl := r.irrefl
  trans _ _ _ hab hbc := r.trans _ _ _ hbc hab
  total a b h := (r.total a b h).symm

@[simp] theorem reverse_prefers {a b : A} : r.reverse.Prefers a b ↔ r.Prefers b a := Iff.rfl

/-- Move the alternatives of `S` to the top of `r`, keeping the order within `S` and within its
complement ([Nisan2007], Definition 9.9). -/
def toTopSet (S : Set A) : Ranking A where
  Prefers x y := (x ∈ S ∧ y ∉ S) ∨ ((x ∈ S ↔ y ∈ S) ∧ r.Prefers x y)
  irrefl x h := h.elim (fun h => h.2 h.1) fun h => r.irrefl x h.2
  trans x y z := by
    rintro (⟨hx, hy⟩ | ⟨hxy, h1⟩) (⟨hy', hz⟩ | ⟨hyz, h2⟩)
    · exact absurd hy' hy
    · exact Or.inl ⟨hx, fun hz => hy (hyz.2 hz)⟩
    · exact Or.inl ⟨hxy.2 hy', hz⟩
    · exact Or.inr ⟨hxy.trans hyz, r.trans _ _ _ h1 h2⟩
  total x y hxy := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact (r.total x y hxy).imp (fun h => Or.inr ⟨iff_of_true hx hy, h⟩)
        fun h => Or.inr ⟨iff_of_true hy hx, h⟩
    · exact Or.inl (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact (r.total x y hxy).imp (fun h => Or.inr ⟨iff_of_false hx hy, h⟩)
        fun h => Or.inr ⟨iff_of_false hy hx, h⟩

/-- `toTopSet S` ranks `x` above `y` when `x ∈ S` and `y ∉ S`, or when `x` and `y` are on the same
side of `S` and `r` ranks `x` above `y`. -/
theorem toTopSet_prefers_iff {S : Set A} {x y : A} :
    (r.toTopSet S).Prefers x y ↔ (x ∈ S ∧ y ∉ S) ∨ ((x ∈ S ↔ y ∈ S) ∧ r.Prefers x y) :=
  Iff.rfl

theorem toTopSet_prefers_of_mem_of_notMem {S : Set A} {x y : A} (hx : x ∈ S) (hy : y ∉ S) :
    (r.toTopSet S).Prefers x y :=
  Or.inl ⟨hx, hy⟩

theorem toTopSet_prefers_iff_of_mem {S : Set A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    (r.toTopSet S).Prefers x y ↔ r.Prefers x y :=
  ⟨fun h => h.elim (fun h => absurd hy h.2) And.right,
    fun h => Or.inr ⟨iff_of_true hx hy, h⟩⟩

/-- If `x ∈ S`, `toTopSet S` ranks `x` above `y` exactly when `y ∉ S` or `r` ranks `x` above
`y`. -/
theorem toTopSet_prefers_of_mem {S : Set A} {x y : A} (hx : x ∈ S) :
    (r.toTopSet S).Prefers x y ↔ y ∉ S ∨ r.Prefers x y := by
  by_cases hy : y ∈ S <;> simp [toTopSet_prefers_iff, hx, hy]

/-- If `x ∉ S`, `toTopSet S` ranks `x` above `y` exactly when `y ∉ S` and `r` ranks `x` above
`y`. -/
theorem toTopSet_prefers_of_notMem {S : Set A} {x y : A} (hx : x ∉ S) :
    (r.toTopSet S).Prefers x y ↔ y ∉ S ∧ r.Prefers x y := by
  simp [toTopSet_prefers_iff, hx]

/-- Move `b` to the top of `r`, keeping the order of the other alternatives: `toTopSet {b}`. -/
def toTop (b : A) : Ranking A := r.toTopSet {b}

/-- Move `b` to the bottom of `r`, keeping the order of the other alternatives. -/
def toBottom (b : A) : Ranking A := (r.reverse.toTop b).reverse

/-- `b` is ranked above every other alternative. -/
@[expose] def IsTop (b : A) : Prop := ∀ x, x ≠ b → r.Prefers b x

/-- `b` is ranked below every other alternative. -/
@[expose] def IsBottom (b : A) : Prop := ∀ x, x ≠ b → r.Prefers x b

theorem toTop_prefers_of_ne {b x y : A} (hx : x ≠ b) (hy : y ≠ b) :
    (r.toTop b).Prefers x y ↔ r.Prefers x y :=
  (r.toTopSet_prefers_of_notMem hx).trans (and_iff_right hy)

theorem toBottom_prefers_of_ne {b x y : A} (hx : x ≠ b) (hy : y ≠ b) :
    (r.toBottom b).Prefers x y ↔ r.Prefers x y :=
  r.reverse.toTop_prefers_of_ne hy hx

theorem isTop_toTop (b : A) : (r.toTop b).IsTop b :=
  fun _ hx => r.toTopSet_prefers_of_mem_of_notMem rfl hx

theorem isBottom_toBottom (b : A) : (r.toBottom b).IsBottom b :=
  r.reverse.isTop_toTop b

/-- If `b` is at the top of two rankings, they agree on every comparison involving `b`. -/
theorem prefers_iff_of_isTop {s : Ranking A} {b x y : A} (hr : r.IsTop b) (hs : s.IsTop b)
    (hxy : x = b ∨ y = b) : r.Prefers x y ↔ s.Prefers x y := by
  rcases hxy with rfl | rfl
  · by_cases hy : y = x
    · subst hy; exact iff_of_false (r.irrefl _) (s.irrefl _)
    · exact iff_of_true (hr y hy) (hs y hy)
  · by_cases hx : x = y
    · subst hx; exact iff_of_false (r.irrefl _) (s.irrefl _)
    · exact iff_of_false (r.asymm (hr x hx)) (s.asymm (hs x hx))

/-- If `b` is at the bottom of two rankings, they agree on every comparison involving `b`. -/
theorem prefers_iff_of_isBottom {s : Ranking A} {b x y : A} (hr : r.IsBottom b)
    (hs : s.IsBottom b) (hxy : x = b ∨ y = b) : r.Prefers x y ↔ s.Prefers x y :=
  r.reverse.prefers_iff_of_isTop (s := s.reverse) hr hs hxy.symm

/-- Every type carries a ranking, by the Szpilrajn extension theorem
(`Cslib.ForMathlib.Relation.Acyclic.exists_strictTotalOrder`). -/
theorem nonempty (A : Type*) : Nonempty (Ranking A) := by
  obtain ⟨lt, hsto, -⟩ :=
    Cslib.ForMathlib.Relation.Acyclic.exists_strictTotalOrder (r := fun _ _ : A => False)
      ⟨fun _ h => by rcases h with h | ⟨_, h⟩ <;> exact h⟩
  exact ⟨⟨lt, hsto.irrefl, fun _ _ _ => hsto.trans _ _ _, fun a b hab =>
    or_iff_not_imp_left.2 fun h => not_not.1 fun h' => hab (hsto.trichotomous a b h h')⟩⟩

instance (A : Type*) : Nonempty (Ranking A) := Ranking.nonempty A

/-- Two alternatives at the top of the same ranking coincide. -/
theorem IsTop.unique {r : Ranking A} {a b : A} (ha : r.IsTop a) (hb : r.IsTop b) : a = b := by
  by_contra hab
  exact r.asymm (ha b (Ne.symm hab)) (hb a hab)

/-- The **top** alternative of a ranking of a finite nonempty type. -/
noncomputable def top [Finite A] [Nonempty A] : A :=
  (Finite.wellFounded_of_trans_of_irrefl r.Prefers).min Set.univ Set.univ_nonempty

theorem isTop_top [Finite A] [Nonempty A] : r.IsTop r.top := by
  intro x hx
  have hwf := Finite.wellFounded_of_trans_of_irrefl r.Prefers
  refine r.prefers_of_not_prefers hx fun h => ?_
  exact hwf.not_lt_min Set.univ (Set.mem_univ x) h

theorem isTop_iff_eq_top [Finite A] [Nonempty A] {a : A} : r.IsTop a ↔ a = r.top :=
  ⟨fun h => h.unique r.isTop_top, fun h => h ▸ r.isTop_top⟩

/-- Extend a ranking `s` of the alternatives in `S` to all alternatives, ranking `S` above its
complement, which is ordered by `r`. -/
def extend {S : Set A} (s : Ranking S) : Ranking A where
  Prefers x y :=
    (∃ (hx : x ∈ S) (hy : y ∈ S), s.Prefers ⟨x, hx⟩ ⟨y, hy⟩) ∨ (x ∈ S ∧ y ∉ S) ∨
      (x ∉ S ∧ y ∉ S ∧ r.Prefers x y)
  irrefl x := by
    rintro (⟨hx, hx₂, h⟩ | ⟨hx, hx'⟩ | ⟨-, -, h⟩)
    · exact s.irrefl _ h
    · exact hx' hx
    · exact r.irrefl x h
  trans x y z := by
    rintro (⟨hx, hy, h1⟩ | ⟨hx, hy⟩ | ⟨hx, hy, h1⟩) (⟨hy', hz, h2⟩ | ⟨hy', hz⟩ | ⟨hy', hz, h2⟩)
    · exact Or.inl ⟨hx, hz, s.trans _ _ _ h1 h2⟩
    · exact Or.inr (Or.inl ⟨hx, hz⟩)
    · exact absurd hy hy'
    · exact absurd hy' hy
    · exact absurd hy' hy
    · exact Or.inr (Or.inl ⟨hx, hz⟩)
    · exact absurd hy' hy
    · exact absurd hy' hy
    · exact Or.inr (Or.inr ⟨hx, hz, r.trans _ _ _ h1 h2⟩)
  total x y hxy := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · have hne : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
      exact (s.total _ _ hne).imp (fun h => Or.inl ⟨hx, hy, h⟩) fun h => Or.inl ⟨hy, hx, h⟩
    · exact Or.inl (Or.inr (Or.inl ⟨hx, hy⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx⟩))
    · exact (r.total x y hxy).imp (fun h => Or.inr (Or.inr ⟨hx, hy, h⟩))
        fun h => Or.inr (Or.inr ⟨hy, hx, h⟩)

/-- On alternatives of `S`, the extension of `s` agrees with `s`. -/
theorem extend_prefers_of_mem {S : Set A} (s : Ranking S) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    (r.extend s).Prefers x y ↔ s.Prefers ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [extend, hx, hy]

/-- The restriction of a ranking to the alternatives in `S`. -/
def restrict (S : Set A) : Ranking S where
  Prefers x y := r.Prefers x y
  irrefl x := r.irrefl x
  trans x y z := r.trans x y z
  total x y hxy := r.total x y fun h => hxy (Subtype.ext h)

@[simp] theorem restrict_prefers {S : Set A} {x y : S} :
    (r.restrict S).Prefers x y ↔ r.Prefers x y := Iff.rfl

/-- `r.extend s` ranks `x` above `y` when both lie in `S` and `s` ranks `x` above `y`, when
`x ∈ S` and `y ∉ S`, or when neither lies in `S` and `r` ranks `x` above `y`. -/
theorem extend_prefers_iff {S : Set A} (s : Ranking S) {x y : A} :
    (r.extend s).Prefers x y ↔
      (∃ (hx : x ∈ S) (hy : y ∈ S), s.Prefers ⟨x, hx⟩ ⟨y, hy⟩) ∨ (x ∈ S ∧ y ∉ S) ∨
        (x ∉ S ∧ y ∉ S ∧ r.Prefers x y) :=
  Iff.rfl

/-- The extension of a ranking of `S` ranks the alternatives of `S` above the others. -/
theorem extend_prefers_of_mem_of_notMem {S : Set A} (s : Ranking S) {x y : A} (hx : x ∈ S)
    (hy : y ∉ S) : (r.extend s).Prefers x y :=
  Or.inr (Or.inl ⟨hx, hy⟩)

/-- Off `S`, the extension of a ranking of `S` agrees with `r`. -/
theorem extend_prefers_of_notMem {S : Set A} (s : Ranking S) {x y : A} (hx : x ∉ S)
    (hy : y ∉ S) : (r.extend s).Prefers x y ↔ r.Prefers x y := by
  simp [extend_prefers_iff, hx, hy]

/-- Two rankings that agree on whether `a` is above `b` also agree on whether `b` is above
`a`. -/
theorem prefers_iff_swap {s t : Ranking A} {a b : A} (h : s.Prefers a b ↔ t.Prefers a b) :
    s.Prefers b a ↔ t.Prefers b a := by
  by_cases hab : a = b
  · subst hab; exact h
  · rw [← s.not_prefers_iff hab, ← t.not_prefers_iff hab, h]

/-- Transport a strict ranking along an equivalence of alternatives. -/
def relabel {B : Type*} (e : A ≃ B) : Ranking B where
  Prefers x y := r.Prefers (e.symm x) (e.symm y)
  irrefl _ := r.irrefl _
  trans _ _ _ := r.trans _ _ _
  total _ _ hxy := r.total _ _ fun h => hxy (e.symm.injective h)

@[simp] theorem relabel_prefers {B : Type*} (e : A ≃ B) {x y : B} :
    (r.relabel e).Prefers x y ↔ r.Prefers (e.symm x) (e.symm y) := Iff.rfl

/-- Two alternatives `a, b` are **adjacent** in `r` with `a` immediately above `b`. -/
@[expose] def Adjacent (a b : A) : Prop :=
  r.Prefers a b ∧ ∀ c, r.Prefers a c → ¬ r.Prefers c b

theorem Adjacent.unique_right {r : Ranking A} {a b c : A}
    (hab : r.Adjacent a b) (hac : r.Adjacent a c) : b = c := by
  by_contra hbc
  rcases r.total b c hbc with h | h
  · exact hac.2 b hab.1 h
  · exact hab.2 c hac.1 h

theorem adjacent_relabel_swap_prefers [DecidableEq A] {r : Ranking A} {a b : A}
    (hadj : r.Adjacent a b) {x y : A} :
    (r.relabel (Equiv.swap a b)).Prefers x y ↔
      if x = a ∧ y = b then False
      else if x = b ∧ y = a then True
      else r.Prefers x y := by
  have hab : a ≠ b := r.ne_of_prefers hadj.1
  have hstep : ∀ z, z ≠ a → z ≠ b → (r.Prefers z a ↔ r.Prefers z b) := fun z hza hzb =>
    ⟨fun hza' => r.trans z a b hza' hadj.1, fun hzb' =>
      r.prefers_of_not_prefers hza.symm fun haz => hadj.2 z haz hzb'⟩
  have hstep' : ∀ z, z ≠ a → z ≠ b → (r.Prefers a z ↔ r.Prefers b z) := fun z hza hzb => by
    rw [← r.not_prefers_iff hza, ← r.not_prefers_iff hzb, hstep z hza hzb]
  rw [relabel_prefers, Equiv.symm_swap, Equiv.swap_apply_def, Equiv.swap_apply_def]
  rcases eq_or_ne x a with rfl | hxa
  · rcases eq_or_ne y x with rfl | hya
    · simp [hab, r.irrefl]
    · rcases eq_or_ne y b with rfl | hyb
      · simp [hya, r.asymm hadj.1]
      · simpa [hab, hya, hyb] using (hstep' y hya hyb).symm
  · rcases eq_or_ne x b with rfl | hxb
    · rcases eq_or_ne y a with rfl | hya
      · simp [hab.symm, hadj.1]
      · rcases eq_or_ne y x with rfl | hyb
        · simp [hxa, r.irrefl]
        · simpa [hxa, hya, hyb] using hstep' y hya hyb
    · rcases eq_or_ne y a with rfl | hya
      · simpa [hxa, hxb] using (hstep x hxa hxb).symm
      · rcases eq_or_ne y b with rfl | hyb
        · simpa [hxa, hxb, hya] using hstep x hxa hxb
        · simp [hxa, hxb, hya, hyb]

/-- The strict ranking on `Fin n` induced by a permutation `π : Equiv.Perm (Fin n)`, listing
alternatives from most preferred (`π 0`) to least preferred (`π (n - 1)`), so `a` is preferred
to `b` when `π.symm a < π.symm b`. -/
def ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Ranking (Fin n) where
  Prefers a b := π.symm a < π.symm b
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  total _ _ hab := lt_or_gt_of_ne (π.symm.injective.ne hab)

@[simp] theorem ofPerm_prefers {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : Fin n} :
    (ofPerm π).Prefers a b ↔ π.symm a < π.symm b := Iff.rfl

theorem ofPerm_relabel {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    (ofPerm π).relabel σ = ofPerm (π.trans σ) := by
  ext a b
  simp [ofPerm_prefers, relabel_prefers]

theorem ofPerm_adjacent {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.val + 1 < n) :
    (ofPerm π).Adjacent (π k) (π ⟨k.val + 1, hk⟩) := by
  refine ⟨by simp [Fin.lt_def], fun c h1 h2 => ?_⟩
  simp only [ofPerm_prefers, Equiv.symm_apply_apply, Fin.lt_def] at h1 h2
  omega

section FiniteRank

variable [Fintype A]

/-- The finite set of alternatives strictly ranked above `a` in `r`. -/
noncomputable def aboveSet (a : A) : Finset A :=
  letI := Classical.decPred fun x => r.Prefers x a
  Finset.univ.filter fun x => r.Prefers x a

theorem mem_aboveSet {a x : A} : x ∈ r.aboveSet a ↔ r.Prefers x a := by
  classical
  unfold aboveSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem notMem_aboveSet_self (a : A) : a ∉ r.aboveSet a :=
  fun h => r.irrefl a (r.mem_aboveSet.1 h)

theorem notMem_aboveSet_of_prefers {r : Ranking A} {a b : A} (h : r.Prefers a b) :
    b ∉ r.aboveSet a :=
  fun hb => r.asymm h (r.mem_aboveSet.1 hb)

theorem aboveSet_of_adjacent {r : Ranking A} {a b : A} [DecidableEq A]
    (hadj : r.Adjacent a b) : r.aboveSet b = insert a (r.aboveSet a) := by
  ext x
  simp only [mem_aboveSet, Finset.mem_insert]
  rcases eq_or_ne x a with rfl | hxa
  · exact iff_of_true hadj.1 (Or.inl rfl)
  · exact ⟨fun hxb => Or.inr (r.prefers_of_not_prefers hxa.symm fun hax => hadj.2 x hax hxb),
      fun h => h.elim (absurd · hxa) fun hxa' => r.trans x a b hxa' hadj.1⟩

/-- The 0-based position (rank) of `a` in `r`: the number of alternatives strictly above `a`. -/
noncomputable def rankNat (a : A) : ℕ :=
  (r.aboveSet a).card

theorem rankNat_lt_card (a : A) : r.rankNat a < Fintype.card A := by
  unfold rankNat
  have hsub : r.aboveSet a ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have ha : a ∈ r.aboveSet a := h.symm ▸ Finset.mem_univ a
    exact r.irrefl a (r.mem_aboveSet.1 ha)
  have hlt := Finset.card_lt_card hsub
  rwa [Finset.card_univ] at hlt

private theorem rankNat_lt_of_prefers {a b : A} (h : r.Prefers a b) :
    r.rankNat a < r.rankNat b := by
  unfold rankNat
  have hsub : r.aboveSet a ⊂ r.aboveSet b := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, r.mem_aboveSet.2 h, fun ha => r.irrefl a (r.mem_aboveSet.1 ha)⟩
    · intro x hx
      exact r.mem_aboveSet.2 (r.trans x a b (r.mem_aboveSet.1 hx) h)
  exact Finset.card_lt_card hsub

theorem rankNat_lt_iff {a b : A} : r.rankNat a < r.rankNat b ↔ r.Prefers a b := by
  refine ⟨fun h => ?_, r.rankNat_lt_of_prefers⟩
  have hab : a ≠ b := fun he => (he ▸ h).false
  exact (r.total a b hab).resolve_right fun hba => (r.rankNat_lt_of_prefers hba).asymm h

theorem rankNat_injective : Function.Injective r.rankNat := by
  intro a b h
  by_contra hab
  rcases r.total a b hab with h' | h'
  · exact (r.rankNat_lt_of_prefers h').ne h
  · exact (r.rankNat_lt_of_prefers h').ne h.symm

/-- The unique order-preserving bijection `Fin (Fintype.card A) ≃ A` listing alternatives from top
(`0`) to bottom (`card A - 1`). -/
noncomputable def rankEquiv : Fin (Fintype.card A) ≃ A :=
  let f : A → Fin (Fintype.card A) := fun a => ⟨r.rankNat a, r.rankNat_lt_card a⟩
  have hf : Function.Injective f := fun _ _ h => r.rankNat_injective (congrArg Fin.val h)
  (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, (Fintype.card_fin _).symm⟩)).symm

theorem rankEquiv_symm_val (a : A) : (r.rankEquiv.symm a).val = r.rankNat a := by
  simp [rankEquiv]

theorem rankEquiv_prefers_iff {j k : Fin (Fintype.card A)} :
    r.Prefers (r.rankEquiv j) (r.rankEquiv k) ↔ j < k := by
  rw [← r.rankNat_lt_iff, ← r.rankEquiv_symm_val, ← r.rankEquiv_symm_val,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.lt_def]

theorem adjacent_iff_rankNat {a b : A} :
    r.Adjacent a b ↔ r.rankNat b = r.rankNat a + 1 := by
  constructor
  · rintro ⟨hab, hno⟩
    have hlt : r.rankNat a < r.rankNat b := r.rankNat_lt_of_prefers hab
    by_contra hne
    have hmid : r.rankNat a + 1 < r.rankNat b := by omega
    have hbd : r.rankNat a + 1 < Fintype.card A := hmid.trans (r.rankNat_lt_card b)
    let c := r.rankEquiv ⟨r.rankNat a + 1, hbd⟩
    have hc : r.rankNat c = r.rankNat a + 1 := by
      rw [← r.rankEquiv_symm_val]; simp [c]
    exact hno c (r.rankNat_lt_iff.1 (by omega)) (r.rankNat_lt_iff.1 (by omega))
  · intro h
    refine ⟨r.rankNat_lt_iff.1 (by omega), fun c hac hcb => ?_⟩
    have h1 := r.rankNat_lt_of_prefers hac
    have h2 := r.rankNat_lt_of_prefers hcb
    omega

end FiniteRank

theorem isTop_or_exists_adjacent [Finite A] (c : A) :
    r.IsTop c ∨ ∃ p : A, r.Adjacent p c := by
  have := Fintype.ofFinite A
  cases h : r.rankNat c with
  | zero =>
    left
    have hempty : r.aboveSet c = ∅ := Finset.card_eq_zero.1 h
    exact fun x hxc => r.prefers_of_not_prefers hxc fun hxc' => by
      simpa [hempty] using r.mem_aboveSet.2 hxc'
  | succ k =>
    right
    have hk : k < Fintype.card A := by have := r.rankNat_lt_card c; omega
    refine ⟨r.rankEquiv ⟨k, hk⟩, r.adjacent_iff_rankNat.2 ?_⟩
    rw [h, ← r.rankEquiv_symm_val, Equiv.symm_apply_apply]

end Ranking

namespace WeakRanking

variable (R : WeakRanking A)

/-- The strict part of a weak ranking: `a` is ranked strictly above `b`. -/
@[expose] def Prefers (a b : A) : Prop := ¬ R.AtLeast b a

theorem refl (a : A) : R.AtLeast a a := (R.total a a).elim id id

instance isPreorder (R : WeakRanking A) : IsPreorder A R.AtLeast where
  refl := R.refl
  trans := R.trans

instance instTotal (R : WeakRanking A) : Std.Total R.AtLeast := ⟨R.total⟩

theorem atLeast_of_prefers {a b : A} (h : R.Prefers a b) : R.AtLeast a b :=
  (R.total a b).resolve_right h

theorem prefers_irrefl (a : A) : ¬ R.Prefers a a := fun h => h (R.refl a)

theorem prefers_asymm {a b : A} (h : R.Prefers a b) : ¬ R.Prefers b a :=
  fun h' => h' (R.atLeast_of_prefers h)

theorem prefers_trans {a b c : A} (hab : R.Prefers a b) (hbc : R.Prefers b c) :
    R.Prefers a c :=
  fun hca => hbc (R.trans _ _ _ hca (R.atLeast_of_prefers hab))

/-- `b` is ranked strictly above every other alternative. -/
@[expose] def IsTop (b : A) : Prop := ∀ x, x ≠ b → R.Prefers b x

/-- `b` is ranked strictly below every other alternative. -/
@[expose] def IsBottom (b : A) : Prop := ∀ x, x ≠ b → R.Prefers x b

/-- Move the alternatives of `S` strictly above `Sᶜ`, keeping `R`'s weak order within `S` and
within `Sᶜ`. -/
def toTopSet (S : Set A) : WeakRanking A where
  AtLeast x y := (x ∈ S ∧ y ∉ S) ∨ ((x ∈ S ↔ y ∈ S) ∧ R.AtLeast x y)
  total x y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact (R.total x y).imp (fun h => Or.inr ⟨iff_of_true hx hy, h⟩)
        fun h => Or.inr ⟨iff_of_true hy hx, h⟩
    · exact Or.inl (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact (R.total x y).imp (fun h => Or.inr ⟨iff_of_false hx hy, h⟩)
        fun h => Or.inr ⟨iff_of_false hy hx, h⟩
  trans x y z := by
    rintro (⟨hx, hy⟩ | ⟨hxy, h1⟩) (⟨hy', hz⟩ | ⟨hyz, h2⟩)
    · exact absurd hy' hy
    · exact Or.inl ⟨hx, fun hz => hy (hyz.2 hz)⟩
    · exact Or.inl ⟨hxy.2 hy', hz⟩
    · exact Or.inr ⟨hxy.trans hyz, R.trans _ _ _ h1 h2⟩

theorem toTopSet_atLeast_iff_of_mem {S : Set A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    (R.toTopSet S).AtLeast x y ↔ R.AtLeast x y :=
  ⟨fun h => h.elim (fun h => absurd hy h.2) And.right,
    fun h => Or.inr ⟨iff_of_true hx hy, h⟩⟩

theorem toTopSet_prefers_of_mem_of_notMem {S : Set A} {x y : A} (hx : x ∈ S) (hy : y ∉ S) :
    (R.toTopSet S).Prefers x y :=
  fun h => h.elim (fun ⟨hy', _⟩ => hy hy') fun ⟨hyx, _⟩ => hy (hyx.2 hx)

theorem toTopSet_mem_of_atLeast {S : Set A} {x y : A}
    (hy : y ∈ S) (h : (R.toTopSet S).AtLeast x y) : x ∈ S :=
  by_contra fun hx => R.toTopSet_prefers_of_mem_of_notMem hy hx h

theorem toTopSet_prefers_of_prefers {S : Set A} {x y : A}
    (hS : x ∈ S → y ∈ S) (h : R.Prefers y x) : (R.toTopSet S).Prefers y x :=
  fun hxy => hxy.elim (fun ⟨hx, hy⟩ => hy (hS hx)) fun ⟨_, h'⟩ => h h'

/-- The weak ranking induced by a score function into a totally preordered type: smaller score is
weakly preferred (`f x ≤ f y`). -/
@[expose] def ofPreorder {β : Type*} [LE β] [IsTrans β (· ≤ ·)]
    [Std.Total (· ≤ · : β → β → Prop)] (f : A → β) : WeakRanking A where
  AtLeast x y := f x ≤ f y
  total _ _ := Std.Total.total _ _
  trans _ _ _ := _root_.trans

@[simp] theorem ofPreorder_atLeast {β : Type*} [LE β] [IsTrans β (· ≤ ·)]
    [Std.Total (· ≤ · : β → β → Prop)] (f : A → β) {x y : A} :
    (ofPreorder f).AtLeast x y ↔ f x ≤ f y :=
  Iff.rfl

@[simp] theorem ofPreorder_prefers {β : Type*} [LinearOrder β] (f : A → β) {x y : A} :
    (ofPreorder f).Prefers x y ↔ f x < f y :=
  not_le

end WeakRanking

/-- A ranking, viewed as a weak ranking with no ties. -/
@[expose] def Ranking.toWeakRanking (r : Ranking A) : WeakRanking A where
  AtLeast a b := a = b ∨ r.Prefers a b
  total a b := by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · exact (r.total a b h).imp Or.inr Or.inr
  trans a b c := by
    rintro (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (r.trans _ _ _ hab hbc)

@[simp] theorem Ranking.toWeakRanking_atLeast (r : Ranking A) {a b : A} :
    r.toWeakRanking.AtLeast a b ↔ a = b ∨ r.Prefers a b := Iff.rfl

@[simp] theorem Ranking.toWeakRanking_prefers (r : Ranking A) {a b : A} :
    r.toWeakRanking.Prefers a b ↔ r.Prefers a b := by
  constructor
  · intro h
    have hab : a ≠ b := fun hab => h (Or.inl hab.symm)
    exact (r.not_prefers_iff hab.symm).1 fun h' => h (Or.inr h')
  · rintro h (hba | hba)
    · exact r.ne_of_prefers h hba.symm
    · exact r.asymm h hba

/-- A **preference profile**: one ranking for each voter. -/
abbrev Profile (V A : Type*) := V → Ranking A

end Cslib.GameTheory.SocialChoice
