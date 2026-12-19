/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadK.Walks
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced rectangles and the Borodin–Razborov–Smolensky decomposition

Defines *balanced `s`-rectangles* (`BalancedRectangle`) over `Fin m → α`, proves the hypergraph
two-coloring lemma for bounded-frequency segment families, and derives the
Borodin–Razborov–Smolensky balanced rectangle cover theorem
(`NBP.exists_balancedRectangle_cover_of_isReadK`) together with its weighted union bound
(`BalancedRectangle.ncard_mul_le_of_cover`).

## Main definitions

* `Cslib.BranchingPrograms.BalancedRectangle`: a balanced `s`-rectangle over `Fin m → α`.
* `Cslib.BranchingPrograms.BalancedRectangle.toSet`: carrier set of a balanced rectangle.

## Main results

* `Cslib.BranchingPrograms.NBP.exists_balancedRectangle_cover_of_isReadK`: every syntactic
  read-`k`-times `NBP` on `m ≥ 64 * k ^ 2 * 4 ^ k` inputs is covered by at most
  `(P.wireCount + 1) ^ (4 * k ^ 2)` balanced `(m / (16 * 4 ^ k))`-rectangles.
* `Cslib.BranchingPrograms.BalancedRectangle.ncard_mul_le_of_cover`: weighted union bound for a
  set covered by a list of balanced rectangles.

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [E. A. Okol'nishnikova, *On Lower Bounds for Branching Programs*][Okolnishnikova1993]
-/

public section

namespace Cslib.BranchingPrograms

open Finset
open scoped BigOperators

/-! ### Balanced rectangles -/

/-- A *balanced `s`-rectangle* over `Fin m → α` is a set `{x | predLeft x ∧ predRight x}` where
`left` and `right` are disjoint coordinate sets of size at least `s` each, `predLeft` does not
depend on coordinates in `right`, and `predRight` does not depend on coordinates in `left`
[Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993]. -/
structure BalancedRectangle (m : ℕ) (α : Type*) (s : ℕ) where
  /-- The first distinguished coordinate set. -/
  left : Finset (Fin m)
  /-- The second distinguished coordinate set. -/
  right : Finset (Fin m)
  /-- The two distinguished coordinate sets are disjoint. -/
  disjoint : Disjoint left right
  /-- The first set has at least `s` coordinates. -/
  card_left : s ≤ left.card
  /-- The second set has at least `s` coordinates. -/
  card_right : s ≤ right.card
  /-- Predicate independent of `right`. -/
  predLeft : (Fin m → α) → Prop
  /-- Predicate independent of `left`. -/
  predRight : (Fin m → α) → Prop
  /-- `predLeft` does not depend on coordinates in `right`. -/
  indepLeft : ∀ x y, (∀ i ∉ right, x i = y i) → (predLeft x ↔ predLeft y)
  /-- `predRight` does not depend on coordinates in `left`. -/
  indepRight : ∀ x y, (∀ i ∉ left, x i = y i) → (predRight x ↔ predRight y)

/-- The set of inputs belonging to a balanced rectangle. -/
@[expose]
def BalancedRectangle.toSet {m s : ℕ} {α : Type*} (R : BalancedRectangle m α s) :
    Set (Fin m → α) :=
  {x | R.predLeft x ∧ R.predRight x}

/-- Transport a balanced rectangle along a coordinate-wise alphabet equivalence `e : α ≃ β`. -/
@[expose]
def BalancedRectangle.mapEquiv {m s : ℕ} {α β : Type*} (e : α ≃ β)
    (R : BalancedRectangle m α s) : BalancedRectangle m β s where
  left := R.left
  right := R.right
  disjoint := R.disjoint
  card_left := R.card_left
  card_right := R.card_right
  predLeft y := R.predLeft (e.symm ∘ y)
  predRight y := R.predRight (e.symm ∘ y)
  indepLeft _ _ h := R.indepLeft _ _ fun i hi => congrArg e.symm (h i hi)
  indepRight _ _ h := R.indepRight _ _ fun i hi => congrArg e.symm (h i hi)

/-- Transporting a balanced rectangle along an alphabet equivalence preserves its cardinality. -/
theorem BalancedRectangle.ncard_mapEquiv {m s : ℕ} {α β : Type*} (e : α ≃ β)
    (R : BalancedRectangle m α s) : (R.mapEquiv e).toSet.ncard = R.toSet.ncard := by
  have hImg : (fun x : Fin m → α => e ∘ x) '' R.toSet = (R.mapEquiv e).toSet := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [BalancedRectangle.toSet, BalancedRectangle.mapEquiv, Function.comp_def] using hx
    · intro hy
      exact ⟨e.symm ∘ y, hy, funext fun i => e.apply_symm_apply (y i)⟩
  have hinj : Function.Injective (fun x : Fin m → α => e ∘ x) :=
    fun _ _ h => funext fun i => e.injective (congrFun h i)
  rw [← hImg, Set.ncard_image_of_injective _ hinj]

/-- Glue assignments on `(R.left ∪ R.right)ᶜ`, `R.left`, and `R.right` into a full input
`Fin m → α`. -/
@[expose]
def BalancedRectangle.glue {m s : ℕ} {α : Type*} (R : BalancedRectangle m α s)
    (z : ↥(R.left ∪ R.right)ᶜ → α) (u : R.left → α) (w : R.right → α) (i : Fin m) : α :=
  if hA : i ∈ R.left then u ⟨i, hA⟩
  else if hB : i ∈ R.right then w ⟨i, hB⟩
  else z ⟨i, mem_compl.mpr (by simp [hA, hB])⟩

/-- Evaluating `R.glue z u w` on `R.left` recovers `u`. -/
theorem BalancedRectangle.glue_left {m s : ℕ} {α : Type*} (R : BalancedRectangle m α s)
    (z : ↥(R.left ∪ R.right)ᶜ → α) (u : R.left → α) (w : R.right → α) (i : R.left) :
    R.glue z u w i.val = u i := by
  simp [BalancedRectangle.glue, i.property]

/-- Evaluating `R.glue z u w` on `R.right` recovers `w`. -/
theorem BalancedRectangle.glue_right {m s : ℕ} {α : Type*} (R : BalancedRectangle m α s)
    (z : ↥(R.left ∪ R.right)ᶜ → α) (u : R.left → α) (w : R.right → α) (j : R.right) :
    R.glue z u w j.val = w j := by
  simp [BalancedRectangle.glue, disjoint_right.mp R.disjoint j.property, j.property]

/-- Evaluating `R.glue z u w` on `(R.left ∪ R.right)ᶜ` recovers `z`. -/
theorem BalancedRectangle.glue_compl {m s : ℕ} {α : Type*} (R : BalancedRectangle m α s)
    (z : ↥(R.left ∪ R.right)ᶜ → α) (u : R.left → α) (w : R.right → α)
    (k : ↥(R.left ∪ R.right)ᶜ) : R.glue z u w k.val = z k := by
  have hk : k.val ∉ R.left ∧ k.val ∉ R.right := by simpa using k.property
  simp [BalancedRectangle.glue, hk.1, hk.2]

open scoped Classical in
/-- Left slice of `R` at a fixed exterior assignment `z : ↥(R.left ∪ R.right)ᶜ → α`. -/
@[expose]
noncomputable def BalancedRectangle.leftSlice {m s : ℕ} {α : Type*} [Fintype α] [Inhabited α]
    (R : BalancedRectangle m α s) (z : ↥(R.left ∪ R.right)ᶜ → α) : Finset (R.left → α) :=
  Finset.univ.filter fun u => R.predLeft (R.glue z u fun _ => default)

open scoped Classical in
/-- Right slice of `R` at a fixed exterior assignment `z : ↥(R.left ∪ R.right)ᶜ → α`. -/
@[expose]
noncomputable def BalancedRectangle.rightSlice {m s : ℕ} {α : Type*} [Fintype α] [Inhabited α]
    (R : BalancedRectangle m α s) (z : ↥(R.left ∪ R.right)ᶜ → α) : Finset (R.right → α) :=
  Finset.univ.filter fun w => R.predRight (R.glue z (fun _ => default) w)

/-- Membership of a glued assignment in `R.toSet` factors into `R.leftSlice z` and
`R.rightSlice z`. -/
theorem BalancedRectangle.mem_glue_iff {m s : ℕ} {α : Type*} [Fintype α] [Inhabited α]
    (R : BalancedRectangle m α s) (z : ↥(R.left ∪ R.right)ᶜ → α)
    (u : R.left → α) (w : R.right → α) :
    R.glue z u w ∈ R.toSet ↔ u ∈ R.leftSlice z ∧ w ∈ R.rightSlice z := by
  classical
  simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, BalancedRectangle.leftSlice,
    BalancedRectangle.rightSlice, mem_filter, mem_univ, true_and]
  exact and_congr (R.indepLeft _ _ fun i hiB => by simp [BalancedRectangle.glue, hiB])
    (R.indepRight _ _ fun i hiA => by simp [BalancedRectangle.glue, hiA])

/-- Fiberwise product decomposition of the cardinality of a balanced rectangle over exterior
assignments `z : ↥(R.left ∪ R.right)ᶜ → α`. -/
theorem BalancedRectangle.ncard_eq_sum_slice {m s : ℕ} {α : Type*} [Fintype α] [Inhabited α]
    (R : BalancedRectangle m α s) :
    R.toSet.ncard =
      ∑ z : ↥(R.left ∪ R.right)ᶜ → α, #(R.leftSlice z) * #(R.rightSlice z) := by
  classical
  have hself (x : Fin m → α) :
      R.glue (fun k => x k.val) (fun i => x i.val) (fun j => x j.val) = x :=
    funext fun i => by simp only [BalancedRectangle.glue]; split_ifs <;> rfl
  rw [Set.ncard_eq_toFinset_card',
    card_bij' (t := Finset.univ.sigma fun z => R.leftSlice z ×ˢ R.rightSlice z)
      (fun x _ => ⟨fun k => x k.val, (fun i => x i.val, fun j => x j.val)⟩)
      (fun p _ => R.glue p.1 p.2.1 p.2.2)
      (fun x hx => mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ((R.mem_glue_iff ..).mp
        (by rw [hself]; exact Set.mem_toFinset.mp hx))⟩)
      (fun p hp => Set.mem_toFinset.mpr
        ((R.mem_glue_iff ..).mpr (mem_product.mp (mem_sigma.mp hp).2)))
      (fun x _ => hself x)
      (fun p _ => Sigma.ext (funext (R.glue_compl p.1 p.2.1 p.2.2))
        (heq_of_eq (Prod.ext (funext (R.glue_left p.1 p.2.1 p.2.2))
          (funext (R.glue_right p.1 p.2.1 p.2.2))))),
    card_sigma]
  exact Finset.sum_congr rfl fun z _ => card_product _ _

/-- Weighted union bound for a finite set covered by a list of balanced rectangles whose sizes
satisfy `R.toSet.ncard * c ≤ M`. -/
theorem BalancedRectangle.ncard_mul_le_of_cover {m s : ℕ} {α : Type*} [Finite α]
    (S : Set (Fin m → α)) (cover : List (BalancedRectangle m α s)) (c M : ℕ)
    (hcover : ∀ x ∈ S, ∃ R ∈ cover, x ∈ R.toSet)
    (hcard : ∀ R ∈ cover, R.toSet.ncard * c ≤ M) :
    S.ncard * c ≤ cover.length * M := by
  classical
  have := Fintype.ofFinite α
  have hsub : S.toFinset ⊆ cover.toFinset.biUnion fun R => R.toSet.toFinset := fun x hx => by
    obtain ⟨R, hR, hxR⟩ := hcover x (Set.mem_toFinset.mp hx)
    exact mem_biUnion.mpr ⟨R, List.mem_toFinset.mpr hR, Set.mem_toFinset.mpr hxR⟩
  calc S.ncard * c = #S.toFinset * c := by rw [Set.ncard_eq_toFinset_card']
    _ ≤ (∑ R ∈ cover.toFinset, #R.toSet.toFinset) * c :=
        Nat.mul_le_mul_right c ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ R ∈ cover.toFinset, R.toSet.ncard * c := by
        simp only [Finset.sum_mul, Set.ncard_eq_toFinset_card']
    _ ≤ ∑ _R ∈ cover.toFinset, M := sum_le_sum fun R hR => hcard R (List.mem_toFinset.mp hR)
    _ = #cover.toFinset * M := by simp
    _ ≤ cover.length * M := Nat.mul_le_mul_right M (List.toFinset_card_le cover)

/-! ### Hypergraph two-coloring -/

/-- Separation count for disjoint sets `P, Q ⊆ Fin q` of size at most `k`: at least `2 ^ q / 4 ^ k`
subsets `S : Finset (Fin q)` satisfy `P ⊆ S` and `Disjoint Q S`. -/
private theorem two_pow_le_card_sep {q k : ℕ} (P Q : Finset (Fin q))
    (hd : Disjoint P Q) (hP : #P ≤ k) (hQ : #Q ≤ k) :
    2 ^ q ≤ 4 ^ k * #{S : Finset (Fin q) | P ⊆ S ∧ Disjoint Q S} := by
  classical
  have hdisj (T) (hT : T ∈ (P ∪ Q)ᶜ.powerset) : Disjoint P T ∧ Disjoint Q T :=
    disjoint_union_left.mp (subset_compl_iff_disjoint_left.mp (mem_powerset.mp hT))
  have hle : #((P ∪ Q)ᶜ.powerset) ≤ #{S : Finset (Fin q) | P ⊆ S ∧ Disjoint Q S} :=
    card_le_card_of_injOn (P ∪ ·)
      (fun T hT => mem_filter.mpr ⟨mem_univ _, subset_union_left,
        disjoint_union_right.mpr ⟨hd.symm, (hdisj T hT).2⟩⟩)
      (fun T₁ hT₁ T₂ hT₂ h => by
        simpa [union_sdiff_cancel_left (hdisj T₁ hT₁).1,
          union_sdiff_cancel_left (hdisj T₂ hT₂).1] using congrArg (· \ P) h)
  rw [card_powerset, card_compl, Fintype.card_fin, card_union_of_disjoint hd] at hle
  calc 2 ^ q ≤ 2 ^ (2 * k + (q - (#P + #Q))) :=
        Nat.pow_le_pow_right (by decide) (by linarith [le_add_tsub (a := q) (b := #P + #Q)])
    _ = 4 ^ k * 2 ^ (q - (#P + #Q)) := by rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
    _ ≤ 4 ^ k * #{S : Finset (Fin q) | P ⊆ S ∧ Disjoint Q S} := Nat.mul_le_mul_left _ hle

/-- First-moment double-counting bound: for any family `occ : Fin m → Finset (Fin q)` of sets of
size at most `k`, the number of disjoint pairs in `V × V` is bounded by `4 ^ k / 2 ^ q` times the
sum over `S : Finset (Fin q)` of `#{i ∈ V | occ i ⊆ S} * #{j ∈ V | Disjoint (occ j) S}`. -/
private theorem two_pow_mul_sum_disjoint_le {m k q : ℕ} (V : Finset (Fin m))
    (occ : Fin m → Finset (Fin q)) (hocc : ∀ i, #(occ i) ≤ k) :
    2 ^ q * ∑ i ∈ V, #{j ∈ V | Disjoint (occ i) (occ j)} ≤
      4 ^ k * ∑ S : Finset (Fin q),
        #{i ∈ V | occ i ⊆ S} * #{j ∈ V | Disjoint (occ j) S} := by
  classical
  calc _ = ∑ i ∈ V, ∑ j ∈ V, if Disjoint (occ i) (occ j) then 2 ^ q else 0 := by
        simp only [card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    _ ≤ ∑ i ∈ V, ∑ j ∈ V, 4 ^ k * #{S : Finset (Fin q) | occ i ⊆ S ∧ Disjoint (occ j) S} :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => if hd : Disjoint (occ i) (occ j) then
          (ite_eq_left hd).symm ▸ two_pow_le_card_sep _ _ hd (hocc i) (hocc j)
        else (ite_eq_right hd).symm ▸ Nat.zero_le _
    _ = _ := by
        simp only [← Finset.mul_sum, card_filter, Finset.sum_mul_sum, mul_ite, mul_one, mul_zero,
          ← ite_and, and_comm]
        exact congrArg (4 ^ k * ·)
          (Finset.sum_comm.trans (sum_congr rfl fun _ _ => Finset.sum_comm)).symm

/-- **Hypergraph two-coloring lemma**: given a family `U : Fin q → Finset (Fin m)` of segments
each of size at most `m / (4 * k)` where every coordinate belongs to at most `k` segments, and an
excluded set `W` of at most `4 * k ^ 2` coordinates, there is a subset `S` of segments and
disjoint sets `A, B ⊆ Fin m \ W` of size at least `m / (16 * 4 ^ k)` each such that segments in
`S` avoid `B` and segments outside `S` avoid `A`. -/
private theorem exists_balanced_disjoint_sets_of_bounded_freq {m k q : ℕ}
    (hk : 1 ≤ k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (U : Fin q → Finset (Fin m))
    (hU_card : ∀ a, #(U a) ≤ m / (4 * k))
    (hU_freq : ∀ i, #{a : Fin q | i ∈ U a} ≤ k)
    (W : Finset (Fin m)) (hW : #W ≤ 4 * k ^ 2) :
    ∃ (S : Finset (Fin q)) (A B : Finset (Fin m)),
      Disjoint A B ∧ Disjoint A W ∧ Disjoint B W ∧
      (∀ a ∈ S, Disjoint (U a) B) ∧
      (∀ a ∉ S, Disjoint (U a) A) ∧
      m / (16 * 4 ^ k) ≤ #A ∧ m / (16 * 4 ^ k) ≤ #B := by
  classical
  let occ (i : Fin m) : Finset (Fin q) := Finset.univ.filter fun a => i ∈ U a
  let Z : Finset (Fin m) := Finset.univ.filter fun i => occ i = ∅
  by_cases hZ : m ≤ 2 * #Z
  · obtain ⟨A, hAZ', hAcard⟩ := exists_subset_card_eq (Nat.div_le_self #(Z \ W) 2)
    have hhalf_ge : m / (16 * 4 ^ k) ≤ #(Z \ W) / 2 := by
      have : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) 4
      have : 64 * k ^ 2 * 4 ≤ m := (Nat.mul_le_mul_left _ this).trans hm
      have := le_card_sdiff W Z
      exact (Nat.div_le_div_left (by omega : 8 ≤ 16 * 4 ^ k) (by omega)).trans (by omega)
    refine ⟨∅, A, (Z \ W) \ A, disjoint_sdiff, disjoint_of_subset_left hAZ' sdiff_disjoint,
      disjoint_of_subset_left sdiff_subset sdiff_disjoint, fun _ ha => (notMem_empty _ ha).elim,
      fun a _ => disjoint_right.mpr fun i hiA hia => notMem_empty a
        ((mem_filter.mp (mem_sdiff.mp (hAZ' hiA)).1).2 ▸ mem_filter.mpr ⟨mem_univ a, hia⟩),
      hAcard ▸ hhalf_ge, hhalf_ge.trans
        (by linarith [card_sdiff_add_card_eq_card hAZ', Nat.div_mul_le_self #(Z \ W) 2])⟩
  · have hV : m ≤ 2 * #Zᶜ := by linarith [show #Zᶜ + #Z = m by simp]
    let A₀ (S : Finset (Fin q)) := Zᶜ.filter fun i => occ i ⊆ S
    let B₀ (S : Finset (Fin q)) := Zᶜ.filter fun i => Disjoint (occ i) S
    let D := ∑ i ∈ Zᶜ, #{j ∈ Zᶜ | Disjoint (occ i) (occ j)}
    have hpartners : ∀ i ∈ Zᶜ, m ≤ 4 * #{j ∈ Zᶜ | Disjoint (occ i) (occ j)} := fun i _ =>
      have hbad : 4 * #((occ i).biUnion U) ≤ m := (Nat.mul_le_mul_left 4 <| card_biUnion_le.trans <|
        (sum_le_card_nsmul _ _ _ fun a _ => hU_card a).trans
          (Nat.mul_le_mul_right _ (hU_freq i))).trans (mul_assoc 4 k _ ▸ Nat.mul_div_le m (4 * k))
      have hle : #Zᶜ - #((occ i).biUnion U) ≤ #{j ∈ Zᶜ | Disjoint (occ i) (occ j)} :=
        (le_card_sdiff _ _).trans (card_le_card fun j hj => mem_filter.mpr ⟨(mem_sdiff.mp hj).1,
          disjoint_left.mpr fun a hai haj =>
            (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨a, hai, (mem_filter.mp haj).2⟩)⟩)
      by omega
    have h1 : m ^ 2 ≤ 8 * D := by
      nlinarith [show #Zᶜ * m ≤ 4 * D by simpa [D, Finset.mul_sum] using sum_le_sum hpartners]
    have h2 : 2 ^ q * D ≤ 4 ^ k * ∑ S, #(A₀ S) * #(B₀ S) :=
      two_pow_mul_sum_disjoint_le Zᶜ occ hU_freq
    obtain ⟨S, -, hS⟩ : ∃ S ∈ univ, m ^ 2 ≤ 8 * 4 ^ k * (#(A₀ S) * #(B₀ S)) :=
      exists_le_of_sum_le univ_nonempty <| by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Nat.cast_id]
        nlinarith [Nat.mul_le_mul_left (2 ^ q) h1, Nat.mul_le_mul_left 8 h2]
    have hpart (X Y : Finset (Fin m)) (hXY : m ^ 2 ≤ 8 * 4 ^ k * (#X * #Y)) :
        m / (16 * 4 ^ k) ≤ #(X \ W) :=
      have hX : m ≤ 8 * 4 ^ k * #X := Nat.le_of_mul_le_mul_right ((sq m ▸ hXY).trans
        (mul_assoc _ #X #Y ▸ Nat.mul_le_mul_left _ (by simpa using card_le_univ Y)))
        (lt_of_lt_of_le (by positivity) hm)
      Nat.div_le_of_le_mul (by nlinarith [card_le_card_sdiff_add_card (s := X) (t := W)])
    refine ⟨S, A₀ S \ W, B₀ S \ W, disjoint_left.mpr fun i hiA hiB =>
        let ⟨hiZ, hiS⟩ := mem_filter.mp (mem_sdiff.mp hiA).1
        let ⟨a, ha⟩ := ne_empty_iff_nonempty.mp (by simpa [Z] using mem_compl.mp hiZ)
        disjoint_left.mp (mem_filter.mp (mem_sdiff.mp hiB).1).2 ha (hiS ha),
      sdiff_disjoint, sdiff_disjoint,
      fun a haS => disjoint_right.mpr fun i hiB hia => disjoint_left.mp
        (mem_filter.mp (mem_sdiff.mp hiB).1).2 (mem_filter.mpr ⟨mem_univ a, hia⟩) haS,
      fun a haS => disjoint_right.mpr fun i hiA hia =>
        haS ((mem_filter.mp (mem_sdiff.mp hiA).1).2 (mem_filter.mpr ⟨mem_univ a, hia⟩)),
      hpart _ _ hS, hpart _ _ (mul_comm #(A₀ S) _ ▸ hS)⟩

/-! ### Borodin–Razborov–Smolensky balanced rectangle decomposition -/

namespace NBP

private theorem filterMap_finRange_getElem? {α : Type*} (n : ℕ) (l : List α) (h : l.length ≤ n) :
    (List.finRange n).filterMap (fun i : Fin n => l[i.val]?) = l := by
  change (List.finRange n).filterMap ((fun i => l[i]?) ∘ Fin.val) = l
  rw [← List.filterMap_map,
    show (List.finRange n).map Fin.val = List.range n from List.ext_getElem (by simp) (by simp),
    show n = l.length + (n - l.length) from (Nat.add_sub_of_le h).symm,
    List.range_add, List.filterMap_append, List.filterMap_range_getElem?,
    List.filterMap_eq_nil_iff.mpr fun i hi =>
      let ⟨_, _, he⟩ := List.mem_map.mp hi
      he ▸ List.getElem?_eq_none_iff.mpr (Nat.le_add_right _ _), List.append_nil]

/-- **Borodin–Razborov–Smolensky (1993) balanced rectangle cover theorem**: the accepting set of
any syntactic read-`k`-times nondeterministic branching program `P` on `m ≥ 64 * k ^ 2 * 4 ^ k`
inputs is covered by at most `(P.wireCount + 1) ^ (4 * k ^ 2)` balanced `s`-rectangles with
`s = m / (16 * 4 ^ k)` [Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993]. -/
theorem exists_balancedRectangle_cover_of_isReadK
    {m n k : ℕ} {α : Type*} [DecidableEq α] (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m) :
    ∃ cover : List (BalancedRectangle m α (m / (16 * 4 ^ k))),
      cover.length ≤ (P.wireCount + 1) ^ (4 * k ^ 2) ∧
      (∀ R ∈ cover, R.toSet ⊆ {x | P.Accepts x}) ∧
      (∀ x, P.Accepts x → ∃ R ∈ cover, x ∈ R.toSet) := by
  classical
  let Code := Fin (4 * k ^ 2) → Option (Edge P)
  let decode (c : Code) : List (Edge P) := (List.finRange (4 * k ^ 2)).filterMap c
  let segVars (edges : List (Edge P)) (a : Fin (edges.length + 1)) : Finset (Fin m) :=
    P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)
  let SegAct (edges : List (Edge P)) (x : Fin m → α) (a : Fin (edges.length + 1)) : Prop :=
    ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a), σ.Active x
  let ValidEdges (edges : List (Edge P)) : Prop := edges.length < 4 * k ^ 2 ∧
    (∀ a, #(segVars edges a) ≤ m / (4 * k)) ∧ (∀ i, #{a | i ∈ segVars edges a} ≤ k)
  have hrect (edges : List (Edge P)) (hve : ValidEdges edges) :
      ∃ R : BalancedRectangle m α (m / (16 * 4 ^ k)), R.toSet ⊆ {x | P.Accepts x} ∧
        ∀ x, (∀ e ∈ edges, e.on x = true) → (∀ a, SegAct edges x a) → x ∈ R.toSet := by
    let W : Finset (Fin m) := (edges.filterMap fun e => e.label.map Prod.fst).toFinset
    have hW : #W ≤ 4 * k ^ 2 :=
      ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)).trans (le_of_lt hve.1)
    obtain ⟨S, A, B, hAB, _, hBW, hS_B, hSc_A, hA, hB⟩ :=
      exists_balanced_disjoint_sets_of_bounded_freq hk hm (segVars edges) hve.2.1 hve.2.2 W hW
    refine ⟨{
      left := A, right := B, disjoint := hAB, card_left := hA, card_right := hB
      predLeft := fun x => (∀ e ∈ edges, e.on x = true) ∧ ∀ a ∈ S, SegAct edges x a
      predRight := fun x => ∀ a ∉ S, SegAct edges x a
      indepLeft := fun x y hxy => and_congr
        (forall₂_congr fun e he => iff_of_eq <| congrArg (· = true) <|
          e.on_eq_of_eq_on_label fun i a hla => hxy i (disjoint_right.mp hBW
            (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, he, by simp [hla]⟩))))
        (forall₂_congr fun a ha => exists_congr fun σ =>
          σ.active_iff_of_eq_on_reachVars fun i hi => hxy i (disjoint_left.mp (hS_B a ha) hi))
      indepRight := fun x y hxy => forall₂_congr fun a ha => exists_congr fun σ =>
        σ.active_iff_of_eq_on_reachVars fun i hi => hxy i (disjoint_left.mp (hSc_A a ha) hi)
    }, fun x ⟨⟨he, hS⟩, hSc⟩ => (accepts_iff_exists_active_walk P x).mpr
        (exists_active_walk_of_segments P x edges P.sourceNode P.targetNode he
          fun a => if ha : a ∈ S then hS a ha else hSc a ha),
      fun x he hs => ⟨⟨he, fun a _ => hs a⟩, fun a _ => hs a⟩⟩
  let validCodes : Finset Code := univ.filter fun c => ValidEdges (decode c)
  let rectOf (c : validCodes) := (hrect (decode c.val) (mem_filter.mp c.property).2).choose
  refine ⟨validCodes.attach.toList.map rectOf,
    (by simp : (validCodes.attach.toList.map rectOf).length = #validCodes) ▸
      (card_le_univ validCodes).trans_eq
        (by simp only [Code, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, card_edge]),
    fun R hR => let ⟨c, _, hEq⟩ := List.mem_map.mp hR
      hEq ▸ (hrect (decode c.val) (mem_filter.mp c.property).2).choose_spec.1,
    fun x hx => by
      obtain ⟨π, hπ⟩ := (accepts_iff_exists_active_walk P x).mp hx
      obtain ⟨edges, hcard, hcross, hwalk, hact⟩ :=
        exists_greedyCut P (m / (4 * k)) π.length π le_rfl
      obtain ⟨hlen, hfreq⟩ := greedyCut_length_and_freq P hk hread edges hcross hwalk
      let c : Code := fun i => edges[i.val]?
      have hdec : decode c = edges := filterMap_finRange_getElem? (4 * k ^ 2) edges (le_of_lt hlen)
      have hvc : c ∈ validCodes := mem_filter.mpr ⟨mem_univ _, hdec ▸ ⟨hlen, hcard, hfreq⟩⟩
      exact ⟨rectOf ⟨c, hvc⟩, List.mem_map.mpr ⟨⟨c, hvc⟩, mem_toList.mpr (mem_attach _ _), rfl⟩,
        (hrect (decode c) (mem_filter.mp hvc).2).choose_spec.2 x
          (hdec ▸ (hact x hπ).1) (hdec ▸ (hact x hπ).2)⟩⟩

end NBP

end Cslib.BranchingPrograms
