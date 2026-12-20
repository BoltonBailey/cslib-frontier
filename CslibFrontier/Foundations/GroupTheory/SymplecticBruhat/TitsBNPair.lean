/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# Abstract Bruhat–Tits `(B, N)`-Pairs and the Parabolic Subgroup Lattice

Abstract theory of Tits `(B, N)`-pairs (1962) and Bruhat double-coset decompositions (1956):
definition of the Weyl group `TitsWeylGroup B N`, Bruhat double cosets `bruhatDoubleCoset`,
the axiom structure `IsTitsBNPair`, unique double-coset decomposition, the Coxeter length /
exchange lemma, and the parabolic subgroup lattice order-isomorphism
`Set S ≃o {P : Subgroup G // B ≤ P}`.

## Main definitions

* `TitsWeylGroup`: Weyl group `W := N ⧸ (B ⊓ N)` realized as `N ⧸ B.subgroupOf N`.
* `bruhatDoubleCoset`: Bruhat double coset `B w B ⊆ G` attached to `w : TitsWeylGroup B N`.
* `IsTitsBNPair`: structure packaging Tits's five `(B, N)`-pair axioms.
* `titsStandardParabolic`: standard parabolic subgroup `P_J = ⋃_{w ∈ ⟨J⟩} B w B` for `J : Set S`.
* `titsStandardParabolicOrderIso`: order-isomorphism `Set S ≃o {P : Subgroup G // B ≤ P}`.

## Main results

* `bruhat_mem_iff_rep`: membership in `B w B` reduces to `B · nw · B` for any fixed lift `nw ∈ N`.
* `titsBNPair_bruhat_existsUnique`: every `g : G` lies in a unique Bruhat double coset `B w B`.
* `titsStandardParabolicOrderIso_apply`, `mem_titsStandardParabolic_iff`: unfolding specs for
  standard parabolics and the lattice order-isomorphism.
* `natCard_titsStandardParabolic`: there are exactly `2 ^ |S|` subgroups containing `B`.
* `tits_sup_normal_eq_standardParabolic`: every normal subgroup `M ⊴ G` satisfies `B ⊔ M = P_J`
  for some `J : Set S`.

## Implementation notes

The proof establishes disjointness of Bruhat double cosets by strong induction on minimal word
length in the generating set `S` of involutions (`HasTitsWordLen` / `IsTitsMinLen`). It then
proves the Tits length-step dichotomy (`tits_minLen_step`) and exchange property (`tits_exchange`),
which force both injectivity (`tits_mem_J_of_mem_closure`) and surjectivity
(`tits_parabolic_eq_of_le`) of the map `J ↦ P_J`.

## References

* F. Bruhat, *Sur les représentations induites des groupes de Lie*, Bull. Soc. Math. France (1956).
* J. Tits, *Théorème de Bruhat et sous-groupes paraboliques*, C. R. Acad. Sci. Paris (1962).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

universe u

/-- Weyl group `W := N ⧸ (B ⊓ N)` (realized as `N ⧸ B.subgroupOf N`) of a BN-pair. -/
@[nolint unusedArguments]
abbrev TitsWeylGroup {G : Type u} [Group G] (B N : Subgroup G)
    [(B.subgroupOf N).Normal] : Type u :=
  N ⧸ B.subgroupOf N

/-- Bruhat double coset `B w B ⊆ G` attached to `w : TitsWeylGroup B N`. -/
@[expose] def bruhatDoubleCoset {G : Type u} [Group G] (B N : Subgroup G)
    [(B.subgroupOf N).Normal] (w : TitsWeylGroup B N) : Set G :=
  {g : G | ∃ (b₁ b₂ : B) (nw : N),
    (QuotientGroup.mk nw : TitsWeylGroup B N) = w ∧ g = b₁.val * nw.val * b₂.val}

/-- J. Tits's `(B, N)`-pair axioms (1962). -/
structure IsTitsBNPair {G : Type u} [Group G] (B N : Subgroup G)
    [(B.subgroupOf N).Normal] (S : Set (TitsWeylGroup B N)) : Prop where
  /-- `B` and `N` generate `G`. -/
  sup_eq_top : B ⊔ N = ⊤
  /-- `S` generates the Weyl group `W = N ⧸ (B ⊓ N)`. -/
  closure_eq_top : Subgroup.closure S = ⊤
  /-- Simple reflections satisfy `s ^ 2 = 1`. -/
  sq_eq_one : ∀ s ∈ S, s ^ 2 = 1
  /-- Left Tits double-coset multiplication axiom `s B w ⊆ B w B ∪ B (s * w) B`. -/
  tits_mul : ∀ s ∈ S, ∀ (w : TitsWeylGroup B N) (ns nw : N) (b : B),
    (QuotientGroup.mk ns : TitsWeylGroup B N) = s →
    (QuotientGroup.mk nw : TitsWeylGroup B N) = w →
    ns.val * b.val * nw.val ∈ bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (s * w)
  /-- Non-normalization axiom `¬ (s B s⁻¹ ≤ B)`. -/
  not_conj_le : ∀ s ∈ S, ∀ ns : N,
    (QuotientGroup.mk ns : TitsWeylGroup B N) = s →
    ¬ ∀ b : B, ns.val * b.val * ns.val⁻¹ ∈ B

section DoubleCosetBasic

variable {G : Type u} [Group G] {B N : Subgroup G} [(B.subgroupOf N).Normal]

/-- Left multiplication by `b ∈ B` preserves a Bruhat double coset `B w B`. -/
lemma bruhat_mul_B_left {w : TitsWeylGroup B N} {g : G} (b : B)
    (hg : g ∈ bruhatDoubleCoset B N w) : b.val * g ∈ bruhatDoubleCoset B N w := by
  rcases hg with ⟨b₁, b₂, nw, hnw, rfl⟩
  exact ⟨b * b₁, b₂, nw, hnw, by simp [mul_assoc]⟩

/-- Right multiplication by `b ∈ B` preserves a Bruhat double coset `B w B`. -/
lemma bruhat_mul_B_right {w : TitsWeylGroup B N} {g : G} (b : B)
    (hg : g ∈ bruhatDoubleCoset B N w) : g * b.val ∈ bruhatDoubleCoset B N w := by
  rcases hg with ⟨b₁, b₂, nw, hnw, rfl⟩
  exact ⟨b₁, b₂ * b, nw, hnw, by simp [mul_assoc]⟩

/-- Membership in `B w B` depends only on the Weyl coset `w`: any fixed lift `nw ∈ N` of `w`
realizes `B w B = {b₁ * nw * b₂ | b₁, b₂ ∈ B}`. -/
theorem bruhat_mem_iff_rep {w : TitsWeylGroup B N} {nw : N}
    (hnw : (QuotientGroup.mk nw : TitsWeylGroup B N) = w) (g : G) :
    g ∈ bruhatDoubleCoset B N w ↔ ∃ b₁ b₂ : B, g = b₁.val * nw.val * b₂.val := by
  constructor
  · rintro ⟨b₁, b₂, nw', hnw', rfl⟩
    have hrel : nw⁻¹ * nw' ∈ B.subgroupOf N := QuotientGroup.eq.mp (hnw.trans hnw'.symm)
    refine ⟨b₁, ⟨(nw⁻¹ * nw').val, hrel⟩ * b₂, ?_⟩
    simp [mul_assoc]
  · rintro ⟨b₁, b₂, rfl⟩
    exact ⟨b₁, b₂, nw, hnw, rfl⟩

private lemma bruhat_one_iff (g : G) : g ∈ bruhatDoubleCoset B N 1 ↔ g ∈ B := by
  rw [bruhat_mem_iff_rep (nw := 1) (QuotientGroup.mk_one _)]
  constructor
  · rintro ⟨b₁, b₂, rfl⟩
    simpa only [Subgroup.coe_one, mul_one] using B.mul_mem b₁.property b₂.property
  · intro hg
    exact ⟨⟨g, hg⟩, 1, by simp⟩

private lemma bruhat_inv {w : TitsWeylGroup B N} {g : G}
    (hg : g ∈ bruhatDoubleCoset B N w) : g⁻¹ ∈ bruhatDoubleCoset B N w⁻¹ := by
  rcases hg with ⟨b₁, b₂, nw, hnw, rfl⟩
  exact ⟨b₂⁻¹, b₁⁻¹, nw⁻¹, by rw [QuotientGroup.mk_inv, hnw], by simp [mul_assoc]⟩

/-- Every representative `nw ∈ N` belongs to the double coset of its Weyl-group image. -/
lemma bruhat_mem_of_rep (nw : N) :
    nw.val ∈ bruhatDoubleCoset B N (QuotientGroup.mk nw) :=
  ⟨1, 1, nw, rfl, by simp⟩

/-- A representative `nw ∈ N` with Weyl image `w` belongs to `bruhatDoubleCoset B N w`. -/
private lemma bruhat_mem_of_mk_eq {nw : N} {w : TitsWeylGroup B N} (h : QuotientGroup.mk nw = w) :
    nw.val ∈ bruhatDoubleCoset B N w :=
  h ▸ bruhat_mem_of_rep nw

private lemma bruhat_subset_of_mem {w : TitsWeylGroup B N} {P : Subgroup G} (hBP : B ≤ P)
    {g : G} (hgP : g ∈ P) (hgC : g ∈ bruhatDoubleCoset B N w) :
    bruhatDoubleCoset B N w ⊆ P := by
  rcases hgC with ⟨b₁, b₂, nw, hnw, rfl⟩
  have hnwP : nw.val ∈ P := by
    have heq : nw.val = b₁.val⁻¹ * (b₁.val * nw.val * b₂.val) * b₂.val⁻¹ := by simp [mul_assoc]
    rw [heq]
    exact P.mul_mem (P.mul_mem (P.inv_mem (hBP b₁.property)) hgP) (P.inv_mem (hBP b₂.property))
  intro x hx
  rcases (bruhat_mem_iff_rep hnw x).mp hx with ⟨b₃, b₄, rfl⟩
  exact P.mul_mem (P.mul_mem (hBP b₃.property) hnwP) (hBP b₄.property)

end DoubleCosetBasic

section TitsLengthAndBruhat

variable {G : Type u} [Group G] {B N : Subgroup G} [(B.subgroupOf N).Normal]
variable {S : Set (TitsWeylGroup B N)}

private lemma tits_s_inv (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S) :
    s⁻¹ = s := by
  rw [inv_eq_iff_mul_eq_one, ← sq]
  exact hBN.sq_eq_one s hs

private lemma tits_s_mul_cancel (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    (w : TitsWeylGroup B N) : s * (s * w) = w := by
  rw [← mul_assoc, ← sq, hBN.sq_eq_one s hs, one_mul]

private lemma tits_mul_s_cancel (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    (w : TitsWeylGroup B N) : w * s * s = w := by
  rw [mul_assoc, ← sq, hBN.sq_eq_one s hs, mul_one]

private lemma tits_s_ne_one (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S) :
    s ≠ 1 := fun h1 =>
  hBN.not_conj_le s hs 1 (by rw [QuotientGroup.mk_one, h1]) fun b => by simp [b.property]

private lemma bruhat_inv_rep (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    {ns : N} (hns : (QuotientGroup.mk ns : TitsWeylGroup B N) = s) :
    ns.val⁻¹ ∈ bruhatDoubleCoset B N s := by
  rw [← tits_s_inv hBN hs, ← hns]
  exact bruhat_inv (bruhat_mem_of_rep ns)

private lemma tits_mul_doubleCoset (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    {w : TitsWeylGroup B N} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ bruhatDoubleCoset B N s) (hg₂ : g₂ ∈ bruhatDoubleCoset B N w) :
    g₁ * g₂ ∈ bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (s * w) := by
  rcases hg₁ with ⟨b₁, b₂, ns, hns, rfl⟩
  rcases hg₂ with ⟨b₃, b₄, nw, hnw, rfl⟩
  have hmid := hBN.tits_mul s hs w ns nw (b₂ * b₃) hns hnw
  have heq : b₁.val * ns.val * b₂.val * (b₃.val * nw.val * b₄.val) =
      b₁.val * (ns.val * (b₂ * b₃).val * nw.val * b₄.val) := by
    simp [mul_assoc]
  rw [heq]
  exact hmid.imp (fun hm => bruhat_mul_B_left b₁ (bruhat_mul_B_right b₄ hm))
    (fun hm => bruhat_mul_B_left b₁ (bruhat_mul_B_right b₄ hm))

private lemma tits_mul_doubleCoset_right (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N}
    (hs : s ∈ S) {w : TitsWeylGroup B N} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ bruhatDoubleCoset B N w) (hg₂ : g₂ ∈ bruhatDoubleCoset B N s) :
    g₁ * g₂ ∈ bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (w * s) := by
  have hg₂_inv : g₂⁻¹ ∈ bruhatDoubleCoset B N s := tits_s_inv hBN hs ▸ bruhat_inv hg₂
  rcases tits_mul_doubleCoset hBN hs hg₂_inv (bruhat_inv hg₁) with hm | hm
  · exact Or.inl (by simpa only [mul_inv_rev, inv_inv] using bruhat_inv hm)
  · exact Or.inr (by simpa only [mul_inv_rev, inv_inv, tits_s_inv hBN hs] using bruhat_inv hm)

private lemma exists_list_of_mem_closure_invol {W : Type u} [Group W]
    {T : Set W} (hinv : ∀ t ∈ T, t⁻¹ = t) {w : W} (hw : w ∈ Subgroup.closure T) :
    ∃ l : List W, (∀ t ∈ l, t ∈ T) ∧ l.prod = w := by
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ l : List W, (∀ t ∈ l, t ∈ T) ∧ l.prod = x) ?_ ?_ ?_ ?_ hw
  · exact fun t ht => ⟨[t], by simp [ht], List.prod_singleton⟩
  · exact ⟨[], by simp, List.prod_nil⟩
  · rintro _ _ _ _ ⟨l₁, h1, rfl⟩ ⟨l₂, h2, rfl⟩
    exact ⟨l₁ ++ l₂, fun t ht => (List.mem_append.mp ht).elim (h1 t) (h2 t), List.prod_append⟩
  · rintro _ hx ⟨l, hl, rfl⟩
    clear hx
    refine ⟨l.reverse, fun t ht => hl t (List.mem_reverse.mp ht), ?_⟩
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons, mul_inv_rev,
        hinv a (hl a List.mem_cons_self), ih fun x hx => hl x (List.mem_cons_of_mem a hx)]

private theorem titsStandardParabolic_mul_mem (hBN : IsTitsBNPair B N S) (J : Set S)
    {g₁ g₂ : G}
    (hg₁ : ∃ w ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ s ∈ J, s.val = y},
      g₁ ∈ bruhatDoubleCoset B N w)
    (hg₂ : ∃ w ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ s ∈ J, s.val = y},
      g₂ ∈ bruhatDoubleCoset B N w) :
    ∃ w ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ s ∈ J, s.val = y},
      g₁ * g₂ ∈ bruhatDoubleCoset B N w := by
  set TJ : Set (TitsWeylGroup B N) := {y | ∃ s ∈ J, s.val = y}
  have hinvJ : ∀ t ∈ TJ, t⁻¹ = t := by
    rintro _ ⟨s, _, rfl⟩
    exact tits_s_inv hBN s.property
  rcases hg₁ with ⟨w₁, hw₁, hg₁⟩
  rcases hg₂ with ⟨w₂, hw₂, hg₂⟩
  obtain ⟨l, hl, rfl⟩ := exists_list_of_mem_closure_invol hinvJ hw₁
  suffices hind : ∀ (l : List (TitsWeylGroup B N)), (∀ t ∈ l, t ∈ TJ) →
      ∀ (x : G), x ∈ bruhatDoubleCoset B N l.prod →
      ∀ (y : G) (u : TitsWeylGroup B N), u ∈ Subgroup.closure TJ →
        y ∈ bruhatDoubleCoset B N u →
        ∃ w ∈ Subgroup.closure TJ, x * y ∈ bruhatDoubleCoset B N w from
    hind l hl g₁ hg₁ g₂ w₂ hw₂ hg₂
  intro l
  induction l with
  | nil =>
    intro _ x hx y u hu hy
    rw [List.prod_nil, bruhat_one_iff] at hx
    exact ⟨u, hu, bruhat_mul_B_left ⟨x, hx⟩ hy⟩
  | cons t l ih =>
    intro hl x hx y u hu hy
    have htTJ : t ∈ TJ := hl t List.mem_cons_self
    have htS : t ∈ S := by
      rcases htTJ with ⟨s, _, rfl⟩
      exact s.property
    obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t
    obtain ⟨nl, hnl⟩ := QuotientGroup.mk_surjective l.prod
    have hntl : (QuotientGroup.mk (nt * nl) : TitsWeylGroup B N) = (t :: l).prod := by
      rw [QuotientGroup.mk_mul, hnt, hnl, List.prod_cons]
    rcases (bruhat_mem_iff_rep hntl x).mp hx with ⟨b₁, b₂, rfl⟩
    obtain ⟨w', hw', hmid⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem t hz)) (nl.val * b₂.val)
      (bruhat_mul_B_right b₂ (bruhat_mem_of_mk_eq hnl)) y u hu hy
    have hstep := tits_mul_doubleCoset hBN htS
      (bruhat_mul_B_left b₁ (bruhat_mem_of_mk_eq hnt)) hmid
    have heq : b₁.val * (nt * nl).val * b₂.val * y = (b₁.val * nt.val) * (nl.val * b₂.val * y) := by
      simp [mul_assoc]
    rw [heq]
    rcases hstep with h1 | h2
    · exact ⟨w', hw', h1⟩
    · exact ⟨t * w', Subgroup.mul_mem _ (Subgroup.subset_closure htTJ) hw', h2⟩

/-- Standard parabolic subgroup `P_J = ⋃_{w ∈ ⟨J⟩} B w B` indexed by `J : Set S`. -/
def titsStandardParabolic (hBN : IsTitsBNPair B N S) (J : Set S) : Subgroup G where
  carrier := {g : G |
    ∃ w ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ s ∈ J, s.val = y},
      g ∈ bruhatDoubleCoset B N w}
  one_mem' := ⟨1, Subgroup.one_mem _, (bruhat_one_iff 1).mpr B.one_mem⟩
  mul_mem' := titsStandardParabolic_mul_mem hBN J
  inv_mem' := by
    rintro g ⟨w, hw, hg⟩
    exact ⟨w⁻¹, Subgroup.inv_mem _ hw, bruhat_inv hg⟩

private def HasTitsWordLen (S : Set (TitsWeylGroup B N)) (k : ℕ) (w : TitsWeylGroup B N) : Prop :=
  ∃ l : List (TitsWeylGroup B N), l.length = k ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = w

private def IsTitsMinLen (S : Set (TitsWeylGroup B N)) (k : ℕ) (w : TitsWeylGroup B N) : Prop :=
  HasTitsWordLen S k w ∧ ∀ j < k, ¬ HasTitsWordLen S j w

private lemma isTitsMinLen_zero_iff {w : TitsWeylGroup B N} :
    IsTitsMinLen S 0 w ↔ w = 1 := by
  constructor
  · rintro ⟨⟨l, hlen, _, rfl⟩, _⟩
    rw [List.length_eq_zero_iff.mp hlen, List.prod_nil]
  · rintro rfl
    exact ⟨⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

private lemma hasTitsWordLen_mul_left {j : ℕ} {s x : TitsWeylGroup B N}
    (hs : s ∈ S) (hx : HasTitsWordLen S j x) : HasTitsWordLen S (j + 1) (s * x) := by
  rcases hx with ⟨l₀, hl₀, hl₀S, hl₀p⟩
  exact ⟨s :: l₀, by rw [List.length_cons, hl₀],
    fun y hy => (List.mem_cons.mp hy).elim (· ▸ hs) (hl₀S y), by rw [List.prod_cons, hl₀p]⟩

private lemma hasTitsWordLen_mul_right {j : ℕ} {x t : TitsWeylGroup B N}
    (hx : HasTitsWordLen S j x) (ht : t ∈ S) : HasTitsWordLen S (j + 1) (x * t) := by
  rcases hx with ⟨l₀, hl₀, hl₀S, hl₀p⟩
  exact ⟨l₀ ++ [t], by rw [List.length_append, List.length_singleton, hl₀],
    fun y hy => (List.mem_append.mp hy).elim (hl₀S y)
      (by simpa only [List.mem_singleton] using (· ▸ ht)),
    by rw [List.prod_append, List.prod_singleton, hl₀p]⟩

private lemma exists_titsMinLen (hBN : IsTitsBNPair B N S) (w : TitsWeylGroup B N) :
    ∃ k : ℕ, IsTitsMinLen S k w := by
  have hw : w ∈ Subgroup.closure S := hBN.closure_eq_top.symm ▸ trivial
  obtain ⟨l, hl, rfl⟩ := exists_list_of_mem_closure_invol (fun s hs => tits_s_inv hBN hs) hw
  exact Nat.exists_least (P := fun k => HasTitsWordLen S k l.prod) ⟨l.length, l, rfl, hl, rfl⟩

private lemma titsMinLen_unique {k₁ k₂ : ℕ} {w : TitsWeylGroup B N}
    (h1 : IsTitsMinLen S k₁ w) (h2 : IsTitsMinLen S k₂ w) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.right k₁ hlt h1.left
  · exact h1.right k₂ hgt h2.left

/-- F. Bruhat (1956) and J. Tits's (1962) unique double-coset decomposition (`∃!`). -/
theorem titsBNPair_bruhat_existsUnique (hBN : IsTitsBNPair B N S) (g : G) :
    ∃! w : TitsWeylGroup B N, g ∈ bruhatDoubleCoset B N w := by
  -- Phase 1: existence via `P_univ = ⊤`, since `B ⊔ N = ⊤` and `⟨S⟩ = W`.
  have hex : ∃ w : TitsWeylGroup B N, g ∈ bruhatDoubleCoset B N w := by
    let P_top := titsStandardParabolic hBN Set.univ
    have hB_le : B ≤ P_top := fun b hb => ⟨1, Subgroup.one_mem _, (bruhat_one_iff b).mpr hb⟩
    have hN_le : N ≤ P_top := fun x hx => by
      have hset : {y : TitsWeylGroup B N | ∃ s ∈ (Set.univ : Set S), s.val = y} = S := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
        exact ⟨fun ⟨s, hs⟩ => hs ▸ s.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
      refine ⟨QuotientGroup.mk ⟨x, hx⟩, ?_, bruhat_mem_of_rep ⟨x, hx⟩⟩
      rw [hset, hBN.closure_eq_top]
      trivial
    have htop : P_top = ⊤ := eq_top_iff.mpr (hBN.sup_eq_top ▸ sup_le hB_le hN_le)
    obtain ⟨w, _, hw⟩ : g ∈ P_top := htop.symm ▸ trivial
    exact ⟨w, hw⟩
  obtain ⟨w₀, hw₀⟩ := hex
  refine ⟨w₀, hw₀, fun w₁ hw₁ => ?_⟩
  -- Phase 2: disjointness by strong induction on the shorter word length of `u` and `v`.
  suffices hdisj : ∀ k : ℕ, ∀ u v : TitsWeylGroup B N,
      HasTitsWordLen S k u → (∀ j < k, ¬ HasTitsWordLen S j u ∧ ¬ HasTitsWordLen S j v) →
      (∃ x : G, x ∈ bruhatDoubleCoset B N u ∧ x ∈ bruhatDoubleCoset B N v) → u = v by
    obtain ⟨k₀, hk₀, _⟩ := exists_titsMinLen hBN w₁
    obtain ⟨k, hk_or, hk_min⟩ := Nat.exists_least
      (P := fun k => HasTitsWordLen S k w₁ ∨ HasTitsWordLen S k w₀) ⟨k₀, Or.inl hk₀⟩
    have hno : ∀ j < k, ¬ HasTitsWordLen S j w₁ ∧ ¬ HasTitsWordLen S j w₀ := fun j hj =>
      not_or.mp (hk_min j hj)
    rcases hk_or with hk1 | hk0
    · exact hdisj k w₁ w₀ hk1 hno ⟨g, hw₁, hw₀⟩
    · exact (hdisj k w₀ w₁ hk0 (fun j hj => (hno j hj).symm) ⟨g, hw₀, hw₁⟩).symm
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hu hmin ⟨x, hxu, hxv⟩
    rcases hu with ⟨l, hlen, hlS, rfl⟩
    cases l with
    | nil =>
      rw [List.prod_nil] at hxu ⊢
      have hxB : x ∈ B := (bruhat_one_iff x).mp hxu
      rcases hxv with ⟨b₁, b₂, nv, hnv, rfl⟩
      have hnvB : nv ∈ B.subgroupOf N := by
        change nv.val ∈ B
        have heq : nv.val = b₁.val⁻¹ * (b₁.val * nv.val * b₂.val) * b₂.val⁻¹ := by simp [mul_assoc]
        rw [heq]
        exact B.mul_mem (B.mul_mem (B.inv_mem b₁.property) hxB) (B.inv_mem b₂.property)
      exact ((QuotientGroup.eq_one_iff nv).mpr hnvB).symm.trans hnv
    | cons s t =>
      have hsS : s ∈ S := hlS s List.mem_cons_self
      have ht_len : HasTitsWordLen S t.length t.prod :=
        ⟨t, rfl, fun y hy => hlS y (List.mem_cons_of_mem s hy), rfl⟩
      have ht_lt : t.length < k := by
        rw [← hlen, List.length_cons]
        omega
      obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
      obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t.prod
      have hnst : (QuotientGroup.mk (ns * nt) : TitsWeylGroup B N) = (s :: t).prod := by
        rw [QuotientGroup.mk_mul, hns, hnt, List.prod_cons]
      rcases (bruhat_mem_iff_rep hnst x).mp hxu with ⟨b₁, b₂, rfl⟩
      have hprod_mem := tits_mul_doubleCoset hBN hsS
        (bruhat_mul_B_right b₁⁻¹ (bruhat_inv_rep hBN hsS hns)) hxv
      have heq_nt : ns.val⁻¹ * b₁.val⁻¹ * (b₁.val * (ns * nt).val * b₂.val) * b₂.val⁻¹ =
          nt.val := by
        simp [mul_assoc]
      have hnt_in : nt.val ∈ bruhatDoubleCoset B N v ∪ bruhatDoubleCoset B N (s * v) := by
        rw [← heq_nt]
        exact hprod_mem.imp (bruhat_mul_B_right b₂⁻¹) (bruhat_mul_B_right b₂⁻¹)
      have hdisj_lt : ∀ z : TitsWeylGroup B N, nt.val ∈ bruhatDoubleCoset B N z → t.prod = z := by
        intro z hz
        obtain ⟨m, hm_le, hm_or, hm_min⟩ := Nat.exists_least_le
          (P := fun m => HasTitsWordLen S m t.prod ∨ HasTitsWordLen S m z) (Or.inl ht_len)
        have hno : ∀ j < m, ¬ HasTitsWordLen S j t.prod ∧ ¬ HasTitsWordLen S j z := fun j hj =>
          not_or.mp (hm_min j hj)
        rcases hm_or with hm1 | hm2
        · exact ih m (by omega) t.prod z hm1 hno ⟨nt.val, bruhat_mem_of_mk_eq hnt, hz⟩
        · exact (ih m (by omega) z t.prod hm2
            (fun j hj => (hno j hj).symm) ⟨nt.val, hz, bruhat_mem_of_mk_eq hnt⟩).symm
      rw [List.prod_cons]
      rcases hnt_in with hv_mem | hsv_mem
      · exact absurd (hdisj_lt v hv_mem ▸ ht_len) (hmin t.length ht_lt).right
      · rw [hdisj_lt (s * v) hsv_mem, tits_s_mul_cancel hBN hsS]

/-- Uniqueness helper: if `g` belongs to both `B w₁ B` and `B w₂ B`, then `w₁ = w₂`. -/
lemma tits_bruhat_eq_of_mem (hBN : IsTitsBNPair B N S) {w₁ w₂ : TitsWeylGroup B N} {g : G}
    (h1 : g ∈ bruhatDoubleCoset B N w₁) (h2 : g ∈ bruhatDoubleCoset B N w₂) : w₁ = w₂ :=
  (titsBNPair_bruhat_existsUnique hBN g).unique h1 h2

end TitsLengthAndBruhat

section ExchangeAndParabolics

variable {G : Type u} [Group G] {B N : Subgroup G} [(B.subgroupOf N).Normal]
variable {S : Set (TitsWeylGroup B N)}

private lemma tits_mul_step_core (hBN : IsTitsBNPair B N S) {s t u w : TitsWeylGroup B N}
    (hs : s ∈ S) (ht : t ∈ S) (hw_eq : w = u * t) (hsw_ne : s * w ≠ u)
    (hsu_mul : ∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N u →
      g₁ * g₂ ∈ bruhatDoubleCoset B N (s * u))
    {g₁ g₂ : G} (hg₁ : g₁ ∈ bruhatDoubleCoset B N s) (hg₂ : g₂ ∈ bruhatDoubleCoset B N w) :
    g₁ * g₂ ∈ bruhatDoubleCoset B N (s * w) := by
  rcases tits_mul_doubleCoset hBN hs hg₁ hg₂ with hbad | hgood
  · exfalso
    obtain ⟨nu, hnu⟩ := QuotientGroup.mk_surjective u
    obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t
    have hnunt : (QuotientGroup.mk (nu * nt) : TitsWeylGroup B N) = w := by
      rw [QuotientGroup.mk_mul, hnu, hnt, hw_eq]
    rcases (bruhat_mem_iff_rep hnunt g₂).mp hg₂ with ⟨b₃, b₄, rfl⟩
    have h1 : g₁ * (b₃.val * nu.val) ∈ bruhatDoubleCoset B N (s * u) :=
      hsu_mul _ _ hg₁ (bruhat_mul_B_left b₃ (bruhat_mem_of_mk_eq hnu))
    have hprod_eq : g₁ * (b₃.val * (nu * nt).val * b₄.val) * b₄.val⁻¹ * nt.val⁻¹ =
        g₁ * (b₃.val * nu.val) := by
      simp [mul_assoc]
    have h2 : g₁ * (b₃.val * nu.val) ∈ bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (w * t) := by
      rw [← hprod_eq]
      exact tits_mul_doubleCoset_right hBN ht (bruhat_mul_B_right b₄⁻¹ hbad)
        (bruhat_inv_rep hBN ht hnt)
    rcases h2 with h2w | h2wt
    · exact hsw_ne (by rw [← tits_bruhat_eq_of_mem hBN h1 h2w, tits_s_mul_cancel hBN hs])
    · have heq := tits_bruhat_eq_of_mem hBN h1 h2wt
      rw [hw_eq, tits_mul_s_cancel hBN ht] at heq
      exact tits_s_ne_one hBN hs (mul_right_cancel (heq.trans (one_mul _).symm))
  · exact hgood

private lemma tits_minLen_split_last {k : ℕ} {w : TitsWeylGroup B N}
    (hw : IsTitsMinLen S (k + 1) w) :
    ∃ u t : TitsWeylGroup B N, t ∈ S ∧ w = u * t ∧ IsTitsMinLen S k u := by
  rcases hw.left with ⟨l, hlen, hlS, hprod⟩
  have hl_ne : l ≠ [] := fun h => by
    rw [h, List.length_nil] at hlen
    omega
  let l' := l.dropLast
  let t := l.getLast hl_ne
  have hl_eq : l = l' ++ [t] := (List.dropLast_append_getLast hl_ne).symm
  have hl'_len : l'.length = k := by
    have h := congrArg List.length hl_eq
    rw [List.length_append, List.length_singleton, hlen] at h
    omega
  have htS : t ∈ S := hlS t (List.getLast_mem hl_ne)
  have hl'S : ∀ y ∈ l', y ∈ S := fun y hy => hlS y (hl_eq ▸ List.mem_append_left [t] hy)
  have hw_eq : w = l'.prod * t := by
    rw [← hprod, hl_eq, List.prod_append, List.prod_singleton]
  exact ⟨l'.prod, t, htS, hw_eq, ⟨l', hl'_len, hl'S, rfl⟩,
    fun j hj hlt => hw.right (j + 1) (by omega) (hw_eq ▸ hasTitsWordLen_mul_right hlt htS)⟩

private lemma tits_mul_eq_of_gt (hBN : IsTitsBNPair B N S) :
    ∀ k : ℕ, ∀ s ∈ S, ∀ w : TitsWeylGroup B N,
      IsTitsMinLen S k w → (∀ j ≤ k, ¬ HasTitsWordLen S j (s * w)) →
      ∀ g₁ g₂ : G, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N w →
        g₁ * g₂ ∈ bruhatDoubleCoset B N (s * w) := by
  intro k
  induction k with
  | zero =>
    intro s _ w hw _ g₁ g₂ hg₁ hg₂
    rw [isTitsMinLen_zero_iff.mp hw] at hg₂ ⊢
    rw [mul_one]
    exact bruhat_mul_B_right ⟨g₂, (bruhat_one_iff g₂).mp hg₂⟩ hg₁
  | succ k ih =>
    intro s hs w hw hgt g₁ g₂ hg₁ hg₂
    obtain ⟨u, t, htS, hw_eq, hu_min⟩ := tits_minLen_split_last hw
    have hsu_gt : ∀ j ≤ k, ¬ HasTitsWordLen S j (s * u) := fun j hj hsuj => by
      apply hgt (j + 1) (by omega)
      rw [hw_eq, ← mul_assoc]
      exact hasTitsWordLen_mul_right hsuj htS
    exact tits_mul_step_core hBN hs htS hw_eq (fun hsw => hgt k (Nat.le_succ k) (hsw ▸ hu_min.left))
      (ih s hs u hu_min hsu_gt) hg₁ hg₂

private lemma tits_exists_self_in_sq (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N}
    (hs : s ∈ S) (ns : N) (hns : (QuotientGroup.mk ns : TitsWeylGroup B N) = s) :
    ∃ b : B, ns.val * b.val * ns.val⁻¹ ∈ bruhatDoubleCoset B N s := by
  have hnot := hBN.not_conj_le s hs ns hns
  push Not at hnot
  obtain ⟨b, hb⟩ := hnot
  have hmem : ns.val * b.val * ns.val⁻¹ ∈ bruhatDoubleCoset B N s ∪ bruhatDoubleCoset B N 1 := by
    have hmul := tits_mul_doubleCoset hBN hs
      (bruhat_mul_B_right b (bruhat_mem_of_mk_eq hns)) (bruhat_inv_rep hBN hs hns)
    rwa [← sq, hBN.sq_eq_one s hs] at hmul
  exact ⟨b, hmem.resolve_right fun h1 => hb ((bruhat_one_iff _).mp h1)⟩

private lemma tits_not_both_mul_eq (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N}
    (hs : s ∈ S) (w : TitsWeylGroup B N) :
    ¬ ((∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N w →
          g₁ * g₂ ∈ bruhatDoubleCoset B N (s * w)) ∧
       (∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N (s * w) →
          g₁ * g₂ ∈ bruhatDoubleCoset B N w)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
  obtain ⟨nw, hnw⟩ := QuotientGroup.mk_surjective w
  obtain ⟨b, hb⟩ := tits_exists_self_in_sq hBN hs ns hns
  have hA : (ns.val * b.val * ns.val⁻¹) * nw.val ∈ bruhatDoubleCoset B N (s * w) :=
    h1 _ _ hb (bruhat_mem_of_mk_eq hnw)
  have hB : ns.val * (b.val * (ns.val⁻¹ * nw.val)) ∈ bruhatDoubleCoset B N w :=
    h2 _ _ (bruhat_mem_of_mk_eq hns)
      (bruhat_mul_B_left b (h1 _ _ (bruhat_inv_rep hBN hs hns) (bruhat_mem_of_mk_eq hnw)))
  have heq_el : (ns.val * b.val * ns.val⁻¹) * nw.val =
      ns.val * (b.val * (ns.val⁻¹ * nw.val)) := by
    simp [mul_assoc]
  rw [heq_el] at hA
  exact tits_s_ne_one hBN hs
    (mul_right_cancel ((tits_bruhat_eq_of_mem hBN hA hB).trans (one_mul w).symm))

private lemma tits_minLen_mul_ne (hBN : IsTitsBNPair B N S) :
    ∀ k : ℕ, ∀ s ∈ S, ∀ w : TitsWeylGroup B N,
      IsTitsMinLen S k w → ¬ IsTitsMinLen S k (s * w) := by
  intro k
  induction k with
  | zero =>
    intro s hs w hw hsw
    rw [isTitsMinLen_zero_iff.mp hw, mul_one, isTitsMinLen_zero_iff] at hsw
    exact tits_s_ne_one hBN hs hsw
  | succ k ih =>
    intro s hs w hw hsw
    have hstep : ∀ x : TitsWeylGroup B N, IsTitsMinLen S (k + 1) x →
        IsTitsMinLen S (k + 1) (s * x) →
        ∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N x →
          g₁ * g₂ ∈ bruhatDoubleCoset B N (s * x) := by
      intro x hx hsx g₁ g₂ hg₁ hg₂
      obtain ⟨u, t, htS, hx_eq, hu_min⟩ := tits_minLen_split_last hx
      have hlt_mul : ∀ j' < k, ¬ HasTitsWordLen S j' (s * u) := fun j' hj' hsuj' => by
        apply hsx.right (j' + 1) (by omega)
        rw [hx_eq, ← mul_assoc]
        exact hasTitsWordLen_mul_right hsuj' htS
      have hsu_gt : ∀ j ≤ k, ¬ HasTitsWordLen S j (s * u) := fun j hj hsuj =>
        (lt_or_eq_of_le hj).elim (fun hlt => hlt_mul j hlt hsuj)
          (fun heq => ih s hs u hu_min ⟨heq ▸ hsuj, hlt_mul⟩)
      exact tits_mul_step_core hBN hs htS hx_eq
        (fun hsx' => hsx.right k (Nat.lt_succ_self k) (hsx' ▸ hu_min.left))
        (tits_mul_eq_of_gt hBN k s hs u hu_min hsu_gt) hg₁ hg₂
    have hsw_back := tits_s_mul_cancel hBN hs w
    exact tits_not_both_mul_eq hBN hs w ⟨hstep w hw hsw, fun g₁ g₂ hg₁ hg₂ => by
      have h := hstep (s * w) hsw (hsw_back.symm ▸ hw) g₁ g₂ hg₁ hg₂
      rwa [hsw_back] at h⟩

/-- Length-step dichotomy: left multiplication by `s ∈ S` changes minimal word length by `±1`. -/
private lemma tits_minLen_step (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    {w : TitsWeylGroup B N} {k : ℕ} (hw : IsTitsMinLen S k w) :
    IsTitsMinLen S (k + 1) (s * w) ∨ (∃ k', k = k' + 1 ∧ IsTitsMinLen S k' (s * w)) := by
  obtain ⟨m, hm⟩ := exists_titsMinLen hBN (s * w)
  have hm_le : m ≤ k + 1 := by
    by_contra hgt
    exact hm.right (k + 1) (by omega) (hasTitsWordLen_mul_left hs hw.left)
  have hk_le : k ≤ m + 1 := by
    by_contra hgt
    exact hw.right (m + 1) (by omega)
      (tits_s_mul_cancel hBN hs w ▸ hasTitsWordLen_mul_left hs hm.left)
  have hne : m ≠ k := fun h => tits_minLen_mul_ne hBN k s hs w hw (h ▸ hm)
  by_cases h1 : m = k + 1
  · exact Or.inl (h1 ▸ hm)
  · exact Or.inr ⟨m, by omega, hm⟩

/-- Coxeter exchange lemma for the Weyl group of a Tits `(B, N)`-pair. -/
private lemma tits_exchange (hBN : IsTitsBNPair B N S) :
    ∀ (l : List (TitsWeylGroup B N)), (∀ t ∈ l, t ∈ S) → IsTitsMinLen S l.length l.prod →
      ∀ s ∈ S, ∀ k', l.length = k' + 1 → IsTitsMinLen S k' (s * l.prod) →
      ∃ l₁ l₂ : List (TitsWeylGroup B N), ∃ t ∈ S,
        l = l₁ ++ t :: l₂ ∧ s * l.prod = (l₁ ++ l₂).prod := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _ _ _ _ h
    simp only [List.length_nil] at h
    omega
  | append_singleton l' t ih =>
    intro hlS hmin s hs k' hlen hsw_min
    have htS : t ∈ S := hlS t (List.mem_append_right l' List.mem_cons_self)
    have hl'S : ∀ y ∈ l', y ∈ S := fun y hy => hlS y (List.mem_append_left [t] hy)
    have hl'_len : l'.length = k' := by
      rw [List.length_append, List.length_singleton] at hlen
      omega
    have hprod_eq : (l' ++ [t]).prod = l'.prod * t := by rw [List.prod_append, List.prod_singleton]
    have hl'_min : IsTitsMinLen S l'.length l'.prod :=
      ⟨⟨l', rfl, hl'S, rfl⟩, fun j hj hlt => by
        apply hmin.right (j + 1)
        · rw [List.length_append, List.length_singleton]
          omega
        · exact hprod_eq.symm ▸ hasTitsWordLen_mul_right hlt htS⟩
    rcases tits_minLen_step hBN hs hl'_min with hsl'_gt | ⟨k'', hk'', hsl'_lt⟩
    · -- Case 1: `ℓ(s l') = ℓ(l') + 1`, so deleting the last letter `t` works.
      have hsw_eq : s * l'.prod = l'.prod * t := by
        obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
        obtain ⟨nw, hnw⟩ := QuotientGroup.mk_surjective l'.prod
        obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t
        obtain ⟨b, hb⟩ := tits_exists_self_in_sq hBN hs ns hns
        let nx : N := ns * nw * nt
        have hnx : (QuotientGroup.mk nx : TitsWeylGroup B N) = s * (l' ++ [t]).prod := by
          simp [nx, hns, hnw, hnt, hprod_eq, mul_assoc]
        have hsx_gt : ∀ j ≤ k', ¬ HasTitsWordLen S j (s * (s * (l' ++ [t]).prod)) := by
          rw [tits_s_mul_cancel hBN hs]
          exact fun j hj => hmin.right j (by omega)
        have hz1 : (ns.val * b.val * nw.val) * nt.val ∈ bruhatDoubleCoset B N (l'.prod * t) := by
          have h := tits_mul_eq_of_gt hBN k' s hs (s * (l' ++ [t]).prod) hsw_min hsx_gt _ _
            hb (bruhat_mem_of_mk_eq hnx)
          have heq : (ns.val * b.val * ns.val⁻¹) * nx.val = (ns.val * b.val * nw.val) * nt.val := by
            simp [nx, mul_assoc]
          rwa [tits_s_mul_cancel hBN hs, hprod_eq, heq] at h
        have hnsw : ns.val * b.val * nw.val ∈ bruhatDoubleCoset B N (s * l'.prod) :=
          tits_mul_eq_of_gt hBN l'.length s hs l'.prod hl'_min
            (fun j hj => hsl'_gt.right j (by omega)) _ _
            (bruhat_mul_B_right b (bruhat_mem_of_mk_eq hns)) (bruhat_mem_of_mk_eq hnw)
        rcases tits_mul_doubleCoset_right hBN htS hnsw (bruhat_mem_of_mk_eq hnt) with h2a | h2b
        · exact (tits_bruhat_eq_of_mem hBN hz1 h2a).symm
        · have heq := tits_bruhat_eq_of_mem hBN hz1 h2b
          rw [mul_assoc] at heq
          exact absurd (mul_right_cancel (heq.symm.trans (one_mul _).symm)) (tits_s_ne_one hBN hs)
      refine ⟨l', [], t, htS, rfl, ?_⟩
      rw [hprod_eq, ← mul_assoc, hsw_eq, tits_mul_s_cancel hBN htS, List.append_nil]
    · -- Case 2: `ℓ(s l') = ℓ(l') - 1`, apply the induction hypothesis to `l'`.
      obtain ⟨l₁, l₂, u, huS, hl'_eq, hprod'⟩ := ih hl'S hl'_min s hs k'' hk'' hsl'_lt
      refine ⟨l₁, l₂ ++ [t], u, huS, by simp [hl'_eq], ?_⟩
      rw [hprod_eq, ← mul_assoc, hprod']
      simp [mul_assoc]

/-- A simple reflection `s ∈ S` lies in `⟨J⟩` only if `s ∈ J`. -/
private lemma tits_mem_J_of_mem_closure (hBN : IsTitsBNPair B N S) (J : Set S) (s : S)
    (hs : s.val ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ t ∈ J, t.val = y}) : s ∈ J := by
  set TJ : Set (TitsWeylGroup B N) := {y | ∃ t ∈ J, t.val = y}
  have hinvJ : ∀ t ∈ TJ, t⁻¹ = t := by
    rintro _ ⟨t, _, rfl⟩
    exact tits_s_inv hBN t.property
  obtain ⟨l₀, hl₀, hl₀p⟩ := exists_list_of_mem_closure_invol hinvJ hs
  obtain ⟨r, ⟨l, hlen, hlTJ, hlprod⟩, hr_min⟩ :=
    Nat.exists_least (P := fun r => ∃ l : List (TitsWeylGroup B N),
      l.length = r ∧ (∀ t ∈ l, t ∈ TJ) ∧ l.prod = s.val) ⟨l₀.length, l₀, rfl, hl₀, hl₀p⟩
  -- Any unreduced word in `TJ` can be strictly shortened within `TJ` by the exchange lemma.
  have hshorten : ∀ m : List (TitsWeylGroup B N), (∀ t ∈ m, t ∈ TJ) →
      ¬ IsTitsMinLen S m.length m.prod →
      ∃ m' : List (TitsWeylGroup B N), m'.length < m.length ∧ (∀ t ∈ m', t ∈ TJ) ∧
        m'.prod = m.prod := by
    intro m
    induction m with
    | nil =>
      intro _ hnot
      exact absurd (isTitsMinLen_zero_iff.mpr rfl) hnot
    | cons a tail ih =>
      intro hm hnot
      have haTJ : a ∈ TJ := hm a List.mem_cons_self
      have haS : a ∈ S := by
        rcases haTJ with ⟨t, _, rfl⟩
        exact t.property
      have htailTJ : ∀ z ∈ tail, z ∈ TJ := fun z hz => hm z (List.mem_cons_of_mem a hz)
      have htailS : ∀ z ∈ tail, z ∈ S := fun z hz => by
        rcases htailTJ z hz with ⟨t, _, rfl⟩
        exact t.property
      by_cases htail_min : IsTitsMinLen S tail.length tail.prod
      · rcases tits_minLen_step hBN haS htail_min with hgt | ⟨k', hk', hlt⟩
        · exact absurd (by simpa only [List.length_cons, List.prod_cons] using hgt) hnot
        · obtain ⟨l₁, l₂, u, _, htail_eq, hdel⟩ :=
            tits_exchange hBN tail htailS htail_min a haS k' hk' hlt
          refine ⟨l₁ ++ l₂, ?_, ?_, by rw [← hdel, List.prod_cons]⟩
          · have hlen_t := congrArg List.length htail_eq
            simp only [List.length_append, List.length_cons] at hlen_t ⊢
            omega
          · intro y hy
            apply htailTJ y
            rw [htail_eq]
            rcases List.mem_append.mp hy with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem u h2)
      · obtain ⟨tail', hlen', hTJ', hprod'⟩ := ih htailTJ htail_min
        exact ⟨a :: tail', Nat.succ_lt_succ hlen',
          fun z hz => (List.mem_cons.mp hz).elim (· ▸ haTJ) (hTJ' z),
          by rw [List.prod_cons, hprod', List.prod_cons]⟩
  have hl_min : IsTitsMinLen S r s.val := by
    rw [← hlen, ← hlprod]
    by_contra hnot
    obtain ⟨l', hlen', hTJ', hprod'⟩ := hshorten l hlTJ hnot
    exact hr_min l'.length (hlen ▸ hlen') ⟨l', rfl, hTJ', hprod'.trans hlprod⟩
  have hs_min : IsTitsMinLen S 1 s.val :=
    ⟨⟨[s.val], rfl, fun y hy => (List.mem_singleton.mp hy) ▸ s.property, List.prod_singleton⟩,
      fun j hj hlen' => by
        have hj0 : j = 0 := by omega
        subst hj0
        exact tits_s_ne_one hBN s.property (isTitsMinLen_zero_iff.mp
          ⟨hlen', fun _ h => absurd h (Nat.not_lt_zero _)⟩)⟩
  rw [titsMinLen_unique hl_min hs_min] at hlen
  rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
  rw [List.prod_singleton] at hlprod
  rcases hlTJ a List.mem_cons_self with ⟨t, htJ, hta⟩
  exact (Subtype.ext (hta.trans hlprod) : t = s) ▸ htJ

/-- Every subgroup `P` containing `B` equals the standard parabolic `P_{J_P}`. -/
private lemma tits_parabolic_eq_of_le (hBN : IsTitsBNPair B N S) (P : Subgroup G) (hBP : B ≤ P) :
    P = titsStandardParabolic hBN
      {s : S | ∃ ns : N, (QuotientGroup.mk ns : TitsWeylGroup B N) = s.val ∧ ns.val ∈ P} := by
  let JP : Set S := {s : S | ∃ ns : N, (QuotientGroup.mk ns : TitsWeylGroup B N) = s.val ∧
    ns.val ∈ P}
  let TJ : Set (TitsWeylGroup B N) := {y | ∃ s ∈ JP, s.val = y}
  apply le_antisymm
  · -- `P ≤ P_{J_P}` by induction on minimal word length of the Bruhat cell of `x ∈ P`.
    intro g hgP
    obtain ⟨w, hgw, _⟩ := titsBNPair_bruhat_existsUnique hBN g
    obtain ⟨k, hk⟩ := exists_titsMinLen hBN w
    suffices hmem : ∀ k : ℕ, ∀ w : TitsWeylGroup B N, IsTitsMinLen S k w →
        ∀ x ∈ P, x ∈ bruhatDoubleCoset B N w → w ∈ Subgroup.closure TJ from
      ⟨w, hmem k w hk g hgP hgw, hgw⟩
    intro k
    induction k with
    | zero =>
      intro w hw _ _ _
      rw [isTitsMinLen_zero_iff.mp hw]
      exact Subgroup.one_mem _
    | succ k ih =>
      intro w hw x hxP hxC
      rcases hw.left with ⟨l, hlen, hlS, hprod⟩
      cases l with
      | nil =>
        simp only [List.length_nil] at hlen
        omega
      | cons s t =>
        have hsS : s ∈ S := hlS s List.mem_cons_self
        have ht_len : t.length = k := by
          rw [List.length_cons] at hlen
          omega
        have hst_eq : s * t.prod = w := by rw [← hprod, List.prod_cons]
        have ht_min : IsTitsMinLen S k t.prod :=
          ⟨⟨t, ht_len, fun y hy => hlS y (List.mem_cons_of_mem s hy), rfl⟩, fun j hj hlt =>
            hw.right (j + 1) (by omega) (hst_eq ▸ hasTitsWordLen_mul_left hsS hlt)⟩
        have hCw_sub : bruhatDoubleCoset B N w ⊆ P := bruhat_subset_of_mem hBP hxP hxC
        obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
        obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t.prod
        have hgt : ∀ j ≤ k, ¬ HasTitsWordLen S j (s * t.prod) := fun j hj =>
          hw.right j (by omega) ∘ (hst_eq ▸ ·)
        have hnsntP : ns.val * nt.val ∈ P := hCw_sub (hst_eq ▸
          tits_mul_eq_of_gt hBN k s hsS t.prod ht_min hgt _ _
            (bruhat_mem_of_mk_eq hns) (bruhat_mem_of_mk_eq hnt))
        obtain ⟨b₀, hb₀⟩ := tits_exists_self_in_sq hBN hsS ns hns
        have hconjP : ns.val * b₀.val * ns.val⁻¹ ∈ P := by
          have h1 : ns.val * b₀.val * nt.val ∈ P := hCw_sub (hst_eq ▸
            tits_mul_eq_of_gt hBN k s hsS t.prod ht_min hgt _ _
              (bruhat_mul_B_right b₀ (bruhat_mem_of_mk_eq hns)) (bruhat_mem_of_mk_eq hnt))
          have heq : ns.val * b₀.val * ns.val⁻¹ =
              (ns.val * b₀.val * nt.val) * (ns.val * nt.val)⁻¹ := by
            simp [mul_assoc]
          rw [heq]
          exact P.mul_mem h1 (P.inv_mem hnsntP)
        have hnsP : ns.val ∈ P :=
          bruhat_subset_of_mem hBP hconjP hb₀ (bruhat_mem_of_mk_eq hns)
        have hntP : nt.val ∈ P := by
          simpa using P.mul_mem (P.inv_mem hnsP) hnsntP
        rw [← hst_eq]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨⟨s, hsS⟩, ⟨ns, hns, hnsP⟩, rfl⟩)
          (ih t.prod ht_min nt.val hntP (bruhat_mem_of_mk_eq hnt))
  · -- Reverse inclusion `P_{J_P} ≤ P` by closure induction on `⟨TJ⟩`.
    rintro g ⟨w, hw, hgw⟩
    suffices hsub : ∀ u ∈ Subgroup.closure TJ, bruhatDoubleCoset B N u ⊆ P from hsub w hw hgw
    intro u hu
    refine Subgroup.closure_induction (p := fun y _ => bruhatDoubleCoset B N y ⊆ P)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨s, ⟨ns, hns, hnsP⟩, rfl⟩
      exact bruhat_subset_of_mem hBP hnsP (bruhat_mem_of_mk_eq hns)
    · exact fun x hx => hBP ((bruhat_one_iff x).mp hx)
    · intro u₁ u₂ _ _ h1 h2 x hx
      obtain ⟨n₁, hn₁⟩ := QuotientGroup.mk_surjective u₁
      obtain ⟨n₂, hn₂⟩ := QuotientGroup.mk_surjective u₂
      have hn12 : (QuotientGroup.mk (n₁ * n₂) : TitsWeylGroup B N) = u₁ * u₂ := by
        rw [QuotientGroup.mk_mul, hn₁, hn₂]
      rcases (bruhat_mem_iff_rep hn12 x).mp hx with ⟨b₁, b₂, rfl⟩
      exact P.mul_mem (P.mul_mem (hBP b₁.property)
        (P.mul_mem (h1 (bruhat_mem_of_mk_eq hn₁)) (h2 (bruhat_mem_of_mk_eq hn₂))))
        (hBP b₂.property)
    · intro u₁ _ h1 x hx
      have hinv := bruhat_inv hx
      rw [inv_inv] at hinv
      have hmem := P.inv_mem (h1 hinv)
      rwa [inv_inv] at hmem

/-- J. Tits's parabolic subgroup lattice order-isomorphism `Set S ≃o {P // B ≤ P}` (1962). -/
def titsStandardParabolicOrderIso (hBN : IsTitsBNPair B N S) :
    Set S ≃o {P : Subgroup G // B ≤ P} where
  toFun J := ⟨titsStandardParabolic hBN J, fun b hb =>
    ⟨1, Subgroup.one_mem _, (bruhat_one_iff b).mpr hb⟩⟩
  invFun P := {s : S | ∃ ns : N, (QuotientGroup.mk ns : TitsWeylGroup B N) = s.val ∧
    ns.val ∈ P.val}
  left_inv J := by
    ext s
    constructor
    · rintro ⟨ns, hns, ⟨w, hw, hnsC⟩⟩
      exact tits_mem_J_of_mem_closure hBN J s
        ((tits_bruhat_eq_of_mem hBN (bruhat_mem_of_mk_eq hns) hnsC) ▸ hw)
    · intro hsJ
      obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s.val
      exact ⟨ns, hns, ⟨s.val, Subgroup.subset_closure ⟨s, hsJ, rfl⟩, bruhat_mem_of_mk_eq hns⟩⟩
  right_inv P := Subtype.ext (tits_parabolic_eq_of_le hBN P.val P.property).symm
  map_rel_iff' {J₁ J₂} := by
    constructor
    · intro hle s hs1
      obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s.val
      rcases hle ⟨s.val, Subgroup.subset_closure ⟨s, hs1, rfl⟩, bruhat_mem_of_mk_eq hns⟩ with
        ⟨w, hw, hnsC⟩
      exact tits_mem_J_of_mem_closure hBN J₂ s
        ((tits_bruhat_eq_of_mem hBN (bruhat_mem_of_mk_eq hns) hnsC) ▸ hw)
    · rintro hsub g ⟨w, hw, hgw⟩
      refine ⟨w, Subgroup.closure_mono ?_ hw, hgw⟩
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hsub hs, rfl⟩

/-- Unfolding specification for `titsStandardParabolicOrderIso`. -/
@[simp]
theorem titsStandardParabolicOrderIso_apply (hBN : IsTitsBNPair B N S) (J : Set S) :
    (titsStandardParabolicOrderIso hBN J).val = titsStandardParabolic hBN J := by
  rfl

/-- Membership characterization for `titsStandardParabolic`. -/
theorem mem_titsStandardParabolic_iff (hBN : IsTitsBNPair B N S) (J : Set S) (g : G) :
    g ∈ titsStandardParabolic hBN J ↔
      ∃ w ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ s ∈ J, s.val = y},
        g ∈ bruhatDoubleCoset B N w :=
  Iff.rfl

/-- A Tits `(B, N)`-pair has exactly `2 ^ |S|` standard parabolic subgroups containing `B`. -/
theorem natCard_titsStandardParabolic (hBN : IsTitsBNPair B N S) [Fintype S] :
    Nat.card {P : Subgroup G // B ≤ P} = 2 ^ Fintype.card S := by
  rw [Nat.card_congr (titsStandardParabolicOrderIso hBN).toEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_set]

/-- Parabolic rigidity for normal subgroups: every normal `M ⊴ G` satisfies `B ⊔ M = P_J` for some
`J : Set S`. -/
theorem tits_sup_normal_eq_standardParabolic (hBN : IsTitsBNPair B N S)
    (M : Subgroup G) (_ : M.Normal) :
    ∃ JM : Set S, B ⊔ M = titsStandardParabolic hBN JM :=
  ⟨(titsStandardParabolicOrderIso hBN).symm ⟨B ⊔ M, le_sup_left⟩,
    (congrArg Subtype.val
      ((titsStandardParabolicOrderIso hBN).apply_symm_apply ⟨B ⊔ M, le_sup_left⟩)).symm⟩

end ExchangeAndParabolics

end Cslib.GroupTheory.SymplecticPSLAndBruhat
