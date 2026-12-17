/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Data.ZMod.Multiples
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval

/-!
# Digit sums and truncated representation counts

For a positive radix `D`, digits are representatives modulo `D` in the integers
modulo `D * D`. A sum produces a nonzero carry exactly when it falls outside
the chosen representatives.

## Main results

* `Cslib.digit_sum_misses` is an original inequality bounding the number of pairs
  whose sum misses a target. Only the first summand and the target must have
  distinct residues modulo the radix. The second summand is unrestricted.
* `Cslib.carry_count_lower_bound` gives at least `D ^ 2 / 4` ordered pairs with
  nonzero carry in every complete system, with natural number division.
* `Cslib.transversal_pollard` gives Pollard's bound at every truncation level
  for a full transversal of an essential subgroup contained in the Frattini
  subgroup of a finite abelian group. For example, in a cyclic group of
  order `d * m` the subgroup of order `m` works when `d` and `m` have the same
  prime divisors. No condition is imposed on the second set.

The partial-transversal proof uses a union and intersection transform. Two different translates
in one residue class meet the first set. The larger intersection forces misses
in the union formed using the smaller one.

For the full transversal, select vertices on both sides of the bipartite graph
with edges from `x` to `x + a` for each digit `a`. A failure of the bound gives a
negative minimum of a weighted vertex count minus the internal edge count.
Take a smallest minimizer. Intersecting with a simultaneous translate limits
overlaps outside the common period subgroup. The order of its image modulo
the digit subgroup divides both selected sizes and every overlap. Rounding
both bounds by this same divisor contradicts the second moment of the degrees.
-/

open Finset
open scoped Pointwise

namespace Cslib.DigitSums

variable {G : Type*} [AddCommGroup G]

private theorem mem_shift [DecidableEq G] {x v : G} {A : Finset G} :
    x ∈ v +ᵥ A ↔ x - v ∈ A := by
  rw [← neg_vadd_mem_iff, vadd_eq_add, sub_eq_add_neg, add_comm]

private def thin (H : AddSubgroup G) (T : Finset G) :=
  ∀ a ∈ T, ∀ b ∈ T, a - b ∈ H → a = b

private theorem thin_tr [DecidableEq G] {H : AddSubgroup G} {T : Finset G}
    (ht : thin H T) (e : G) : thin H (e +ᵥ T) := by
  intro x hx y hy h
  rw [mem_shift] at hx hy
  exact sub_left_inj.mp (ht _ hx _ hy (by simpa using h))

variable [Fintype G]

omit [Fintype G] in
private theorem spread [Finite G] {H L : AddSubgroup G} (hHL : H ≤ L) (S : Finset G)
    (hs : thin H S) {z : G} (hS : ∀ a ∈ S, a - z ∈ L) :
    Nat.card H * #S ≤ Nat.card L := by
  classical
  let f : H × ↥S → L := fun ⟨h, a⟩ =>
    ⟨h.val + (a.val - z), L.add_mem (hHL h.property) (hS _ a.property)⟩
  have hi : Function.Injective f := by
    rintro ⟨h, a⟩ ⟨k, b⟩ e
    have eq : h.val + (a.val - z) = k.val + (b.val - z) := congrArg Subtype.val e
    rw [← add_sub_assoc, ← add_sub_assoc, sub_left_inj] at eq
    have he : a.val - b.val = k.val - h.val := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm a.val, eq]
    have ha : a = b := Subtype.ext (hs _ a.property _ b.property
      (he ▸ H.sub_mem k.property h.property))
    subst b
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
  simpa only [Nat.card_prod, Nat.card_eq_finsetCard] using
    Nat.card_le_card_of_injective f hi

private theorem coset_size {H : AddSubgroup G} {D p : ℕ} (hp : 0 < p)
    (hc : Fintype.card G = p * D) (hh : Nat.card H = p) (A : Finset G)
    (h : thin H A) : #A ≤ D := by
  have he := spread (L := ⊤) le_top A h (z := 0) (fun _ _ => trivial)
  rw [AddSubgroup.card_top, hh, Nat.card_eq_fintype_card, hc] at he
  exact Nat.le_of_mul_le_mul_left he hp

variable [DecidableEq G]

-- A sumset with distinct residues cannot contain a nontrivial period.
private theorem separated_size {H : AddSubgroup G}
    (gen : ∀ x : G, x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w)
    {D p : ℕ} (hp : 0 < p) (hc : Fintype.card G = p * D) (hh : Nat.card H = p)
    (A C : Finset G) (ha : A.Nonempty) (hc' : C.Nonempty) (h : thin H (A + C)) :
    #A + #C ≤ D + 1 := by
  classical
  generalize hC : #C = n
  induction n using Nat.strong_induction_on generalizing A C with
  | _ n ih =>
    subst n
    obtain ⟨c, hcm⟩ := hc'
    have hs : thin H A := by
      intro a ha b hb he
      exact add_right_cancel (h _ (add_mem_add ha hcm) _ (add_mem_add hb hcm)
        (by simpa using he))
    by_cases ht : 1 < #C
    · obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp ht
      have hx : ∃ x ∈ A, x + (z - y) ∉ A := by
        obtain ⟨w, hw, hw0, k, hk⟩ := gen _ (sub_ne_zero.mpr hyz.symm)
        obtain ⟨x, hx⟩ := ha
        by_contra! hp'
        have hm (m : ℕ) : x + m • (z - y) ∈ A := by
          induction m with
          | zero => simpa
          | succ m ih => rw [succ_nsmul, ← add_assoc]; exact hp' _ ih
        have he := hs _ (hm k) _ hx (by simpa [hk] using hw)
        exact hw0 (by simpa [hk] using he)
      obtain ⟨x, hx, hn⟩ := hx
      let e := x - y
      have hp' : (A ∩ (e +ᵥ C)).Nonempty :=
        ⟨x, mem_inter.mpr ⟨hx, by rwa [mem_shift, show x - e = y by exact sub_sub_cancel x y]⟩⟩
      have hl : #(A ∩ (e +ᵥ C)) < #C := by
        conv_rhs => rw [← card_vadd_finset e C]
        apply card_lt_card
        refine ⟨inter_subset_right, fun hg => hn ?_⟩
        apply (mem_inter.mp (hg (x := x + (z - y)) ?_)).1
        rwa [mem_shift, show x + (z - y) - e = z by unfold e; abel]
      have sub : (A ∪ (e +ᵥ C)) + (A ∩ (e +ᵥ C)) ⊆ e +ᵥ (A + C) := by
        intro u hu
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hu
        obtain ⟨hb, hv⟩ := mem_inter.mp hb
        rw [mem_shift]
        rcases mem_union.mp ha with h₁ | h₂
        · rw [add_sub_assoc]
          exact add_mem_add h₁ (mem_shift.mp hv)
        · rw [add_comm a b, add_sub_assoc]
          exact add_mem_add hb (mem_shift.mp h₂)
      have hnew : thin H ((A ∪ (e +ᵥ C)) + (A ∩ (e +ᵥ C))) :=
        fun a ha b hb => thin_tr h e a (sub ha) b (sub hb)
      have hi := ih _ hl _ _ (ha.mono subset_union_left) hp' hnew rfl
      rwa [card_union_add_card_inter, card_vadd_finset] at hi
    · have := coset_size hp hc hh A hs
      omega

-- Apply the preceding bound to the difference set and order two lifts by multiplicity.
private theorem multi {H : AddSubgroup G}
    (gen : ∀ x : G, x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w)
    {D p : ℕ} (hp : 0 < p) (hc : Fintype.card G = p * D) (hh : Nat.card H = p)
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) (hs : D + 1 < #A + #B) :
    ∃ e v : G, v ∈ H ∧ v ≠ 0 ∧ 0 < #(A ∩ (e +ᵥ B)) ∧
      #(A ∩ (e +ᵥ B)) ≤ #(A ∩ (v +ᵥ (e +ᵥ B))) := by
  let C := B.map (Equiv.neg G).toEmbedding
  have hn : ¬thin H (A + C) := by
    intro h
    have hi := separated_size gen hp hc hh A C ha hb.map h
    rw [show #C = #B from card_map _] at hi
    omega
  unfold thin at hn
  push Not at hn
  obtain ⟨u, hu, w, hw, hv, hne⟩ := hn
  obtain ⟨a, ha, c, hc', rfl⟩ := mem_add.mp hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
  have hit (z : G) (hz : z ∈ A) (w : G) (hw : w ∈ C) : 0 < #(A ∩ ((z + w) +ᵥ B)) := by
    apply card_pos.mpr
    refine ⟨z, mem_inter.mpr ⟨hz, ?_⟩⟩
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
    simpa [mem_shift] using hb
  have ht (u v : G) : (u - v) +ᵥ (v +ᵥ B) = u +ᵥ B := by rw [← add_vadd, sub_add_cancel]
  rcases le_total #(A ∩ ((x + y) +ᵥ B)) #(A ∩ ((a + c) +ᵥ B)) with hl | hl
  · exact ⟨_, _, hv, sub_ne_zero.mpr hne, hit x hx y hy, by rwa [ht]⟩
  · exact ⟨_, _, (show x + y - (a + c) ∈ H by simpa using H.neg_mem hv),
      sub_ne_zero.mpr hne.symm, hit a ha c hc', by rwa [ht]⟩

section

omit [Fintype G]

private def miss (T A B : Finset G) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, if x + y ∈ T then (0 : ℤ) else 1

private theorem comm (T A B : Finset G) : miss T A B = miss T B A := by
  unfold miss
  rw [sum_comm]
  simp only [add_comm]

private theorem nonneg (T A B : Finset G) : 0 ≤ miss T A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide

private theorem cut (T A B F : Finset G) (h : F ⊆ A) :
    miss T A B = miss T F B + miss T (A \ F) B := by
  unfold miss
  rw [add_comm, sum_sdiff h]

private theorem dyson (T A B : Finset G) :
    miss T A B = miss T (A ∪ B) (A ∩ B) + miss T (A \ B) (B \ A) := by
  have he : A ∪ B = A ∪ (B \ A) := by ext; simp
  have hd : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hu : miss T (A ∪ B) (A ∩ B) =
      miss T A (A ∩ B) + miss T (B \ A) (A ∩ B) := by
    rw [he]
    exact sum_union hd
  rw [hu, comm T A B, cut T B A (A ∩ B) inter_subset_right, comm T (A ∩ B) A,
    show B \ (A ∩ B) = B \ A by ext; simp, comm T (B \ A) A,
    cut T A (B \ A) (A ∩ B) inter_subset_left, comm T (A ∩ B) (B \ A),
    show A \ (A ∩ B) = A \ B by ext; simp, add_assoc]

private theorem shifted (e : G) (T A B : Finset G) :
    miss (e +ᵥ T) A (e +ᵥ B) = miss T A B := by
  unfold miss
  refine sum_congr rfl fun x _ => ?_
  rw [vadd_finset_def (s := B)]
  simp only [vadd_eq_add]
  rw [sum_image (add_right_injective e).injOn]
  simp only [mem_shift, show ∀ y, x + (e + y) - e = x + y from fun y => by abel]

private theorem row_bound {T U : Finset G} {b : ℕ} (h : ∀ x : G, b ≤ #(U \ (x +ᵥ T)))
    (I : Finset G) : (b : ℤ) * #I ≤ miss T U I := by
  rw [comm, mul_comm]
  have he (x : G) : (b : ℤ) ≤ ∑ y ∈ U, if x + y ∈ T then (0 : ℤ) else 1 := by
    have ht (y : G) : y ∈ (-x) +ᵥ T ↔ x + y ∈ T := by rw [mem_shift, sub_neg_eq_add, add_comm]
    have eq : U \ ((-x) +ᵥ T) = U.filter (fun y => x + y ∉ T) := by ext; simp [ht]
    have hh := h (-x)
    rw [eq] at hh
    simpa only [← sum_boole, ite_not] using (Int.ofNat_le.mpr hh : (b : ℤ) ≤
      ((U.filter fun y => x + y ∉ T).card : ℤ))
  simpa only [sum_const, nsmul_eq_mul, miss] using sum_le_sum (s := I) fun x _ => he x

private theorem degree (T U I : Finset G) (D : ℕ) (ht : #T ≤ D) :
    ((#U : ℤ) - D) * #I ≤ miss T U I := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _))
    (row_bound (T := T) (U := U) (b := #U - D) ?_ I)
  · omega
  intro x
  have := le_card_sdiff (x +ᵥ T) U
  rw [card_vadd_finset] at this
  omega

-- Each second match gives two different points of the union in one coset.
-- At least one misses the target, and different matches use different cosets.
private theorem collision {A B T : Finset G} {H : AddSubgroup G} {v : G}
    (hv : v ∈ H) (hne : v ≠ 0)
    (ha : thin H A) (ht : thin H T) :
    #(A ∩ (v +ᵥ B)) ≤ #((A ∪ B) \ T) := by
  let w := fun x => if x ∈ T then -v else 0
  have hw (x) : w x ∈ H := by
    unfold w
    split
    · exact H.neg_mem hv
    · exact H.zero_mem
  refine card_le_card_of_injOn (fun x => x + w x) ?_ ?_
  · intro x hx
    obtain ⟨h, h'⟩ := mem_inter.mp hx
    by_cases he : x ∈ T
    · have hb : x + -v ∈ B := by simpa [mem_shift, sub_eq_add_neg] using h'
      simp only [w, ite_eq_left he]
      exact mem_sdiff.mpr ⟨mem_union_right A hb, fun h₁ =>
        (neg_ne_zero.mpr hne) (by simpa using ht _ h₁ _ he (by simpa using H.neg_mem hv))⟩
    · simp only [w, ite_eq_right he, add_zero]
      exact mem_sdiff.mpr ⟨mem_union_left B h, he⟩
  · intro x hx y hy eq
    change x + w x = y + w y at eq
    apply ha _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
    rw [show x - y = w y - w x by rw [sub_eq_sub_iff_add_eq_add, eq, add_comm y]]
    exact H.sub_mem (hw y) (hw x)

end

-- For i ≤ t use the residual problem with parameter t - i. Otherwise the
-- larger of the two lower bounds on the union term is enough on its own.
private theorem payment (a b i D t m n : ℤ)
    (hi : 0 ≤ i) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (h₁ : (a + b - i - D) * i ≤ m) (h₂ : i * i ≤ m)
    (h₃ : i ≤ t → (t - i) * (a + b - 2 * i - D - (t - i)) ≤ n) :
    t * (a + b - D - t) ≤ m + n := by
  rcases le_total i t with h | h
  · linarith only [h₁, h₃ h]
  by_cases hs : a + b - D ≤ i + t
  · nlinarith only [h₂, hn, mul_le_mul_of_nonneg_left hs ht, mul_le_mul_of_nonneg_right h hi]
  · nlinarith only [h₁, hn, mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (le_of_not_ge hs))]

private theorem miss_bound {H : AddSubgroup G}
    (gen : ∀ x : G, x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w)
    {D p : ℕ} (hp : 0 < p) (hc : Fintype.card G = p * D) (hh : Nat.card H = p)
    (A B T : Finset G) (ha : thin H A) (ht : thin H T) (t : ℕ) (h : t ≤ #A) :
    (t : ℤ) * ((#A : ℤ) + #B - D - t) ≤ miss T A B := by
  generalize hB : #B = b
  induction b using Nat.strong_induction_on generalizing A B T t with
  | _ b ih =>
    subst b
    by_cases hz : t = 0
    · simpa [hz] using nonneg T A B
    by_cases hs : #A + #B ≤ D + t
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (nonneg T A B)
    have hA := coset_size hp hc hh _ ha
    obtain ⟨e, v, hv, hne, hi, hj⟩ :=
      multi gen hp hc hh A B (card_pos.mp (by omega)) (card_pos.mp (by omega)) (by omega)
    let C := e +ᵥ B
    let I := A ∩ C
    let U := A ∪ C
    have hC : #C = #B := card_vadd_finset _ _
    have hu : #U + #I = #A + #B := (card_union_add_card_inter A C).trans (by rw [hC])
    change 0 < #I at hi
    rw [← shifted e, dyson]
    refine payment #A #B #I D t _ _ (by omega) (by omega) (nonneg _ _ _) ?_ ?_ ?_
    · rw [show (#A : ℤ) + #B - #I = #U by omega]
      exact degree _ U I D (coset_size hp hc hh _ (thin_tr ht e))
    · exact row_bound (U := U) (b := #I) (fun x =>
        hj.trans (collision hv hne ha (thin_tr (thin_tr ht e) x))) I
    · intro ht'
      have hx : #(A \ C) + #I = #A := card_sdiff_add_card_inter A C
      have hy : #(C \ A) + #I = #C := by
        unfold I
        rw [inter_comm, card_sdiff_add_card_inter]
      have hx' : thin H (A \ C) :=
        fun x h₁ y h₂ => ha x (mem_sdiff.mp h₁).1 y (mem_sdiff.mp h₂).1
      have recBound := ih _ (by omega : #(C \ A) < #B) _ _ _ hx' (thin_tr ht e)
        (t - #I) (by omega) rfl
      rwa [show (t : ℤ) - #I = ↑(t - #I : ℕ) by omega,
        show (#A : ℤ) + #B - 2 * #I = (#(A \ C) : ℤ) + #(C \ A) by omega]

private theorem radix_subgroup (D : ℕ) [NeZero D] :
    ∃ H : AddSubgroup (ZMod (D * D)), Nat.card H = D ∧
      (∀ x : ZMod (D * D), x ∈ H ↔ D • x = 0) ∧
      ∀ x : ZMod (D * D), x ≠ 0 → ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w := by
  let H := AddSubgroup.zmultiples (D : ZMod (D * D))
  have hem (x : ZMod (D * D)) : x ∈ H ↔ D • x = 0 := by
    rw [ZMod.mem_zmultiples_iff_dvd_val (dvd_mul_left D D), nsmul_eq_mul,
      ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
      Nat.mul_dvd_mul_iff_left (NeZero.pos D), ZMod.natCast_zmod_val]
  refine ⟨H, ?_, hem, ?_⟩
  · unfold H
    rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne _),
      Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (NeZero.pos _)]
  intro x hx
  by_cases h : D • x = 0
  · exact ⟨x, (hem x).mpr h, hx, 1, one_smul _ _⟩
  · exact ⟨D • x, (hem _).mpr (by rw [← mul_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]),
      h, D, rfl⟩

private theorem thin_of_inj {D : ℕ} {H : AddSubgroup (ZMod (D * D))}
    (he : ∀ x : ZMod (D * D), x ∈ H ↔ D • x = 0)
    {A : Finset (ZMod (D * D))} (ha : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑A) :
    thin H A := by
  intro x hx y hy h
  exact ha hx hy (sub_eq_zero.mp (by rw [← smul_sub, (he _).mp h]))

end Cslib.DigitSums

namespace Cslib

open DigitSums

/-- In a cyclic group of square order, count the pairs whose sum misses a target.
The first set and the target contain at most one representative per residue modulo
the radix. The second set is arbitrary. Multiplication by the radix tests equality
of residues without choosing representatives. -/
public theorem digit_sum_misses {D : ℕ} [NeZero D] (A B T : Finset (ZMod (D * D)))
    (ha : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑A)
    (ht : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑T)
    (t : ℕ) (h : t ≤ #A) :
    t * (#A + #B - (D + t)) ≤ #{z ∈ A ×ˢ B | z.1 + z.2 ∉ T} := by
  by_cases hs : #A + #B ≤ D + t
  · simp [Nat.sub_eq_zero_of_le hs]
  obtain ⟨H, hh, he, gen⟩ := radix_subgroup D
  have hb := miss_bound gen (NeZero.pos D) (ZMod.card _) hh A B T (thin_of_inj he ha)
    (thin_of_inj he ht) t h
  have heq : (#{z ∈ A ×ˢ B | z.1 + z.2 ∉ T} : ℤ) = miss T A B := by
    rw [← sum_boole, sum_product]
    simp only [ite_not, miss]
  apply Int.ofNat_le.mp
  rw [heq, Nat.cast_mul, Nat.cast_sub (by omega : D + t ≤ #A + #B), Nat.cast_add,
    Nat.cast_add, ← sub_sub]
  exact hb

/-- Two independent uniform digits from a complete system of representatives
modulo the radix produce at least this many ordered pairs with nonzero carry. -/
public theorem carry_count_lower_bound {D : ℕ} [NeZero D] (A : Finset (ZMod (D * D)))
    (ha : Set.InjOn (fun x : ZMod (D * D) => D • x) ↑A) (hc : #A = D) :
    D ^ 2 / 4 ≤ #{z ∈ A ×ˢ A | z.1 + z.2 ∉ A} := by
  refine le_trans ?_ (digit_sum_misses A A A ha ha (D / 2) (by omega))
  rw [hc, Nat.add_sub_add_left]
  apply (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 4)).mpr
  have h : D - D / 2 = D / 2 ∨ D - D / 2 = D / 2 + 1 := by omega
  rcases h with h | h <;> nlinarith [Nat.sub_add_cancel (Nat.div_le_self D 2)]

end Cslib

namespace Cslib.DigitSums

/-! ### The graph and the minimization domain -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def left (A T : Finset G) (x : G) : ℤ := ∑ a ∈ A, if x + a ∈ T then (1 : ℤ) else 0

private def right (A B : Finset G) (y : G) : ℤ := ∑ a ∈ A, if y - a ∈ B then (1 : ℤ) else 0

private def hits (A B T : Finset G) : ℤ := ∑ x ∈ B, left A T x

private def cost (A B T : Finset G) (u : ℤ) : ℤ :=
  (#A - u) * #B + u * #T - hits A B T - u * (#A - u)

private def overlap (B T : Finset G) (v : G) : ℕ :=
  #(B ∩ (v +ᵥ B)) + #(T ∩ (v +ᵥ T))

variable [Fintype G]

private def valid (A B T : Finset G) (u : ℤ) : Prop :=
  0 ≤ u ∧ u ≤ #A ∧ #A ≤ #B + #T ∧ #B + #T + #A ≤ 2 * Fintype.card G

private structure Worst (A B T : Finset G) (u : ℤ) : Prop where
  ok : valid A B T u
  neg : cost A B T u < 0
  best : ∀ B' T' u', valid A B' T' u' → cost A B T u ≤ cost A B' T' u'
  small : ∀ B' T' u', valid A B' T' u' → #B' + #T' < #B + #T → cost A B T u < cost A B' T' u'

end

/-! ### Counting edges by either endpoint -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem right_card (A B : Finset G) (y : G) :
    right A B y = (#{x ∈ B | y - x ∈ A} : ℤ) := by
  unfold right
  rw [sum_boole]
  congr 1
  exact card_equiv (Equiv.subLeft y) fun a => by simp [and_comm]

private theorem left_card (A T : Finset G) (x : G) :
    left A T x = (#{y ∈ T | y - x ∈ A} : ℤ) := by
  unfold left
  rw [sum_boole]
  congr 1
  exact card_equiv (Equiv.addLeft x) fun a => by simp [and_comm]

private theorem hits_eq (A B T : Finset G) :
    hits A B T = ∑ y ∈ T, right A B y := by
  simp only [hits, left_card, right_card, ← sum_boole]
  rw [sum_comm]

private theorem hits_le (A B T : Finset G) : hits A B T ≤ (#B : ℤ) * #T := by
  calc
    _ ≤ ∑ _x ∈ B, (#T : ℤ) := by
      apply sum_le_sum
      intro x _
      rw [left_card]
      exact Int.ofNat_le.mpr (card_filter_le _ _)
    _ = _ := by simp

private theorem hits_misses (A B T : Finset G) :
    (∑ x ∈ B, ∑ y ∈ T, if y - x ∈ A then (0 : ℤ) else 1) =
    (#B : ℤ) * #T - hits A B T := by
  rw [eq_sub_iff_add_eq, hits, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ B, (#T : ℤ) := by
      refine sum_congr rfl fun x _ => ?_
      rw [left_card, ← sum_boole, ← sum_add_distrib]
      simp only [ite_add_ite, zero_add, add_zero, ite_self, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by simp

end

/-! ### Partial transversals give nonnegative cost -/

section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [DecidableEq G] [Fintype G] in
private theorem generated [Finite G] {H : AddSubgroup G}
    (hgen : ∀ K : AddSubgroup G, K ≠ ⊥ → K ⊓ H ≠ ⊥)
    (x : G) (hx : x ≠ 0) : ∃ w ∈ H, w ≠ 0 ∧ ∃ k : ℕ, k • x = w := by
  have h : AddSubgroup.zmultiples x ≠ ⊥ := by
    intro h
    have hx' := AddSubgroup.mem_zmultiples x
    rw [h, AddSubgroup.mem_bot] at hx'
    exact hx hx'
  by_contra! hbad
  apply hgen _ h
  refine eq_bot_iff.mpr fun w hw => ?_
  obtain ⟨hw₁, hw₂⟩ := AddSubgroup.mem_inf.mp hw
  rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at hw₁
  obtain ⟨k, hk⟩ := hw₁
  exact AddSubgroup.mem_bot.mpr (by by_contra hn; exact hbad w hw₂ hn k hk)

private theorem cost_thin {A B T : Finset G} {H : AddSubgroup G} {u : ℤ}
    (hh : Nat.card H * #A = Fintype.card G)
    (hgen : ∀ K : AddSubgroup G, K ≠ ⊥ → K ⊓ H ≠ ⊥)
    (ha : thin H A) (hu : 0 ≤ u) (hd : u ≤ #A)
    (hthin : thin H B ∨ thin H T) (hb : u ≤ #B) (ht : (#A : ℤ) - u ≤ #T) :
    0 ≤ cost A B T u := by
  let C := B.map (Equiv.neg G).toEmbedding
  have hC : #C = #B := card_map _
  have he : miss A C T = (#B : ℤ) * #T - hits A B T := by
    rw [← hits_misses]
    simp only [miss, C, sum_map, Equiv.coe_toEmbedding, Equiv.neg_apply,
      sub_eq_neg_add]
  have hp : 0 < Nat.card H := Nat.card_pos
  unfold cost
  rcases hthin with h | h
  · have hc : thin H C := by
      intro x hx y hy hsub
      obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
      change -x' - -y' ∈ H at hsub
      rw [neg_sub_neg] at hsub
      rw [h y' hy' x' hx' hsub]
    have hk := miss_bound (generated hgen) hp hh.symm rfl C T A hc ha
      ((#B : ℤ) - u).toNat (by omega)
    rw [he, hC, Int.toNat_of_nonneg (by omega : 0 ≤ (#B : ℤ) - u)] at hk
    linarith only [hk]
  · have hk := miss_bound (generated hgen) hp hh.symm rfl T C A h ha
      ((#T : ℤ) - #A + u).toNat (by omega)
    rw [comm, he, hC, Int.toNat_of_nonneg (by omega : 0 ≤ (#T : ℤ) - #A + u)] at hk
    linarith only [hk]

end

/-! ### Vertex deletion and disjoint neighborhoods -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A B T : Finset G} {u : ℤ} {H : AddSubgroup G}

-- Two distinct vertices in a common coset have disjoint neighborhoods.
private theorem double_degree {X Y : Finset G} (f : G → G → G)
    (hf : ∀ x, Function.Injective (f x))
    (hcol : ∀ x y, x - y ∈ H → ∀ a ∈ A, ∀ b ∈ A, f x a = f y b → x = y)
    (hx : ¬thin H X) (r : ℤ)
    (hdeg : ∀ x ∈ X, r < ∑ a ∈ A, if f x a ∈ Y then (1 : ℤ) else 0) :
    2 * (r + 1) ≤ #Y := by
  let N (x : G) := (A.filter (fun a => f x a ∈ Y)).image (f x)
  have hsub (x : G) : N x ⊆ Y := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp ha).2
  have hlarge (x) (h : x ∈ X) : r < #(N x) := by
    unfold N
    rw [card_image_of_injective _ (hf x), ← sum_boole]
    exact hdeg x h
  unfold thin at hx
  push Not at hx
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hx
  have hd : Disjoint (N x) (N y) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨b, hb, he⟩ := mem_image.mp hz'
    exact hne (hcol x y hxy a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 he.symm)
  have hc := card_le_card (union_subset (hsub x) (hsub y))
  rw [card_union_of_disjoint hd] at hc
  have := hlarge x hx
  have := hlarge y hy
  omega

variable [Fintype G]

private theorem worst_sizes (w : Worst A B T u) :
    u < #B ∧ (#A : ℤ) - u < #T := by
  have hbound := hits_le A B T
  have hn := w.neg
  unfold cost at hn
  have hprod : 0 < ((#B : ℤ) - u) * (#T - ((#A : ℤ) - u)) := by
    linarith only [hbound, hn]
  have hs := w.ok.2.2.1
  rcases mul_pos_iff.mp hprod with h | h <;> omega

private theorem degree_bounds (w : Worst A B T u)
    (ha : thin H A)
    (hthin : thin H B ∨ thin H T → u ≤ #B → (#A : ℤ) - u ≤ #T → 0 ≤ cost A B T u) :
    (∀ x ∈ B, (#A : ℤ) - u < left A T x) ∧ (∀ y ∈ T, u < right A B y) ∧
      2 * (u + 1) ≤ #B ∧ 2 * ((#A : ℤ) - u + 1) ≤ #T := by
  obtain ⟨hb, ht⟩ := worst_sizes w
  obtain ⟨hu, hu', _, hs⟩ := w.ok
  have hnt : ¬(thin H B ∨ thin H T) := fun h => w.neg.not_ge (hthin h hb.le ht.le)
  have hl (x) (hx : x ∈ B) : (#A : ℤ) - u < left A T x := by
    have hc := card_erase_add_one hx
    have h := w.small (B.erase x) T u (by unfold valid; omega) (by omega)
    unfold cost hits at h
    rw [show (#B : ℤ) = ↑(#(B.erase x)) + 1 by omega,
      ← add_sum_erase B (left A T) hx] at h
    linarith only [h]
  have hr' (y) (hy : y ∈ T) : u < right A B y := by
    have hc := card_erase_add_one hy
    have h := w.small B (T.erase y) u (by unfold valid; omega) (by omega)
    unfold cost at h
    rw [show (#T : ℤ) = ↑(#(T.erase y)) + 1 by omega, hits_eq, hits_eq,
      ← add_sum_erase T (right A B) hy] at h
    linarith only [h]
  refine ⟨hl, hr', ?_, ?_⟩
  · refine double_degree (A := A) (H := H) (X := T) (fun y a => y - a)
      (fun _ _ _ h => sub_right_inj.mp h) ?_ (fun h => hnt (.inr h)) u hr'
    intro x y hxy a ha' b hb' he
    have hs : x - y = a - b := sub_eq_sub_iff_sub_eq_sub.mp he
    exact sub_eq_zero.mp (hs.trans (sub_eq_zero.mpr (ha _ ha' _ hb' (hs ▸ hxy))))
  · refine double_degree (A := A) (H := H) (X := B) (fun x a => x + a)
      (fun _ _ _ h => add_left_cancel h) ?_ (fun h => hnt (.inl h)) _ hl
    intro x y hxy a ha' b hb' he
    have hs : x - y = b - a := sub_eq_sub_iff_add_eq_add.mpr (by rwa [add_comm b])
    exact sub_eq_zero.mp (hs.trans (sub_eq_zero.mpr (ha _ hb' _ ha' (hs ▸ hxy))))

end

/-! ### Varying the truncation level -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private theorem optimize {A B T : Finset G} {u : ℤ} (w : Worst A B T u)
    (hl : ∀ x ∈ B, (#A : ℤ) - u < left A T x) (hr : ∀ y ∈ T, u < right A B y)
    (hb : 2 * (u + 1) ≤ #B) (ht : 2 * ((#A : ℤ) - u + 1) ≤ #T) :
    2 ≤ #A ∧ #A < #B ∧ #A < #T ∧ |(#B : ℤ) - #T| ≤ (#A : ℤ) - 1 ∧
      2 * (#A : ℤ) * (#B + (#T : ℤ)) - (#A : ℤ) ^ 2 - |(#B : ℤ) - #T| ^ 2 + 4 ≤
        4 * hits A B T := by
  obtain ⟨hu, hd, hs⟩ := w.ok
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #B)
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #T)
  have hl' := hl x hx
  have hr' := hr y hy
  rw [left, sum_boole] at hl'
  rw [right, sum_boole] at hr'
  have h₁ := card_filter_le A (fun a => x + a ∈ T)
  have h₂ := card_filter_le A (fun a => y - a ∈ B)
  have lo := w.best B T (u - 1) ⟨by omega, by omega, hs⟩
  have hi := w.best B T (u + 1) ⟨by omega, by omega, hs⟩
  unfold cost at lo hi
  have hm : -1 ≤ 2 * u - (#A + (#B : ℤ) - #T) := by linarith only [hi]
  have hp : 2 * u - (#A + (#B : ℤ) - #T) ≤ 1 := by linarith only [lo]
  refine ⟨by omega, by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  have hc : cost A B T u ≤ -1 := by have := w.neg; omega
  unfold cost at hc
  rw [sq_abs]
  linarith only [sq_nonneg (2 * u - (#A + (#B : ℤ) - #T)), hc]

-- At index two the trivial period subgroup does not give 3q ≤ d.
-- Integrality forces at least s internal edges, contradicting the energy bound.
private theorem index_two {s h E δ : ℤ} (hs : 8 ≤ s) (hδ : 0 ≤ δ) (hδd : δ ≤ 1)
    (hits : 2 * 2 * s - 2 ^ 2 - δ ^ 2 + 4 ≤ 4 * h)
    (lo : 8 * 2 * h - 2 ^ 2 * s ≤ 4 * E)
    (hi : E ≤ 2 * (2 - 1) ^ 2 + 2 * 1 * s) : False := by
  have hsq : δ ^ 2 ≤ 1 := by nlinarith
  have hbound : 4 * s - 1 ≤ 4 * h := by linarith
  have hh : s ≤ h := by omega
  linarith

end

/-! ### Intersecting a minimizer with a translate -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem translate_cost (A B T : Finset G) (u : ℤ) (v : G) :
    cost A (v +ᵥ B) (v +ᵥ T) u = cost A B T u := by
  have h (x a : G) : v + x + a ∈ v +ᵥ T ↔ x + a ∈ T := by
    rw [mem_shift, add_assoc v, add_sub_cancel_left]
  unfold cost hits left
  rw [card_vadd_finset, card_vadd_finset, vadd_finset_def (s := B)]
  simp only [vadd_eq_add]
  rw [sum_image (add_right_injective v).injOn]
  simp only [h]

variable [Fintype G]

private theorem hits_indicator (A B T : Finset G) :
    hits A B T = ∑ x : G, ∑ a ∈ A, if x ∈ B ∧ x + a ∈ T then (1 : ℤ) else 0 := by
  have eq : univ.filter (fun x => x ∈ B) = B := by ext; simp
  unfold hits
  conv_lhs => rw [← eq, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ B <;> simp [hx, left]

omit [Fintype G] in
private theorem uncross_cost [Finite G] (A B T C S : Finset G) (u : ℤ) :
    cost A (B ∩ C) (T ∩ S) u + cost A (B ∪ C) (T ∪ S) u ≤ cost A B T u + cost A C S u := by
  let := Fintype.ofFinite G
  have he : hits A B T + hits A C S ≤ hits A (B ∩ C) (T ∩ S) + hits A (B ∪ C) (T ∪ S) := by
    simp only [hits_indicator, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
    simp only [mem_inter, mem_union]
    split_ifs <;> first | decide | tauto
  have hB := congrArg (fun n : ℕ => (n : ℤ)) (card_union_add_card_inter B C)
  have hT := congrArg (fun n : ℕ => (n : ℤ)) (card_union_add_card_inter T S)
  simp only [Nat.cast_add] at hB hT
  unfold cost
  linarith only [he, congrArg (fun n : ℤ => (#A - u) * n) hB, congrArg (u * ·) hT]

private theorem uncross (A B T : Finset G) (u : ℤ) (w : Worst A B T u)
    (hs : #B + #T ≤ Fintype.card G) :
    ∀ v, overlap B T v = #B + #T ∨ overlap B T v < #A := by
  intro v
  by_cases he : overlap B T v = #B + #T
  · exact Or.inl he
  right
  by_contra! h
  unfold overlap at he h
  have hb : #(B ∩ (v +ᵥ B)) ≤ #B := card_le_card inter_subset_left
  have ht : #(T ∩ (v +ᵥ T)) ≤ #T := card_le_card inter_subset_left
  have hb' := card_union_add_card_inter B (v +ᵥ B)
  have ht' := card_union_add_card_inter T (v +ᵥ T)
  rw [card_vadd_finset] at hb' ht'
  obtain ⟨hu, hu', ha, _⟩ := w.ok
  have hi := w.small (B ∩ (v +ᵥ B)) (T ∩ (v +ᵥ T)) u ⟨hu, hu', h, by omega⟩ (by omega)
  have hj := w.best (B ∪ (v +ᵥ B)) (T ∪ (v +ᵥ T)) u ⟨hu, hu', by omega, by omega⟩
  have hc := uncross_cost A B T (v +ᵥ B) (v +ᵥ T) u
  rw [translate_cost] at hc
  exact (add_lt_add_of_lt_of_le hi hj).not_ge hc

end

/-! ### The selected differences generate modulo the subgroup -/

section

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable [DecidableEq G]

private theorem cosets {A B T : Finset G} {u : ℤ} {H : AddSubgroup G}
    (hh : Nat.card H * #A = Fintype.card G) (ha : thin H A)
    (hb : B.Nonempty) (ht : T.Nonempty)
    (hl : ∀ x ∈ B, (#A : ℤ) - u < left A T x) (hr : ∀ y ∈ T, u < right A B y)
    (K : AddSubgroup G) (hB : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ K)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x - y ∈ K) : K ⊔ H = ⊤ := by
  obtain ⟨x, hx⟩ := hb
  obtain ⟨y, hy⟩ := ht
  let P := {a ∈ A | x + a ∈ T}
  let Q := {a ∈ A | y - a ∈ B}
  have hp : Nat.card H * #P ≤ Nat.card (K ⊔ H : AddSubgroup G) := by
    refine spread le_sup_right P
      (fun a h b h' => ha _ (mem_filter.mp h).1 _ (mem_filter.mp h').1) (z := y - x) ?_
    intro a h
    rw [show a - (y - x) = x + a - y by abel]
    exact (show K ≤ K ⊔ H from le_sup_left) (hT _ (mem_filter.mp h).2 y hy)
  have hq : Nat.card H * #Q ≤ Nat.card (K ⊔ H : AddSubgroup G) := by
    refine spread le_sup_right Q
      (fun a h b h' => ha _ (mem_filter.mp h).1 _ (mem_filter.mp h').1) (z := y - x) ?_
    intro a h
    rw [show a - (y - x) = x - (y - a) by abel]
    exact (show K ≤ K ⊔ H from le_sup_left) (hB x hx _ (mem_filter.mp h).2)
  have hs : #A < #P + #Q := by
    have hl' := hl x hx
    have hr' := hr y hy
    rw [left, sum_boole] at hl'
    rw [right, sum_boole] at hr'
    unfold P Q
    omega
  have h := Nat.mul_lt_mul_of_pos_left hs (Nat.card_pos (α := H))
  rw [Nat.mul_add, hh, ← Nat.card_eq_fintype_card] at h
  let L := K ⊔ H
  have hd : L.index * Nat.card L < 2 * Nat.card L := by
    rw [L.index_mul_card]
    unfold L
    omega
  have hidx : L.index < 2 := Nat.lt_of_mul_lt_mul_right hd
  have : 0 < L.index := AddSubgroup.index_pos
  exact AddSubgroup.index_eq_one.mp (show L.index = 1 by omega)

end

/-! ### Common periods and divisibility -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem full_inter (X : Finset G) (v : G) :
    #(X ∩ (v +ᵥ X)) = #X ↔ v +ᵥ X = X := by
  constructor
  · intro h
    have h₁ := eq_of_subset_of_card_le (inter_subset_left (s₁ := X) (s₂ := v +ᵥ X)) h.ge
    have h₂ : X ∩ (v +ᵥ X) = v +ᵥ X :=
      eq_of_subset_of_card_le inter_subset_right (by rw [card_vadd_finset, h])
    exact h₂.symm.trans h₁
  · intro h
    rw [h, inter_self]

private theorem full_overlap (B T : Finset G) (v : G) :
    overlap B T v = #B + #T ↔ v +ᵥ B = B ∧ v +ᵥ T = T := by
  rw [← full_inter B, ← full_inter T, overlap]
  have hl : #(B ∩ (v +ᵥ B)) ≤ #B := card_le_card inter_subset_left
  have hr : #(T ∩ (v +ᵥ T)) ≤ #T := card_le_card inter_subset_left
  omega

private theorem stable_inter {K : AddSubgroup G} {X : Finset G}
    (hx : ∀ z ∈ K, z +ᵥ X = X) (v : G) :
    ∀ z ∈ K, z +ᵥ (X ∩ (v +ᵥ X)) = X ∩ (v +ᵥ X) := by
  intro z hz
  rw [vadd_finset_inter, hx _ hz, ← add_vadd, add_comm z v, add_vadd, hx _ hz]

variable [Fintype G]

omit [Fintype G] in
private theorem stable_dvd [Finite G] {K : AddSubgroup G} {X : Finset G}
    (hx : ∀ z ∈ K, z +ᵥ X = X) : Nat.card K ∣ #X := by
  classical
  let := Fintype.ofFinite G
  let π := QuotientAddGroup.mk' K
  rw [card_eq_sum_card_image π X]
  apply dvd_sum
  intro y hy
  obtain ⟨x, hx', rfl⟩ := mem_image.mp hy
  have hf : #(K : Set G).toFinset = #{a ∈ X | π a = π x} := by
    refine card_equiv (Equiv.addRight x) fun a => ?_
    rw [Equiv.coe_addRight, mem_filter, map_add, add_eq_right]
    change _ ↔ a + x ∈ X ∧ (a : G ⧸ K) = 0
    rw [QuotientAddGroup.eq_zero_iff, Set.mem_toFinset, SetLike.mem_coe]
    refine ⟨fun ha => ⟨?_, ha⟩, And.right⟩
    rw [← hx a ha]
    exact (add_mem_vadd_finset_iff _).mpr hx'
  rw [← hf]
  simp [Nat.card_eq_fintype_card]

omit [Fintype G] in
private theorem overlaps_positive {X : Finset G} {x y : G} (hx : x ∈ X) (hy : y ∈ X) :
    0 < #(X ∩ ((x - y) +ᵥ X)) := by
  refine card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, ?_⟩⟩
  simpa only [sub_add_cancel] using (add_mem_vadd_finset_iff (x - y)).mpr hy

omit [Fintype G] [DecidableEq G] in
private theorem period_slice [Finite G] {K H : AddSubgroup G} {A : Finset G}
    (ht : thin H A) (P : Finset G) (hs : P ⊆ A) (a : G)
    (hp : ∀ c ∈ P, a - c ∈ K) :
    #P ≤ Nat.card ((QuotientAddGroup.mk' H).comp K.subtype).range := by
  let f := (QuotientAddGroup.mk' H).comp K.subtype
  let g : P → f.range := fun c =>
    ⟨f ⟨a - c.val, hp _ c.property⟩, AddMonoidHom.mem_range.mpr ⟨_, rfl⟩⟩
  have hgi : Function.Injective g := by
    intro x y h
    have e : ((a - x.val : G) : G ⧸ H) = ((a - y.val : G) : G ⧸ H) :=
      congrArg Subtype.val h
    apply Subtype.ext
    apply ht _ (hs x.property) _ (hs y.property)
    rw [QuotientAddGroup.eq] at e
    rwa [show -(a - x.val) + (a - y.val) = x.val - y.val by abel] at e
  simpa only [Nat.card_eq_finsetCard] using
    Nat.card_le_card_of_injective g hgi

omit [DecidableEq G] in
private theorem period_order {K H : AddSubgroup G} {A : Finset G}
    (hh : Nat.card H * #A = Fintype.card G) (hmin : 2 ≤ #A) (hk : Nat.card K < #A)
    (hgen : ∀ L : AddSubgroup G, L ≠ ⊥ → L ⊓ H ≠ ⊥) :
    let q := Nat.card ((QuotientAddGroup.mk' H).comp K.subtype).range
    0 < q ∧ q ∣ #A ∧ q ∣ Nat.card K ∧ (3 * q ≤ #A ∨ (#A = 2 ∧ q = 1)) := by
  let f := (QuotientAddGroup.mk' H).comp K.subtype
  let q := Nat.card f.range
  have hq : 0 < q := Nat.card_pos
  have hd : q ∣ #A := by
    have ec := H.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_eq_fintype_card (α := G), ← hh, mul_comm] at ec
    have e : #A = Nat.card (G ⧸ H) := Nat.eq_of_mul_eq_mul_right Nat.card_pos ec
    rw [e]
    exact f.range.card_addSubgroup_dvd_card
  have hkv : q ∣ Nat.card K := AddSubgroup.card_range_dvd f
  refine ⟨hq, hd, hkv, ?_⟩
  by_cases h0 : K = ⊥
  · have := Nat.le_of_dvd (show 0 < Nat.card K from Nat.card_pos) hkv
    have := K.eq_bot_iff_card.mp h0
    change 3 * q ≤ #A ∨ (#A = 2 ∧ q = 1)
    omega
  obtain ⟨x, hx⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp (hgen K h0)
  have hne : f.ker ≠ ⊥ := by
    refine AddSubgroup.ne_bot_iff_exists_ne_zero.mpr ⟨⟨⟨x.val, x.property.1⟩, ?_⟩, ?_⟩
    · change (x.val : G ⧸ H) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr x.property.2
    · intro he
      exact hx (Subtype.ext (congrArg (fun z : f.ker => z.val.val) he))
  have hp : 0 < Nat.card f.ker := Nat.card_pos
  have hp' : Nat.card f.ker ≠ 1 := mt f.ker.eq_bot_iff_card.mpr hne
  have htwo : 2 * q ≤ Nat.card K := by
    rw [← AddSubgroup.card_ker_mul_card_range f]
    exact Nat.mul_le_mul_right q (by omega)
  have := Nat.le_of_dvd (show 0 < #A - Nat.card K by omega) (Nat.dvd_sub hd hkv)
  change 3 * q ≤ #A ∨ (#A = 2 ∧ q = 1)
  omega

private theorem periods (A B T : Finset G) (H : AddSubgroup G)
    (hh : Nat.card H * #A = Fintype.card G) (ht : thin H A)
    (hgen : ∀ K : AddSubgroup G, K ≠ ⊥ → K ⊓ H ≠ ⊥)
    (hfr : ∀ K : AddSubgroup G, K ≠ ⊤ → K ⊔ H ≠ ⊤)
    (hb : #A < #B) (ht' : #A < #T) (hs : #B + #T ≤ Fintype.card G)
    (hmin : 2 ≤ #A)
    (hol : ∀ v, overlap B T v = #B + #T ∨ overlap B T v < #A)
    (hcos : ∀ K : AddSubgroup G, (∀ x ∈ B, ∀ y ∈ B, x - y ∈ K) →
      (∀ x ∈ T, ∀ y ∈ T, x - y ∈ K) → K ⊔ H = ⊤) :
    ∃ q : ℕ, 0 < q ∧ (3 * q ≤ #A ∨ (#A = 2 ∧ q = 1)) ∧ #A + q ≤ #B ∧ #A + q ≤ #T ∧
      (∀ a ∈ A, #{c ∈ A | overlap B T (a - c) = #B + #T} ≤ q) ∧
      ∀ v, overlap B T v = #B + #T ∨ overlap B T v + q ≤ #A := by
  let K : AddSubgroup G := AddAction.stabilizer G B ⊓ AddAction.stabilizer G T
  have he (v : G) : overlap B T v = #B + #T ↔ v ∈ K := by
    change _ ↔ v ∈ AddAction.stabilizer G B ∧ v ∈ AddAction.stabilizer G T
    rw [full_overlap, AddAction.mem_stabilizer_iff, AddAction.mem_stabilizer_iff]
  have hB : ∀ z ∈ K, z +ᵥ B = B := fun _ h => AddAction.mem_stabilizer_iff.mp h.1
  have hT : ∀ z ∈ K, z +ᵥ T = T := fun _ h => AddAction.mem_stabilizer_iff.mp h.2
  have db := stable_dvd hB
  have dt := stable_dvd hT
  have dov (v) : Nat.card K ∣ overlap B T v :=
    dvd_add (stable_dvd (stable_inter hB v)) (stable_dvd (stable_inter hT v))
  have hk : Nat.card K < #A := by
    by_contra! h
    have hin (v) (pos : 0 < overlap B T v) : v ∈ K := by
      have := Nat.le_of_dvd pos (dov v)
      exact (he v).mp ((hol v).resolve_right (by omega))
    have hn : K ≠ ⊤ := by
      intro htop
      have : Nat.card K = Fintype.card G := by
        rw [htop, AddSubgroup.card_top, Nat.card_eq_fintype_card]
      have := Nat.le_of_dvd (show 0 < #B by omega) db
      omega
    apply hfr K hn
    apply hcos
    · intro x hx y hy
      apply hin
      have := overlaps_positive hx hy
      unfold overlap
      omega
    · intro x hx y hy
      apply hin
      have := overlaps_positive hx hy
      unfold overlap
      omega
  obtain ⟨hq, hd, hkv, h3⟩ := period_order (K := K) hh hmin hk hgen
  let q := Nat.card ((QuotientAddGroup.mk' H).comp K.subtype).range
  have gap {a b : ℕ} (ha : q ∣ a) (hb : q ∣ b) (hlt : a < b) : a + q ≤ b := by
    have := Nat.le_of_dvd (show 0 < b - a by omega) (Nat.dvd_sub hb ha)
    omega
  refine ⟨q, hq, h3, gap hd (dvd_trans hkv db) hb, gap hd (dvd_trans hkv dt) ht', ?_, ?_⟩
  · intro a _
    exact period_slice (K := K) ht _ (filter_subset _ _) a
      (fun c hc => (he _).mp (mem_filter.mp hc).2)
  · intro v
    exact (hol v).imp_right (gap (dvd_trans hkv (dov v)) hd)

end

/-! ### The second moment of the degrees -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private theorem pair_count (U : Finset G) (a c : G) :
    (∑ x : G, (if x + a ∈ U then (1 : ℤ) else 0) *
      (if x + c ∈ U then (1 : ℤ) else 0)) = #(U ∩ ((a - c) +ᵥ U)) := by
  rw [← filter_mem_eq_of_subset (subset_univ (U ∩ ((a - c) +ᵥ U))), ← sum_boole]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  have hm : x + a ∈ (a - c) +ᵥ U ↔ x + c ∈ U := by
    rw [mem_shift, show x + a - (a - c) = x + c by abel]
  simp only [Equiv.coe_addRight, mem_inter, hm]
  by_cases hx : x + a ∈ U <;> simp [hx]

private theorem half_energy (A U : Finset G) (e : G → G) :
    (∑ x : G, (∑ a ∈ A, if x + e a ∈ U then (1 : ℤ) else 0) ^ 2) =
      ∑ a ∈ A, ∑ c ∈ A, (#(U ∩ ((e a - e c) +ᵥ U)) : ℤ) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← pair_count]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem energy_eq (A B T : Finset G) :
    (∑ x : G, left A T x ^ 2) + (∑ y : G, right A B y ^ 2) =
      ∑ a ∈ A, ∑ c ∈ A, (overlap B T (a - c) : ℤ) := by
  have hb := half_energy A B (fun x => -x)
  rw [sum_comm (s := A) (t := A)] at hb
  simp only [show ∀ a b : G, -a - -b = b - a by intros; abel, ← sub_eq_add_neg] at hb
  unfold left right
  rw [half_energy A T (fun a => a), hb, add_comm]
  simp only [overlap, Nat.cast_add, sum_add_distrib]

omit [AddCommGroup G] [DecidableEq G] in
private theorem lower_half (B : Finset G) (f : G → ℤ) (d : ℤ) :
    4 * d * (∑ x ∈ B, f x) - d ^ 2 * #B ≤ 4 * ∑ x : G, f x ^ 2 := by
  have h : (∑ x ∈ B, (4 * d * f x - d ^ 2)) ≤ ∑ x ∈ B, 4 * f x ^ 2 := by
    exact sum_le_sum fun x _ => by linarith only [sq_nonneg (2 * f x - d)]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (#B : ℤ), ← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun x _ _ => sq_nonneg (f x)) (by decide))

omit [Fintype G] in
private theorem row_upper (A B T : Finset G) (q : ℕ) (hs : #A ≤ #B + #T)
    (hol : ∀ v, overlap B T v = #B + #T ∨ overlap B T v + q ≤ #A)
    (a : G) (hper : #{c ∈ A | overlap B T (a - c) = #B + #T} ≤ q) :
    (∑ c ∈ A, (overlap B T (a - c) : ℤ)) ≤ ((#A : ℤ) - q) ^ 2 + q * (#B + (#T : ℤ)) := by
  let z : ℤ := (#B : ℤ) + #T - (#A - (q : ℤ))
  calc
    _ ≤ ∑ c ∈ A, ((#A : ℤ) - q +
        (if overlap B T (a - c) = #B + #T then (1 : ℤ) else 0) * z) := by
      refine sum_le_sum fun c _ => ?_
      unfold z
      have hv := hol (a - c)
      split <;> simp only [zero_mul, one_mul] <;> omega
    _ = (#A : ℤ) * (#A - (q : ℤ)) +
        (#{c ∈ A | overlap B T (a - c) = #B + #T} : ℤ) * z := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole]
    _ ≤ (#A : ℤ) * (#A - (q : ℤ)) + q * z := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hper)
        (by unfold z; omega)) _
    _ = _ := by unfold z; ring

omit [Fintype G] in
private theorem energy [Finite G] (A B T : Finset G)
    (q : ℕ) (hs : #A ≤ #B + #T)
    (hper : ∀ a ∈ A, #{c ∈ A | overlap B T (a - c) = #B + #T} ≤ q)
    (hol : ∀ v, overlap B T v = #B + #T ∨ overlap B T v + q ≤ #A) :
    ∃ E : ℤ, 8 * (#A : ℤ) * hits A B T - (#A : ℤ) ^ 2 * (#B + (#T : ℤ)) ≤ 4 * E ∧
      E ≤ (#A : ℤ) * ((#A : ℤ) - q) ^ 2 + (#A : ℤ) * q * (#B + (#T : ℤ)) := by
  let := Fintype.ofFinite G
  refine ⟨(∑ x : G, left A T x ^ 2) + (∑ y : G, right A B y ^ 2), ?_, ?_⟩
  · have hb := lower_half B (left A T) #A
    have ht := lower_half T (right A B) #A
    rw [← hits_eq] at ht
    unfold hits at ht ⊢
    linarith only [hb, ht]
  · rw [energy_eq]
    have h := sum_le_sum (s := A) fun a ha => row_upper A B T q hs hol a (hper a ha)
    rw [sum_const, nsmul_eq_mul] at h
    linarith only [h]

end

/-! ### Incompatible numerical bounds -/

section

private theorem finish {d q s h E : ℤ}
    (hd : 0 < d) (hq : 0 < q) (hq3 : 3 * q ≤ d)
    (hs : 2 * d + 2 * q ≤ s)
    (h₁ : d * (s + d + 2 * q) < 4 * h)
    (h₂ : d * (s - d) < 2 * h)
    (lo : 8 * d * h - d ^ 2 * s ≤ 4 * E)
    (hi : E ≤ d * (d - q) ^ 2 + d * q * s) : False := by
  have first : (d - 4 * q) * s - 2 * d ^ 2 + 12 * d * q - 4 * q ^ 2 < 0 := by
    by_contra! hnon
    linarith only [mul_lt_mul_of_pos_left h₁ hd, lo, hi, mul_nonneg hd.le hnon]
  have last : (3 * d - 4 * q) * s - 8 * d ^ 2 + 8 * d * q - 4 * q ^ 2 < 0 := by
    by_contra! hnon
    linarith only [mul_lt_mul_of_pos_left h₂ hd, lo, hi, mul_nonneg hd.le hnon]
  have cross : 0 ≤ d ^ 2 + 2 * d * q - 12 * q ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hq3)
      (show 0 ≤ d + 5 * q by omega), sq_nonneg q]
  rcases le_total (4 * q) d with hq4 | hq4
  · linarith only [first, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq4),
      mul_nonneg hq.le (show 0 ≤ d - 2 * q by omega)]
  rcases le_total s (3 * d + 2 * q) with hl | hl
  · linarith only [first, cross, mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hq4)]
  · linarith only [last, cross, mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 3 * d - 4 * q by omega)]

private theorem impossible {d q s h E δ : ℤ}
    (hd : 0 < d) (hq : 0 < q) (hq3 : 3 * q ≤ d)
    (hδ : 0 ≤ δ) (hδd : δ ≤ d) (hs : 2 * d + 2 * q + δ ≤ s)
    (hits : 2 * d * s - d ^ 2 - δ ^ 2 < 4 * h)
    (lo : 8 * d * h - d ^ 2 * s ≤ 4 * E)
    (hi : E ≤ d * (d - q) ^ 2 + d * q * s) : False := by
  have sq := mul_le_mul_of_nonneg_left hδd hδ
  refine finish hd hq hq3 (by omega) ?_ ?_ lo hi
  · linarith only [hits, sq, mul_le_mul_of_nonneg_left hs hd.le]
  · linarith only [hits, sq, mul_le_mul_of_nonneg_left hδd hd.le]

end

/-! ### From a truncated sum to a minimum -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable (A : Finset G)

-- Complementing both vertex classes preserves the objective after changing u to d-u.
private theorem hits_compl
    (B T : Finset G) :
    hits A Bᶜ Tᶜ = (#A : ℤ) * #Tᶜ - ((#A : ℤ) * #B - hits A B T) := by
  have h₁ : hits A Bᶜ Tᶜ + hits A B Tᶜ = (#A : ℤ) * #Tᶜ := by
    rw [hits, hits, sum_compl_add_sum, ← hits, hits_eq]
    simp [right, mul_comm]
  have h₂ : hits A B Tᶜ + hits A B T = (#A : ℤ) * #B := by
    rw [hits_eq, hits_eq, sum_compl_add_sum, ← hits_eq]
    simp [hits, left, mul_comm]
  omega

private theorem cost_compl
    (B T : Finset G) (u : ℤ) :
    cost A Bᶜ Tᶜ (#A - u) = cost A B T u := by
  have hc (S : Finset G) : (#Sᶜ : ℤ) = Fintype.card G - (#S : ℤ) := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  rw [cost, cost, hits_compl A, hc, hc]
  ring

-- First minimize the objective, then the number of selected vertices.
private theorem attain {B T : Finset G} {u : ℤ} (h : valid A B T u)
    (hneg : cost A B T u < 0) : ∃ B T u, Worst A B T u := by
  classical
  let S : Finset (Finset G × Finset G × ℤ) :=
    (univ ×ˢ (univ ×ˢ Icc 0 (#A : ℤ))).filter fun p => valid A p.1 p.2.1 p.2.2
  have mem (B T : Finset G) (u : ℤ) : (B, T, u) ∈ S ↔ valid A B T u := by
    simp only [S, mem_filter, mem_product, mem_univ, true_and, mem_Icc]
    exact and_iff_right_of_imp fun hv => ⟨hv.1, hv.2.1⟩
  let f := fun p : Finset G × Finset G × ℤ => cost A p.1 p.2.1 p.2.2
  obtain ⟨p, hp, hlo⟩ := S.exists_min_image f ⟨(B, T, u), (mem B T u).mpr h⟩
  let U := S.filter fun z => f z = f p
  obtain ⟨⟨B₀, T₀, u₀⟩, h₀, hsize⟩ :=
    U.exists_min_image (fun z => #z.1 + #z.2.1) ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  obtain ⟨hmem, heq⟩ := mem_filter.mp h₀
  have best (C D : Finset G) (v : ℤ) (hv : valid A C D v) :
      cost A B₀ T₀ u₀ ≤ cost A C D v := heq.le.trans (hlo (C, D, v) ((mem C D v).mpr hv))
  refine ⟨B₀, T₀, u₀, (mem _ _ _).mp hmem, (best _ _ _ h).trans_lt hneg, best, ?_⟩
  intro C D v hv hlt
  apply lt_of_le_of_ne (best _ _ _ hv)
  intro he
  exact (not_le.mpr hlt) (hsize (C, D, v)
    (mem_filter.mpr ⟨(mem _ _ _).mpr hv, he.symm.trans heq⟩))

private theorem cost_ok
    (hw : ∀ B T u, Worst A B T u → #B + #T ≤ Fintype.card G → False)
    (B T : Finset G) (u : ℤ) (hu : 0 ≤ u) (ha : u ≤ #A) (hb : u ≤ #B)
    (hle : (#A : ℤ) + #B - u ≤ Fintype.card G) : 0 ≤ cost A B T u := by
  have outer (C D : Finset G) (v : ℤ) (hc : v ≤ #C) (hs : #C + #D ≤ #A) :
      0 ≤ cost A C D v := by
    unfold cost
    have hd : 0 ≤ (#A : ℤ) - v - #D := by omega
    linarith only [hits_le A C D, mul_nonneg (sub_nonneg.mpr hc) hd]
  by_cases hs : #B + #T ≤ #A
  · exact outer B T u hb hs
  have hB := card_add_card_compl B
  have hT := card_add_card_compl T
  by_cases hs' : #Bᶜ + #Tᶜ ≤ #A
  · rw [← cost_compl A]
    exact outer _ _ _ (by omega) hs'
  by_contra! hneg
  obtain ⟨C, D, v, w⟩ :=
    attain A (show valid A B T u from ⟨hu, ha, by omega, by omega⟩) hneg
  apply hw C D v w
  have hc := card_add_card_compl C
  have hd := card_add_card_compl D
  by_contra! hlarge
  obtain ⟨hv, hv', hlo, hhi⟩ := w.ok
  have hv'' : valid A Cᶜ Dᶜ (#A - v) := by unfold valid; omega
  exact (w.small _ _ _ hv'' (by omega)).ne (cost_compl A C D v).symm

private theorem reduce
    (hw : ∀ B T u, Worst A B T u → #B + #T ≤ Fintype.card G → False)
    (B : Finset G) (u : ℕ) (hu : u ≤ #A) (hb : u ≤ #B) :
    u * min (Fintype.card G) (#A + #B - u) ≤ ∑ y : G, min u #{x ∈ B | y - x ∈ A} := by
  let T := univ.filter fun y => (u : ℤ) < right A B y
  have count : (↑(∑ y : G, min u #{x ∈ B | y - x ∈ A}) : ℤ) =
      (#A : ℤ) * #B + (u : ℤ) * #T - hits A B T := by
    have hsum : (∑ y : G, right A B y) = (#A : ℤ) * #B := by
      rw [← hits_eq]
      simp [hits, left, mul_comm]
    have hc : (↑u : ℤ) * #T = ∑ _y ∈ T, (u : ℤ) := by simp [mul_comm]
    rw [Nat.cast_sum, ← hsum, hc, hits_eq]
    unfold T
    rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [right_card]
    split <;> omega
  apply Int.ofNat_le.mp
  rw [count, Nat.cast_mul]
  by_cases hle : #A + #B - u ≤ Fintype.card G
  · rw [min_eq_right hle, Nat.cast_sub (by omega : u ≤ #A + #B), Nat.cast_add]
    have h := cost_ok A hw B T u (by omega) (by omega) (by omega) (by omega)
    unfold cost at h
    linarith only [h]
  rw [min_eq_left (le_of_not_ge hle)]
  have h := hits_le A Bᶜ Tᶜ
  rw [hits_compl A] at h
  have hB := card_add_card_compl B
  have hT := card_add_card_compl T
  have hd : (#A : ℤ) ≥ #Bᶜ + (u : ℤ) := by omega
  have he : (↑(Fintype.card G) : ℤ) = #T + (#Tᶜ : ℤ) := by omega
  rw [he]
  linarith only [h, mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg #Tᶜ)]

end

private theorem no_worst {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {A : Finset G} {H : AddSubgroup G}
    (hgen : ∀ K : AddSubgroup G, K ≠ ⊥ → K ⊓ H ≠ ⊥)
    (hfr : ∀ K : AddSubgroup G, K ≠ ⊤ → K ⊔ H ≠ ⊤)
    (hh : Nat.card H * #A = Fintype.card G) (ha : thin H A)
    (B T : Finset G) (u : ℤ) (w : Worst A B T u) (hs : #B + #T ≤ Fintype.card G) :
    False := by
  obtain ⟨hl, hr, hb, ht⟩ := degree_bounds w ha
    (cost_thin hh hgen ha w.ok.1 w.ok.2.1)
  obtain ⟨hd, hb', ht', hδ, hhits⟩ := optimize w hl hr hb ht
  have hc := cosets hh ha (card_pos.mp (by omega : 0 < #B))
    (card_pos.mp (by omega : 0 < #T)) hl hr
  obtain ⟨q, hq, hq3, hqb, hqt, hper, hol⟩ :=
    periods A B T H hh ha hgen hfr hb' ht' hs hd (uncross A B T u w hs) hc
  obtain ⟨E, lo, hi⟩ := energy A B T q w.ok.2.2.1 hper hol
  have hδs : 2 * (#A : ℤ) + 2 * q + |(#B : ℤ) - #T| ≤ #B + (#T : ℤ) := by
    rw [add_comm, ← le_sub_iff_add_le]
    exact abs_le.mpr ⟨by omega, by omega⟩
  rcases hq3 with h | ⟨h, rfl⟩
  · exact impossible (δ := |(#B : ℤ) - #T|) (by omega) (by omega) (by omega)
      (abs_nonneg _) (by omega) hδs (by omega) lo hi
  · rw [h] at hi lo hhits hδ
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at hi lo hhits hδ
    exact index_two (by omega) (abs_nonneg _) hδ hhits lo hi

end Cslib.DigitSums

namespace Cslib

open DigitSums

/-- Pollard's truncated representation bound for a complete transversal of a subgroup
of a finite abelian group. Every nonzero subgroup must meet `H` nontrivially and no
proper subgroup may generate the group together with `H`. The second summand `B`
is arbitrary. At each output we count at most `u` representations. -/
public theorem transversal_pollard {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (H : AddSubgroup G)
    (hgen : ∀ K : AddSubgroup G, K ≠ ⊥ → K ⊓ H ≠ ⊥)
    (hfr : ∀ K : AddSubgroup G, K ≠ ⊤ → K ⊔ H ≠ ⊤)
    (A B : Finset G) (hh : Nat.card H * #A = Fintype.card G)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H → x = y)
    (u : ℕ) (hu : u ≤ #A) (hb : u ≤ #B) :
    u * min (Fintype.card G) (#A + #B - u) ≤ ∑ y : G, min u #{x ∈ B | y - x ∈ A} :=
  DigitSums.reduce A (no_worst hgen hfr hh ha) B u hu hb

end Cslib
