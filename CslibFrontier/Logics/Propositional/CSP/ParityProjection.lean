/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Logics.Propositional.CNF.Coding
import CslibFrontier.Logics.Propositional.CNF.Parity

/-!
# Hidden bits in local constraint representations of parity products

Suppose an assignment of visible and hidden bits is accepted exactly when
all local constraints hold. Equivalently, each rejection has a certificate
on at most the arity many bits. Projecting out the hidden bits is existential
quantification. We also track the minimum multiplicity of accepted assignments.

For a product of parity checks longer than the arity, every short visible pattern
extends to a solution. Thus a rejection certificate must use a hidden bit.
After fixing the hidden bits the remaining width has dropped by one. Each
accepted input is isolated, so the satisfiability coding lemma bounds the
number of accepted pairs.

## Main results

* `Cslib.Logic.PL.hiddenBits_parity_product`: a lower bound on hidden bits, allowing arbitrary
  per-block target parities, shared hidden bits, and repeated witnesses across all checks.

The conclusion concerns local constraints. A zero of a sum of signed
interactions need not be certified by the vanishing of individual terms.
-/

public section

namespace Cslib.Logic.PL

open Finset Function

variable {I J H : Type*} {k M : ℕ}

private theorem card_le_of_certificates [Fintype I] [DecidableEq I]
    (P : (I → Bool) → Prop) (hk : 1 ≤ k)
    (hc : ∀ x, ¬P x → ∃ s : Finset I, s.card ≤ k ∧ ∀ z, Set.EqOn z x s → ¬P z)
    (hi : ∀ x, P x → ∀ i, ¬P (update x i (!x i))) :
    (Nat.card {x // P x} : ℝ) * 2 ^ ((Fintype.card I : ℝ) / k) ≤
      2 ^ Fintype.card I := by
  classical
  let e := Fintype.equivFin I
  choose s hs he using fun x : {x // ¬P x} => hc x.val x.property
  let φ : CNF (Fin (Fintype.card I)) :=
    (univ : Finset {x // ¬P x}).toList.map fun x => (Clause.exclude (s x) x.val).relabel e
  have hall (z : BitString (Fintype.card I)) : φ.eval z = true ↔ P (z ∘ e) := by
    simp only [φ, CNF.eval_map_eq_true_iff, mem_toList, mem_univ, true_implies,
      Clause.eval_relabel, Clause.eval_exclude_eq_true_iff]
    exact ⟨fun h => by_contra fun hn => (h ⟨z ∘ e, hn⟩).elim fun _ ⟨_, hne⟩ => hne rfl,
      fun hz x => by_contra fun h => he x _ (by simpa [Set.EqOn] using h) hz⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)).trans
    (CNF.card_isolatedInputs_mul_two_rpow_le (φ := φ) hk (by simpa [φ] using hs))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_le_card_of_injOn (· ∘ e.symm) (fun x hx => BitString.mem_isolatedInputs.mpr
    ⟨(hall _).mpr (by simpa [comp_assoc] using (mem_filter.mp hx).2), fun i =>
      Bool.eq_false_iff.mpr fun h => hi x (mem_filter.mp hx).2 (e.symm i) ?_⟩)
    e.symm.surjective.injective_comp_right.injOn
  have hupd : update (x ∘ e.symm) i (!(x ∘ e.symm) i) ∘ e = update x (e.symm i) (!x (e.symm i)) :=
    funext fun j => by simp [update_apply, e.eq_symm_apply]
  exact hupd ▸ (hall _).mp h

variable [Fintype I]

private theorem parity_extension (c : J → Bool) (x : J × I → Bool) (s : Finset (J × I))
    (h : s.card < Fintype.card I) :
    ∃ z : J × I → Bool, Set.EqOn z x s ∧
      ∀ j, parityOn univ (fun i => z (j, i)) = c j := by
  classical
  obtain ⟨i₀, -, hmiss⟩ := exists_mem_notMem_of_card_lt_card
    (card_image_le.trans_lt (by rwa [card_univ]) : (s.image Prod.snd).card < #univ)
  refine ⟨fun p =>
      if p.2 = i₀ then c p.1 ^^ parityOn (univ.erase i₀) (fun t => x (p.1, t)) else x p,
    fun ⟨_, _⟩ ht => ite_eq_right fun he => hmiss (mem_image.mpr ⟨_, ht, he⟩), fun j => ?_⟩
  rw [parityOn_eq_xor_erase (mem_univ i₀)]
  simp [parityOn_congr fun t ht => ite_eq_right (ne_of_mem_erase ht)]

private theorem separated [DecidableEq I] [DecidableEq J] {c : J → Bool} {x : J × I → Bool}
    (h : ∀ j, parityOn univ (fun i => x (j, i)) = c j) (a : J × I) :
    ¬∀ j, parityOn univ (fun i => update x a (!x a) (j, i)) = c j := fun he => by
  have hupd : (fun t => update x a (!x a) (a.1, t)) = update (fun t => x (a.1, t)) a.2 (!x a) :=
    funext fun t => by simp [update_apply, Prod.ext_iff]
  simpa [hupd, parityOn_update_not (mem_univ a.2), h] using he a.1

variable [Fintype J] [Fintype H]

private theorem parity_witness_count [DecidableEq H] (c : J → Bool)
    (R : (J × I → Bool) → (H → Bool) → Prop) (hn : 0 < Fintype.card I)
    (h : ∀ x, (∀ j, parityOn univ (fun i => x (j, i)) = c j) → M ≤ Nat.card {y // R x y}) :
    M * 2 ^ ((Fintype.card I - 1) * Fintype.card J) ≤ ∑ y, Nat.card {x // R x y} := by
  classical
  let S (j : J) := univ.filter fun z : I → Bool => parityOn univ z = c j
  let v (a : ∀ j, ↥(S j)) (p : J × I) := (a p.1).val p.2
  calc
    _ = ∑ _a : ∀ j, ↥(S j), M := by
      simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_coe, smul_eq_mul, S,
        card_filter_parityOn_eq (s := (univ : Finset I)) (card_pos.mp (by rwa [card_univ])),
        prod_const, ← pow_mul, mul_comm M]
    _ ≤ ∑ a : ∀ j, ↥(S j), Nat.card {y // R (v a) y} :=
      sum_le_sum fun a _ => h (v a) fun j => (mem_filter.mp (a j).property).2
    _ ≤ ∑ x : J × I → Bool, Nat.card {y // R x y} :=
      (sum_image (f := fun x => Nat.card {y // R x y}) fun _ _ _ _ he =>
        funext fun j => Subtype.ext <| funext fun i => congrFun he (j, i)).symm.trans_le
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    _ = _ := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
      exact sum_comm

private theorem coding_arithmetic {n r m : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : (M : ℝ) * 2 ^ ((n - 1) * r) * 2 ^ (((r : ℝ) * n) / k) ≤
      2 ^ m * 2 ^ (r * n)) :
    M ^ k * 2 ^ (r * n) ≤ 2 ^ (k * (m + r)) := by
  have hp := pow_le_pow_left₀ (by positivity) h k
  have hexp : (m + r * n) * k = (n - 1) * r * k + k * (m + r) := by
    zify [hn]
    ring
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (((r : ℝ) * n) / k)),
    ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ (by positivity), ← Nat.cast_mul,
    Real.rpow_natCast, ← pow_mul, ← pow_add, ← pow_mul, hexp, pow_add, mul_assoc,
    mul_left_comm ((M : ℝ) ^ k)] at hp
  exact_mod_cast le_of_mul_le_mul_left hp (by positivity : (0 : ℝ) < 2 ^ ((n - 1) * r * k))

/-- **Counting direct product for bounded-arity constraints.** Assume every rejection
of the joint predicate has a certificate on at most `k + 1` bits. Suppose the projection
is exactly the product of `r` parity checks of length `n > k + 1` with per-block targets `c`
and every solution has at least `M ≥ 1` witnesses. The hidden length `m` satisfies
`M ^ k * 2 ^ (r * n) ≤ 2 ^ (k * (m + r))`. Take `M = 1` for existential projection and
`M = 2 ^ b` for `r * n + k * b ≤ k * (m + r)`. -/
theorem hiddenBits_parity_product {c : J → Bool} (R : (J × I → Bool) → (H → Bool) → Prop)
    (hM : 1 ≤ M) (hn : k + 1 < Fintype.card I)
    (hc : ∀ x y, ¬R x y → ∃ (s : Finset (J × I)) (t : Finset H),
      s.card + t.card ≤ k + 1 ∧
      ∀ z w, Set.EqOn z x s → Set.EqOn w y t → ¬R z w)
    (hout : ∀ x y, R x y → ∀ j, parityOn univ (fun i => x (j, i)) = c j)
    (hin : ∀ x : J × I → Bool, (∀ j, parityOn univ (fun i => x (j, i)) = c j) →
      M ≤ Nat.card {y // R x y}) :
    M ^ k * 2 ^ (Fintype.card J * Fintype.card I) ≤
      2 ^ (k * (Fintype.card H + Fintype.card J)) := by
  classical
  have cert (y : H → Bool) (x) (hx : ¬R x y) :
      ∃ s : Finset (J × I), s.card ≤ k ∧ ∀ z, Set.EqOn z x s → ¬R z y := by
    obtain ⟨s, t, hst, h⟩ := hc x y hx
    refine ⟨s, by_contra fun hlt => ?_, fun z hz => h z y hz fun _ _ => rfl⟩
    obtain ⟨z, hz, hp⟩ := parity_extension c x s (by omega)
    obtain ⟨w, hw⟩ := (Nat.card_pos_iff.mp (hM.trans (hin z hp))).1
    exact h z w hz (by simp [card_eq_zero.mp (by omega : t.card = 0), Set.EqOn]) hw
  rcases eq_or_ne k 0 with rfl | hk0
  · have : IsEmpty J := ⟨fun j => by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
      obtain ⟨x, -, hx⟩ := parity_extension c (fun _ => false) ∅
        (by simpa using Nat.zero_lt_of_lt hn)
      obtain ⟨y, hy⟩ := (Nat.card_pos_iff.mp (hM.trans (hin x hx))).1
      obtain ⟨s, hs, hns⟩ := cert y _ fun h => separated hx (j, i) (hout _ y h)
      exact hns x (by simp [card_eq_zero.mp (Nat.le_zero.mp hs), Set.EqOn]) hy⟩
    simp
  refine coding_arithmetic (by omega) (by omega)
    ((mul_le_mul_of_nonneg_right
      (by simpa using Nat.cast_le (α := ℝ).mpr (parity_witness_count c R (by omega) hin))
      (by positivity)).trans ?_)
  simpa [← sum_mul, Fintype.card_prod] using sum_le_sum (s := univ) fun y _ =>
    card_le_of_certificates (fun x => R x y) (by omega) (cert y) fun x hx a h =>
      separated (hout x y hx) a (hout _ y h)

end Cslib.Logic.PL
