/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Probability.KLocality.ColumnCounts
import CslibFrontier.Probability.KLocality.Energy

/-!
# One hidden bit per modular addition

For a fixed output of a finite group operation, the first operand runs through
the group and the second runs through a permutation of it. Every input column
has the same number of ones regardless of the output, for **any** injective
Boolean encoding. With `n` additions in a group of size `t`, the column-count
bound gives `t ^ n ≤ t ^ m` for every pairwise lift with `m` hidden bits.

For modular addition, the ordinary integer sum equals the result plus the
modulus times one carry bit. Squaring this affine equation and enforcing valid
encodings gives a matching lift for the uniform law.

## Main definitions

* `Cslib.BitString.EncodesSums` describes the operands and results of a list of additions.

## Main results

* `Cslib.BitString.le_localizationComplexity_sums` works for arbitrary nontrivial groups,
  injective encodings and positive masses on the graph.
* `Cslib.BitString.localizationComplexity_uniform_modular_sums` applies to encodings with an affine
  decoder and quadratically exposed range.
* `Cslib.BitString.localizationComplexity_binary_sums` covers every positive binary word size.
* `Cslib.BitString.localizationComplexity_oneHot_sums` covers every modulus greater than one.

## References

* Hidden-bit localization complexity follows [Schlesinger and Grochow][SchlesingerGrochow2026];
  the group lower bound and modular-addition exact costs in this module are original.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {ι G : Type*} {n t : ℕ}

/-- The two input words at index `j` encode `a` and `b`. The output encodes their sum. -/
@[expose] def EncodesSums [Add G] (e : G → ι → Bool)
    (x : (Fin n × Bool × ι) ⊕ (Fin n × ι) → Bool) : Prop :=
  ∀ j, ∃ a b : G, (fun i => x (.inl (j, false, i))) = e a ∧
    (fun i => x (.inl (j, true, i))) = e b ∧ (fun i => x (.inr (j, i))) = e (a + b)

/-- No pairwise lift can use fewer hidden bits than additions, even if hidden
bits interact and the distribution on operands is arbitrary with full support. -/
theorem le_localizationComplexity_sums [Finite ι] [AddGroup G] [Nontrivial G]
    (e : G → ι → Bool) (he : Function.Injective e)
    {p : PMF ((Fin n × Bool × ι) ⊕ (Fin n × ι) → Bool)}
    (hp : ∀ x, x ∈ p.support ↔ EncodesSums e x) :
    (n : ℕ∞) ≤ localizationComplexity 2 p := by
  classical
  have : Finite G := Finite.of_injective e he
  let := Fintype.ofFinite G
  by_cases ht : localizationComplexity 2 p = ⊤
  · rw [ht]
    exact le_top
  let T := Fintype.card G
  let g := (Fintype.equivFin G).symm
  let π (a : G) := (g.trans (Equiv.neg G)).trans (Equiv.addRight a)
  let A (u : Fin n → G) (r : Fin T) (ji : Fin n × Bool × ι) :=
    if ji.2.1 then e (π (u ji.1) r) ji.2.2 else e (g r) ji.2.2
  let B (u : Fin n → G) (ji : Fin n × ι) := e (u ji.1) ji.2
  have ha (u r) : Sum.elim (A u r) (B u) ∈ p.support := by
    refine (hp _).mpr fun j => ⟨g r, -g r + u j, rfl, rfl, ?_⟩
    rw [add_neg_cancel_left]
    rfl
  have hc (u v : Fin n → G) (i) :
      ∑ r, (A u r i).toNat = ∑ r, (A v r i).toNat := by
    rcases i with ⟨j, b, i⟩
    cases b
    · rfl
    exact ((π (u j)).sum_comp (fun a => (e a i).toNat)).trans
      ((π (v j)).sum_comp (fun a => (e a i).toNat)).symm
  have hT : 1 < T := Fintype.one_lt_card
  have h := card_le_pow_of_column_counts (zero_lt_one.trans hT) A B ha hc
    (fun u v huv _ => by
      funext j
      obtain ⟨a, b, ha', hb', hc'⟩ := (hp _).mp (huv ⟨0, zero_lt_one.trans hT⟩) j
      let r : Fin T := ⟨0, zero_lt_one.trans hT⟩
      have ea : g r = a := he ha'
      have eb : -g r + u j = b := he hb'
      have ec : v j = a + b := he hc'
      rw [ec, ← ea, ← eb, add_neg_cancel_left])
    (ENat.le_natCast_toNat_self_iff.mpr ht)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.cast_le.mpr ((Nat.pow_le_pow_iff_right hT).mp h)).trans
    (ENat.natCast_toNat_le_self _)

private theorem carry_spec (a b c : Fin t) (z : Bool) :
    ((a.val : ℝ) + b.val - (c.val + (t : ℝ) * bitVal ℝ z)) ^ 2 = 0 ↔
      c = a + b ∧ decide ((t : ℝ) ≤ (a.val : ℝ) + b.val) = z := by
  have cast : bitVal ℝ z = (z.toNat : ℝ) := by cases z <;> simp
  simp only [sq_eq_zero_iff, sub_eq_zero, cast, ← Nat.cast_add, ← Nat.cast_mul,
    Nat.cast_inj, Nat.cast_le, Fin.ext_iff, Fin.val_add]
  by_cases h : t ≤ a.val + b.val
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : a.val + b.val - t < t)]
    cases z <;> simp [h] <;> omega
  rw [Nat.mod_eq_of_lt (by omega : a.val + b.val < t)]
  cases z <;> simp [h] <;> omega

private theorem sum_energy {κ : Type*} (e : Fin t → ι → Bool)
    {D P : (ι → Bool) → ℝ} (hd : D ∈ lowDegree ℝ ι 1) (he : ∀ a, D (e a) = a.val)
    (hp : P ∈ lowDegree ℝ ι 2) (hn : ∀ x, 0 ≤ P x)
    (hz : ∀ x, P x = 0 ↔ x ∈ Set.range e)
    (f g h : ι → κ) (i : κ) :
    ∃ E ∈ lowDegree ℝ κ 2, (∀ x, 0 ≤ E x) ∧
      ∀ x, E x = 0 ↔ (∃ a b, x ∘ f = e a ∧ x ∘ g = e b ∧ x ∘ h = e (a + b)) ∧
        decide ((t : ℝ) ≤ D (x ∘ f) + D (x ∘ g)) = x i := by
  have readD (k : ι → κ) : (fun x => D (x ∘ k)) ∈ lowDegree ℝ κ 1 :=
    comp_mem_lowDegree (φ := fun x => x ∘ k) (fun j => bitVal_mem_lowDegree (k j)) hd
  have readP (k : ι → κ) : (fun x => P (x ∘ k)) ∈ lowDegree ℝ κ 2 :=
    comp_mem_lowDegree (φ := fun x => x ∘ k) (fun j => bitVal_mem_lowDegree (k j)) hp
  have hgap := Submodule.sub_mem _ (Submodule.add_mem _ (readD f) (readD g))
    (Submodule.add_mem _ (readD h)
      (Submodule.smul_mem _ (t : ℝ) (bitVal_mem_lowDegree (R := ℝ) i)))
  have hs := pow_mem_lowDegree hgap 2
  rw [Nat.mul_one] at hs
  have hv := Submodule.add_mem _ (readP f) (Submodule.add_mem _ (readP g) (readP h))
  refine ⟨_, Submodule.add_mem _ hv hs, ?_⟩
  rw [← forall_and]
  intro x
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hgh := add_nonneg (hn (x ∘ g)) (hn (x ∘ h))
  have hval := add_nonneg (hn (x ∘ f)) hgh
  refine ⟨add_nonneg hval (sq_nonneg _), ?_⟩
  rw [add_eq_zero_iff_of_nonneg_left hval (sq_nonneg _), add_eq_zero_iff_of_nonneg_left (hn _) hgh,
    add_eq_zero_iff_of_nonneg_left (hn _) (hn _), hz, hz, hz]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hgap'⟩
    rw [← ha, ← hb, ← hc, he, he, he, carry_spec] at hgap'
    obtain ⟨rfl, hw⟩ := hgap'
    exact ⟨⟨a, b, ha.symm, hb.symm, hc.symm⟩, by rwa [← ha, ← hb, he, he]⟩
  rintro ⟨⟨a, b, ha, hb, hc⟩, hw⟩
  refine ⟨⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩, ⟨a + b, hc.symm⟩⟩, ?_⟩
  rw [ha, hb, he, he] at hw
  rw [ha, hb, hc, he, he, he, carry_spec]
  exact ⟨rfl, hw⟩

/-- One carry per addition suffices if valid words are exposed by a quadratic penalty
and the encoded residue has an affine numerical value. The decoder may behave arbitrarily
on invalid words. -/
theorem localizationComplexity_uniform_modular_sums [Finite ι] (ht : 1 < t)
    (e : Fin t → ι → Bool)
    {D P : (ι → Bool) → ℝ} (hd : D ∈ lowDegree ℝ ι 1) (he : ∀ a, D (e a) = a.val)
    (hp : P ∈ lowDegree ℝ ι 2) (hn : ∀ x, 0 ≤ P x)
    (hz : ∀ x, P x = 0 ↔ x ∈ Set.range e)
    (A : Finset ((Fin n × Bool × ι) ⊕ (Fin n × ι) → Bool)) (hA : A.Nonempty)
    (ha : ∀ x, x ∈ A ↔ EncodesSums e x) :
    localizationComplexity 2 (uniformOfFinset A hA) = n := by
  classical
  have : NeZero t := ⟨by omega⟩
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  have hi : Function.Injective e := by
    intro x y h
    have h' := congrArg D h
    rw [he, he, Nat.cast_inj] at h'
    exact Fin.ext h'
  refine le_antisymm ?_ (le_localizationComplexity_sums e hi fun x =>
    (mem_support_uniformOfFinset_iff hA x).trans (ha x))
  let I := (Fin n × Bool × ι) ⊕ (Fin n × ι)
  let f (j : Fin n) (b : Bool) (i : ι) : I ⊕ Fin n := .inl (.inl (j, b, i))
  let g (j : Fin n) (i : ι) : I ⊕ Fin n := .inl (.inr (j, i))
  let w (x : I → Bool) (j : Fin n) := decide ((t : ℝ) ≤
    D (fun i => x (.inl (j, false, i))) + D (fun i => x (.inl (j, true, i))))
  choose E hE hpos hzero using fun j =>
    sum_energy e hd he hp hn hz (f j false) (f j true) (g j) (.inr j)
  apply localizationComplexity_uniform_le_of_graph A hA w
    (sum_mem_lowDegree Finset.univ (fun j _ => hE j))
  · intro x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => hpos j x
  intro x y
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j _),
    ha, funext_iff (f := w x)]
  simp only [Finset.mem_univ, forall_const, hzero, forall_and]
  rfl

/-- Repeating addition modulo `2 ^ w` costs one bit per addition, independently of the
positive word size `w`. All operand and result bits are visible. -/
theorem localizationComplexity_binary_sums {w : ℕ} (hw : 0 < w)
    (A : Finset ((Fin n × Bool × Fin w) ⊕ (Fin n × Fin w) → Bool)) (hA : A.Nonempty)
    (ha : ∀ x, x ∈ A ↔ EncodesSums (equivFin w).symm x) :
    localizationComplexity 2 (uniformOfFinset A hA) = n := by
  let D (x : BitString w) := ((equivFin w x).val : ℝ)
  have hd : D ∈ lowDegree ℝ (Fin w) 1 := by
    have h (i : Fin w) := Submodule.smul_mem _ ((2 : ℝ) ^ i.val)
      (bitVal_mem_lowDegree (R := ℝ) i)
    convert sum_mem_lowDegree Finset.univ (fun i _ => h i) using 1
    funext x
    unfold D
    rw [val_equivFin_eq_sum, Nat.cast_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    cases x i <;> simp
  refine localizationComplexity_uniform_modular_sums
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hw.ne') (equivFin w).symm hd
    (fun a => by simp [D]) (const_mem_lowDegree 2 (0 : ℝ)) (fun _ => le_rfl) ?_ A hA ha
  intro x
  exact iff_of_true rfl ((equivFin w).symm.surjective x)

private theorem weight_one_iff (x : BitString t) :
    weight x = 1 ↔ x ∈ Set.range (fun a : Fin t => fun i => decide (i = a)) := by
  rw [weight, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    funext i
    have hi := Finset.ext_iff.mp ha i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi
    simp [← hi]
  rintro ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  ext i
  simp

/-- In a one-hot encoding, addition modulo any `t > 1` costs one bit per copy.
In particular this includes odd moduli, where complementary input pairs need not exist. -/
theorem localizationComplexity_oneHot_sums (ht : 1 < t)
    (A : Finset ((Fin n × Bool × Fin t) ⊕ (Fin n × Fin t) → Bool)) (hA : A.Nonempty)
    (ha : ∀ x, x ∈ A ↔ EncodesSums (fun a i : Fin t => decide (i = a)) x) :
    localizationComplexity 2 (uniformOfFinset A hA) = n := by
  have h (i : Fin t) := Submodule.smul_mem _ (i.val : ℝ)
    (bitVal_mem_lowDegree (R := ℝ) i)
  have hd := sum_mem_lowDegree Finset.univ (fun i _ => h i)
  have hp := pow_mem_lowDegree (one_sub_mem_lowDegree
    (weight_mem_lowDegree (R := ℝ) (ι := Fin t))) 2
  rw [Nat.mul_one] at hp
  refine localizationComplexity_uniform_modular_sums ht (fun a i : Fin t => decide (i = a))
    hd ?_ hp ?_ ?_ A hA ha
  · intro a
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp
    intro i _ hi
    simp [hi]
  · intro x
    rw [Pi.pow_apply]
    exact sq_nonneg _
  intro x
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.one_apply, sq_eq_zero_iff, sub_eq_zero,
    eq_comm (a := (1 : ℝ)), Nat.cast_eq_one, weight_one_iff]

-- Concrete regime witness: two copies of one-hot addition modulo 3 have nonempty, proper
-- graph support and exact pairwise localization cost `2`.
private example :
    ∃ (A : Finset ((Fin 2 × Bool × Fin 3) ⊕ (Fin 2 × Fin 3) → Bool)) (hA : A.Nonempty),
      (∀ x, x ∈ A ↔ EncodesSums (fun a i : Fin 3 => decide (i = a)) x) ∧
      (∃ x, x ∉ A) ∧
      localizationComplexity 2 (uniformOfFinset A hA) = (2 : ℕ) := by
  classical
  let e : Fin 3 → Fin 3 → Bool := fun a i => decide (i = a)
  let A : Finset ((Fin 2 × Bool × Fin 3) ⊕ (Fin 2 × Fin 3) → Bool) :=
    Finset.univ.filter (EncodesSums e)
  have ha : ∀ x, x ∈ A ↔ EncodesSums e x := fun x => by simp [A]
  have hA : A.Nonempty :=
    ⟨Sum.elim (fun ji => e 2 ji.2.2) (fun ji => e 1 ji.2),
      (ha _).mpr fun _ => ⟨2, 2, rfl, rfl, rfl⟩⟩
  have hnot : ∃ x, x ∉ A := ⟨fun _ => false, fun hx => by
    obtain ⟨a, _, ha', _, _⟩ := (ha _).mp hx 0
    have hfalse := congrFun ha' a
    simp [e] at hfalse⟩
  exact ⟨A, hA, ha, hnot, localizationComplexity_oneHot_sums (by decide : 1 < 3) A hA ha⟩

end Cslib.BitString
