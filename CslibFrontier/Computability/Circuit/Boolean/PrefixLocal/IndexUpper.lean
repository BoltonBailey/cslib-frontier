/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.Basic
import Mathlib.Tactic.NormNum

/-!
# A deterministic indexing circuit

An original construction. At order `k + 2` the address splits into `k + 1` blocks, padded with
zeros to a common length. Binary trees decode the blocks into vectors of equality indicators.
For each value of the first block, a single gate can then select the entry in its slice using
the remaining `k` blocks. The first block selects the answer from these slice outputs.

## Main results

* `index_upper` bounds the total number of gates by a constant depending on the order times
  the number of possible values of one padded block.
-/

namespace Cslib.BitString.PrefixLocal

open Finset

variable {X : Type} {S : Set (X → Bool)} {k : ℕ} {f g : X → Bool}

/-- A polynomial for a bit in the earlier wires. The equation must hold for both candidates
for the new wire, even though the polynomial is only constrained on reachable rows. -/
private def Represents (S : Set (X → Bool)) (k : ℕ) (f : X → Bool) : Prop :=
  ∃ P ∈ lowDegree ℝ (Option S) k, ∀ x b, P (row S x b) = bitVal ℝ (f x)

private theorem represents_wire (h : f ∈ S) : Represents S 1 f :=
  ⟨_, bitVal_mem_lowDegree (some (⟨f, h⟩ : S)), fun _ _ => rfl⟩

private theorem Represents.eq_bit (hf : Represents S 1 f) (a : Bool) :
    Represents S 1 (fun x => decide (f x = a)) := by
  cases a
  · obtain ⟨P, hP, eP⟩ := hf
    refine ⟨1 - P, one_sub_mem_lowDegree hP, fun x b => ?_⟩
    rw [Pi.sub_apply, Pi.one_apply, eP]
    simp [bitVal_not]
  · simpa using hf

/-- The mismatch penalty is zero exactly when the proposed output agrees with the
polynomial. Its degree exceeds the polynomial's degree by at most one. -/
private theorem Represents.step (hf : Represents S (k + 1) f) : Step (k + 2) S f := by
  obtain ⟨P, hP, eP⟩ := hf
  have hY := bitVal_mem_lowDegree (R := ℝ) (none : Option S)
  have hp := mul_mem_lowDegree hP (one_sub_mem_lowDegree hY)
  have hq := mul_mem_lowDegree (one_sub_mem_lowDegree hP) hY
  refine ⟨_, Submodule.add_mem _ hp hq, fun x b => ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, eP, row]
  cases f x <;> cases b <;> simp

private theorem and_penalty (a b y : Bool) :
    let t := 1 - (bitVal ℝ a + bitVal ℝ b)
    let v := bitVal ℝ a * bitVal ℝ b + bitVal ℝ y * (1 + (t + t))
    0 ≤ v ∧ (v = 0 ↔ y = (a && b)) := by
  cases a <;> cases b <;> cases y <;> norm_num

/-- The quadratic AND penalty `PQ + Y(3 - 2P - 2Q)` also allows complemented inputs. -/
private theorem Represents.and_step (hf : Represents S 1 f) (hg : Represents S 1 g) :
    Step (k + 2) S (fun x => f x && g x) := by
  obtain ⟨P, hP, eP⟩ := hf
  obtain ⟨Q, hQ, eQ⟩ := hg
  let Y (w : Option S → Bool) := bitVal ℝ (w none)
  let R : (Option S → Bool) → ℝ := 1 - (P + Q)
  let L : (Option S → Bool) → ℝ := 1 + (R + R)
  have hY : Y ∈ lowDegree ℝ (Option S) 1 := bitVal_mem_lowDegree none
  have hR : R ∈ lowDegree ℝ (Option S) 1 := one_sub_mem_lowDegree (Submodule.add_mem _ hP hQ)
  have hL : L ∈ lowDegree ℝ (Option S) 1 :=
    Submodule.add_mem _ (one_mem_lowDegree 1) (Submodule.add_mem _ hR hR)
  have hE := Submodule.add_mem _ (mul_mem_lowDegree hP hQ) (mul_mem_lowDegree hY hL)
  refine ⟨P * Q + Y * L, lowDegree_mono (by lia) hE, fun x b => ?_⟩
  simp only [L, R, Y, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, eP, eQ, row]
  exact and_penalty (f x) (g x) b

/-- A family of bits that can each be added to the same prefix may be appended in any order. -/
private theorem add_layer {ι : Type} [Fintype ι] (w : ι → X → Bool)
    (h : ∀ i, Step k S (w i)) :
    ∃ T, Extends k S (Fintype.card ι) T ∧ ∀ i, w i ∈ T := by
  classical
  suffices ∀ t : Finset ι, ∃ T, Extends k S #t T ∧ ∀ i ∈ t, w i ∈ T by
    simpa using this univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨S, .refl S, by simp⟩
  | insert i t hi ih =>
    obtain ⟨T, hT, hw⟩ := ih
    rw [card_insert_of_notMem hi]
    refine ⟨_, hT.snoc ((h i).mono hT.subset), fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw j hj)

private theorem indicator_cons {m : ℕ} (u v : Fin (m + 1) → Bool) :
    decide (u = v) = (decide (Fin.tail u = Fin.tail v) && decide (u 0 = v 0)) := by
  simp [funext_iff, Fin.forall_fin_succ, Fin.tail, Bool.and_comm]

/-- Decode a family of equally long blocks. Each node of a binary tree tests equality
to a suffix, using the parent and one (possibly negated) address bit. -/
private theorem decode {ι : Type} [Fintype ι] {m : ℕ} (bits : X → ι → Fin m → Bool)
    (h : ∀ i j, (fun x => bits x i j) ∈ S ∨ ∀ x, bits x i j = false) :
    ∃ T, Extends (k + 2) S (Fintype.card ι * (2 ^ (m + 1) - 1)) T ∧
      ∀ i w, (fun x => decide (bits x i = w)) ∈ T := by
  induction m with
  | zero =>
    have ht : Step (k + 2) S (fun _ => true) :=
      Represents.step ⟨_, one_mem_lowDegree _, fun _ _ => rfl⟩
    obtain ⟨T, hT, hmem⟩ := add_layer (fun _ : ι => fun _ => true) (fun _ => ht)
    refine ⟨T, by simpa using hT, fun i w => ?_⟩
    simpa [Subsingleton.elim (bits _ i) w] using hmem i
  | succ m ih =>
    obtain ⟨T, hT, hmem⟩ := ih (fun x i => Fin.tail (bits x i)) (fun i j => h i j.succ)
    let next := fun (p : ι × (Fin (m + 1) → Bool)) (x : X) => decide (bits x p.1 = p.2)
    have hnext : ∀ p, Step (k + 2) T (next p) := by
      rintro ⟨i, w⟩
      have hbit : Represents T 1 (fun x => bits x i 0) := by
        rcases h i 0 with hw | hfalse
        · exact represents_wire (hT.subset hw)
        · exact ⟨_, const_mem_lowDegree _ 0, fun x _ => by simp [hfalse]⟩
      simp only [next, indicator_cons]
      exact (represents_wire (hmem i (Fin.tail w))).and_step (hbit.eq_bit (w 0))
    obtain ⟨U, hU, hu⟩ := add_layer next hnext
    refine ⟨U, ?_, fun i w => hu (i, w)⟩
    have he : 2 ^ (m + 1) - 1 + 2 ^ (m + 1) = 2 ^ (m + 1 + 1) - 1 := by
      rw [pow_succ _ (m + 1)]
      have := Nat.two_pow_pos (m + 1)
      lia
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← Nat.left_distrib, he] using hT.trans hU

/-- One gate reads a table at a `k`-block address whose block indicators are already wires.
In the sum over possible addresses, exactly the true address has indicator product one. -/
private theorem lookup_step {β : Type} [Finite β] [DecidableEq β]
    (a : X → Fin k → β) (data : (Fin k → β) → X → Bool)
    (ha : ∀ i v, (fun x => decide (a x i = v)) ∈ S) (hd : ∀ w, data w ∈ S) :
    Step (k + 2) S (fun x => data (a x) x) := by
  let := Fintype.ofFinite β
  choose I hI eI using fun i v => represents_wire (ha i v)
  choose D hD eD using fun w => represents_wire (hd w)
  have hind (w : Fin k → β) :
      (∏ i, I i (w i)) ∈ lowDegree ℝ (Option S) k := by
    simpa using prod_mem_lowDegree univ (f := fun i => I i (w i)) (fun i _ => hI i (w i))
  apply Represents.step
  refine ⟨_, sum_mem_lowDegree univ (f := fun w => (∏ i, I i (w i)) * D w)
    (fun w _ => mul_mem_lowDegree (hind w) (hD w)), fun x b => ?_⟩
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, eI, eD, bitVal,
    decide_eq_true_eq, Fintype.prod_boole, ← funext_iff, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_ite_eq]

/-- Select the first block with a layer of AND gates and a linear sum. This implementation
also works at order two, where a quadratic expression need not fit into the final sum. -/
private theorem select {β : Type} [Fintype β] [DecidableEq β] (a : X → β)
    (data : β → X → Bool) (ha : ∀ w, (fun x => decide (a x = w)) ∈ S)
    (hd : ∀ w, data w ∈ S) :
    Computes (k + 2) S (Fintype.card β) (fun x => data (a x) x) := by
  let mask := fun w x => decide (a x = w) && data w x
  obtain ⟨T, hT, hm⟩ := add_layer (k := k + 2) mask (fun w =>
    (represents_wire (ha w)).and_step (represents_wire (hd w)))
  refine ⟨T, hT, Represents.step ?_⟩
  choose P hP eP using fun w => represents_wire (hm w)
  refine ⟨_, lowDegree_mono (show 1 ≤ k + 1 by lia)
    (sum_mem_lowDegree univ (fun w _ => hP w)), fun x b => ?_⟩
  simp only [Finset.sum_apply, eP, mask]
  rw [Fintype.sum_eq_single (a x)]
  · simp
  · intro w hw
    simp [Ne.symm hw]

/-- Each injected bit occupies a distinct position in the blocks. Unused positions read
zero, and the table is indexed by projecting back onto the occupied positions. -/
private theorem index_of_split {d m : ℕ} (e : Fin d ↪ Fin (k + 1) × Fin m) :
    Computes (k + 2) (indexInputs d) ((k + 1) * (2 ^ (m + 1) - 1) + 2 ^ m + 2 ^ m) index := by
  let a (x : IndexInput d) (i : Fin (k + 1)) (j : Fin m) :=
    Function.extend e x.2 (fun _ => false) (i, j)
  have ha : ∀ i j, (fun x => a x i j) ∈ indexInputs d ∨ ∀ x, a x i j = false := by
    intro i j
    by_cases h : ∃ r, e r = (i, j)
    · obtain ⟨r, hr⟩ := h
      refine Or.inl (Or.inr ⟨r, ?_⟩)
      funext x
      simp only [a, ← hr, e.injective.extend_apply]
    · exact Or.inr fun x => Function.extend_apply' x.2 (fun _ => false) (i, j) h
  obtain ⟨T, hT, hm⟩ := decode (k := k) a ha
  let pack (z : Fin (k + 1) → Fin m → Bool) (r : Fin d) := z (e r).1 (e r).2
  let data (v : Fin m → Bool) (w : Fin k → Fin m → Bool) (x : IndexInput d) :=
    x.1 (pack (Fin.cons v w))
  let slice (v : Fin m → Bool) (x : IndexInput d) := data v (Fin.tail (a x)) x
  have hs (v) : Step (k + 2) T (slice v) :=
    lookup_step (fun x => Fin.tail (a x)) (data v) (fun i => hm i.succ)
      (fun w => hT.subset (Or.inl ⟨pack (Fin.cons v w), rfl⟩))
  obtain ⟨U, hU, hu⟩ := add_layer slice hs
  obtain ⟨V, hV, hout⟩ := select (k := k) (fun x => a x 0) slice
    (fun w => hU.subset (hm 0 w)) hu
  have he : (fun x => slice (a x 0) x) = index := by
    funext x
    simp only [slice, data, Fin.cons_self_tail, index]
    apply congrArg x.1
    funext r
    exact e.injective.extend_apply x.2 (fun _ => false) r
  rw [he] at hout
  refine ⟨V, ?_, hout⟩
  simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using (hT.trans hU).trans hV

/-- At order `k + 2`, deterministic indexing with `d` address bits costs at most a
constant depending only on `k` times `2 ^ ⌈d / (k + 1)⌉`, counting the output gate. -/
public theorem index_upper (k : ℕ) :
    ∃ C : ℕ, ∀ d : ℕ, ∃ s : ℕ, Computes (k + 2) (indexInputs d) s index ∧
      s + 1 ≤ C * 2 ^ ((d + k) / (k + 1)) := by
  refine ⟨2 * (k + 1) + 3, fun d => ?_⟩
  let m := (d + k) / (k + 1)
  have h : Nonempty (Fin d ↪ Fin (k + 1) × Fin m) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin, Fintype.card_prod, m]
    have := Nat.mod_add_div (d + k) (k + 1)
    have := Nat.mod_lt (d + k) (Nat.succ_pos k)
    lia
  obtain ⟨e⟩ := h
  refine ⟨_, index_of_split e, ?_⟩
  rw [Nat.add_mul _ 3, Nat.mul_assoc, Nat.mul_left_comm 2, ← Nat.pow_succ']
  have := Nat.two_pow_pos m
  have := Nat.mul_le_mul_left (k + 1) (Nat.sub_le (2 ^ (m + 1)) 1)
  lia

end Cslib.BitString.PrefixLocal
