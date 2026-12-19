/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Tactic.LinarithCast

/-!
# Linear Multi-Parity `B₂` Synthesis and Hash Composition (CLY22)

This module provides the structural building blocks for constructing randomness-efficient linear
`B₂` almost-universal hash families following Chen, Li, and Yang (CCC 2022, ECCC TR22-086):

1. **Multi-output linear parity synthesis over `B₂`**:
   Given `m` parity sets `rows : Fin m → Finset (Fin n)`, we construct a `B₂` circuit computing
   `fun x j => parityOn (rows j) x` of size at most `1 + ∑ j, ((rows j).card - 1)`
   (`exists_b2Circuit_multiParity_le`), yielding at most `B` gates whenever
   `∑ j, (rows j).card ≤ B` and at least one row is nonempty
   (`exists_b2Circuit_multiParity_le_of_sum_le`), and at most `n * m + 1` gates unconditionally
   (`exists_b2Circuit_multiParity_le_mul_add_one`).
2. **Coordinate-projection extension**:
   Appending coordinate projections `w : Fin b → Fin n` to a `B₂` circuit via `Circuit.wiring`
   adds zero gates (`b2CircuitAppendCoords`).
3. **Composition and monotonicity of `AlmostUniversalHashB2` (CLY22 Proposition 3.7)**:
   Composing an `ε₁`-almost-universal hash `H₁` and an `ε₂`-almost-universal hash `H₂` yields
   an `(ε₁ + ε₂)`-almost-universal hash `H₂.comp H₁` with circuit size `s₁ + s₂`
   (`AlmostUniversalHashB2.comp`).

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.BitString Cslib.Probability Finset
open scoped ENNReal NNReal

section LinearParitySynthesis

/-- Two distinct `n`-bit strings differ on at least one coordinate, so the support of `x + y` is
nonempty. -/
theorem xorSupport_nonempty {n : ℕ} {x y : BitString n} (hxy : x ≠ y) :
    (Finset.univ.filter fun i : Fin n => (x + y) i = true).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp only [Pi.add_apply, Bool.add_eq_xor]
  cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- Synthesizing the parity on a nonempty coordinate set `S` over `B₂` takes `S.card - 1` binary
gates once all input projections are available. -/
theorem synthesis_parityOn_nonempty {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (hs : inputs n ⊆ s) {S : Finset (Fin n)} (hS : S.Nonempty) :
    Synthesis (fullInterpretation (k := 2)) s {fun x => parityOn S x} (S.card - 1) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.card_singleton, Nat.sub_self, parityOn_singleton] using
      Synthesis.of_mem (hs ⟨i, rfl⟩)
  | cons i T hi hT ih =>
    have hinput : Synthesis (fullInterpretation (k := 2)) s {fun x : Fin n → Bool => x i} 0 :=
      Synthesis.of_mem (hs ⟨i, rfl⟩)
    have hbin := hinput.full_binary ih xor
    have hcard : 0 + (T.card - 1) + 1 = (T.cons i hi).card - 1 := by
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT
      rw [Finset.card_cons]
      omega
    rw [hcard] at hbin
    refine hbin.mono subset_rfl ?_ le_rfl
    rintro _ rfl
    ext x
    simp [Finset.cons_eq_insert, parityOn_insert hi]

/-- Synthesizing `m` parities `rows : Fin m → Finset (Fin n)` over `B₂` takes at most
`1 + ∑ j, ((rows j).card - 1)` gates (charging one constant gate for empty rows). -/
theorem exists_b2Circuit_multiParity_le {n m : ℕ} (rows : Fin m → Finset (Fin n)) :
    ∃ c : Circuit (fullSignature 2 Bool) n m,
      c.Computes fullInterpretation (fun x j => parityOn (rows j) x) ∧
        c.size ≤ 1 + ∑ j : Fin m, ((rows j).card - 1) := by
  have hconst : Synthesis (fullInterpretation (k := 2)) (inputs n)
      {fun _ : Fin n → Bool => false} 1 :=
    Synthesis.full_const false
  let s₁ := inputs n ∪ {fun _ : Fin n → Bool => false}
  have hrow : ∀ j : Fin m,
      Synthesis (fullInterpretation (k := 2)) s₁ {fun x => parityOn (rows j) x}
        ((rows j).card - 1) := by
    intro j
    by_cases hne : (rows j).Nonempty
    · exact synthesis_parityOn_nonempty Set.subset_union_left hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      simpa only [Nat.sub_self, parityOn_empty] using
        Synthesis.of_mem (Set.mem_union_right _ rfl)
  have hfam := Synthesis.family (fun j x => parityOn (rows j) x)
    (fun j => (rows j).card - 1) hrow
  obtain ⟨c, hc, hsize⟩ := (hconst.trans hfam).exists_circuit_outputs
  exact ⟨c, hc, by simpa only [Nat.add_comm] using hsize⟩

/-- If `∑ j, (rows j).card ≤ B` and some row is nonempty, the multi-parity `B₂` circuit has size
at most `B`. -/
theorem exists_b2Circuit_multiParity_le_of_sum_le {n m B : ℕ}
    (rows : Fin m → Finset (Fin n)) (hne : ∃ j : Fin m, (rows j).Nonempty)
    (hsum : ∑ j : Fin m, (rows j).card ≤ B) :
    ∃ c : Circuit (fullSignature 2 Bool) n m,
      c.Computes fullInterpretation (fun x j => parityOn (rows j) x) ∧ c.size ≤ B := by
  obtain ⟨c, hc, hsize⟩ := exists_b2Circuit_multiParity_le rows
  refine ⟨c, hc, hsize.trans ?_⟩
  obtain ⟨j₀, hj₀⟩ := hne
  have hsub : 1 + ∑ j : Fin m, ((rows j).card - 1) ≤ ∑ j : Fin m, (rows j).card := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun j => (rows j).card - 1)
      (Finset.mem_univ j₀)
    have hsplit' := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun j => (rows j).card)
      (Finset.mem_univ j₀)
    have hrest : ∑ j ∈ Finset.univ.erase j₀, ((rows j).card - 1) ≤
        ∑ j ∈ Finset.univ.erase j₀, (rows j).card :=
      Finset.sum_le_sum fun j _ => Nat.sub_le _ 1
    have hj₀pos : 1 ≤ (rows j₀).card := Finset.card_pos.mpr hj₀
    omega
  exact hsub.trans hsum

/-- Unconditional quadratic `n * m + 1` upper bound for synthesizing `m` parity rows over `B₂`. -/
theorem exists_b2Circuit_multiParity_le_mul_add_one {n m : ℕ}
    (rows : Fin m → Finset (Fin n)) :
    ∃ c : Circuit (fullSignature 2 Bool) n m,
      c.Computes fullInterpretation (fun x j => parityOn (rows j) x) ∧ c.size ≤ n * m + 1 := by
  obtain ⟨c, hc, hsize⟩ := exists_b2Circuit_multiParity_le rows
  refine ⟨c, hc, hsize.trans ?_⟩
  have hle : ∑ j : Fin m, ((rows j).card - 1) ≤ ∑ _j : Fin m, n :=
    Finset.sum_le_sum fun j _ => (Nat.sub_le _ 1).trans (by simpa using (rows j).card_le_univ)
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm] at hle
  omega

/-- Append `b` coordinate projections `w : Fin b → Fin n` to an existing `B₂` circuit with zero
additional gates. -/
def b2CircuitAppendCoords {n m b : ℕ} (c : Circuit (fullSignature 2 Bool) n m)
    (w : Fin b → Fin n) : Circuit (fullSignature 2 Bool) n (m + b) :=
  c.append (Circuit.wiring (fullSignature 2 Bool) w)

/-- Appending coordinate projections via `b2CircuitAppendCoords` leaves circuit size unchanged. -/
@[simp] theorem size_b2CircuitAppendCoords {n m b : ℕ}
    (c : Circuit (fullSignature 2 Bool) n m) (w : Fin b → Fin n) :
    (b2CircuitAppendCoords c w).size = c.size := by
  simp [b2CircuitAppendCoords]

/-- Evaluating `b2CircuitAppendCoords c w` appends the projected coordinates `fun j => x (w j)` to
the outputs of `c`. -/
@[simp] theorem eval_b2CircuitAppendCoords {n m b : ℕ}
    (c : Circuit (fullSignature 2 Bool) n m) (w : Fin b → Fin n) (x : BitString n) :
    (b2CircuitAppendCoords c w).eval fullInterpretation x =
      Fin.append (c.eval fullInterpretation x) (fun j => x (w j)) := by
  simp [b2CircuitAppendCoords, Circuit.eval_wiring, Function.comp_def]

end LinearParitySynthesis

section HashComposition

/-- Relax the circuit-size and collision-probability bounds of an `AlmostUniversalHashB2`. -/
def AlmostUniversalHashB2.weaken {n m size₁ size₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H : AlmostUniversalHashB2 n m size₁ ε₁) (hsize : size₁ ≤ size₂) (hε : ε₁ ≤ ε₂) :
    AlmostUniversalHashB2 n m size₂ ε₂ where
  seed := H.seed
  fintype := H.fintype
  nonempty := H.nonempty
  circuit := H.circuit
  size_le v := (H.size_le v).trans hsize
  universal := H.universal.mono (ENNReal.coe_le_coe.mpr hε)

open Classical in
private theorem comp_collision_sum_le {n m₁ m₂ s₁ s₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H₁ : AlmostUniversalHashB2 n m₁ s₁ ε₁) (H₂ : AlmostUniversalHashB2 m₁ m₂ s₂ ε₂)
    (f₁ g₁ : H₁.seed → BitString m₁) :
    let A₁ := Finset.univ.filter fun v₁ => f₁ v₁ = g₁ v₁
    ∑ v₁ : H₁.seed,
        ((Finset.univ.filter fun v₂ : H₂.seed =>
          (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
            (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card : ℝ) ≤
      (A₁.card : ℝ) * (Fintype.card H₂.seed : ℝ) +
        (Fintype.card H₁.seed : ℝ) * ((ε₂ : ℝ) * (Fintype.card H₂.seed : ℝ)) := by
  intro A₁
  have hterm : ∀ v₁ : H₁.seed,
      ((Finset.univ.filter fun v₂ : H₂.seed =>
        (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
          (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card : ℝ) ≤
        (if v₁ ∈ A₁ then (Fintype.card H₂.seed : ℝ) else 0) +
          (ε₂ : ℝ) * (Fintype.card H₂.seed : ℝ) := by
    intro v₁
    by_cases hv : v₁ ∈ A₁
    · simp only [hv, ↓reduceIte]
      have hle : (Finset.univ.filter fun v₂ : H₂.seed =>
          (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
            (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card ≤ Fintype.card H₂.seed :=
        Finset.card_le_univ _
      cast_linarith [hle,
        mul_nonneg ε₂.coe_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card H₂.seed))]
    · simp only [hv, ↓reduceIte, zero_add]
      have hne : f₁ v₁ ≠ g₁ v₁ := by simpa [A₁] using hv
      have hdiv := H₂.universal.card_filter_le ENNReal.coe_ne_top hne
      have hS₂ : (0 : ℝ) < Fintype.card H₂.seed := Nat.cast_pos.mpr Fintype.card_pos
      simpa using (div_le_iff₀ hS₂).mp hdiv
  calc
    _ ≤ ∑ v₁ : H₁.seed, ((if v₁ ∈ A₁ then (Fintype.card H₂.seed : ℝ) else 0) +
          (ε₂ : ℝ) * (Fintype.card H₂.seed : ℝ)) :=
      Finset.sum_le_sum fun v₁ _ => hterm v₁
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]

open Classical in
private theorem comp_collision_card_le {n m₁ m₂ s₁ s₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H₁ : AlmostUniversalHashB2 n m₁ s₁ ε₁) (H₂ : AlmostUniversalHashB2 m₁ m₂ s₂ ε₂)
    {x y : BitString n} (hxy : x ≠ y) :
    ((Finset.univ.filter fun v : H₁.seed × H₂.seed =>
        ((H₂.circuit v.2).comp (H₁.circuit v.1)).eval fullInterpretation x =
          ((H₂.circuit v.2).comp (H₁.circuit v.1)).eval fullInterpretation y).card : ℝ) ≤
      ((ε₁ + ε₂ : ℝ≥0) : ℝ) * (Fintype.card H₁.seed : ℝ) * (Fintype.card H₂.seed : ℝ) := by
  let f₁ : H₁.seed → BitString m₁ := fun v₁ => (H₁.circuit v₁).eval fullInterpretation x
  let g₁ : H₁.seed → BitString m₁ := fun v₁ => (H₁.circuit v₁).eval fullInterpretation y
  let A₁ : Finset H₁.seed := Finset.univ.filter fun v₁ => f₁ v₁ = g₁ v₁
  have hS₁ : (0 : ℝ) < Fintype.card H₁.seed := Nat.cast_pos.mpr Fintype.card_pos
  have hS₂n : (0 : ℝ) ≤ Fintype.card H₂.seed := Nat.cast_nonneg _
  have hpart : (Finset.univ.filter fun v : H₁.seed × H₂.seed =>
      (H₂.circuit v.2).eval fullInterpretation (f₁ v.1) =
        (H₂.circuit v.2).eval fullInterpretation (g₁ v.1)).card =
      ∑ v₁ : H₁.seed, (Finset.univ.filter fun v₂ : H₂.seed =>
        (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
          (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Finset.card_filter]
  have hA₁ : (A₁.card : ℝ) ≤ (ε₁ : ℝ) * (Fintype.card H₁.seed : ℝ) := by
    have hdiv : (A₁.card : ℝ) / (Fintype.card H₁.seed : ℝ) ≤ (ε₁ : ℝ) := by
      simpa [A₁, f₁, g₁] using H₁.universal.card_filter_le ENNReal.coe_ne_top hxy
    exact (div_le_iff₀ hS₁).mp hdiv
  simp only [Circuit.eval_comp]
  change ((Finset.univ.filter fun v : H₁.seed × H₂.seed =>
      (H₂.circuit v.2).eval fullInterpretation (f₁ v.1) =
        (H₂.circuit v.2).eval fullInterpretation (g₁ v.1)).card : ℝ) ≤ _
  rw [hpart]
  push_cast
  calc
    _ ≤ (A₁.card : ℝ) * (Fintype.card H₂.seed : ℝ) +
        (Fintype.card H₁.seed : ℝ) * ((ε₂ : ℝ) * (Fintype.card H₂.seed : ℝ)) :=
      comp_collision_sum_le H₁ H₂ f₁ g₁
    _ ≤ ((ε₁ : ℝ) * (Fintype.card H₁.seed : ℝ)) * (Fintype.card H₂.seed : ℝ) +
        (Fintype.card H₁.seed : ℝ) * ((ε₂ : ℝ) * (Fintype.card H₂.seed : ℝ)) := by
      gcongr
    _ = _ := by ring

/-- Compose two `AlmostUniversalHashB2` families by feeding the circuit outputs of `H₁` into `H₂`
(CLY22 Proposition 3.7). -/
@[expose] def AlmostUniversalHashB2.comp {n m₁ m₂ s₁ s₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H₂ : AlmostUniversalHashB2 m₁ m₂ s₂ ε₂) (H₁ : AlmostUniversalHashB2 n m₁ s₁ ε₁) :
    AlmostUniversalHashB2 n m₂ (s₁ + s₂) (ε₁ + ε₂) where
  seed := H₁.seed × H₂.seed
  circuit v := (H₂.circuit v.2).comp (H₁.circuit v.1)
  size_le v := by
    rw [Circuit.size_comp]
    exact Nat.add_le_add (H₁.size_le v.1) (H₂.size_le v.2)
  universal := IsUniversalHash.of_card_div_le fun x y hxy => by
    have hcard : (0 : ℝ) < (Fintype.card (H₁.seed × H₂.seed) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hcard, Fintype.card_prod]
    cast_linarith [comp_collision_card_le H₁ H₂ hxy]

/-- The seed type of a weakened family has the same cardinality as the original. -/
theorem AlmostUniversalHashB2.card_seed_weaken {n m size₁ size₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H : AlmostUniversalHashB2 n m size₁ ε₁) (hsize : size₁ ≤ size₂) (hε : ε₁ ≤ ε₂) :
    Fintype.card (H.weaken hsize hε).seed = Fintype.card H.seed := by
  unfold AlmostUniversalHashB2.weaken
  rfl

/-- The seed cardinality of a composition is the product of the seed cardinalities. -/
theorem AlmostUniversalHashB2.card_seed_comp {n m₁ m₂ s₁ s₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H₂ : AlmostUniversalHashB2 m₁ m₂ s₂ ε₂) (H₁ : AlmostUniversalHashB2 n m₁ s₁ ε₁) :
    Fintype.card (H₂.comp H₁).seed = Fintype.card H₁.seed * Fintype.card H₂.seed := by
  unfold AlmostUniversalHashB2.comp
  exact Fintype.card_prod _ _

end HashComposition

end Cslib.MCSP.SharpMagnification
