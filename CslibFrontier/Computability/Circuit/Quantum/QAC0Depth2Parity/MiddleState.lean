/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Middle-state factorization and control decomposition for depth-2 `QAC⁰`

This internal helper module provides the shared algebraic infrastructure for the depth-2 `QAC⁰`
impossibility proof in `CslibFrontier/Computability/Circuit/Quantum/QAC0Depth2Parity.lean`:

1. **Complex vector inner products and Parseval identities** (`cInner`, `cNormSq`, `gate1Entry`,
   `parseval_gate1_single`) for single-qubit gate layers.
2. **Block partitions of `QACLayer`** (`blockOf`, `ctrlBlock1`, `ctrlBlock1Rest`, `ctrlBlock2`,
   `TargetsInCtrlBlocks`) and `±1` phase factors (`czSign`).
3. **Middle-state factorization for clean `Fanout_n`** (`phiIn`, `phiOut`, `rhsAlpha`,
   `phiIn_mul_phiOut_eq_rhs`): splitting `W₂ · L₁ · W₁ |y, b, 0^a⟩ = L₂ · W₃† |y ⊕ b^n, b, 0^a⟩`
   across the control qubit's `L₁`-block `S₁`.
4. **Control-wire decomposition** (`lhsV0`, `lhsV1`, `lhsDelta`, `phiIn_split_ctrl_eq`,
   `lhsV0_inner_lhsV1`): expanding `phiIn` in the two `W₁`-output states of the control qubit,
   whose inner product on `S₁ \ {c}` is `1 - 2 · lhsDelta C y`.

## Main definitions

* `Cslib.Quantum.QAC0Depth2Parity.inWire`, `ctrlWire`, `targetSet`: wire indices for the `n`
  target wires, control wire, and target finset in `Fin (n + 1 + a)`.
* `Cslib.Quantum.QAC0Depth2Parity.blockOf`, `ctrlBlock1`, `ctrlBlock1Rest`, `ctrlBlock2`:
  the unique `QACLayer` block (or singleton) containing a wire, and abbreviations for the control
  wire's blocks in `L₁` and `L₂`.
* `Cslib.Quantum.QAC0Depth2Parity.TargetsInCtrlBlocks`: `Prop`-valued structure asserting that
  every target wire lies in both `ctrlBlock1 C` and `ctrlBlock2 C`.
* `Cslib.Quantum.QAC0Depth2Parity.phiIn`, `phiOut`, `rhsAlpha`: left-side block factors and
  right-side single-qubit amplitudes of the depth-2 middle state.
* `Cslib.Quantum.QAC0Depth2Parity.lhsV0`, `lhsV1`, `lhsDelta`: conditional middle-state vectors
  on `ctrlBlock1Rest C` and their overlap parameter.

## Main results

* `Cslib.Quantum.QAC0Depth2Parity.phiIn_mul_phiOut_eq_rhs`: the middle-state amplitude identity
  for any clean depth-2 `QAC⁰` `Fanout_n` circuit.
* `Cslib.Quantum.QAC0Depth2Parity.phiIn_split_ctrl_eq`: decomposition of `phiIn` into `lhsV0`
  and `lhsV1` weighted by the control qubit's `W₁` and `W₂` entries.
* `Cslib.Quantum.QAC0Depth2Parity.lhsV0_inner_lhsV1`: exact overlap
  `⟨lhsV0 C y, lhsV1 C y⟩ = 1 - 2 · lhsDelta C y`.

## Implementation notes

All internal definitions live in `namespace Cslib.Quantum.QAC0Depth2Parity` and are imported
privately by the top-level module `QAC0Depth2Parity`, keeping the public `Cslib.Quantum` namespace
minimal. Algebraic abbreviations (`ctrlBlock1`, `ctrlBlock1Rest`, `ctrlBlock2`) are reducible
`abbrev`s so `Finset` lemmas apply without extra unfolding, while definitions unfolded across the
proof submodules (`cInner`, `cNormSq`, `gate1Entry`, `czSign`, `rhsAlpha`, `phiIn`, `phiOut`,
`lhsV0`, `lhsV1`, `lhsDelta`) are individually marked `@[expose]`.

## References

* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
-/

public section

namespace Cslib.Quantum.QAC0Depth2Parity

open Matrix Finset Cslib.Quantum

/-! ### 1. Complex inner products and finite summation helpers -/

section InnerProduct

variable {ι : Type*} [Fintype ι]

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ : ℂ) ^ 2) := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma unitaryEquiv_ket_apply [DecidableEq ι] (U : unitaryGroup ι ℂ) (w z : ι) :
    (unitaryEquiv U (ket w)).ofLp z = (U : Matrix ι ι ℂ) z w := by
  simp [unitaryEquiv_apply, mulVec, dotProduct]

/-- Standard Hermitian inner product `∑ i, star (v i) * w i` on `ι → ℂ`. -/
@[expose] def cInner (v w : ι → ℂ) : ℂ :=
  ∑ i, star (v i) * w i

/-- Squared Euclidean norm `∑ i, ‖v i‖ ^ 2` on `ι → ℂ`. -/
@[expose] noncomputable def cNormSq (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

lemma cInner_self (v : ι → ℂ) : cInner v v = (cNormSq v : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum, Complex.ofReal_pow, star_mul_self_eq_norm_sq]

lemma star_cInner (v w : ι → ℂ) : star (cInner v w) = cInner w v := by
  simp only [cInner, star_sum, star_mul', star_star, mul_comm]

lemma cInner_linComb (a₀ a₁ b₀ b₁ : ℂ) (v₀ v₁ : ι → ℂ) :
    cInner (fun i => a₀ * v₀ i + a₁ * v₁ i) (fun i => b₀ * v₀ i + b₁ * v₁ i) =
      star a₀ * b₀ * cInner v₀ v₀ + star a₀ * b₁ * cInner v₀ v₁ +
      star a₁ * b₀ * cInner v₁ v₀ + star a₁ * b₁ * cInner v₁ v₁ := by
  sum_ring [cInner, star_add, star_mul]

private lemma exists_ne_zero_of_cNormSq_eq_one {v : ι → ℂ} (hv : cNormSq v = 1) :
    ∃ i, v i ≠ 0 := by
  by_contra! h
  simp [cNormSq, h] at hv

lemma sum_ite_all_true {M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (f : (ι → Bool) → M) :
    (∑ w : ι → Bool, if ∀ i, w i = true then f w else 0) = f (fun _ => true) := by
  have hiff : ∀ w : ι → Bool, (∀ i, w i = true) ↔ w = fun _ => true := fun _ => funext_iff.symm
  simp only [hiff, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

lemma prod_coe_sort_norm_sq {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℂ) :
    ‖∏ q : {q // q ∈ S}, f q.val‖ ^ 2 = ∏ q ∈ S, ‖f q‖ ^ 2 := by
  rw [norm_prod, ← Finset.prod_pow, Finset.prod_coe_sort S fun q => ‖f q‖ ^ 2]

end InnerProduct

/-! ### 2. Single-qubit gate entries and Parseval identities -/

section SingleQubitGate

/-- Matrix entry `⟨y| u |x⟩` of a single-qubit gate `u : Gate 1`. -/
@[expose] noncomputable def gate1Entry (u : Gate 1) (y x : Bool) : ℂ :=
  (u : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y) (fun _ => x)

lemma gate1Entry_one (y x : Bool) :
    gate1Entry (1 : Gate 1) y x = if y = x then 1 else 0 := by
  simp [gate1Entry, Matrix.one_apply, funext_iff]

lemma gate1Entry_hadamard (y x : Bool) :
    gate1Entry Gate.hadamard y x = (if y && x then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
  Gate.hadamard_apply (fun _ => y) (fun _ => x)

private lemma gate1Entry_mul (u v : Gate 1) (y x : Bool) :
    gate1Entry (u * v) y x =
      gate1Entry u y false * gate1Entry v false x + gate1Entry u y true * gate1Entry v true x := by
  rw [gate1Entry, Submonoid.coe_mul, Matrix.mul_apply,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

lemma singleLayer_apply_gate1Entry {N : ℕ} (W : Fin N → Gate 1) (y x : Fin N → Bool) :
    (singleLayer W : Matrix _ _ ℂ) y x = ∏ q : Fin N, gate1Entry (W q) (y q) (x q) :=
  singleLayer_apply W y x

private lemma gate1_col_inner (u : Gate 1) (b₁ b₂ : Bool) :
    ∑ c : Bool, star (gate1Entry u c b₁) * gate1Entry u c b₂ = if b₁ = b₂ then 1 else 0 := by
  have hu := congrFun (congrFun u.property.1 (fun _ => b₁)) (fun _ => b₂)
  rw [Matrix.mul_apply, Matrix.one_apply, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
    if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl] at hu
  exact hu

lemma gate1_unit_vec (u : Gate 1) (b : Bool) :
    ‖gate1Entry u false b‖ ^ 2 + ‖gate1Entry u true b‖ ^ 2 = 1 := by
  have h := gate1_col_inner u b b
  rw [ite_eq_left rfl, Fintype.sum_bool, add_comm] at h
  simp_rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_add] at h
  exact Complex.ofReal_injective (by simpa using h)

lemma gate1_norm_sq_le_one (u : Gate 1) (c b : Bool) :
    ‖gate1Entry u c b‖ ^ 2 ≤ 1 := by
  have h := gate1_unit_vec u b
  cases c <;> nlinarith [sq_nonneg ‖gate1Entry u false b‖, sq_nonneg ‖gate1Entry u true b‖]

lemma gate1_orth_cols (u : Gate 1) :
    star (gate1Entry u false false) * gate1Entry u false true +
      star (gate1Entry u true false) * gate1Entry u true true = 0 := by
  have h := gate1_col_inner u false true
  rwa [Fintype.sum_bool, add_comm, ite_eq_right (by decide)] at h

lemma gate1_true_sq_sum (u : Gate 1) :
    ‖gate1Entry u true false‖ ^ 2 + ‖gate1Entry u true true‖ ^ 2 = 1 := by
  simpa [gate1Entry] using gate1_unit_vec (star u) true

private lemma parseval_gate1_inner {N : ℕ} (S : Finset (Fin N)) (W : Fin N → Gate 1)
    (f g : ({q // q ∈ S} → Bool) → ℂ) :
    ∑ u : {q // q ∈ S} → Bool,
        star (∑ w : {q // q ∈ S} → Bool,
          (∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w q)) * f w) *
        (∑ w : {q // q ∈ S} → Bool,
          (∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w q)) * g w) =
      ∑ w : {q // q ∈ S} → Bool, star (f w) * g w := by
  trans ∑ w₁ : {q // q ∈ S} → Bool, ∑ w₂ : {q // q ∈ S} → Bool, (star (f w₁) * g w₂) *
      ∑ u : {q // q ∈ S} → Bool, ∏ q : {q // q ∈ S},
        star (gate1Entry (W q.val) (u q) (w₁ q)) * gate1Entry (W q.val) (u q) (w₂ q)
  · sum_ring [star_sum, star_mul, star_prod, Finset.prod_mul_distrib]
  · refine Finset.sum_congr rfl fun w₁ _ => ?_
    have hinner : ∀ w₂ : {q // q ∈ S} → Bool,
        ∑ u : {q // q ∈ S} → Bool, ∏ q : {q // q ∈ S},
          star (gate1Entry (W q.val) (u q) (w₁ q)) * gate1Entry (W q.val) (u q) (w₂ q) =
          if w₁ = w₂ then 1 else 0 := fun w₂ => by
      rw [← Fintype.prod_sum (fun (q : {q // q ∈ S}) (c : Bool) =>
        star (gate1Entry (W q.val) c (w₁ q)) * gate1Entry (W q.val) c (w₂ q))]
      simp_rw [gate1_col_inner]
      simp [Finset.prod_boole, ← funext_iff]
    simp_rw [hinner]
    simp

private lemma parseval_gate1_prod {N : ℕ} (S : Finset (Fin N)) (W : Fin N → Gate 1)
    (f : ({q // q ∈ S} → Bool) → ℂ) :
    ∑ u : {q // q ∈ S} → Bool,
        ‖∑ w : {q // q ∈ S} → Bool,
          (∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w q)) * f w‖ ^ 2 =
      ∑ w : {q // q ∈ S} → Bool, ‖f w‖ ^ 2 :=
  Complex.ofReal_injective <| by
    change (cNormSq _ : ℂ) = (cNormSq f : ℂ)
    rw [← cInner_self, ← cInner_self]
    exact parseval_gate1_inner S W f f

lemma parseval_gate1_single (u : Gate 1) (a0 a1 : ℂ) :
    ∑ bc : Bool, ‖gate1Entry u bc false * a0 + gate1Entry u bc true * a1‖ ^ 2 =
      ‖a0‖ ^ 2 + ‖a1‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← star_mul_self_eq_norm_sq, Fintype.sum_bool, star_add, star_mul]
  have h00 : star (gate1Entry u true false) * gate1Entry u true false +
      star (gate1Entry u false false) * gate1Entry u false false = 1 := by
    simpa [Fintype.sum_bool] using gate1_col_inner u false false
  have h11 : star (gate1Entry u true true) * gate1Entry u true true +
      star (gate1Entry u false true) * gate1Entry u false true = 1 := by
    simpa [Fintype.sum_bool] using gate1_col_inner u true true
  have h01 : star (gate1Entry u true false) * gate1Entry u true true +
      star (gate1Entry u false false) * gate1Entry u false true = 0 := by
    simpa [Fintype.sum_bool] using gate1_col_inner u false true
  have h10 : star (gate1Entry u true true) * gate1Entry u true false +
      star (gate1Entry u false true) * gate1Entry u false false = 0 := by
    simpa [Fintype.sum_bool] using gate1_col_inner u true false
  linear_combination (star a0 * a0) * h00 + (star a1 * a1) * h11 +
    (star a0 * a1) * h01 + (star a1 * a0) * h10

end SingleQubitGate

/-! ### 3. `czSign`, `QACLayer` block partitions, and subset-splitting equivalences -/

section LayerBlocks

variable {N : ℕ}

/-- Phase sign `(-1)` when all qubits in `S` are `true`, and `1` otherwise. -/
@[expose] def czSign (S : Finset (Fin N)) (z : Fin N → Bool) : ℂ :=
  if ∀ q ∈ S, z q = true then -1 else 1

lemma czSign_mul_self (S : Finset (Fin N)) (z : Fin N → Bool) :
    czSign S z * czSign S z = 1 := by
  unfold czSign
  split_ifs <;> norm_num

lemma star_czSign (S : Finset (Fin N)) (z : Fin N → Bool) :
    star (czSign S z) = czSign S z := by
  unfold czSign
  split_ifs <;> simp

lemma czSign_congr {S : Finset (Fin N)} {z₁ z₂ : Fin N → Bool}
    (hz : ∀ q ∈ S, z₁ q = z₂ q) : czSign S z₁ = czSign S z₂ :=
  if_congr (forall₂_congr fun q hq => by rw [hz q hq]) rfl rfl

lemma czSign_eq_one_add_neg_two (S : Finset (Fin N)) (z : Fin N → Bool) :
    czSign S z = 1 + if ∀ q ∈ S, z q = true then (-2 : ℂ) else 0 := by
  unfold czSign
  split_ifs <;> ring

lemma czSign_ne_zero (S : Finset (Fin N)) (z : Fin N → Bool) : czSign S z ≠ 0 := by
  unfold czSign
  split_ifs <;> norm_num

lemma norm_czSign (S : Finset (Fin N)) (z : Fin N → Bool) : ‖czSign S z‖ = 1 := by
  unfold czSign
  split_ifs <;> simp

lemma layerUnitary_apply (L : QACLayer N) (y x : Fin N → Bool) :
    (L.unitary : Matrix _ _ ℂ) y x =
      if y = x then ∏ S ∈ L.blocks, czSign S y else 0 := by
  simp only [QACLayer.unitary_apply_eq_prod, czOn_apply, ↓reduceIte]
  rfl

private lemma layerUnitary_mul_self (L : QACLayer N) : L.unitary * L.unitary = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply,
    layerUnitary_apply, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  split_ifs <;> simp [← Finset.prod_mul_distrib, czSign_mul_self]

/-- The unique block of `L` containing qubit `q`, or `{q}` if no block of `L` contains `q`. -/
@[expose] noncomputable def blockOf (L : QACLayer N) (q : Fin N) : Finset (Fin N) :=
  open Classical in
  if h : ∃ S ∈ L.blocks, q ∈ S then h.choose else {q}

lemma mem_blockOf (L : QACLayer N) (q : Fin N) : q ∈ blockOf L q := by
  classical
  unfold blockOf
  split_ifs with h
  · exact h.choose_spec.2
  · exact mem_singleton_self q

private lemma blockOf_eq_of_mem (L : QACLayer N) {q : Fin N} {S : Finset (Fin N)}
    (hS : S ∈ L.blocks) (hq : q ∈ S) : blockOf L q = S := by
  classical
  have hex : ∃ S' ∈ L.blocks, q ∈ S' := ⟨S, hS, hq⟩
  rw [blockOf, dite_eq_left hex]
  by_contra hne
  exact Finset.disjoint_left.mp (L.pairwiseDisjoint hex.choose_spec.1 hS hne) hex.choose_spec.2 hq

lemma blockOf_eq_of_mem_blockOf (L : QACLayer N) {q q' : Fin N} (hq' : q' ∈ blockOf L q) :
    blockOf L q' = blockOf L q := by
  classical
  by_cases h : ∃ S ∈ L.blocks, q ∈ S
  · simp only [blockOf, dite_eq_left h] at hq' ⊢
    exact blockOf_eq_of_mem L h.choose_spec.1 hq'
  · simp only [blockOf, dite_eq_right h, mem_singleton] at hq'
    simp [hq', blockOf, h]

lemma block_eq_or_disjoint_blockOf (L : QACLayer N) {B : Finset (Fin N)}
    (hB : B ∈ L.blocks) (q : Fin N) : B = blockOf L q ∨ Disjoint B (blockOf L q) := by
  by_cases hq : q ∈ B
  · exact Or.inl (blockOf_eq_of_mem L hB hq).symm
  · exact Or.inr <| Finset.disjoint_left.mpr fun r hrB hrq => hq <|
      ((blockOf_eq_of_mem L hB hrB).symm.trans (blockOf_eq_of_mem_blockOf L hrq)) ▸
        mem_blockOf L q

lemma blockOf_mem_blocks_of_card_gt_one (L : QACLayer N) {q : Fin N}
    (hcard : 1 < (blockOf L q).card) : blockOf L q ∈ L.blocks := by
  classical
  unfold blockOf at hcard ⊢
  split_ifs with h
  · exact h.choose_spec.1
  · simp [h] at hcard

lemma prod_czSign_split_blockOf (L : QACLayer N) (q₀ : Fin N) (z : Fin N → Bool) :
    (∏ B ∈ L.blocks, czSign B z) =
      (if blockOf L q₀ ∈ L.blocks then czSign (blockOf L q₀) z else 1) *
        ∏ B ∈ L.blocks.filter (· ≠ blockOf L q₀), czSign B z := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not L.blocks (· = blockOf L q₀), Finset.filter_eq']
  split_ifs <;> simp

/-- Splitting a bit string on `Fin N` into its restrictions to `S` and `Sᶜ`. -/
@[expose] def splitSubEquiv (S : Finset (Fin N)) :
    (Fin N → Bool) ≃ ({q // q ∈ S} → Bool) × ({q // q ∉ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun q => q ∈ S) (fun _ => Bool)

private lemma splitSubEquiv_symm_mem (S : Finset (Fin N))
    (w1 : {q // q ∈ S} → Bool) (w2 : {q // q ∉ S} → Bool) (q : {q // q ∈ S}) :
    (splitSubEquiv S).symm (w1, w2) q.val = w1 q := by
  simp [splitSubEquiv, q.property]

private lemma splitSubEquiv_symm_notMem (S : Finset (Fin N))
    (w1 : {q // q ∈ S} → Bool) (w2 : {q // q ∉ S} → Bool) (q : {q // q ∉ S}) :
    (splitSubEquiv S).symm (w1, w2) q.val = w2 q := by
  simp [splitSubEquiv, q.property]

private def complSubEquiv (S : Finset (Fin N)) : {q // q ∈ Sᶜ} ≃ {q // q ∉ S} :=
  ⟨fun q => ⟨q.val, Finset.mem_compl.mp q.property⟩,
    fun q => ⟨q.val, Finset.mem_compl.mpr q.property⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Splitting a bit string on `S` into its restrictions to `A ⊆ S` and `S \ A`. -/
@[expose] def splitSubsetEquiv {S A : Finset (Fin N)} (hAS : A ⊆ S) :
    ({q // q ∈ S} → Bool) ≃ ({q // q ∈ A} → Bool) × ({q // q ∈ S \ A} → Bool) where
  toFun u :=
    (fun q => u ⟨q.val, hAS q.property⟩, fun q => u ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩)
  invFun p q :=
    if h : q.val ∈ A then p.1 ⟨q.val, h⟩ else p.2 ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property, h⟩⟩
  left_inv u := funext fun q => by by_cases h : q.val ∈ A <;> simp [h]
  right_inv := fun ⟨p1, p2⟩ => Prod.ext
    (funext fun q => by
      have hq : q.val ∈ A := q.property
      simp [hq])
    (funext fun q => by
      have hq : q.val ∉ A := (Finset.mem_sdiff.mp q.property).2
      simp [hq])

lemma prod_split_sub {M : Type*} [CommMonoid M] (S : Finset (Fin N)) (f : Fin N → M) :
    (∏ q : Fin N, f q) = (∏ q : {q // q ∈ S}, f q.val) * (∏ q : {q // q ∉ S}, f q.val) := by
  rw [← Finset.prod_mul_prod_compl S f, ← Finset.prod_coe_sort S f,
    ← Finset.prod_coe_sort Sᶜ f, ← (complSubEquiv S).prod_comp]
  rfl

/-- Combine two bit strings by taking `u` on `S` and `v` off `S`. -/
@[expose] def mergeSub (S : Finset (Fin N)) (u v : Fin N → Bool) : Fin N → Bool :=
  fun q => if q ∈ S then u q else v q

lemma mergeSub_mem {S : Finset (Fin N)} {u v : Fin N → Bool} {q : Fin N} (hq : q ∈ S) :
    mergeSub S u v q = u q := by
  simp [mergeSub, hq]

lemma mergeSub_not_mem {S : Finset (Fin N)} {u v : Fin N → Bool} {q : Fin N} (hq : q ∉ S) :
    mergeSub S u v q = v q := by
  simp [mergeSub, hq]

lemma sum_prod_bool_eq_prod_sum {R : Type*} [CommSemiring R]
    (S : Finset (Fin N)) (f : Fin N → Bool → R) :
    ∑ u : {q // q ∈ S} → Bool, ∏ q : {q // q ∈ S}, f q.val (u q) =
      ∏ q ∈ S, (f q false + f q true) := by
  rw [← Fintype.prod_sum]
  simp_rw [Fintype.sum_bool, add_comm]
  exact Finset.prod_coe_sort S fun q => f q false + f q true

lemma prod_norm_sq_unit (S : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∑ u : {q // q ∈ S} → Bool, ‖∏ q : {q // q ∈ S}, α q.val (u q)‖ ^ 2 = 1 := by
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [sum_prod_bool_eq_prod_sum S fun q b => ‖α q b‖ ^ 2]
  exact Finset.prod_eq_one hunit

private lemma prod_norm_sq_unit_of_sign (S : Finset (Fin N))
    (P : ({q // q ∈ S} → Bool) → Prop) [DecidablePred P] (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∑ w : {q // q ∈ S} → Bool,
      ‖(if P w then (-1 : ℂ) else 1) * ∏ q : {q // q ∈ S}, α q.val (w q)‖ ^ 2 = 1 := by
  simpa [apply_ite norm] using prod_norm_sq_unit S α hunit

lemma l2_blocks_split (L : QACLayer N) (q₀ : Fin N) (z zext : Fin N → Bool) :
    (∏ B ∈ L.blocks, czSign B (mergeSub (blockOf L q₀) z zext)) =
      (if blockOf L q₀ ∈ L.blocks then czSign (blockOf L q₀) z else 1) *
        ∏ B ∈ L.blocks.filter (· ≠ blockOf L q₀), czSign B zext := by
  classical
  rw [prod_czSign_split_blockOf L q₀]
  exact congrArg₂ (· * ·) (if_congr Iff.rfl (czSign_congr fun _ => mergeSub_mem) rfl)
    (Finset.prod_congr rfl fun B hB => czSign_congr fun q hq =>
      mergeSub_not_mem <| Finset.disjoint_left.mp
        ((block_eq_or_disjoint_blockOf L (Finset.mem_filter.mp hB).1 q₀).resolve_left
          (Finset.mem_filter.mp hB).2) hq)

end LayerBlocks

/-! ### 4. Wire layout and `parityInput` lemmas -/

section WireLayout

variable {n a : ℕ}

/-- The `i`-th input/target wire in `Fin (n + 1 + a)`. -/
@[expose] def inWire (i : Fin n) : Fin (n + 1 + a) := ⟨i.val, by omega⟩

/-- The control/parity wire `n` in `Fin (n + 1 + a)`. -/
@[expose] def ctrlWire (n a : ℕ) : Fin (n + 1 + a) := ⟨n, by omega⟩

/-- The finset of all `n` input/target wires in `Fin (n + 1 + a)`. -/
@[expose] def targetSet (n a : ℕ) : Finset (Fin (n + 1 + a)) :=
  Finset.univ.image (inWire (n := n) (a := a))

lemma inWire_injective : Function.Injective (inWire (n := n) (a := a)) :=
  fun _ _ h => Fin.ext (by simpa [inWire] using congrArg Fin.val h)

lemma inWire_ne_ctrlWire (i : Fin n) : inWire (a := a) i ≠ ctrlWire n a :=
  fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)

lemma mem_targetSet_iff {q : Fin (n + 1 + a)} : q ∈ targetSet n a ↔ q.val < n :=
  ⟨fun h => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact i.isLt,
   fun h => Finset.mem_image.mpr ⟨⟨q.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩⟩

lemma ctrlWire_notMem_targetSet (n a : ℕ) : ctrlWire n a ∉ targetSet n a := by
  simp [mem_targetSet_iff, ctrlWire]

lemma inWire_mem_erase_ctrl {S : Finset (Fin (n + 1 + a))} {i : Fin n}
    (hi : inWire (a := a) i ∈ S) : inWire (a := a) i ∈ S.erase (ctrlWire n a) :=
  Finset.mem_erase.mpr ⟨inWire_ne_ctrlWire i, hi⟩

@[simp] lemma parityInput_inWire (n a : ℕ) (x : Fin n → Bool) (b : Bool) (i : Fin n) :
    parityInput n a x b (inWire i) = x i := by
  simp [parityInput, inWire, i.isLt]

@[simp] lemma parityInput_ctrlWire (n a : ℕ) (x : Fin n → Bool) (b : Bool) :
    parityInput n a x b (ctrlWire n a) = b := by
  simp [parityInput, ctrlWire]

lemma parityInput_anc (n a : ℕ) (x : Fin n → Bool) (b : Bool) {k : Fin (n + 1 + a)}
    (hk : n < k.val) : parityInput n a x b k = false := by
  simp [parityInput, show ¬(k.val < n) by omega, show k.val ≠ n by omega]

private lemma parityInput_ne_ctrl (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)}
    (hq : q ≠ ctrlWire n a) : parityInput n a y b q = parityInput n a y false q := by
  have hval : q.val ≠ n := fun h => hq (Fin.ext h)
  simp only [parityInput, hval, ↓reduceIte]

lemma parityInput_eq_iff {z : Fin (n + 1 + a) → Bool} {x : Fin n → Bool} {c : Bool} :
    z = parityInput n a x c ↔
      (∀ k : Fin (n + 1 + a), n < k.val → z k = false) ∧
      (fun i => z (inWire i)) = x ∧ z (ctrlWire n a) = c := by
  refine ⟨fun h => h ▸ ⟨fun k => parityInput_anc n a x c, funext (parityInput_inWire n a x c),
    parityInput_ctrlWire n a x c⟩, fun ⟨hanc, hx, hc⟩ => funext fun k => ?_⟩
  by_cases h1 : k.val < n
  · simpa [parityInput, h1, inWire] using congrFun hx ⟨k.val, h1⟩
  · by_cases h2 : k.val = n
    · simpa [parityInput, h1, h2, ctrlWire, show k = ctrlWire n a from Fin.ext h2] using hc
    · rw [parityInput_anc n a x c (by omega), hanc k (by omega)]

private lemma parityInput_flip_active (y : Fin n → Bool) (b : Bool)
    {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    parityInput n a (fun i => y i ^^ !b) (!b) q = !(parityInput n a (fun i => y i ^^ b) b q) := by
  unfold parityInput
  split_ifs <;> first | omega | (cases b <;> simp)

/-- The block of layer `L₁` containing the control wire. -/
noncomputable abbrev ctrlBlock1 (C : Depth2QAC (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l1 (ctrlWire n a)

/-- The non-control wires in the control wire's `L₁`-block. -/
noncomputable abbrev ctrlBlock1Rest (C : Depth2QAC (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  (ctrlBlock1 C).erase (ctrlWire n a)

/-- The block of layer `L₂` containing the control wire. -/
noncomputable abbrev ctrlBlock2 (C : Depth2QAC (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 (ctrlWire n a)

/-- Every target wire lies in the control wire's block in both `L₁` and `L₂`. -/
structure TargetsInCtrlBlocks (C : Depth2QAC (n + 1 + a)) : Prop where
  /-- Every target wire belongs to the control wire's `L₁`-block. -/
  mem_ctrlBlock1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C
  /-- Every target wire belongs to the control wire's `L₂`-block. -/
  mem_ctrlBlock2 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C

end WireLayout

/-! ### 5. Middle-state factorization for clean `Fanout_n` -/

section MiddleState

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private lemma fanout_middle_eq (hC : CleanlyComputesFanout n a C) (y : Fin n → Bool) (b : Bool) :
    unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y b)) =
      unitaryEquiv (C.l2.unitary * star (singleLayer C.w3))
        (ket (parityInput n a (fun i => y i ^^ b) b)) := by
  have h1 := congrArg (unitaryEquiv (C.l2.unitary * star (singleLayer C.w3))) (hC y b)
  have h3 : star (singleLayer C.w3) * singleLayer C.w3 = 1 :=
    Subtype.ext (singleLayer C.w3).property.1
  have hcancel : C.l2.unitary * star (singleLayer C.w3) *
      (singleLayer C.w3 * C.l2.unitary * singleLayer C.w2 * C.l1.unitary * singleLayer C.w1) =
      singleLayer C.w2 * C.l1.unitary * singleLayer C.w1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (star (singleLayer C.w3)), h3, one_mul, ← mul_assoc C.l2.unitary,
      layerUnitary_mul_self, one_mul]
  rwa [Depth2QAC.eval, Depth2QAC.unitary, ← unitaryEquiv_mul, hcancel] at h1

/-- Single-qubit amplitude `(W₃†)_{c, (y ⊕ b^n, b, 0^a)_q}` on wire `q`. -/
@[expose] noncomputable def rhsAlpha (y : Fin n → Bool) (b : Bool)
    (q : Fin (n + 1 + a)) (c : Bool) : ℂ :=
  gate1Entry (star (C.w3 q)) c (parityInput n a (fun i => y i ^^ b) b q)

lemma rhsAlpha_unit (y : Fin n → Bool) (b : Bool) (q : Fin (n + 1 + a)) :
    ‖rhsAlpha C y b q false‖ ^ 2 + ‖rhsAlpha C y b q true‖ ^ 2 = 1 :=
  gate1_unit_vec (star (C.w3 q)) _

lemma rhsAlpha_orth (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    star (rhsAlpha C y b q false) * rhsAlpha C y (!b) q false +
      star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true = 0 := by
  have h := gate1_col_inner (star (C.w3 q)) (parityInput n a (fun i => y i ^^ b) b q)
    (!(parityInput n a (fun i => y i ^^ b) b q))
  rw [Fintype.sum_bool, add_comm,
    ite_eq_right (by cases parityInput n a (fun i => y i ^^ b) b q <;> decide)] at h
  simpa only [rhsAlpha, parityInput_flip_active y b hq] using h

lemma rhsAlpha_true_sq_sum (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    ‖rhsAlpha C y b q true‖ ^ 2 + ‖rhsAlpha C y (!b) q true‖ ^ 2 = 1 := by
  simp only [rhsAlpha, parityInput_flip_active y b hq]
  cases parityInput n a (fun i => y i ^^ b) b q <;>
    simpa [add_comm] using gate1_true_sq_sum (star (C.w3 q))

lemma rhsAlpha_anc (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (c : Bool)
    (hq : n < q.val) : rhsAlpha C y b q c = rhsAlpha C y false q c := by
  simp [rhsAlpha, parityInput_anc n a _ _ hq]

lemma rhsAlpha_indep_y (y : Fin n → Bool) (b c : Bool) {q : Fin (n + 1 + a)}
    (hq : q ∉ targetSet n a) : rhsAlpha C y b q c = rhsAlpha C (fun _ => false) b q c := by
  have hnotlt : ¬ q.val < n := fun h => hq (mem_targetSet_iff.mpr h)
  simp [rhsAlpha, parityInput, hnotlt]

lemma rhsAlpha_norm_sq_le_one (y : Fin n → Bool) (b c : Bool) (q : Fin (n + 1 + a)) :
    ‖rhsAlpha C y b q c‖ ^ 2 ≤ 1 :=
  gate1_norm_sq_le_one (star (C.w3 q)) c _

lemma orth_prod_V {V : Finset (Fin (n + 1 + a))} {j : Fin n} (hjV : inWire (a := a) j ∈ V)
    (y : Fin n → Bool) (b : Bool) :
    ∑ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q)) = 0 := by
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [sum_prod_bool_eq_prod_sum V (fun q c => star (rhsAlpha C y b q c) * rhsAlpha C y (!b) q c)]
  exact Finset.prod_eq_zero hjV (rhsAlpha_orth C y b (Nat.le_of_lt j.isLt))

private lemma rhs_middle_apply (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    (unitaryEquiv (C.l2.unitary * star (singleLayer C.w3))
        (ket (parityInput n a (fun i => y i ^^ b) b))).ofLp z =
      (∏ D ∈ C.l2.blocks, czSign D z) * ∏ q : Fin (n + 1 + a), rhsAlpha C y b q (z q) := by
  simp [singleLayer_star, unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct,
    layerUnitary_apply, ket_apply, rhsAlpha, gate1Entry]

/-- Left-side middle-state factor on `ctrlBlock1 C`, capturing all dependence on control bit `b`. -/
@[expose] noncomputable def phiIn (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  ∑ w : {q // q ∈ ctrlBlock1 C} → Bool,
    (if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ ctrlBlock1 C}, w q = true then (-1 : ℂ)
      else 1) *
      ∏ q : {q // q ∈ ctrlBlock1 C},
        gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y b q.val)

/-- Left-side middle-state factor outside `ctrlBlock1 C`, independent of control bit `b`. -/
@[expose] noncomputable def phiOut (y : Fin n → Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  ∑ w : {q // q ∉ ctrlBlock1 C} → Bool,
    (∏ B ∈ C.l1.blocks.filter (· ≠ ctrlBlock1 C),
      if ∀ q ∈ B, (if h : q ∉ ctrlBlock1 C then w ⟨q, h⟩ else false) = true then (-1 : ℂ) else 1) *
      ∏ q : {q // q ∉ ctrlBlock1 C},
        gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)

lemma phiIn_congr (y : Fin n → Bool) (b : Bool) {z₁ z₂ : Fin (n + 1 + a) → Bool}
    (hz : ∀ q ∈ ctrlBlock1 C, z₁ q = z₂ q) : phiIn C y b z₁ = phiIn C y b z₂ := by
  classical
  exact Finset.sum_congr rfl fun _ _ => congrArg _ <|
    Finset.prod_congr rfl fun q _ => by rw [hz q.val q.property]

lemma phiOut_congr (y : Fin n → Bool) {z₁ z₂ : Fin (n + 1 + a) → Bool}
    (hz : ∀ q ∉ ctrlBlock1 C, z₁ q = z₂ q) : phiOut C y z₁ = phiOut C y z₂ := by
  classical
  exact Finset.sum_congr rfl fun _ _ => congrArg _ <|
    Finset.prod_congr rfl fun q _ => by rw [hz q.val q.property]

lemma phiOut_congr_y {y₁ y₂ : Fin n → Bool} (z : Fin (n + 1 + a) → Bool)
    (hy : ∀ i : Fin n, inWire (a := a) i ∉ ctrlBlock1 C → y₁ i = y₂ i) :
    phiOut C y₁ z = phiOut C y₂ z := by
  classical
  refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  congr 2
  by_cases hlt : q.val.val < n
  · simp only [parityInput, hlt, ↓reduceDIte,
      hy ⟨q.val.val, hlt⟩ (by simpa [inWire] using q.property)]
  · simp [parityInput, hlt]

private lemma l1_blocks_split_ctrl
    (w1 : {q // q ∈ ctrlBlock1 C} → Bool) (w2 : {q // q ∉ ctrlBlock1 C} → Bool) :
    (∏ B ∈ C.l1.blocks, czSign B ((splitSubEquiv (ctrlBlock1 C)).symm (w1, w2))) =
      (if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ ctrlBlock1 C}, w1 q = true then (-1 : ℂ)
        else 1) *
      (∏ B ∈ C.l1.blocks.filter (· ≠ ctrlBlock1 C),
        if ∀ q ∈ B, (if h : q ∉ ctrlBlock1 C then w2 ⟨q, h⟩ else false) = true then (-1 : ℂ)
        else 1) := by
  classical
  rw [prod_czSign_split_blockOf C.l1 (ctrlWire n a)]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun B hB => ?_)
  · unfold czSign
    by_cases hS1 : ctrlBlock1 C ∈ C.l1.blocks
    · simp only [hS1, true_and, ↓reduceIte]
      exact if_congr ⟨fun h q => splitSubEquiv_symm_mem _ w1 w2 q ▸ h q.val q.property,
        fun h q hq => (splitSubEquiv_symm_mem _ w1 w2 ⟨q, hq⟩).symm ▸ h ⟨q, hq⟩⟩ rfl rfl
    · simp [hS1]
  · have hB' := Finset.mem_filter.mp hB
    have hdisj := (block_eq_or_disjoint_blockOf C.l1 hB'.1 (ctrlWire n a)).resolve_left hB'.2
    unfold czSign
    refine if_congr (forall₂_congr fun q hq => ?_) rfl rfl
    have hqnot : q ∉ ctrlBlock1 C := Finset.disjoint_left.mp hdisj hq
    rw [splitSubEquiv_symm_notMem _ w1 w2 ⟨q, hqnot⟩, dite_eq_left hqnot]

private lemma lhs_middle_eq_phiIn_mul_phiOut (y : Fin n → Bool) (b : Bool)
    (z : Fin (n + 1 + a) → Bool) :
    (unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y b))).ofLp z = phiIn C y b z * phiOut C y z := by
  classical
  let S₁ := ctrlBlock1 C
  have hstep : (unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
      (ket (parityInput n a y b))).ofLp z =
      ∑ w, (∏ q, gate1Entry (C.w2 q) (z q) (w q)) *
        ((∏ B ∈ C.l1.blocks, czSign B w) *
          ∏ q, gate1Entry (C.w1 q) (w q) (parityInput n a y b q)) := by
    simp [unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct, layerUnitary_apply,
      unitaryEquiv_ket_apply, gate1Entry]
  rw [hstep, ← (splitSubEquiv S₁).symm.sum_comp, Fintype.sum_prod_type]
  unfold phiIn phiOut
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w2 _ => ?_
  have hne : ∀ q : {q // q ∉ S₁},
      parityInput n a y b q.val = parityInput n a y false q.val := fun q =>
    parityInput_ne_ctrl y b fun h => q.property (h ▸ mem_blockOf C.l1 (ctrlWire n a))
  rw [prod_split_sub S₁, prod_split_sub S₁, l1_blocks_split_ctrl]
  simp only [splitSubEquiv_symm_mem, splitSubEquiv_symm_notMem, Finset.prod_mul_distrib, hne]
  ring

lemma phiIn_mul_phiOut_eq_rhs (hC : CleanlyComputesFanout n a C)
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    phiIn C y b z * phiOut C y z =
      (∏ B ∈ C.l2.blocks, czSign B z) * ∏ q : Fin (n + 1 + a), rhsAlpha C y b q (z q) := by
  rw [← lhs_middle_eq_phiIn_mul_phiOut, fanout_middle_eq C hC y b, rhs_middle_apply]

private lemma phiIn_norm_sq (y : Fin n → Bool) (b : Bool) :
    ∑ u : {q // q ∈ ctrlBlock1 C} → Bool,
      ‖phiIn C y b (fun q => if h : q ∈ ctrlBlock1 C then u ⟨q, h⟩ else false)‖ ^ 2 = 1 := by
  unfold phiIn
  have hd : ∀ (u : {q // q ∈ ctrlBlock1 C} → Bool) (q : {q // q ∈ ctrlBlock1 C}),
      (if h : q.val ∈ ctrlBlock1 C then u ⟨q.val, h⟩ else false) = u q :=
    fun _ q => by simp [q.property]
  simp_rw [hd, Finset.prod_mul_distrib, mul_left_comm (if _ then (-1 : ℂ) else 1)]
  rw [parseval_gate1_prod _ C.w2]
  exact prod_norm_sq_unit_of_sign (ctrlBlock1 C)
    (fun w => ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q, w q = true)
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y b q))
    fun q _ => gate1_unit_vec (C.w1 q) _

lemma phiOut_norm_sq (y : Fin n → Bool) :
    ∑ v : {q // q ∉ ctrlBlock1 C} → Bool,
      ‖phiOut C y (fun q => if h : q ∉ ctrlBlock1 C then v ⟨q, h⟩ else false)‖ ^ 2 = 1 := by
  let S₁ := ctrlBlock1 C
  have htot : ∑ z : Fin (n + 1 + a) → Bool, ‖phiIn C y false z * phiOut C y z‖ ^ 2 = 1 := by
    have h1 : ‖unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y false))‖ ^ 2 = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_ket, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, lhs_middle_eq_phiIn_mul_phiOut] using h1
  rw [← (splitSubEquiv S₁).symm.sum_comp, Fintype.sum_prod_type] at htot
  have hrew : ∀ (u : {q // q ∈ S₁} → Bool) (v : {q // q ∉ S₁} → Bool),
      ‖phiIn C y false ((splitSubEquiv S₁).symm (u, v)) *
        phiOut C y ((splitSubEquiv S₁).symm (u, v))‖ ^ 2 =
      ‖phiIn C y false (fun q => if h : q ∈ S₁ then u ⟨q, h⟩ else false)‖ ^ 2 *
        ‖phiOut C y (fun q => if h : q ∉ S₁ then v ⟨q, h⟩ else false)‖ ^ 2 := fun u v => by
    rw [norm_mul, mul_pow,
      phiIn_congr C y false (z₂ := fun q => if h : q ∈ S₁ then u ⟨q, h⟩ else false) fun q hq => by
        rw [splitSubEquiv_symm_mem S₁ u v ⟨q, hq⟩, dite_eq_left hq],
      phiOut_congr C y (z₂ := fun q => if h : q ∉ S₁ then v ⟨q, h⟩ else false) fun q hq => by
        rw [splitSubEquiv_symm_notMem S₁ u v ⟨q, hq⟩, dite_eq_left hq]]
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul] at htot
  rw [phiIn_norm_sq C y false, one_mul] at htot
  exact htot

lemma phiIn_exists_ne_zero (y : Fin n → Bool) (b : Bool) : ∃ z, phiIn C y b z ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne_zero_of_cNormSq_eq_one (phiIn_norm_sq C y b)
  exact ⟨_, hu⟩

lemma phiOut_exists_ne_zero (y : Fin n → Bool) : ∃ z, phiOut C y z ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_cNormSq_eq_one (phiOut_norm_sq C y)
  exact ⟨_, hv⟩

end MiddleState

/-! ### 6. Control-wire decomposition on `ctrlBlock1Rest C` -/

section ControlDecomp

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

/-- Conditional middle-state vector on `ctrlBlock1Rest C` when the control wire exits `W₁`
in `0`. -/
@[expose] noncomputable def lhsV0 (y : Fin n → Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) : ℂ :=
  ∏ q : {q // q ∈ ctrlBlock1Rest C},
    gate1Entry (C.w2 q.val * C.w1 q.val) (u q) (parityInput n a y false q.val)

/-- Conditional middle-state vector on `ctrlBlock1Rest C` when the control wire exits `W₁`
in `1`. -/
@[expose] noncomputable def lhsV1 (y : Fin n → Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) : ℂ :=
  ∑ w : {q // q ∈ ctrlBlock1Rest C} → Bool,
    (if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ ctrlBlock1Rest C}, w q = true then (-1 : ℂ)
      else 1) *
    ∏ q : {q // q ∈ ctrlBlock1Rest C},
      gate1Entry (C.w2 q.val) (u q) (w q) *
      gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)

/-- Probability weight `δ(y)` that every wire in `ctrlBlock1Rest C` exits `W₁` in `1` (or `0` when
`ctrlBlock1 C ∉ C.l1.blocks`). -/
@[expose] noncomputable def lhsDelta (y : Fin n → Bool) : ℝ :=
  if ctrlBlock1 C ∈ C.l1.blocks then
    ∏ q ∈ ctrlBlock1Rest C, ‖gate1Entry (C.w1 q) true (parityInput n a y false q)‖ ^ 2
  else 0

private noncomputable def ctrlOptionEquiv :
    Option {q // q ∈ ctrlBlock1Rest C} ≃ {q // q ∈ ctrlBlock1 C} where
  toFun
    | none => ⟨ctrlWire n a, mem_blockOf C.l1 (ctrlWire n a)⟩
    | some q => ⟨q.val, Finset.mem_of_mem_erase q.property⟩
  invFun q :=
    if h : q.val = ctrlWire n a then none
    else some ⟨q.val, Finset.mem_erase.mpr ⟨h, q.property⟩⟩
  left_inv
    | none => by simp
    | some q => by simp [(Finset.mem_erase.mp q.property).1]
  right_inv q := by
    by_cases h : q.val = ctrlWire n a
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext h.symm
    · simp [h]

private noncomputable def splitCtrlEquiv :
    ({q // q ∈ ctrlBlock1 C} → Bool) ≃ Bool × ({q // q ∈ ctrlBlock1Rest C} → Bool) :=
  let c0 : {q // q ∈ ctrlBlock1 C} := ⟨ctrlWire n a, mem_blockOf C.l1 (ctrlWire n a)⟩
  { toFun := fun w => (w c0, fun q => w ⟨q.val, Finset.mem_of_mem_erase q.property⟩)
    invFun := fun p q => if h : q.val = ctrlWire n a then p.1
      else p.2 ⟨q.val, Finset.mem_erase.mpr ⟨h, q.property⟩⟩
    left_inv := fun w => funext fun q => by
      by_cases h : q.val = ctrlWire n a
      · simp only [h, ↓reduceDIte]
        exact congrArg w (Subtype.ext h.symm)
      · simp [h]
    right_inv := fun ⟨_, _⟩ => Prod.ext (by simp [c0]) (funext fun q => by
      simp [(Finset.mem_erase.mp q.property).1]) }

private lemma phiIn_split_ctrl_term (y : Fin n → Bool) (b : Bool)
    (z : Fin (n + 1 + a) → Bool) (bc : Bool) (wr : {q // q ∈ ctrlBlock1Rest C} → Bool) :
    (∏ q : {q // q ∈ ctrlBlock1 C},
        gate1Entry (C.w2 q.val) (z q.val) ((splitCtrlEquiv C).symm (bc, wr) q) *
        gate1Entry (C.w1 q.val) ((splitCtrlEquiv C).symm (bc, wr) q) (parityInput n a y b q.val)) =
      (gate1Entry (C.w1 (ctrlWire n a)) bc b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) bc) *
        ∏ q : {q // q ∈ ctrlBlock1Rest C},
          gate1Entry (C.w2 q.val) (z q.val) (wr q) *
          gate1Entry (C.w1 q.val) (wr q) (parityInput n a y false q.val) := by
  rw [← (ctrlOptionEquiv C).prod_comp, Fintype.prod_option]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun q _ => ?_)
  · simp only [ctrlOptionEquiv, splitCtrlEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      ↓reduceDIte, parityInput_ctrlWire]
    ring
  · have hne := (Finset.mem_erase.mp q.property).1
    simp [ctrlOptionEquiv, splitCtrlEquiv, hne, parityInput_ne_ctrl y b hne]

lemma phiIn_split_ctrl_eq (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    phiIn C y b z =
      gate1Entry (C.w1 (ctrlWire n a)) false b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) false *
        lhsV0 C y (fun q : {q // q ∈ ctrlBlock1Rest C} => z q.val) +
      gate1Entry (C.w1 (ctrlWire n a)) true b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) true *
        lhsV1 C y (fun q : {q // q ∈ ctrlBlock1Rest C} => z q.val) := by
  classical
  unfold phiIn lhsV0 lhsV1
  rw [← (splitCtrlEquiv C).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hall : ∀ bc wr,
      (∀ q : {q // q ∈ ctrlBlock1 C}, (splitCtrlEquiv C).symm (bc, wr) q = true) ↔
        bc = true ∧ ∀ q : {q // q ∈ ctrlBlock1Rest C}, wr q = true := fun bc wr => by
    rw [← (ctrlOptionEquiv C).forall_congr_right, Option.forall]
    refine and_congr (by simp [ctrlOptionEquiv, splitCtrlEquiv]) (forall_congr' fun q => ?_)
    simp [ctrlOptionEquiv, splitCtrlEquiv, (Finset.mem_erase.mp q.property).1]
  simp_rw [hall, phiIn_split_ctrl_term]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, one_mul]
    rw [← Finset.mul_sum, sum_prod_bool_eq_prod_sum (ctrlBlock1Rest C) (fun q c =>
      gate1Entry (C.w2 q) (z q) c * gate1Entry (C.w1 q) c (parityInput n a y false q)),
      ← Finset.prod_coe_sort]
    exact congrArg _ (Finset.prod_congr rfl fun q _ => (gate1Entry_mul (C.w2 q) (C.w1 q) _ _).symm)
  · simp only [true_and]
    sum_ring

lemma lhsDelta_mem_Icc (y : Fin n → Bool) : 0 ≤ lhsDelta C y ∧ lhsDelta C y ≤ 1 := by
  unfold lhsDelta
  split_ifs
  · exact ⟨Finset.prod_nonneg fun _ _ => sq_nonneg _,
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => gate1_norm_sq_le_one _ _ _⟩
  · constructor <;> norm_num

private lemma lhsV0_eq_W2_apply (y : Fin n → Bool) (u : {q // q ∈ ctrlBlock1Rest C} → Bool) :
    lhsV0 C y u =
      ∑ w : {q // q ∈ ctrlBlock1Rest C} → Bool,
        (∏ q : {q // q ∈ ctrlBlock1Rest C}, gate1Entry (C.w2 q.val) (u q) (w q)) *
        (∏ q : {q // q ∈ ctrlBlock1Rest C},
          gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) := by
  unfold lhsV0
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (q : {q // q ∈ ctrlBlock1Rest C}) (c : Bool) =>
    gate1Entry (C.w2 q.val) (u q) c * gate1Entry (C.w1 q.val) c (parityInput n a y false q.val))]
  exact Finset.prod_congr rfl fun q _ => by rw [gate1Entry_mul, Fintype.sum_bool, add_comm]

lemma lhsV0_norm_sq (y : Fin n → Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool, ‖lhsV0 C y u‖ ^ 2 = 1 := by
  simp_rw [lhsV0_eq_W2_apply, parseval_gate1_prod]
  exact prod_norm_sq_unit _ (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _

lemma lhsV1_norm_sq (y : Fin n → Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool, ‖lhsV1 C y u‖ ^ 2 = 1 := by
  unfold lhsV1
  simp_rw [Finset.prod_mul_distrib, mul_left_comm (if _ then (-1 : ℂ) else 1)]
  rw [parseval_gate1_prod _ C.w2]
  exact prod_norm_sq_unit_of_sign (ctrlBlock1Rest C)
    (fun w => ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q, w q = true)
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _

lemma lhsV0_inner_lhsV1 (y : Fin n → Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
      star (lhsV0 C y u) * lhsV1 C y u = (((1 - 2 * lhsDelta C y : ℝ) : ℂ)) := by
  unfold lhsV1
  simp_rw [lhsV0_eq_W2_apply, Finset.prod_mul_distrib, mul_left_comm (if _ then (-1 : ℂ) else 1)]
  rw [parseval_gate1_inner _ C.w2]
  have hite : ∀ w : {q // q ∈ ctrlBlock1Rest C} → Bool,
      star (∏ q, gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) *
        ((if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q, w q = true then (-1 : ℂ) else 1) *
          ∏ q, gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) =
      ((‖∏ q : {q // q ∈ ctrlBlock1Rest C},
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)‖ ^ 2 : ℝ) : ℂ) +
      (if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q, w q = true then
        (-2 : ℂ) * ((‖∏ q : {q // q ∈ ctrlBlock1Rest C},
          gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)‖ ^ 2 : ℝ) : ℂ)
        else 0) := fun w => by
    rw [mul_left_comm, star_mul_self_eq_norm_sq, ← Complex.ofReal_pow]
    split_ifs <;> ring
  simp_rw [hite, Finset.sum_add_distrib, ← Complex.ofReal_sum, prod_norm_sq_unit _
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _, Complex.ofReal_one]
  unfold lhsDelta
  by_cases hS1 : ctrlBlock1 C ∈ C.l1.blocks
  · simp only [hS1, true_and, ↓reduceIte]
    rw [sum_ite_all_true, prod_coe_sort_norm_sq (ctrlBlock1Rest C)
      (fun q => gate1Entry (C.w1 q) true (parityInput n a y false q))]
    push_cast
    ring
  · simp only [hS1, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, mul_zero, sub_zero,
      Complex.ofReal_one]

lemma lhsV0_inner_self (y : Fin n → Bool) : cInner (lhsV0 C y) (lhsV0 C y) = 1 := by
  rw [cInner_self, cNormSq, lhsV0_norm_sq, Complex.ofReal_one]

lemma lhsV1_inner_self (y : Fin n → Bool) : cInner (lhsV1 C y) (lhsV1 C y) = 1 := by
  rw [cInner_self, cNormSq, lhsV1_norm_sq, Complex.ofReal_one]

lemma lhsV1_inner_lhsV0 (y : Fin n → Bool) :
    cInner (lhsV1 C y) (lhsV0 C y) = ((1 - 2 * lhsDelta C y : ℝ) : ℂ) := by
  rw [← star_cInner, cInner, lhsV0_inner_lhsV1, Complex.star_def, Complex.conj_ofReal]

end ControlDecomp

end Cslib.Quantum.QAC0Depth2Parity
