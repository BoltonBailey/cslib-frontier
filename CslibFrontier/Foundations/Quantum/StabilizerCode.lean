/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.CSSCode
public import CslibFrontier.Foundations.Quantum.StabilizerNullity
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Symplectic Pauli stabilizer codes, Cleaning Lemma, Union Lemma, and Quantum Singleton bound

This module develops the symplectic `𝔽₂`-linear algebra of Pauli stabilizer codes on `n` qubits
over the canonical unsigned Pauli space `Cslib.Quantum.PauliVec n`
(`(Fin n → ZMod 2) × (Fin n → ZMod 2)`) and symplectic form `Cslib.Quantum.pauliSymp` from
`StabilizerNullity`:

1. **Symplectic complements and qubit supports (`sympOrth`, `pauliSupp`, `pauliVecWeight`,
   `pauliSupportedOn`):**
   Nondegeneracy of `pauliSymp` gives exact duality `finrank (sympOrth V) + finrank V = 2 * n`,
   involution `sympOrth (sympOrth V) = V`, and
   `sympOrth (pauliSupportedOn M) = pauliSupportedOn Mᶜ`.
2. **Stabilizer codes and correctable regions (`StabilizerCode`, `centralizer`, `logicalDim`,
   `HasDistance`, `IsCorrectable`):**
   A stabilizer code is an isotropic subspace `stab ≤ PauliVec n` with centralizer
   `centralizer = sympOrth stab` and logical dimension `logicalDim = n - finrank stab`. A qubit
   region `M` is correctable (`IsCorrectable`) when it supports no nontrivial logical operator
   (`centralizer ⊓ pauliSupportedOn M ≤ stab`).
3. **Cleaning Lemma, Correctable-Pair Bound, Quantum Singleton Bound, Union Lemma, and
   Local-Cleaning Expansion (`cleaning_lemma_iff`, `cleaning_lemma`,
   `logicalDim_le_card_of_correctable_pair`, `quantum_singleton_bound`,
   `isCorrectable_union_of_decoupled`, `isCorrectable_biUnion_of_pairwise_decoupled`,
   `isCorrectable_union_of_boundary_lt`):**
   Taking symplectic complements of `IsCorrectable` yields the Cleaning Lemma
   ([BravyiTerhal2009, Lemma 1]); combining cleaning with coordinate projection yields the
   stabilizer-code tripartition bound `k ≤ |R|` for any cover `A ∪ B ∪ R = univ` with `A, B`
   correctable (the stabilizer specialization of the tripartition step in
   [BravyiPoulinTerhal2010]), which directly implies the stabilizer quantum Singleton bound
   `k + 2 (d - 1) ≤ n`. Generator decoupling gives the Union Lemma
   ([BravyiPoulinTerhal2010, Lemma 2]), and localizing the cleaning stabilizer to boundary
   generators gives the abstract stabilizer-code Expansion Lemma (used below to establish
   hypercube correctability in the [BravyiPoulinTerhal2010] argument).
4. **CSS code bridge (`CSSCode.toStabilizerCode`):**
   Every `Cslib.Quantum.CSSCode n mX mZ` induces a `StabilizerCode n` with identical `logicalDim`,
   exact distance equivalence `HasDistance d ↔ HasDistanceZ d ∧ HasDistanceX d`, and explicit
   `X`/`Z` check generators.

## Main definitions

* `Cslib.Quantum.sympOrth`, `Cslib.Quantum.pauliSupp`, `Cslib.Quantum.pauliVecWeight`,
  `Cslib.Quantum.pauliSupportedOn`: symplectic complement, qubit support, Pauli weight, and
  support-restricted subspace.
* `Cslib.Quantum.StabilizerCode`, `Cslib.Quantum.StabilizerCode.centralizer`,
  `Cslib.Quantum.StabilizerCode.logicalDim`, `Cslib.Quantum.StabilizerCode.HasDistance`,
  `Cslib.Quantum.StabilizerCode.IsCorrectable`, `Cslib.Quantum.IsDecoupled`:
  Pauli stabilizer codes, parameters, correctability, and generator decoupling.
* `Cslib.Quantum.CSSCode.toStabilizerCode`, `Cslib.Quantum.CSSCode.pauliGenerators`:
  canonical embedding of a binary CSS code into `StabilizerCode`.

## Main results

* `Cslib.Quantum.sympOrth_pauliSupportedOn`: `sympOrth (pauliSupportedOn M) = pauliSupportedOn Mᶜ`.
* `Cslib.Quantum.StabilizerCode.cleaning_lemma_iff`,
  `Cslib.Quantum.StabilizerCode.cleaning_lemma`: the Cleaning Lemma ([BravyiTerhal2009, Lemma 1]).
* `Cslib.Quantum.StabilizerCode.logicalDim_le_card_of_correctable_pair`:
  stabilizer-code tripartition bound `k ≤ |R|` (after [BravyiPoulinTerhal2010]).
* `Cslib.Quantum.StabilizerCode.quantum_singleton_bound`:
  stabilizer quantum Singleton bound `k + 2 (d - 1) ≤ n`.
* `Cslib.Quantum.StabilizerCode.isCorrectable_union_of_decoupled`,
  `Cslib.Quantum.StabilizerCode.isCorrectable_biUnion_of_pairwise_decoupled`:
  pairwise and finite Union Lemmas ([BravyiPoulinTerhal2010, Lemma 2]).
* `Cslib.Quantum.StabilizerCode.isCorrectable_union_of_boundary_lt`:
  abstract local-cleaning Expansion Lemma for stabilizer codes (derived from `cleaning_lemma`).
* `Cslib.Quantum.CSSCode.toStabilizerCode_logicalDim`,
  `Cslib.Quantum.CSSCode.toStabilizerCode_hasDistance_iff`,
  `Cslib.Quantum.CSSCode.toStabilizerCode_span_generators`: CSS-to-stabilizer parameter bridges.

## References

* [S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory
  based on stabilizer codes*][BravyiTerhal2009]
* [S. Bravyi, D. Poulin, and B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*][BravyiPoulinTerhal2010]
-/

public section

namespace Cslib.Quantum

open Finset Matrix

/-! ### 1. Symplectic complements and qubit supports -/

/-- The symplectic orthogonal complement `V^⊥ = {p | ∀ q ∈ V, ω(p, q) = 0}` in `PauliVec n`. -/
@[expose] def sympOrth {n : ℕ} (V : Submodule (ZMod 2) (PauliVec n)) :
    Submodule (ZMod 2) (PauliVec n) where
  carrier := {p | ∀ q ∈ V, pauliSymp p q = 0}
  zero_mem' q _ := pauliSymp_zero_left q
  add_mem' {p₁ p₂} h₁ h₂ q hq := by
    rw [pauliSymp_add_left, h₁ q hq, h₂ q hq, add_zero]
  smul_mem' c {p} hp q hq := by
    rw [pauliSymp_smul_left, hp q hq, mul_zero]

/-- Membership characterization for `sympOrth`. -/
@[simp] theorem mem_sympOrth {n : ℕ} {V : Submodule (ZMod 2) (PauliVec n)} {p : PauliVec n} :
    p ∈ sympOrth V ↔ ∀ q ∈ V, pauliSymp p q = 0 :=
  Iff.rfl

/-- Symplectic complement is order-reversing: `U ≤ V → V^⊥ ≤ U^⊥`. -/
theorem sympOrth_antitone {n : ℕ} {U V : Submodule (ZMod 2) (PauliVec n)} (hUV : U ≤ V) :
    sympOrth V ≤ sympOrth U :=
  fun _ hp q hq => hp q (hUV hq)

/-- Exact symplectic dimension duality: `dim (V^⊥) + dim V = 2 * n`. -/
theorem finrank_sympOrth_add_finrank {n : ℕ} (V : Submodule (ZMod 2) (PauliVec n)) :
    Module.finrank (ZMod 2) (sympOrth V) + Module.finrank (ZMod 2) V = 2 * n := by
  let Ψ : PauliVec n →ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
    V.subtype.dualMap.comp (pauliSympToDual n)
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.dualMap_surjective_iff.mpr V.injective_subtype).comp (pauliSympToDual_bijective n).2
  have hker : LinearMap.ker Ψ = sympOrth V := by
    ext p
    rw [LinearMap.mem_ker, mem_sympOrth]
    constructor
    · intro hp q hq
      exact congrFun (congrArg DFunLike.coe hp) ⟨q, hq⟩
    · intro hp
      exact LinearMap.ext fun ⟨q, hq⟩ => hp q hq
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, Subspace.dual_finrank_eq,
    hker, finrank_pauliVec] at hrk
  omega

/-- Double symplectic complement is the identity: `(V^⊥)^⊥ = V`. -/
theorem sympOrth_sympOrth {n : ℕ} (V : Submodule (ZMod 2) (PauliVec n)) :
    sympOrth (sympOrth V) = V := by
  have hle : V ≤ sympOrth (sympOrth V) := fun p hp q hq => by
    rw [pauliSymp_comm]; exact hq p hp
  have hdim1 := finrank_sympOrth_add_finrank V
  have hdim2 := finrank_sympOrth_add_finrank (sympOrth V)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Symplectic complement turns joins into meets: `(U ⊔ V)^⊥ = U^⊥ ⊓ V^⊥`. -/
theorem sympOrth_sup {n : ℕ} (U V : Submodule (ZMod 2) (PauliVec n)) :
    sympOrth (U ⊔ V) = sympOrth U ⊓ sympOrth V := by
  apply le_antisymm
  · exact le_inf (sympOrth_antitone le_sup_left) (sympOrth_antitone le_sup_right)
  · intro p ⟨hpU, hpV⟩ q hq
    rcases Submodule.mem_sup.mp hq with ⟨u, hu, v, hv, rfl⟩
    rw [pauliSymp_add_right, hpU u hu, hpV v hv, add_zero]

/-- Symplectic complement turns meets into joins: `(U ⊓ V)^⊥ = U^⊥ ⊔ V^⊥`. -/
theorem sympOrth_inf {n : ℕ} (U V : Submodule (ZMod 2) (PauliVec n)) :
    sympOrth (U ⊓ V) = sympOrth U ⊔ sympOrth V := by
  have h := sympOrth_sup (sympOrth U) (sympOrth V)
  rw [sympOrth_sympOrth, sympOrth_sympOrth] at h
  rw [← h, sympOrth_sympOrth]

/-- The set of qubits on which a symplectic Pauli vector `p` acts nontrivially. -/
@[expose] def pauliSupp {n : ℕ} (p : PauliVec n) : Finset (Fin n) :=
  Finset.univ.filter fun i => p.fst i ≠ 0 ∨ p.snd i ≠ 0

/-- Membership in `pauliSupp p`. -/
@[simp] theorem mem_pauliSupp {n : ℕ} {p : PauliVec n} {i : Fin n} :
    i ∈ pauliSupp p ↔ p.fst i ≠ 0 ∨ p.snd i ≠ 0 := by
  simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The Pauli weight `|supp(p)|`, i.e., the number of qubits acted on nontrivially by `p`. -/
@[expose] def pauliVecWeight {n : ℕ} (p : PauliVec n) : ℕ :=
  (pauliSupp p).card

/-- `pauliSupp 0 = ∅`. -/
@[simp] theorem pauliSupp_zero {n : ℕ} : pauliSupp (0 : PauliVec n) = ∅ := by
  ext i
  simp only [mem_pauliSupp, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ne_eq, not_true_eq_false,
    or_self, Finset.notMem_empty]

/-- Support subadditivity: `supp(p + q) ⊆ supp(p) ∪ supp(q)`. -/
theorem pauliSupp_add_subset {n : ℕ} (p q : PauliVec n) :
    pauliSupp (p + q) ⊆ pauliSupp p ∪ pauliSupp q := by
  intro i hi
  rw [Finset.mem_union, mem_pauliSupp, mem_pauliSupp]
  rw [mem_pauliSupp] at hi
  by_contra h
  push Not at h
  rcases h with ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
  rcases hi with hx | hz
  · exact hx (by change p.fst i + q.fst i = 0; rw [hp1, hq1, add_zero])
  · exact hz (by change p.snd i + q.snd i = 0; rw [hp2, hq2, add_zero])

/-- Pauli vectors with disjoint qubit supports commute symplectically. -/
theorem pauliSymp_eq_zero_of_disjoint {n : ℕ} {p q : PauliVec n}
    (hdisj : Disjoint (pauliSupp p) (pauliSupp q)) : pauliSymp p q = 0 := by
  unfold pauliSymp
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hp : i ∈ pauliSupp p
  · have hq : i ∉ pauliSupp q := Finset.disjoint_left.mp hdisj hp
    rw [mem_pauliSupp] at hq
    push Not at hq
    rw [hq.1, hq.2, mul_zero, mul_zero, add_zero]
  · rw [mem_pauliSupp] at hp
    push Not at hp
    rw [hp.1, hp.2, zero_mul, zero_mul, add_zero]

/-- The subspace of `PauliVec n` supported inside a qubit subset `M`. -/
@[expose] def pauliSupportedOn {n : ℕ} (M : Finset (Fin n)) : Submodule (ZMod 2) (PauliVec n) where
  carrier := {p | pauliSupp p ⊆ M}
  zero_mem' := by
    change pauliSupp (0 : PauliVec n) ⊆ M
    rw [pauliSupp_zero]
    exact Finset.empty_subset M
  add_mem' {p q} hp hq :=
    (pauliSupp_add_subset p q).trans (Finset.union_subset hp hq)
  smul_mem' c {p} hp := by
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · change pauliSupp ((0 : ZMod 2) • p) ⊆ M
      rw [zero_smul, pauliSupp_zero]
      exact Finset.empty_subset M
    · change pauliSupp ((1 : ZMod 2) • p) ⊆ M
      rwa [one_smul]

/-- Membership in `pauliSupportedOn M`. -/
@[simp] theorem mem_pauliSupportedOn {n : ℕ} {M : Finset (Fin n)} {p : PauliVec n} :
    p ∈ pauliSupportedOn M ↔ pauliSupp p ⊆ M :=
  Iff.rfl

/-- Linear coordinate restriction of a symplectic Pauli vector to a qubit subset `M`. -/
@[expose] def pauliRestrict {n : ℕ} (M : Finset (Fin n)) :
    PauliVec n →ₗ[ZMod 2] PauliVec n where
  toFun p := (fun i => if i ∈ M then p.fst i else 0, fun i => if i ∈ M then p.snd i else 0)
  map_add' p q := Prod.ext
    (funext fun i => by by_cases hi : i ∈ M <;> simp [hi])
    (funext fun i => by by_cases hi : i ∈ M <;> simp [hi])
  map_smul' c p := Prod.ext
    (funext fun i => by by_cases hi : i ∈ M <;> simp [hi])
    (funext fun i => by by_cases hi : i ∈ M <;> simp [hi])

/-- The support of `pauliRestrict M p` is contained in `M`. -/
theorem pauliSupp_pauliRestrict_subset {n : ℕ} (M : Finset (Fin n)) (p : PauliVec n) :
    pauliSupp (pauliRestrict M p) ⊆ M := by
  intro i hi
  rw [mem_pauliSupp] at hi
  by_contra hnot
  rcases hi with hx | hz
  · exact hx (by simp only [pauliRestrict, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hnot])
  · exact hz (by simp only [pauliRestrict, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hnot])

/-- Splitting a Pauli vector supported on a disjoint union `M₁ ∪ M₂` via `pauliRestrict`. -/
theorem pauliRestrict_add_eq_of_subset_union {n : ℕ} {M₁ M₂ : Finset (Fin n)}
    (hdisj : Disjoint M₁ M₂) {p : PauliVec n} (hsupp : pauliSupp p ⊆ M₁ ∪ M₂) :
    pauliRestrict M₁ p + pauliRestrict M₂ p = p := by
  have hcoord : ∀ f : Fin n → ZMod 2, (∀ i ∉ M₁ ∪ M₂, f i = 0) →
      ∀ i, (if i ∈ M₁ then f i else 0) + (if i ∈ M₂ then f i else 0) = f i := by
    intro f hf i
    by_cases h1 : i ∈ M₁
    · have h2 : i ∉ M₂ := Finset.disjoint_left.mp hdisj h1
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : i ∈ M₂
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      · have hnot : i ∉ M₁ ∪ M₂ := fun h => (Finset.mem_union.mp h).elim h1 h2
        rw [ite_eq_right h1, ite_eq_right h2, add_zero, hf i hnot]
  refine Prod.ext (funext <| hcoord p.fst fun i hi => ?_) (funext <| hcoord p.snd fun i hi => ?_)
  · by_contra h; exact hi (hsupp (mem_pauliSupp.mpr (Or.inl h)))
  · by_contra h; exact hi (hsupp (mem_pauliSupp.mpr (Or.inr h)))

/-- The `𝔽₂`-dimension of `pauliSupportedOn M` is `2 * M.card`. -/
theorem finrank_pauliSupportedOn {n : ℕ} (M : Finset (Fin n)) :
    Module.finrank (ZMod 2) (pauliSupportedOn M) = 2 * M.card := by
  let e : pauliSupportedOn M ≃ₗ[ZMod 2] (M → ZMod 2) × (M → ZMod 2) :=
    { toFun := fun p => (fun i => p.val.fst i.val, fun i => p.val.snd i.val)
      invFun := fun q =>
        ⟨(fun i => if hi : i ∈ M then q.fst ⟨i, hi⟩ else 0,
          fun i => if hi : i ∈ M then q.snd ⟨i, hi⟩ else 0),
          mem_pauliSupportedOn.mpr fun i hi => by
            rw [mem_pauliSupp] at hi
            by_contra hnot
            rcases hi with hx | hz
            · exact hx (dite_eq_right hnot)
            · exact hz (dite_eq_right hnot)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · change (if hi : i ∈ M then p.fst i else 0) = p.fst i
          by_cases hi : i ∈ M
          · exact dite_eq_left hi
          · rw [dite_eq_right hi]
            have hnot : i ∉ pauliSupp p := fun h => hi (hp h)
            rw [mem_pauliSupp] at hnot
            push Not at hnot
            exact hnot.1.symm
        · change (if hi : i ∈ M then p.snd i else 0) = p.snd i
          by_cases hi : i ∈ M
          · exact dite_eq_left hi
          · rw [dite_eq_right hi]
            have hnot : i ∉ pauliSupp p := fun h => hi (hp h)
            rw [mem_pauliSupp] at hnot
            push Not at hnot
            exact hnot.2.symm
      right_inv := fun ⟨qx, qz⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => dite_eq_left hi)
        (funext fun ⟨i, hi⟩ => dite_eq_left hi) }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_coe]
  ring

/-- The symplectic complement of `pauliSupportedOn M` is `pauliSupportedOn Mᶜ`. -/
theorem sympOrth_pauliSupportedOn {n : ℕ} (M : Finset (Fin n)) :
    sympOrth (pauliSupportedOn M) = pauliSupportedOn Mᶜ := by
  apply le_antisymm
  · intro p hp i hi
    rw [Finset.mem_compl]
    intro hiM
    rw [mem_pauliSupp] at hi
    rcases hi with hx | hz
    · have hq : ((0 : Fin n → ZMod 2), Pi.single i (1 : ZMod 2)) ∈ pauliSupportedOn M := by
        intro j hj
        rw [mem_pauliSupp] at hj
        rcases hj with h0 | h1
        · exact absurd rfl h0
        · have hji : j = i := by
            by_contra hne
            exact h1 (by simp only [Pi.single_eq_of_ne hne])
          rwa [hji]
      have h0 := hp _ hq
      unfold pauliSymp at h0
      rw [Finset.sum_eq_single i] at h0
      · simp only [Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero, add_zero] at h0
        exact hx h0
      · intro j _ hj; simp only [Pi.single_eq_of_ne hj, mul_zero, Pi.zero_apply, add_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · have hq : (Pi.single i (1 : ZMod 2), (0 : Fin n → ZMod 2)) ∈ pauliSupportedOn M := by
        intro j hj
        rw [mem_pauliSupp] at hj
        rcases hj with h1 | h0
        · have hji : j = i := by
            by_contra hne
            exact h1 (by simp only [Pi.single_eq_of_ne hne])
          rwa [hji]
        · exact absurd rfl h0
      have h0 := hp _ hq
      unfold pauliSymp at h0
      rw [Finset.sum_eq_single i] at h0
      · simp only [Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero, zero_add] at h0
        exact hz h0
      · intro j _ hj; simp only [Pi.single_eq_of_ne hj, mul_zero, Pi.zero_apply, add_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
  · intro p hp q hq
    exact pauliSymp_eq_zero_of_disjoint
      (disjoint_compl_left.mono hp hq)

/-! ### 2. Stabilizer codes, Cleaning Lemma, Singleton Bound, Union and Expansion Lemmas -/

/-- A Pauli **stabilizer code** on `n` qubits, specified by an isotropic `𝔽₂`-subspace
`stab ≤ PauliVec n` (the unsigned stabilizer group modulo phases). -/
structure StabilizerCode (n : ℕ) where
  /-- The unsigned stabilizer subspace `S ≤ (𝔽₂)^n × (𝔽₂)^n`. -/
  stab : Submodule (ZMod 2) (PauliVec n)
  /-- All stabilizer elements commute pairwise under `pauliSymp`. -/
  isotropic : ∀ p ∈ stab, ∀ q ∈ stab, pauliSymp p q = 0

/-- Two qubit regions `M₁, M₂` are **decoupled** with respect to a generator set `G` if they are
disjoint and no generator `g ∈ G` intersects both `M₁` and `M₂`. -/
@[expose] def IsDecoupled {n : ℕ} (G : Finset (PauliVec n)) (M₁ M₂ : Finset (Fin n)) : Prop :=
  Disjoint M₁ M₂ ∧ ∀ g ∈ G, Disjoint (pauliSupp g) M₁ ∨ Disjoint (pauliSupp g) M₂

/-- The Pauli weight of any `n`-qubit Pauli vector is at most `n`. -/
theorem pauliVecWeight_le {n : ℕ} (p : PauliVec n) : pauliVecWeight p ≤ n :=
  (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin n)

/-- A Pauli vector supported inside `∅` is zero. -/
theorem pauliVec_eq_zero_of_supp_empty {n : ℕ} {p : PauliVec n} (hp : pauliSupp p ⊆ ∅) :
    p = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_contra hx; exact Finset.notMem_empty i (hp (mem_pauliSupp.mpr (Or.inl hx)))
  · by_contra hz; exact Finset.notMem_empty i (hp (mem_pauliSupp.mpr (Or.inr hz)))

/-- Abstract tripartition dimension bound: if `U, V ≤ PauliVec n`, every element of `V` can be
cleaned off `A` modulo `U`, every element of `V` supported on `B` lies in `U`, and `A ∪ B ∪ R`
covers `Fin n`, then `finrank V ≤ finrank U + 2 * R.card`. -/
theorem finrank_le_finrank_add_two_mul_card_of_clean_cover {n : ℕ}
    {U V : Submodule (ZMod 2) (PauliVec n)} {A B R : Finset (Fin n)}
    (hclean : V ≤ U ⊔ pauliSupportedOn Aᶜ) (hB : V ⊓ pauliSupportedOn B ≤ U)
    (hcov : ∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R) :
    Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) U + 2 * R.card := by
  let P : Submodule (ZMod 2) (PauliVec n) := pauliSupportedOn Aᶜ
  let W : Submodule (ZMod 2) (PauliVec n) := V ⊓ P
  let WU : Submodule (ZMod 2) (PauliVec n) := U ⊓ P
  let VP : Submodule (ZMod 2) (PauliVec n) := V ⊔ P
  let UP : Submodule (ZMod 2) (PauliVec n) := U ⊔ P
  have hsup_le : Module.finrank (ZMod 2) VP ≤ Module.finrank (ZMod 2) UP :=
    Submodule.finrank_mono (sup_le hclean le_sup_right)
  have hmodV : Module.finrank (ZMod 2) VP + Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) P :=
    Submodule.finrank_sup_add_finrank_inf_eq V P
  have hmodU : Module.finrank (ZMod 2) UP + Module.finrank (ZMod 2) WU =
      Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) P :=
    Submodule.finrank_sup_add_finrank_inf_eq U P
  let π : W →ₗ[ZMod 2] PauliVec n := (pauliRestrict R).comp W.subtype
  have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range π) ≤ 2 * R.card := by
    calc Module.finrank (ZMod 2) (LinearMap.range π)
        ≤ Module.finrank (ZMod 2) (pauliSupportedOn R) :=
          Submodule.finrank_mono (by
            rintro _ ⟨⟨q, _⟩, rfl⟩
            exact pauliSupp_pauliRestrict_subset R q)
      _ = 2 * R.card := finrank_pauliSupportedOn R
  have hker_le : Submodule.map W.subtype (LinearMap.ker π) ≤ WU := by
    rintro q ⟨⟨q', hq'W⟩, hq'ker, rfl⟩
    have hq'R : pauliRestrict R q' = 0 := LinearMap.mem_ker.mp hq'ker
    have hq'B : pauliSupp q' ⊆ B := by
      intro i hi
      have hnotA : i ∉ A := Finset.mem_compl.mp (hq'W.2 hi)
      have hnotR : i ∉ R := fun hiR => by
        have hfx : (pauliRestrict R q').fst i = 0 := congrFun (congrArg Prod.fst hq'R) i
        have hfz : (pauliRestrict R q').snd i = 0 := congrFun (congrArg Prod.snd hq'R) i
        simp only [pauliRestrict, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hiR] at hfx hfz
        rcases mem_pauliSupp.mp hi with hx | hz
        · exact hx hfx
        · exact hz hfz
      rcases hcov i with h | h | h
      · exact absurd h hnotA
      · exact h
      · exact absurd h hnotR
    exact ⟨hB ⟨hq'W.1, hq'B⟩, hq'W.2⟩
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker π) ≤ Module.finrank (ZMod 2) WU := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker π)]
    exact Submodule.finrank_mono hker_le
  have hrk := LinearMap.finrank_range_add_finrank_ker π
  omega

/-- Elementary tripartition of `Fin n` into two regions of size at most `m` and a remainder of
size `n - 2 * m`. -/
private theorem exists_tripartition_of_le (n m : ℕ) :
    ∃ A B R : Finset (Fin n), A.card ≤ m ∧ B.card ≤ m ∧ R.card = n - 2 * m ∧
      ∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => i.val < m
  let B : Finset (Fin n) := Finset.univ.filter fun i => m ≤ i.val ∧ i.val < 2 * m
  let R : Finset (Fin n) := Finset.univ.filter fun i => 2 * m ≤ i.val
  have hcard_Ico : ∀ a b : ℕ,
      (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card ≤ b - a := fun a b =>
    (Finset.card_le_card_of_injOn Fin.val
      (fun _ hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)).trans_eq (Nat.card_Ico a b)
  have hA : A.card ≤ m := by
    have heq : A = Finset.univ.filter fun i : Fin n => 0 ≤ i.val ∧ i.val < m := by
      ext i; simp [A]
    simpa [heq] using hcard_Ico 0 m
  have hB : B.card ≤ m := by simpa [B, show 2 * m - m = m by omega] using hcard_Ico m (2 * m)
  have hR : R.card = n - 2 * m := by
    have hinj : Set.InjOn (fun i : Fin n => i.val - 2 * m) (R : Set (Fin n)) :=
      fun i hi j hj hij => by
        dsimp only at hij
        have hiR := (Finset.mem_filter.mp hi).2
        have hjR := (Finset.mem_filter.mp hj).2
        exact Fin.ext (by omega)
    have himg : R.image (fun i : Fin n => i.val - 2 * m) = Finset.range (n - 2 * m) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, R]
      constructor
      · rintro ⟨i, hi, rfl⟩; have := i.isLt; omega
      · intro hx; exact ⟨⟨x + 2 * m, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  exact ⟨A, B, R, hA, hB, hR, fun i => by
    simp only [A, B, R, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩

/-- If `M₁, M₂` are decoupled for a generating set `G` of `V` and `p ∈ V^⊥` is supported on
`M₁ ∪ M₂`, then the coordinate restriction `pauliRestrict M₁ p` also lies in `V^⊥`. -/
private theorem pauliRestrict_mem_sympOrth_of_isDecoupled {n : ℕ} {G : Finset (PauliVec n)}
    {V : Submodule (ZMod 2) (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = V)
    {M₁ M₂ : Finset (Fin n)} (hdec : IsDecoupled G M₁ M₂)
    {p : PauliVec n} (hp : p ∈ sympOrth V) (hpU : pauliSupp p ⊆ M₁ ∪ M₂) :
    pauliRestrict M₁ p ∈ sympOrth V := by
  have hsplit := pauliRestrict_add_eq_of_subset_union hdec.1 hpU
  have h1_supp := pauliSupp_pauliRestrict_subset M₁ p
  have h2_supp := pauliSupp_pauliRestrict_subset M₂ p
  have h1_comm_gen : ∀ g ∈ G, pauliSymp (pauliRestrict M₁ p) g = 0 := fun g hg => by
    rcases hdec.2 g hg with hdisj1 | hdisj2
    · exact pauliSymp_eq_zero_of_disjoint (hdisj1.symm.mono h1_supp le_rfl)
    · have h2g : pauliSymp (pauliRestrict M₂ p) g = 0 :=
        pauliSymp_eq_zero_of_disjoint (hdisj2.symm.mono h2_supp le_rfl)
      have hpg : pauliSymp p g = 0 := hp g (hG ▸ Submodule.subset_span hg)
      rw [← hsplit, pauliSymp_add_left, h2g, add_zero] at hpg
      exact hpg
  intro v hv
  rw [← hG] at hv
  refine Submodule.span_induction (fun g hg => h1_comm_gen g hg) ?_
    (fun u w _ _ hu hw => by rw [pauliSymp_add_right, hu, hw, add_zero])
    (fun c u _ hu => by rw [pauliSymp_smul_right, hu, mul_zero]) hv
  unfold pauliSymp
  exact Finset.sum_eq_zero fun i _ => by
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero]

private theorem isDecoupled_biUnion_right {n : ℕ} {ι : Type*} {G : Finset (PauliVec n)}
    {A : Finset (Fin n)} {t : Finset ι} {R : ι → Finset (Fin n)}
    (hdec : ∀ j ∈ t, IsDecoupled G A (R j)) :
    IsDecoupled G A (t.biUnion R) := by
  refine ⟨Finset.disjoint_left.mpr fun q hqa hqt => ?_, fun g hg => ?_⟩
  · rcases Finset.mem_biUnion.mp hqt with ⟨j, hj, hqj⟩
    exact Finset.disjoint_left.mp (hdec j hj).1 hqa hqj
  · by_cases hga : Disjoint (pauliSupp g) A
    · exact Or.inl hga
    · refine Or.inr (Finset.disjoint_left.mpr fun q hqg hqt => ?_)
      rcases Finset.mem_biUnion.mp hqt with ⟨j, hj, hqj⟩
      rcases (hdec j hj).2 g hg with h1 | h2
      · exact absurd h1 hga
      · exact Finset.disjoint_left.mp h2 hqg hqj

/-- Splitting a cleaning operator `g ∈ span G` into its generators touching `M` and generators
disjoint from `M` localizes `p + gIn` to `(S ∪ B) \ M`, where `B` is the union of supports of
generators in `G` intersecting `M`. -/
private theorem exists_boundary_cleaning_of_span {n : ℕ} {G : Finset (PauliVec n)}
    {V : Submodule (ZMod 2) (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = V)
    {M S : Finset (Fin n)} {p g : PauliVec n}
    (hpMS : pauliSupp p ⊆ M ∪ S) (hg : g ∈ V) (hclean : pauliSupp (p + g) ⊆ Mᶜ) :
    ∃ gIn ∈ V, pauliSupp (p + gIn) ⊆
      (S ∪ (G.filter fun x => ¬ Disjoint (pauliSupp x) M).biUnion pauliSupp) \ M := by
  let Gin : Finset (PauliVec n) := G.filter fun x => ¬ Disjoint (pauliSupp x) M
  let Gout : Finset (PauliVec n) := G.filter fun x => Disjoint (pauliSupp x) M
  have hGsplit : (G : Set (PauliVec n)) = (Gin : Set (PauliVec n)) ∪ (Gout : Set (PauliVec n)) := by
    ext x
    simp only [Gin, Gout, Set.mem_union, Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro hx
      by_cases h : Disjoint (pauliSupp x) M
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hg_sup : g ∈ Submodule.span (ZMod 2) (Gin : Set (PauliVec n)) ⊔
      Submodule.span (ZMod 2) (Gout : Set (PauliVec n)) := by
    rw [← Submodule.span_union, ← hGsplit, hG]; exact hg
  rcases Submodule.mem_sup.mp hg_sup with ⟨gIn, hgIn, gOut, hgOut, rfl⟩
  have hgIn_V : gIn ∈ V := hG ▸ Submodule.span_mono (fun x hx => (Finset.mem_filter.mp hx).1) hgIn
  have hgIn_supp : pauliSupp gIn ⊆ Gin.biUnion pauliSupp := by
    have hmem : gIn ∈ pauliSupportedOn (Gin.biUnion pauliSupp) :=
      Submodule.span_le.mpr (fun x hx => Finset.subset_biUnion_of_mem pauliSupp hx) hgIn
    exact hmem
  have hgOut_supp : pauliSupp gOut ⊆ Mᶜ := by
    have hmem : gOut ∈ pauliSupportedOn Mᶜ :=
      Submodule.span_le.mpr (fun x hx =>
        Finset.subset_compl_iff_disjoint_right.mpr (Finset.mem_filter.mp hx).2) hgOut
    exact hmem
  have hpIn_notM : pauliSupp (p + gIn) ⊆ Mᶜ := by
    have heq : p + gIn = (p + (gIn + gOut)) + gOut := by
      rw [add_assoc p (gIn + gOut) gOut, add_assoc gIn gOut gOut, pauliVec_add_self, add_zero]
    rw [heq]
    exact (pauliSupp_add_subset _ _).trans (Finset.union_subset hclean hgOut_supp)
  refine ⟨gIn, hgIn_V, fun i hi => ?_⟩
  have hnotM : i ∉ M := Finset.mem_compl.mp (hpIn_notM hi)
  refine Finset.mem_sdiff.mpr ⟨?_, hnotM⟩
  rcases Finset.mem_union.mp (pauliSupp_add_subset p gIn hi) with hip | hig
  · rcases Finset.mem_union.mp (hpMS hip) with hiM | hiS
    · exact absurd hiM hnotM
    · exact Finset.mem_union_left _ hiS
  · exact Finset.mem_union_right _ (hgIn_supp hig)

/-- If `U, V ≤ PauliVec n` satisfy `finrank U < finrank V` and every `p ∈ V \ U` has
Pauli weight at least `d`, then `d ≤ n`. -/
theorem pauli_distance_le_n_of_finrank_lt {n d : ℕ}
    {U V : Submodule (ZMod 2) (PauliVec n)}
    (hlt : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) V)
    (hD : ∀ p ∈ V, p ∉ U → d ≤ pauliVecWeight p) : d ≤ n := by
  have hex : ∃ p ∈ V, p ∉ U := by
    by_contra h
    push Not at h
    exact not_le_of_gt hlt (Submodule.finrank_mono (show V ≤ U from fun p hp => h p hp))
  rcases hex with ⟨p, hpV, hpU⟩
  exact (hD p hpV hpU).trans (pauliVecWeight_le p)

/-- Induction lifting a pairwise decoupled union closure property from pairs to arbitrary finite
families of regions. -/
theorem biUnion_of_pairwise_decoupled {n : ℕ} {ι : Type*} {G : Finset (PauliVec n)}
    (P : Finset (Fin n) → Prop) (hEmpty : P ∅)
    (hUnion : ∀ {M₁ M₂ : Finset (Fin n)}, P M₁ → P M₂ → IsDecoupled G M₁ M₂ → P (M₁ ∪ M₂))
    (s : Finset ι) (R : ι → Finset (Fin n))
    (hP : ∀ i ∈ s, P (R i))
    (hdec : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsDecoupled G (R i) (R j)) :
    P (s.biUnion R) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty]
    exact hEmpty
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert]
    exact hUnion (hP a (Finset.mem_insert_self a t))
      (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdec i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij))
      (isDecoupled_biUnion_right fun j hj =>
        hdec a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) fun h => ha (h ▸ hj))

/-- Any qubit region strictly smaller than the minimum Pauli weight of `V \ U` satisfies
`V ⊓ pauliSupportedOn M ≤ U`. -/
theorem pauli_inf_supportedOn_le_of_card_lt {n d : ℕ}
    {U V : Submodule (ZMod 2) (PauliVec n)}
    (hD : ∀ p ∈ V, p ∉ U → d ≤ pauliVecWeight p) {M : Finset (Fin n)} (hM : M.card < d) :
    V ⊓ pauliSupportedOn M ≤ U := by
  intro p ⟨hpV, hpM⟩
  by_contra hnot
  have hwt : d ≤ pauliVecWeight p := hD p hpV hnot
  have hle : pauliVecWeight p ≤ M.card := Finset.card_le_card hpM
  omega

/-- Symplectic duality for cleaning: `S^⊥ ⊓ P(M) ≤ T` iff `T^⊥ ≤ S ⊔ P(Mᶜ)`. -/
theorem sympOrth_inf_pauliSupportedOn_le_iff {n : ℕ}
    (S T : Submodule (ZMod 2) (PauliVec n)) (M : Finset (Fin n)) :
    sympOrth S ⊓ pauliSupportedOn M ≤ T ↔ sympOrth T ≤ S ⊔ pauliSupportedOn Mᶜ := by
  constructor <;> intro h <;> have h' := sympOrth_antitone h
  · rwa [sympOrth_inf, sympOrth_sympOrth, sympOrth_pauliSupportedOn] at h'
  · rwa [sympOrth_sup, sympOrth_sympOrth, sympOrth_pauliSupportedOn, compl_compl] at h'

/-- Witness extraction from `p ∈ S ⊔ pauliSupportedOn Mᶜ`: some `s ∈ S` cleans `p` off `M`. -/
theorem exists_add_pauliSupp_subset_compl_of_mem_sup {n : ℕ}
    {S : Submodule (ZMod 2) (PauliVec n)} {M : Finset (Fin n)} {p : PauliVec n}
    (hmem : p ∈ S ⊔ pauliSupportedOn Mᶜ) :
    ∃ s ∈ S, pauliSupp (p + s) ⊆ Mᶜ := by
  rcases Submodule.mem_sup.mp hmem with ⟨s, hs, q, hq, rfl⟩
  exact ⟨s, hs, by rwa [add_comm s q, pauliVec_add_cancel_right]⟩

/-- Quantum Singleton bound from a small-region correctability property and tripartition bound. -/
theorem quantum_singleton_bound_of_tripartition {n k d : ℕ} {P : Finset (Fin n) → Prop}
    (hk : 0 < k) (hk_le : k ≤ n)
    (hcard : ∀ {M : Finset (Fin n)}, M.card < d → P M)
    (htri : ∀ {A B R : Finset (Fin n)},
      P A → P B → (∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R) → k ≤ R.card) :
    k + 2 * (d - 1) ≤ n := by
  by_cases hd : d ≤ 1
  · omega
  · obtain ⟨A, B, R, hA, hB, hR, hcov⟩ := exists_tripartition_of_le n (d - 1)
    have hkR := htri (hcard (by omega)) (hcard (by omega)) hcov
    omega

/-- Decoupled union lemma for Pauli submodules `U, V` with generating set `G` of `U`. -/
theorem sympOrth_inf_pauliSupportedOn_union_le_of_isDecoupled {n : ℕ} {G : Finset (PauliVec n)}
    {U V : Submodule (ZMod 2) (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = U)
    {M₁ M₂ : Finset (Fin n)} (h₁ : sympOrth U ⊓ pauliSupportedOn M₁ ≤ V)
    (h₂ : sympOrth U ⊓ pauliSupportedOn M₂ ≤ V) (hdec : IsDecoupled G M₁ M₂) :
    sympOrth U ⊓ pauliSupportedOn (M₁ ∪ M₂) ≤ V := by
  intro p ⟨hpU, hpU'⟩
  let p₁ := pauliRestrict M₁ p
  let p₂ := pauliRestrict M₂ p
  have hsplit : p₁ + p₂ = p := pauliRestrict_add_eq_of_subset_union hdec.1 hpU'
  have hp1U : p₁ ∈ sympOrth U := pauliRestrict_mem_sympOrth_of_isDecoupled hG hdec hpU hpU'
  have hp1V : p₁ ∈ V := h₁ ⟨hp1U, pauliSupp_pauliRestrict_subset M₁ p⟩
  have hp2U : p₂ ∈ sympOrth U := by
    have hp2eq : p₂ = p + p₁ := by rw [← hsplit, add_comm p₁ p₂, pauliVec_add_cancel_right]
    rw [hp2eq]
    exact (sympOrth U).add_mem hpU hp1U
  rw [← hsplit]
  exact V.add_mem hp1V (h₂ ⟨hp2U, pauliSupp_pauliRestrict_subset M₂ p⟩)

/-- Local-cleaning expansion step: if `p ∈ V` supported in `M ∪ S` can be cleaned off `M` by
`g ∈ U = span G` and `(S ∪ B) \ M` (where `B` is the union of supports of generators in `G`
touching `M`) has size `< d`, then `p ∈ U`. -/
theorem mem_of_boundary_cleaning_lt {n d : ℕ} {G : Finset (PauliVec n)}
    {U V : Submodule (ZMod 2) (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = U) (hUV : U ≤ V)
    (hD : ∀ p ∈ V, p ∉ U → d ≤ pauliVecWeight p) {M S : Finset (Fin n)}
    (hbd : ((S ∪ (G.filter fun g => ¬ Disjoint (pauliSupp g) M).biUnion pauliSupp) \ M).card < d)
    {p g : PauliVec n} (hpV : p ∈ V) (hpMS : pauliSupp p ⊆ M ∪ S) (hg : g ∈ U)
    (hclean : pauliSupp (p + g) ⊆ Mᶜ) : p ∈ U := by
  obtain ⟨gIn, hgIn, hpIn_bd⟩ := exists_boundary_cleaning_of_span hG hpMS hg hclean
  have hpIn_U : p + gIn ∈ U := by
    by_contra hnot
    have hwt := hD (p + gIn) (V.add_mem hpV (hUV hgIn)) hnot
    have hle : pauliVecWeight (p + gIn) ≤ _ := Finset.card_le_card hpIn_bd
    omega
  rw [← pauliVec_add_cancel_right p gIn]
  exact U.add_mem hpIn_U hgIn

namespace StabilizerCode

variable {n : ℕ}

/-- The symplectic centralizer `C(S) = S^⊥` of Pauli operators commuting with all stabilizers. -/
@[expose] def centralizer (C : StabilizerCode n) : Submodule (ZMod 2) (PauliVec n) :=
  sympOrth C.stab

private lemma stab_le_centralizer (C : StabilizerCode n) : C.stab ≤ C.centralizer :=
  fun p hp q hq => C.isotropic p hp q hq

private lemma finrank_stab_le (C : StabilizerCode n) :
    Module.finrank (ZMod 2) C.stab ≤ n := by
  have hle : Module.finrank (ZMod 2) C.stab ≤ Module.finrank (ZMod 2) C.centralizer :=
    Submodule.finrank_mono C.stab_le_centralizer
  have hsum := finrank_sympOrth_add_finrank C.stab
  change Module.finrank (ZMod 2) C.centralizer + Module.finrank (ZMod 2) C.stab = 2 * n at hsum
  omega

/-- The number of encoded logical qubits `k = n - dim S`. -/
@[expose] noncomputable def logicalDim (C : StabilizerCode n) : ℕ :=
  n - Module.finrank (ZMod 2) C.stab

/-- The centralizer has `𝔽₂`-dimension `finrank C.stab + 2 * C.logicalDim`. -/
theorem finrank_centralizer_eq (C : StabilizerCode n) :
    Module.finrank (ZMod 2) C.centralizer = Module.finrank (ZMod 2) C.stab + 2 * C.logicalDim := by
  have hsum := finrank_sympOrth_add_finrank C.stab
  have hle := C.finrank_stab_le
  change Module.finrank (ZMod 2) C.centralizer + Module.finrank (ZMod 2) C.stab = 2 * n at hsum
  rw [logicalDim]
  omega

/-- The logical dimension is at most the number of physical qubits `n`. -/
theorem logicalDim_le (C : StabilizerCode n) : C.logicalDim ≤ n :=
  Nat.sub_le _ _

/-- `C` has quantum distance at least `d` if every nontrivial logical operator `p ∈ C(S) \ S`
has Pauli weight at least `d`. For a code with no logical qubits the centralizer equals the
stabilizer, so every lower bound holds vacuously. Comparisons with the projector-based
`ErrorCorrection.HasDistance` require at least one logical qubit. -/
@[expose] def HasDistance (C : StabilizerCode n) (d : ℕ) : Prop :=
  ∀ p ∈ C.centralizer, p ∉ C.stab → d ≤ pauliVecWeight p

/-- A qubit region `M` is **correctable** if it supports no nontrivial logical operator, i.e.,
`C(S) ⊓ pauliSupportedOn M ≤ S` ([BravyiTerhal2009, §2]). -/
@[expose] def IsCorrectable (C : StabilizerCode n) (M : Finset (Fin n)) : Prop :=
  C.centralizer ⊓ pauliSupportedOn M ≤ C.stab

/-- Any region of cardinality strictly less than the code distance is correctable. -/
theorem isCorrectable_of_card_lt (C : StabilizerCode n) {d : ℕ} (hD : C.HasDistance d)
    {M : Finset (Fin n)} (hM : M.card < d) : C.IsCorrectable M :=
  pauli_inf_supportedOn_le_of_card_lt hD hM

/-- Subsets of correctable regions are correctable. -/
theorem isCorrectable_mono (C : StabilizerCode n) {M₁ M₂ : Finset (Fin n)}
    (hsub : M₁ ⊆ M₂) (hM₂ : C.IsCorrectable M₂) : C.IsCorrectable M₁ :=
  fun _ ⟨hpC, hp1⟩ => hM₂ ⟨hpC, hp1.trans hsub⟩

/-- The empty region is always correctable. -/
theorem isCorrectable_empty (C : StabilizerCode n) : C.IsCorrectable ∅ := fun _ ⟨_, hp⟩ => by
  rw [pauliVec_eq_zero_of_supp_empty hp]; exact C.stab.zero_mem

/-- **Cleaning Lemma (equivalential form)** ([BravyiTerhal2009, Lemma 1]):
a qubit region `M` is correctable if and only if every operator in `C(S)` decomposes as a
stabilizer plus an operator supported outside `M`. -/
theorem cleaning_lemma_iff (C : StabilizerCode n) (M : Finset (Fin n)) :
    C.IsCorrectable M ↔ C.centralizer ≤ C.stab ⊔ pauliSupportedOn Mᶜ :=
  sympOrth_inf_pauliSupportedOn_le_iff C.stab C.stab M

/-- **Cleaning Lemma** ([BravyiTerhal2009, Lemma 1]):
if `M` is correctable, then every logical operator `p ∈ C(S)` has an equivalent representative
`p + s` (`s ∈ S`) supported completely outside `M`. -/
theorem cleaning_lemma (C : StabilizerCode n) {M : Finset (Fin n)} (hM : C.IsCorrectable M)
    {p : PauliVec n} (hp : p ∈ C.centralizer) :
    ∃ s ∈ C.stab, pauliSupp (p + s) ⊆ Mᶜ :=
  exists_add_pauliSupp_subset_compl_of_mem_sup ((C.cleaning_lemma_iff M).mp hM hp)

/-- **Correctable-Pair Dimension Bound** (stabilizer specialization of the tripartition bound in
[BravyiPoulinTerhal2010], derived via `cleaning_lemma`):
if the qubit set `Fin n` is covered by `A ∪ B ∪ R` with both `A` and `B` correctable, then
`C.logicalDim ≤ R.card`. -/
theorem logicalDim_le_card_of_correctable_pair (C : StabilizerCode n)
    {A B R : Finset (Fin n)} (hA : C.IsCorrectable A) (hB : C.IsCorrectable B)
    (hcov : ∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R) :
    C.logicalDim ≤ R.card := by
  have hbound := finrank_le_finrank_add_two_mul_card_of_clean_cover
    ((C.cleaning_lemma_iff A).mp hA) hB hcov
  have hdim := C.finrank_centralizer_eq
  omega

/-- If `0 < C.logicalDim` and `C.HasDistance d`, then `d ≤ n`. -/
theorem distance_le_n (C : StabilizerCode n) {d : ℕ}
    (hk : 0 < C.logicalDim) (hD : C.HasDistance d) : d ≤ n :=
  pauli_distance_le_n_of_finrank_lt
    (by have := C.finrank_centralizer_eq; omega) hD

/-- **Stabilizer Quantum Singleton Bound**:
for any Pauli stabilizer code on `n` qubits with `k = logicalDim > 0` and distance at least `d`,
`k + 2 * (d - 1) ≤ n`. -/
theorem quantum_singleton_bound (C : StabilizerCode n) {d : ℕ}
    (hk : 0 < C.logicalDim) (hD : C.HasDistance d) :
    C.logicalDim + 2 * (d - 1) ≤ n :=
  quantum_singleton_bound_of_tripartition hk C.logicalDim_le
    (fun hM => C.isCorrectable_of_card_lt hD hM)
    (fun hA hB hcov => C.logicalDim_le_card_of_correctable_pair hA hB hcov)

/-- **Union Lemma (two regions)** ([BravyiPoulinTerhal2010, Lemma 2]):
if `M₁` and `M₂` are correctable and decoupled with respect to a generating set `G` of `C.stab`,
then `M₁ ∪ M₂` is correctable. -/
theorem isCorrectable_union_of_decoupled (C : StabilizerCode n) {G : Finset (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = C.stab)
    {M₁ M₂ : Finset (Fin n)} (h₁ : C.IsCorrectable M₁) (h₂ : C.IsCorrectable M₂)
    (hdec : IsDecoupled G M₁ M₂) :
    C.IsCorrectable (M₁ ∪ M₂) :=
  sympOrth_inf_pauliSupportedOn_union_le_of_isDecoupled hG h₁ h₂ hdec

/-- **Union Lemma (finite family)** ([BravyiPoulinTerhal2010, Lemma 2]):
the union of any finite family of pairwise decoupled correctable regions is correctable. -/
theorem isCorrectable_biUnion_of_pairwise_decoupled {ι : Type*}
    (C : StabilizerCode n) {G : Finset (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = C.stab)
    (s : Finset ι) (R : ι → Finset (Fin n))
    (hcorr : ∀ i ∈ s, C.IsCorrectable (R i))
    (hdec : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsDecoupled G (R i) (R j)) :
    C.IsCorrectable (s.biUnion R) :=
  biUnion_of_pairwise_decoupled C.IsCorrectable C.isCorrectable_empty
    (fun h₁ h₂ hd => C.isCorrectable_union_of_decoupled hG h₁ h₂ hd) s R hcorr hdec

/-- **Abstract Local-Cleaning Expansion Lemma** (stabilizer-code expansion step derived from
`cleaning_lemma`, supporting the hypercube-correctability argument of [BravyiPoulinTerhal2010]):
if `M` is correctable and `(S ∪ B) \ M` (i.e., `S \ M` together with the exterior
generator-boundary of `M`) has cardinality strictly less than `d`, then `M ∪ S` is correctable. -/
theorem isCorrectable_union_of_boundary_lt (C : StabilizerCode n) {G : Finset (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = C.stab)
    {d : ℕ} (hD : C.HasDistance d) {M S : Finset (Fin n)}
    (hM : C.IsCorrectable M)
    (hbd : ((S ∪ (G.filter fun g => ¬ Disjoint (pauliSupp g) M).biUnion pauliSupp) \ M).card < d) :
    C.IsCorrectable (M ∪ S) := by
  intro p ⟨hpC, hpMS⟩
  obtain ⟨s, hs, hclean⟩ := C.cleaning_lemma hM hpC
  exact mem_of_boundary_cleaning_lt hG C.stab_le_centralizer hD hbd hpC hpMS hs hclean

end StabilizerCode

/-! ### 3. Bridge from binary `CSSCode` to `StabilizerCode` -/

namespace CSSCode

open Cslib.BitString

variable {n mX mZ : ℕ}

private lemma pauliSymp_toZModSpace (a b a' b' : Fin n → Bool) :
    pauliSymp (toZModSpace (Fin n) a, toZModSpace (Fin n) b)
      (toZModSpace (Fin n) a', toZModSpace (Fin n) b') =
      bitEquiv.symm (a ⬝ᵥ b' + b ⬝ᵥ a') := by
  have hsum : pauliSymp (toZModSpace (Fin n) a, toZModSpace (Fin n) b)
      (toZModSpace (Fin n) a', toZModSpace (Fin n) b') =
      (toZModSpace (Fin n) a ⬝ᵥ toZModSpace (Fin n) b') +
      (toZModSpace (Fin n) b ⬝ᵥ toZModSpace (Fin n) a') := by
    unfold pauliSymp dotProduct
    rw [Finset.sum_add_distrib]
  rw [hsum, toZModSpace_dotProduct, toZModSpace_dotProduct, map_add]

private lemma pauliSupp_toZModSpace_X (a : Fin n → Bool) :
    pauliSupp (toZModSpace (Fin n) a, (0 : Fin n → ZMod 2)) =
      Finset.univ.filter fun i => a i = true := by
  ext i
  simp only [mem_pauliSupp, Pi.zero_apply, ne_eq, not_true_eq_false, or_false, Finset.mem_filter,
    Finset.mem_univ, true_and, toZModSpace_apply]
  cases a i <;> decide

private lemma pauliSupp_toZModSpace_Z (b : Fin n → Bool) :
    pauliSupp ((0 : Fin n → ZMod 2), toZModSpace (Fin n) b) =
      Finset.univ.filter fun i => b i = true := by
  ext i
  simp only [mem_pauliSupp, Pi.zero_apply, ne_eq, not_true_eq_false, false_or, Finset.mem_filter,
    Finset.mem_univ, true_and, toZModSpace_apply]
  cases b i <;> decide

/-- The finite set of `X`- and `Z`-check Pauli generators of a CSS code. -/
@[expose] def pauliGenerators (C : CSSCode n mX mZ) : Finset (PauliVec n) :=
  (Finset.univ.image fun i : Fin mX => (toZModSpace (Fin n) (C.hx i), (0 : Fin n → ZMod 2))) ∪
  (Finset.univ.image fun j : Fin mZ => ((0 : Fin n → ZMod 2), toZModSpace (Fin n) (C.hz j)))

/-- The Pauli stabilizer code induced by a binary CSS code `C`:
`stab = {(x, z) | (toZModSpace (Fin n)).symm x ∈ C.stabX ∧ (toZModSpace (Fin n)).symm z ∈ C.stabZ}`.
-/
@[expose] def toStabilizerCode (C : CSSCode n mX mZ) : StabilizerCode n where
  stab :=
    (submoduleZModIso (Fin n) C.stabX).prod (submoduleZModIso (Fin n) C.stabZ)
  isotropic p hp q hq := by
    have hp1 : (toZModSpace (Fin n)).symm p.fst ∈ C.stabX := mem_submoduleZModIso.mp hp.1
    have hp2 : (toZModSpace (Fin n)).symm p.snd ∈ C.stabZ := mem_submoduleZModIso.mp hp.2
    have hq1 : (toZModSpace (Fin n)).symm q.fst ∈ C.stabX := mem_submoduleZModIso.mp hq.1
    have hq2 : (toZModSpace (Fin n)).symm q.snd ∈ C.stabZ := mem_submoduleZModIso.mp hq.2
    have hp' : p = (toZModSpace (Fin n) ((toZModSpace (Fin n)).symm p.fst),
        toZModSpace (Fin n) ((toZModSpace (Fin n)).symm p.snd)) :=
      Prod.ext ((toZModSpace (Fin n)).apply_symm_apply p.fst).symm
        ((toZModSpace (Fin n)).apply_symm_apply p.snd).symm
    have hq' : q = (toZModSpace (Fin n) ((toZModSpace (Fin n)).symm q.fst),
        toZModSpace (Fin n) ((toZModSpace (Fin n)).symm q.snd)) :=
      Prod.ext ((toZModSpace (Fin n)).apply_symm_apply q.fst).symm
        ((toZModSpace (Fin n)).apply_symm_apply q.snd).symm
    rw [hp', hq', pauliSymp_toZModSpace]
    have h1 : (toZModSpace (Fin n)).symm p.fst ⬝ᵥ (toZModSpace (Fin n)).symm q.snd = false :=
      Cslib.BitString.mem_orthogonal.mp hq2 _ (C.stabX_le_codeZ hp1)
    have h2 : (toZModSpace (Fin n)).symm p.snd ⬝ᵥ (toZModSpace (Fin n)).symm q.fst = false := by
      rw [dotProduct_comm]
      exact Cslib.BitString.mem_orthogonal.mp hp2 _ (C.stabX_le_codeZ hq1)
    rw [h1, h2]
    rfl

/-- Membership in `C.toStabilizerCode.stab`. -/
theorem mem_toStabilizerCode_stab (C : CSSCode n mX mZ) (p : PauliVec n) :
    p ∈ C.toStabilizerCode.stab ↔
      (toZModSpace (Fin n)).symm p.fst ∈ C.stabX ∧ (toZModSpace (Fin n)).symm p.snd ∈ C.stabZ := by
  change (p.fst ∈ submoduleZModIso (Fin n) C.stabX ∧
      p.snd ∈ submoduleZModIso (Fin n) C.stabZ) ↔ _
  rw [mem_submoduleZModIso, mem_submoduleZModIso]

/-- Membership in `C.toStabilizerCode.centralizer`. -/
theorem mem_toStabilizerCode_centralizer (C : CSSCode n mX mZ) (p : PauliVec n) :
    p ∈ C.toStabilizerCode.centralizer ↔
      (toZModSpace (Fin n)).symm p.fst ∈ C.codeZ ∧ (toZModSpace (Fin n)).symm p.snd ∈ C.codeX := by
  have hp' : p = (toZModSpace (Fin n) ((toZModSpace (Fin n)).symm p.fst),
      toZModSpace (Fin n) ((toZModSpace (Fin n)).symm p.snd)) :=
    Prod.ext ((toZModSpace (Fin n)).apply_symm_apply p.fst).symm
      ((toZModSpace (Fin n)).apply_symm_apply p.snd).symm
  constructor
  · intro hp
    constructor
    · rw [codeZ, Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct]
      intro j
      have h0 := hp ((0 : Fin n → ZMod 2), toZModSpace (Fin n) (C.hz j))
        ((C.mem_toStabilizerCode_stab _).mpr
          ⟨by simpa only [map_zero] using C.stabX.zero_mem,
           by simpa only [LinearEquiv.symm_apply_apply] using C.hz_row_mem_stabZ j⟩)
      rw [hp', ← map_zero (toZModSpace (Fin n)), pauliSymp_toZModSpace, dotProduct_zero,
        add_zero] at h0
      rw [dotProduct_comm]
      exact bitEquiv.symm.injective (h0.trans bitEquiv_symm_false.symm)
    · rw [codeX, Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct]
      intro i
      have h0 := hp (toZModSpace (Fin n) (C.hx i), (0 : Fin n → ZMod 2))
        ((C.mem_toStabilizerCode_stab _).mpr
          ⟨by simpa only [LinearEquiv.symm_apply_apply] using C.hx_row_mem_stabX i,
           by simpa only [map_zero] using C.stabZ.zero_mem⟩)
      rw [hp', ← map_zero (toZModSpace (Fin n)), pauliSymp_toZModSpace, dotProduct_zero,
        zero_add] at h0
      rw [dotProduct_comm]
      exact bitEquiv.symm.injective (h0.trans bitEquiv_symm_false.symm)
  · rintro ⟨hpZ, hpX⟩ q hq
    rcases (C.mem_toStabilizerCode_stab q).mp hq with ⟨hq1, hq2⟩
    have hq' : q = (toZModSpace (Fin n) ((toZModSpace (Fin n)).symm q.fst),
        toZModSpace (Fin n) ((toZModSpace (Fin n)).symm q.snd)) :=
      Prod.ext ((toZModSpace (Fin n)).apply_symm_apply q.fst).symm
        ((toZModSpace (Fin n)).apply_symm_apply q.snd).symm
    rw [hp', hq', pauliSymp_toZModSpace]
    have h1 : (toZModSpace (Fin n)).symm p.fst ⬝ᵥ (toZModSpace (Fin n)).symm q.snd = false :=
      Cslib.BitString.mem_orthogonal.mp hq2 _ hpZ
    have h2 : (toZModSpace (Fin n)).symm p.snd ⬝ᵥ (toZModSpace (Fin n)).symm q.fst = false :=
      Cslib.BitString.mem_orthogonal.mp hq1 _ hpX
    rw [h1, h2]
    rfl

private lemma toZModSpace_transpose_mulVec {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (u : Fin m → Bool) :
    toZModSpace (Fin n) (H.transpose *ᵥ u) =
      ∑ i : Fin m, bitEquiv.symm (u i) • toZModSpace (Fin n) (H i) := by
  have hmul : H.transpose *ᵥ u = ∑ i : Fin m, u i • H i := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Bool.mul_eq_and]
    exact Finset.sum_congr rfl fun i _ => Bool.and_comm _ _
  rw [hmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smulₛₗ (toZModSpace (Fin n)) (u i) (H i)

/-- `C.pauliGenerators` generates `C.toStabilizerCode.stab`. -/
theorem toStabilizerCode_span_generators (C : CSSCode n mX mZ) :
    Submodule.span (ZMod 2) (C.pauliGenerators : Set (PauliVec n)) = C.toStabilizerCode.stab := by
  apply le_antisymm
  · refine Submodule.span_le.mpr fun g hg => ?_
    rw [SetLike.mem_coe, C.mem_toStabilizerCode_stab]
    rcases Finset.mem_union.mp hg with hX | hZ
    · rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩
      exact ⟨by simpa only [LinearEquiv.symm_apply_apply] using C.hx_row_mem_stabX i,
        by simpa only [map_zero] using C.stabZ.zero_mem⟩
    · rcases Finset.mem_image.mp hZ with ⟨j, _, rfl⟩
      exact ⟨by simpa only [map_zero] using C.stabX.zero_mem,
        by simpa only [LinearEquiv.symm_apply_apply] using C.hz_row_mem_stabZ j⟩
  · intro p hp
    rcases (C.mem_toStabilizerCode_stab p).mp hp with ⟨hpX, hpZ⟩
    rw [CSSCode.stabX, CSSCode.codeX, Cslib.Code.orthogonal_parityCheckCode_bool] at hpX
    rw [CSSCode.stabZ, CSSCode.codeZ, Cslib.Code.orthogonal_parityCheckCode_bool] at hpZ
    rcases hpX with ⟨u, hu⟩
    rcases hpZ with ⟨v, hv⟩
    have hpX_eq : (p.fst, (0 : Fin n → ZMod 2)) =
        ∑ i : Fin mX, bitEquiv.symm (u i) •
          (toZModSpace (Fin n) (C.hx i), (0 : Fin n → ZMod 2)) := by
      refine Prod.ext ?_ (by simp only [Prod.snd_sum, Prod.smul_snd, smul_zero,
        Finset.sum_const_zero])
      rw [Prod.fst_sum, ← (toZModSpace (Fin n)).apply_symm_apply p.fst, ← hu,
        Matrix.mulVecLin_apply, toZModSpace_transpose_mulVec]
      rfl
    have hpZ_eq : ((0 : Fin n → ZMod 2), p.snd) =
        ∑ j : Fin mZ, bitEquiv.symm (v j) •
          ((0 : Fin n → ZMod 2), toZModSpace (Fin n) (C.hz j)) := by
      refine Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero]) ?_
      rw [Prod.snd_sum, ← (toZModSpace (Fin n)).apply_symm_apply p.snd, ← hv,
        Matrix.mulVecLin_apply, toZModSpace_transpose_mulVec]
      rfl
    have hsplit : p = (p.fst, (0 : Fin n → ZMod 2)) + ((0 : Fin n → ZMod 2), p.snd) :=
      Prod.ext (by simp only [Prod.fst_add, add_zero]) (by simp only [Prod.snd_add, zero_add])
    rw [hsplit, hpX_eq, hpZ_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      (Submodule.sum_mem _ fun j _ => ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

/-- The induced stabilizer code has the same logical dimension as the CSS code. -/
theorem toStabilizerCode_logicalDim (C : CSSCode n mX mZ) :
    C.toStabilizerCode.logicalDim = C.logicalDim := by
  let e : C.toStabilizerCode.stab ≃ₗ[ZMod 2]
      (submoduleZModIso (Fin n) C.stabX) × (submoduleZModIso (Fin n) C.stabZ) :=
    { toFun := fun p => (⟨p.val.fst, p.property.1⟩, ⟨p.val.snd, p.property.2⟩)
      invFun := fun q => ⟨(q.fst.val, q.snd.val), ⟨q.fst.property, q.snd.property⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdim_stab : Module.finrank (ZMod 2) C.toStabilizerCode.stab =
      Module.finrank Bool C.stabX + Module.finrank Bool C.stabZ := by
    rw [e.finrank_eq, Module.finrank_prod, finrank_submoduleZModIso, finrank_submoduleZModIso]
  have hZ := C.finrank_stabZ_add_codeZ
  have hle := C.finrank_stabX_le_codeZ
  rw [StabilizerCode.logicalDim, CSSCode.logicalDim, hdim_stab]
  omega

/-- Distance equivalence: `C.toStabilizerCode` has distance `≥ d` iff `C` has both `Z`-distance
and `X`-distance `≥ d`. -/
theorem toStabilizerCode_hasDistance_iff (C : CSSCode n mX mZ) (d : ℕ) :
    C.toStabilizerCode.HasDistance d ↔ C.HasDistanceZ d ∧ C.HasDistanceX d := by
  constructor
  · intro hD
    refine ⟨fun z hz hn => ?_, fun x hx hn => ?_⟩
    · have hpC : (toZModSpace (Fin n) z, (0 : Fin n → ZMod 2)) ∈ C.toStabilizerCode.centralizer :=
        (C.mem_toStabilizerCode_centralizer _).mpr
          ⟨by simpa only [LinearEquiv.symm_apply_apply] using hz,
           by simpa only [map_zero] using C.codeX.zero_mem⟩
      have hpS : (toZModSpace (Fin n) z, (0 : Fin n → ZMod 2)) ∉ C.toStabilizerCode.stab :=
        fun h => hn (by
          simpa only [LinearEquiv.symm_apply_apply] using ((C.mem_toStabilizerCode_stab _).mp h).1)
      simpa only [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight, pauliVecWeight,
        pauliSupp_toZModSpace_X] using hD _ hpC hpS
    · have hpC : ((0 : Fin n → ZMod 2), toZModSpace (Fin n) x) ∈ C.toStabilizerCode.centralizer :=
        (C.mem_toStabilizerCode_centralizer _).mpr
          ⟨by simpa only [map_zero] using C.codeZ.zero_mem,
           by simpa only [LinearEquiv.symm_apply_apply] using hx⟩
      have hpS : ((0 : Fin n → ZMod 2), toZModSpace (Fin n) x) ∉ C.toStabilizerCode.stab :=
        fun h => hn (by
          simpa only [LinearEquiv.symm_apply_apply] using ((C.mem_toStabilizerCode_stab _).mp h).2)
      simpa only [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight, pauliVecWeight,
        pauliSupp_toZModSpace_Z] using hD _ hpC hpS
  · rintro ⟨hDZ, hDX⟩ p hpC hpS
    rcases (C.mem_toStabilizerCode_centralizer p).mp hpC with ⟨hpZ, hpX⟩
    have hle_wt {v : Fin n → ZMod 2} (hv : ∀ i, v i ≠ 0 → i ∈ pauliSupp p) :
        hammingNorm ((toZModSpace (Fin n)).symm v) ≤ pauliVecWeight p := by
      rw [← Cslib.BitString.weight_eq_hammingNorm]
      refine Finset.card_le_card fun i hi => hv i ?_
      rw [Finset.mem_filter] at hi
      rw [toZModSpace_symm_apply] at hi
      intro h0
      rw [h0] at hi
      exact Bool.false_ne_true hi.2
    by_cases h1 : (toZModSpace (Fin n)).symm p.fst ∈ C.stabX
    · have h2 : (toZModSpace (Fin n)).symm p.snd ∉ C.stabZ := fun h2 =>
        hpS ((C.mem_toStabilizerCode_stab p).mpr ⟨h1, h2⟩)
      exact (hDX ((toZModSpace (Fin n)).symm p.snd) hpX h2).trans
        (hle_wt fun _ h => mem_pauliSupp.mpr (Or.inr h))
    · exact (hDZ ((toZModSpace (Fin n)).symm p.fst) hpZ h1).trans
        (hle_wt fun _ h => mem_pauliSupp.mpr (Or.inl h))

end CSSCode

end Cslib.Quantum
