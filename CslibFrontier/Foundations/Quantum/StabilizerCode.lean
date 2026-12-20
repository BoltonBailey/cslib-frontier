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
  have hker : LinearMap.ker Ψ = sympOrth V := by
    ext p
    simp [Ψ, LinearMap.ext_iff, pauliSympToDual]
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.dualMap_surjective_iff.mpr V.injective_subtype).comp (pauliSympToDual_bijective n).2
  rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, Subspace.dual_finrank_eq, hker,
    finrank_pauliVec] at hrk
  omega

/-- Double symplectic complement is the identity: `(V^⊥)^⊥ = V`. -/
theorem sympOrth_sympOrth {n : ℕ} (V : Submodule (ZMod 2) (PauliVec n)) :
    sympOrth (sympOrth V) = V := by
  have h1 := finrank_sympOrth_add_finrank V
  have h2 := finrank_sympOrth_add_finrank (sympOrth V)
  exact (Submodule.eq_of_le_of_finrank_eq
    (fun _ hp q hq => pauliSymp_comm _ _ ▸ hq _ hp) (by omega)).symm

/-- Symplectic complement turns joins into meets: `(U ⊔ V)^⊥ = U^⊥ ⊓ V^⊥`. -/
theorem sympOrth_sup {n : ℕ} (U V : Submodule (ZMod 2) (PauliVec n)) :
    sympOrth (U ⊔ V) = sympOrth U ⊓ sympOrth V := by
  refine le_antisymm (le_inf (sympOrth_antitone le_sup_left) (sympOrth_antitone le_sup_right))
    fun p ⟨hpU, hpV⟩ q hq => ?_
  rcases Submodule.mem_sup.mp hq with ⟨u, hu, v, hv, rfl⟩
  rw [pauliSymp_add_right, hpU u hu, hpV v hv, add_zero]

/-- Symplectic complement turns meets into joins: `(U ⊓ V)^⊥ = U^⊥ ⊔ V^⊥`. -/
theorem sympOrth_inf {n : ℕ} (U V : Submodule (ZMod 2) (PauliVec n)) :
    sympOrth (U ⊓ V) = sympOrth U ⊔ sympOrth V := by
  rw [← sympOrth_sympOrth (sympOrth U ⊔ sympOrth V), sympOrth_sup, sympOrth_sympOrth,
    sympOrth_sympOrth]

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
  simp

/-- Support subadditivity: `supp(p + q) ⊆ supp(p) ∪ supp(q)`. -/
theorem pauliSupp_add_subset {n : ℕ} (p q : PauliVec n) :
    pauliSupp (p + q) ⊆ pauliSupp p ∪ pauliSupp q := by
  intro i hi
  simp only [Finset.mem_union, mem_pauliSupp, Prod.fst_add, Prod.snd_add, Pi.add_apply] at hi ⊢
  generalize p.fst i = a, p.snd i = b, q.fst i = c, q.snd i = d at hi ⊢
  decide +revert

/-- Pauli vectors with disjoint qubit supports commute symplectically. -/
theorem pauliSymp_eq_zero_of_disjoint {n : ℕ} {p q : PauliVec n}
    (hdisj : Disjoint (pauliSupp p) (pauliSupp q)) : pauliSymp p q = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hnot : i ∈ pauliSupp p → i ∉ pauliSupp q := fun h => Finset.disjoint_left.mp hdisj h
  simp only [mem_pauliSupp] at hnot
  generalize p.fst i = a, p.snd i = b, q.fst i = c, q.snd i = d at hnot ⊢
  decide +revert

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

@[local simp] private theorem pauliRestrict_fst {n : ℕ} (M : Finset (Fin n)) (p : PauliVec n)
    (i : Fin n) : (pauliRestrict M p).fst i = if i ∈ M then p.fst i else 0 := rfl

@[local simp] private theorem pauliRestrict_snd {n : ℕ} (M : Finset (Fin n)) (p : PauliVec n)
    (i : Fin n) : (pauliRestrict M p).snd i = if i ∈ M then p.snd i else 0 := rfl

/-- The support of `pauliRestrict M p` is contained in `M`. -/
theorem pauliSupp_pauliRestrict_subset {n : ℕ} (M : Finset (Fin n)) (p : PauliVec n) :
    pauliSupp (pauliRestrict M p) ⊆ M := by
  intro i hi
  by_contra hnot
  simp [hnot] at hi

/-- Splitting a Pauli vector supported on a disjoint union `M₁ ∪ M₂` via `pauliRestrict`. -/
theorem pauliRestrict_add_eq_of_subset_union {n : ℕ} {M₁ M₂ : Finset (Fin n)}
    (hdisj : Disjoint M₁ M₂) {p : PauliVec n} (hsupp : pauliSupp p ⊆ M₁ ∪ M₂) :
    pauliRestrict M₁ p + pauliRestrict M₂ p = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · by_cases h1 : i ∈ M₁
    · simp [h1, Finset.disjoint_left.mp hdisj h1]
    · by_cases h2 : i ∈ M₂
      · simp [h1, h2]
      · have hnot : i ∉ pauliSupp p := fun h => (Finset.mem_union.mp (hsupp h)).elim h1 h2
        simp_all

/-- The `𝔽₂`-dimension of `pauliSupportedOn M` is `2 * M.card`. -/
theorem finrank_pauliSupportedOn {n : ℕ} (M : Finset (Fin n)) :
    Module.finrank (ZMod 2) (pauliSupportedOn M) = 2 * M.card := by
  let e : pauliSupportedOn M ≃ₗ[ZMod 2] (M → ZMod 2) × (M → ZMod 2) :=
    { toFun p := (fun i => p.val.fst i, fun i => p.val.snd i)
      invFun q := ⟨(fun i => if hi : i ∈ M then q.fst ⟨i, hi⟩ else 0,
          fun i => if hi : i ∈ M then q.snd ⟨i, hi⟩ else 0),
        fun i hi => of_not_not fun hnot => by simp [hnot] at hi⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv := fun ⟨p, hp⟩ => by
        refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
        · dsimp only
          split_ifs with hi
          · rfl
          · have : i ∉ pauliSupp p := fun h => hi (hp h)
            simp_all
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => dite_eq_left i.property)
        (funext fun i => dite_eq_left i.property) }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_coe]
  ring

/-- The symplectic complement of `pauliSupportedOn M` is `pauliSupportedOn Mᶜ`. -/
theorem sympOrth_pauliSupportedOn {n : ℕ} (M : Finset (Fin n)) :
    sympOrth (pauliSupportedOn M) = pauliSupportedOn Mᶜ := by
  refine le_antisymm (fun p hp i hi => Finset.mem_compl.mpr fun hiM => ?_)
    (fun _ hp _ hq => pauliSymp_eq_zero_of_disjoint (disjoint_compl_left.mono hp hq))
  rcases mem_pauliSupp.mp hi with hx | hz
  · refine hx ?_
    simpa only [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_single, dotProduct_zero,
      mul_one, add_zero] using hp (0, Pi.single i 1) fun j hj => by
        by_contra h
        simp [Pi.single_eq_of_ne (show j ≠ i from fun e => h (e ▸ hiM))] at hj
  · refine hz ?_
    simpa only [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_single, dotProduct_zero,
      mul_one, zero_add] using hp (Pi.single i 1, 0) fun j hj => by
        by_contra h
        simp [Pi.single_eq_of_ne (show j ≠ i from fun e => h (e ▸ hiM))] at hj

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
    p = 0 :=
  Prod.ext
    (funext fun i => of_not_not fun hx => notMem_empty i (hp (mem_pauliSupp.mpr (Or.inl hx))))
    (funext fun i => of_not_not fun hz => notMem_empty i (hp (mem_pauliSupp.mpr (Or.inr hz))))

/-- Abstract tripartition dimension bound: if `U, V ≤ PauliVec n`, every element of `V` can be
cleaned off `A` modulo `U`, every element of `V` supported on `B` lies in `U`, and `A ∪ B ∪ R`
covers `Fin n`, then `finrank V ≤ finrank U + 2 * R.card`. -/
theorem finrank_le_finrank_add_two_mul_card_of_clean_cover {n : ℕ}
    {U V : Submodule (ZMod 2) (PauliVec n)} {A B R : Finset (Fin n)}
    (hclean : V ≤ U ⊔ pauliSupportedOn Aᶜ) (hB : V ⊓ pauliSupportedOn B ≤ U)
    (hcov : ∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R) :
    Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) U + 2 * R.card := by
  let P := pauliSupportedOn Aᶜ
  let W := V ⊓ P
  let π : W →ₗ[ZMod 2] PauliVec n := (pauliRestrict R).comp W.subtype
  have hsup : Module.finrank (ZMod 2) ↥(V ⊔ P) ≤ Module.finrank (ZMod 2) ↥(U ⊔ P) :=
    Submodule.finrank_mono (sup_le hclean le_sup_right)
  have hmodV := Submodule.finrank_sup_add_finrank_inf_eq V P
  have hmodU := Submodule.finrank_sup_add_finrank_inf_eq U P
  have hrange : Module.finrank (ZMod 2) (LinearMap.range π) ≤ 2 * R.card :=
    (Submodule.finrank_mono (show LinearMap.range π ≤ pauliSupportedOn R from
      fun _ ⟨⟨q, _⟩, h⟩ => h ▸ pauliSupp_pauliRestrict_subset R q)).trans_eq
      (finrank_pauliSupportedOn R)
  have hker : Module.finrank (ZMod 2) (LinearMap.ker π) ≤ Module.finrank (ZMod 2) ↥(U ⊓ P) := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker π)]
    refine Submodule.finrank_mono (show Submodule.map W.subtype (LinearMap.ker π) ≤ U ⊓ P from
      fun _ ⟨⟨q', hq'W⟩, hq'ker, hq⟩ => hq ▸ ⟨hB ⟨hq'W.1, fun i hi => ?_⟩, hq'W.2⟩)
    have hnotR : i ∉ R := fun hiR =>
      Finset.notMem_empty i (pauliSupp_zero ▸
        (LinearMap.mem_ker.mp hq'ker : pauliRestrict R q' = 0) ▸
        (by simpa [hiR] using hi : i ∈ pauliSupp (pauliRestrict R q')))
    exact (hcov i).elim (absurd · (Finset.mem_compl.mp (hq'W.2 hi))) (·.elim id (absurd · hnotR))
  have hrk : Module.finrank (ZMod 2) (LinearMap.range π) +
      Module.finrank (ZMod 2) (LinearMap.ker π) = Module.finrank (ZMod 2) ↥(V ⊓ P) :=
    LinearMap.finrank_range_add_finrank_ker π
  omega

/-- Elementary tripartition of `Fin n` into two regions of size at most `m` and a remainder of
size `n - 2 * m`. -/
private theorem exists_tripartition_of_le (n m : ℕ) :
    ∃ A B R : Finset (Fin n), A.card ≤ m ∧ B.card ≤ m ∧ R.card = n - 2 * m ∧
      ∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R := by
  have hcard (a b : ℕ) :
      (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card = min n b - a := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, show
        (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).image Fin.val =
          Finset.Ico a (min n b) by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨i, h, hx⟩ => hx ▸ ⟨h.1, lt_min i.isLt h.2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨x, (lt_min_iff.mp h2).1⟩, ⟨h1, (lt_min_iff.mp h2).2⟩, rfl⟩⟩,
      Nat.card_Ico]
  exact ⟨_, _, _, (hcard 0 m).trans_le (by omega), (hcard m (2 * m)).trans_le (by omega),
    (hcard (2 * m) n).trans (by omega), fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega⟩

/-- If `M₁, M₂` are decoupled for a generating set `G` of `V` and `p ∈ V^⊥` is supported on
`M₁ ∪ M₂`, then the coordinate restriction `pauliRestrict M₁ p` also lies in `V^⊥`. -/
private theorem pauliRestrict_mem_sympOrth_of_isDecoupled {n : ℕ} {G : Finset (PauliVec n)}
    {V : Submodule (ZMod 2) (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = V)
    {M₁ M₂ : Finset (Fin n)} (hdec : IsDecoupled G M₁ M₂)
    {p : PauliVec n} (hp : p ∈ sympOrth V) (hpU : pauliSupp p ⊆ M₁ ∪ M₂) :
    pauliRestrict M₁ p ∈ sympOrth V := by
  have hsplit := pauliRestrict_add_eq_of_subset_union hdec.1 hpU
  intro v hv
  rw [← hG] at hv
  refine Submodule.span_induction (fun g hg => ?_) (pauliSymp_zero_right _)
    (fun _ _ _ _ hu hw => by rw [pauliSymp_add_right, hu, hw, add_zero])
    (fun _ _ _ hu => by rw [pauliSymp_smul_right, hu, mul_zero]) hv
  rcases hdec.2 g hg with h1 | h2
  · exact pauliSymp_eq_zero_of_disjoint (h1.symm.mono (pauliSupp_pauliRestrict_subset M₁ p) le_rfl)
  · have h2g := pauliSymp_eq_zero_of_disjoint
      (h2.symm.mono (pauliSupp_pauliRestrict_subset M₂ p) le_rfl)
    have hpg := hp g (hG ▸ Submodule.subset_span hg)
    rwa [← hsplit, pauliSymp_add_left, h2g, add_zero] at hpg

private theorem isDecoupled_biUnion_right {n : ℕ} {ι : Type*} {G : Finset (PauliVec n)}
    {A : Finset (Fin n)} {t : Finset ι} {R : ι → Finset (Fin n)}
    (hdec : ∀ j ∈ t, IsDecoupled G A (R j)) :
    IsDecoupled G A (t.biUnion R) := by
  refine ⟨(Finset.disjoint_biUnion_right _ _ _).mpr fun j hj => (hdec j hj).1, fun g hg => ?_⟩
  by_cases hga : Disjoint (pauliSupp g) A
  · exact Or.inl hga
  · exact Or.inr ((Finset.disjoint_biUnion_right _ _ _).mpr fun j hj =>
      ((hdec j hj).2 g hg).resolve_left hga)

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
  let Gin := G.filter fun x => ¬ Disjoint (pauliSupp x) M
  let Gout := G.filter fun x => Disjoint (pauliSupp x) M
  have hg_sup : g ∈ Submodule.span (ZMod 2) (Gin : Set (PauliVec n)) ⊔
      Submodule.span (ZMod 2) (Gout : Set (PauliVec n)) := by
    rw [← Submodule.span_union, show (Gin : Set (PauliVec n)) ∪ (Gout : Set _) = G by
      ext x
      simp [Gin, Gout, ← and_or_left, em'], hG]
    exact hg
  rcases Submodule.mem_sup.mp hg_sup with ⟨gIn, hgIn, gOut, hgOut, rfl⟩
  have hgIn_supp : pauliSupp gIn ⊆ Gin.biUnion pauliSupp :=
    (Submodule.span_le (p := pauliSupportedOn _)).mpr
      (fun _ hx => Finset.subset_biUnion_of_mem pauliSupp hx) hgIn
  have hgOut_supp : pauliSupp gOut ⊆ Mᶜ :=
    (Submodule.span_le (p := pauliSupportedOn _)).mpr
      (fun _ hx => Finset.subset_compl_iff_disjoint_right.mpr (Finset.mem_filter.mp hx).2) hgOut
  have hpIn_notM : pauliSupp (p + gIn) ⊆ Mᶜ := by
    rw [show p + gIn = (p + (gIn + gOut)) + gOut by
      rw [add_assoc, add_assoc, pauliVec_add_self, add_zero]]
    exact (pauliSupp_add_subset _ _).trans (Finset.union_subset hclean hgOut_supp)
  refine ⟨gIn, hG ▸ Submodule.span_mono (fun _ hx => (Finset.mem_filter.mp hx).1) hgIn,
    fun i hi => ?_⟩
  have hnotM := Finset.mem_compl.mp (hpIn_notM hi)
  refine Finset.mem_sdiff.mpr ⟨?_, hnotM⟩
  rcases Finset.mem_union.mp (pauliSupp_add_subset p gIn hi) with hip | hig
  · exact Finset.mem_union_left _ ((Finset.mem_union.mp (hpMS hip)).resolve_left hnotM)
  · exact Finset.mem_union_right _ (hgIn_supp hig)

/-- If `U, V ≤ PauliVec n` satisfy `finrank U < finrank V` and every `p ∈ V \ U` has
Pauli weight at least `d`, then `d ≤ n`. -/
theorem pauli_distance_le_n_of_finrank_lt {n d : ℕ}
    {U V : Submodule (ZMod 2) (PauliVec n)}
    (hlt : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) V)
    (hD : ∀ p ∈ V, p ∉ U → d ≤ pauliVecWeight p) : d ≤ n := by
  obtain ⟨p, hpV, hpU⟩ : ∃ p ∈ V, p ∉ U := by
    by_contra h
    push Not at h
    exact not_le_of_gt hlt (Submodule.finrank_mono h)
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
  | empty => simpa only [Finset.biUnion_empty] using hEmpty
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert]
    exact hUnion (hP a (Finset.mem_insert_self a t))
      (ih (fun _ hi => hP _ (Finset.mem_insert_of_mem hi))
        fun _ hi _ hj => hdec _ (Finset.mem_insert_of_mem hi) _ (Finset.mem_insert_of_mem hj))
      (isDecoupled_biUnion_right fun _ hj =>
        hdec a (Finset.mem_insert_self a t) _ (Finset.mem_insert_of_mem hj) fun h => ha (h ▸ hj))

/-- Any qubit region strictly smaller than the minimum Pauli weight of `V \ U` satisfies
`V ⊓ pauliSupportedOn M ≤ U`. -/
theorem pauli_inf_supportedOn_le_of_card_lt {n d : ℕ}
    {U V : Submodule (ZMod 2) (PauliVec n)}
    (hD : ∀ p ∈ V, p ∉ U → d ≤ pauliVecWeight p) {M : Finset (Fin n)} (hM : M.card < d) :
    V ⊓ pauliSupportedOn M ≤ U := by
  intro p ⟨hpV, hpM⟩
  by_contra hnot
  exact absurd (hD p hpV hnot) (not_le_of_gt ((Finset.card_le_card hpM).trans_lt hM))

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
  rw [← pauliRestrict_add_eq_of_subset_union hdec.1 hpU']
  exact V.add_mem
    (h₁ ⟨pauliRestrict_mem_sympOrth_of_isDecoupled hG hdec hpU hpU',
      pauliSupp_pauliRestrict_subset M₁ p⟩)
    (h₂ ⟨pauliRestrict_mem_sympOrth_of_isDecoupled hG
        ⟨hdec.1.symm, fun g hg => (hdec.2 g hg).symm⟩ hpU (Finset.union_comm M₁ M₂ ▸ hpU'),
      pauliSupp_pauliRestrict_subset M₂ p⟩)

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
  exact pauliVec_add_cancel_right p gIn ▸ U.add_mem
    (pauli_inf_supportedOn_le_of_card_lt hD hbd ⟨V.add_mem hpV (hUV hgIn), hpIn_bd⟩) hgIn

namespace StabilizerCode

variable {n : ℕ}

/-- The symplectic centralizer `C(S) = S^⊥` of Pauli operators commuting with all stabilizers. -/
@[expose] def centralizer (C : StabilizerCode n) : Submodule (ZMod 2) (PauliVec n) :=
  sympOrth C.stab

private lemma stab_le_centralizer (C : StabilizerCode n) : C.stab ≤ C.centralizer :=
  fun p hp q hq => C.isotropic p hp q hq

private lemma finrank_stab_le (C : StabilizerCode n) :
    Module.finrank (ZMod 2) C.stab ≤ n := by
  have : Module.finrank (ZMod 2) C.stab ≤ Module.finrank (ZMod 2) (sympOrth C.stab) :=
    Submodule.finrank_mono C.stab_le_centralizer
  have := finrank_sympOrth_add_finrank C.stab
  omega

/-- The number of encoded logical qubits `k = n - dim S`. -/
@[expose] noncomputable def logicalDim (C : StabilizerCode n) : ℕ :=
  n - Module.finrank (ZMod 2) C.stab

/-- The centralizer has `𝔽₂`-dimension `finrank C.stab + 2 * C.logicalDim`. -/
theorem finrank_centralizer_eq (C : StabilizerCode n) :
    Module.finrank (ZMod 2) C.centralizer = Module.finrank (ZMod 2) C.stab + 2 * C.logicalDim := by
  have := finrank_sympOrth_add_finrank C.stab
  have := C.finrank_stab_le
  rw [centralizer, logicalDim]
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
theorem isCorrectable_empty (C : StabilizerCode n) : C.IsCorrectable ∅ :=
  fun _ ⟨_, hp⟩ => pauliVec_eq_zero_of_supp_empty hp ▸ C.stab.zero_mem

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
  rw [StabilizerNullity.pauliSymp_eq_dotProduct, toZModSpace_dotProduct, toZModSpace_dotProduct,
    map_add]

private lemma pauliSupp_toZModSpace_X (a : Fin n → Bool) :
    pauliSupp (toZModSpace (Fin n) a, (0 : Fin n → ZMod 2)) =
      Finset.univ.filter fun i => a i = true := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pauliSupp, toZModSpace_apply,
    Pi.zero_apply]
  cases a i <;> decide

private lemma pauliSupp_toZModSpace_Z (b : Fin n → Bool) :
    pauliSupp ((0 : Fin n → ZMod 2), toZModSpace (Fin n) b) =
      Finset.univ.filter fun i => b i = true := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pauliSupp, toZModSpace_apply,
    Pi.zero_apply]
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
      (toZModSpace (Fin n)).symm p.fst ∈ C.stabX ∧ (toZModSpace (Fin n)).symm p.snd ∈ C.stabZ :=
  and_congr mem_submoduleZModIso mem_submoduleZModIso

/-- Membership in `C.toStabilizerCode.centralizer`. -/
theorem mem_toStabilizerCode_centralizer (C : CSSCode n mX mZ) (p : PauliVec n) :
    p ∈ C.toStabilizerCode.centralizer ↔
      (toZModSpace (Fin n)).symm p.fst ∈ C.codeZ ∧ (toZModSpace (Fin n)).symm p.snd ∈ C.codeX := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, p = (toZModSpace (Fin n) a, toZModSpace (Fin n) b) :=
    ⟨_, _, Prod.ext ((toZModSpace (Fin n)).apply_symm_apply _).symm
      ((toZModSpace (Fin n)).apply_symm_apply _).symm⟩
  simp only [LinearEquiv.symm_apply_apply]
  refine ⟨fun hp => ⟨Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mpr fun j => ?_,
      Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mpr fun i => ?_⟩,
    fun ⟨hpZ, hpX⟩ q hq => ?_⟩
  · have h0 := hp (toZModSpace (Fin n) 0, toZModSpace (Fin n) (C.hz j))
      ((C.mem_toStabilizerCode_stab _).mpr (by
        simp only [LinearEquiv.symm_apply_apply]
        exact ⟨C.stabX.zero_mem, C.hz_row_mem_stabZ j⟩))
    rw [pauliSymp_toZModSpace, dotProduct_zero, add_zero, dotProduct_comm] at h0
    exact bitEquiv.symm.injective (h0.trans bitEquiv_symm_false.symm)
  · have h0 := hp (toZModSpace (Fin n) (C.hx i), toZModSpace (Fin n) 0)
      ((C.mem_toStabilizerCode_stab _).mpr (by
        simp only [LinearEquiv.symm_apply_apply]
        exact ⟨C.hx_row_mem_stabX i, C.stabZ.zero_mem⟩))
    rw [pauliSymp_toZModSpace, dotProduct_zero, zero_add, dotProduct_comm] at h0
    exact bitEquiv.symm.injective (h0.trans bitEquiv_symm_false.symm)
  · rcases (C.mem_toStabilizerCode_stab q).mp hq with ⟨hq1, hq2⟩
    have hq := pauliSymp_toZModSpace a b
      ((toZModSpace (Fin n)).symm q.1) ((toZModSpace (Fin n)).symm q.2)
    simp only [LinearEquiv.apply_symm_apply] at hq
    rw [hq, Cslib.BitString.mem_orthogonal.mp hq2 _ hpZ,
      Cslib.BitString.mem_orthogonal.mp hq1 _ hpX]
    rfl

private lemma toZModSpace_transpose_mulVec {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (u : Fin m → Bool) :
    toZModSpace (Fin n) (H.transpose *ᵥ u) =
      ∑ i : Fin m, bitEquiv.symm (u i) • toZModSpace (Fin n) (H i) := by
  rw [show H.transpose *ᵥ u = ∑ i : Fin m, u i • H i by
    funext q
    simp [Matrix.mulVec, dotProduct, Bool.mul_eq_and, Bool.and_comm], map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smulₛₗ (toZModSpace (Fin n)) (u i) (H i)

/-- `C.pauliGenerators` generates `C.toStabilizerCode.stab`. -/
theorem toStabilizerCode_span_generators (C : CSSCode n mX mZ) :
    Submodule.span (ZMod 2) (C.pauliGenerators : Set (PauliVec n)) = C.toStabilizerCode.stab := by
  refine le_antisymm (Submodule.span_le.mpr fun g hg => ?_) fun p hp => ?_
  · rw [SetLike.mem_coe, C.mem_toStabilizerCode_stab]
    rcases Finset.mem_union.mp hg with hX | hZ
    · rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩
      simp only [LinearEquiv.symm_apply_apply, map_zero]
      exact ⟨C.hx_row_mem_stabX i, C.stabZ.zero_mem⟩
    · rcases Finset.mem_image.mp hZ with ⟨j, _, rfl⟩
      simp only [LinearEquiv.symm_apply_apply, map_zero]
      exact ⟨C.stabX.zero_mem, C.hz_row_mem_stabZ j⟩
  · rcases (C.mem_toStabilizerCode_stab p).mp hp with ⟨hpX, hpZ⟩
    rw [CSSCode.stabX, CSSCode.codeX, Cslib.Code.orthogonal_parityCheckCode_bool] at hpX
    rw [CSSCode.stabZ, CSSCode.codeZ, Cslib.Code.orthogonal_parityCheckCode_bool] at hpZ
    rcases hpX with ⟨u, hu⟩
    rcases hpZ with ⟨v, hv⟩
    have hmem {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool) (w : Fin m → Bool)
        (f : (Fin n → ZMod 2) →ₗ[ZMod 2] PauliVec n)
        (hf : ∀ i, f (toZModSpace (Fin n) (H i)) ∈ C.pauliGenerators) :
        f (toZModSpace (Fin n) (H.transpose *ᵥ w)) ∈
          Submodule.span (ZMod 2) (C.pauliGenerators : Set (PauliVec n)) := by
      rw [toZModSpace_transpose_mulVec, map_sum]
      exact Submodule.sum_mem _ fun i _ =>
        map_smul f _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span (hf i))
    rw [show p = LinearMap.inl (ZMod 2) _ _ (toZModSpace (Fin n) (C.hx.transpose *ᵥ u)) +
        LinearMap.inr (ZMod 2) _ _ (toZModSpace (Fin n) (C.hz.transpose *ᵥ v)) by
      rw [← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, hu, hv,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      ext <;> simp]
    exact Submodule.add_mem _
      (hmem C.hx u (LinearMap.inl _ _ _) fun i =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (hmem C.hz v (LinearMap.inr _ _ _) fun j =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- The induced stabilizer code has the same logical dimension as the CSS code. -/
theorem toStabilizerCode_logicalDim (C : CSSCode n mX mZ) :
    C.toStabilizerCode.logicalDim = C.logicalDim := by
  have := C.finrank_stabZ_add_codeZ
  have := C.finrank_stabX_le_codeZ
  rw [StabilizerCode.logicalDim, CSSCode.logicalDim, toStabilizerCode,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    finrank_submoduleZModIso, finrank_submoduleZModIso]
  omega

/-- Distance equivalence: `C.toStabilizerCode` has distance `≥ d` iff `C` has both `Z`-distance
and `X`-distance `≥ d`. -/
theorem toStabilizerCode_hasDistance_iff (C : CSSCode n mX mZ) (d : ℕ) :
    C.toStabilizerCode.HasDistance d ↔ C.HasDistanceZ d ∧ C.HasDistanceX d := by
  refine ⟨fun hD => ⟨fun z hz hn => ?_, fun x hx hn => ?_⟩, fun ⟨hDZ, hDX⟩ p hpC hpS => ?_⟩
  · simpa only [← weight_eq_hammingNorm, weight, pauliVecWeight, pauliSupp_toZModSpace_X] using
      hD (toZModSpace (Fin n) z, 0) ((C.mem_toStabilizerCode_centralizer _).mpr
          ⟨by simpa only [LinearEquiv.symm_apply_apply] using hz,
           by simpa only [map_zero] using C.codeX.zero_mem⟩)
        fun h => hn (by
          simpa only [LinearEquiv.symm_apply_apply] using ((C.mem_toStabilizerCode_stab _).mp h).1)
  · simpa only [← weight_eq_hammingNorm, weight, pauliVecWeight, pauliSupp_toZModSpace_Z] using
      hD (0, toZModSpace (Fin n) x) ((C.mem_toStabilizerCode_centralizer _).mpr
          ⟨by simpa only [map_zero] using C.codeZ.zero_mem,
           by simpa only [LinearEquiv.symm_apply_apply] using hx⟩)
        fun h => hn (by
          simpa only [LinearEquiv.symm_apply_apply] using ((C.mem_toStabilizerCode_stab _).mp h).2)
  · rcases (C.mem_toStabilizerCode_centralizer p).mp hpC with ⟨hpZ, hpX⟩
    have hle_wt {v : Fin n → ZMod 2} (hv : ∀ i, v i ≠ 0 → i ∈ pauliSupp p) :
        hammingNorm ((toZModSpace (Fin n)).symm v) ≤ pauliVecWeight p := by
      rw [← weight_eq_hammingNorm]
      exact Finset.card_le_card fun i hi => hv i fun h0 => by
        rw [Finset.mem_filter, toZModSpace_symm_apply, h0] at hi
        exact Bool.false_ne_true hi.2
    by_cases h1 : (toZModSpace (Fin n)).symm p.fst ∈ C.stabX
    · exact (hDX _ hpX fun h2 => hpS ((C.mem_toStabilizerCode_stab p).mpr ⟨h1, h2⟩)).trans
        (hle_wt fun _ h => mem_pauliSupp.mpr (Or.inr h))
    · exact (hDZ _ hpZ h1).trans (hle_wt fun _ h => mem_pauliSupp.mpr (Or.inl h))

end CSSCode

end Cslib.Quantum
