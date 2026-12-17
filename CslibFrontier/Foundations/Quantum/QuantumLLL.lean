/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Quantum.LocalSupport
import CslibFrontier.Tactic.LinarithCast

/-!
# The Quantum Lovász Local Lemma

This module formalizes the **Ambainis–Kempe–Sattath Quantum Lovász Local Lemma**
([Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012]) for local projector frustration-free
problems (quantum `k`-SAT) on `n` qudits of local dimension `q ≥ 1`.

A quantum `k`-SAT instance (`QuantumSATInstance`) consists of `m` local orthogonal projectors
`badLocal i` acting on subsets `supp i ⊆ Fin n`. Each local constraint lifts to
`badProj i = liftOp (supp i) (badLocal i)` on the `n`-qudit Hilbert space `(ℂ^q)^{⊗ n}`, with
satisfying ("good") subspace `goodSubspace i = codeSubspace (1 - badProj i) = ker (badProj i)`.
The instance is *frustration-free* (`IsFrustrationFree`) when there exists a unit vector `ψ`
annihilated simultaneously by every `badProj i`, equivalently when the joint satisfying subspace
`solutionSubspace = ⨅ i, goodSubspace i` has strictly positive complex dimension.

Unlike the classical Lovász Local Lemma, local projectors on overlapping supports need not commute.
Following [Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012], the proof replaces conditional
probabilities by **relative dimensions** `relDim V = finrank ℂ V / q ^ n` and combines two purely
linear-algebraic ingredients:

1. **Subspace modular law** (`relDim_sub_relDim_inf_le`): for `X ≤ Z` and `Y ≤ Z`,
   `relDim Y - relDim (X ⊓ Y) ≤ relDim Z - relDim X`.
2. **Disjoint-support factorization** (`relDim_liftSubspace_inf_of_disjoint`): for disjoint
   subsystems `S, T ⊆ Fin n`,
   `relDim (liftSubspace S W₁ ⊓ liftSubspace T W₂)` equals
   `relDim (liftSubspace S W₁) * relDim (liftSubspace T W₂)`.

Because the intersection of local subspaces `⨅ j ∈ T₂, goodSubspace j` is itself a lifted subspace
supported on `T₂.biUnion supp` (`iInf_liftSubspace`), a division-free induction on `T.card` yields
the asymmetric Quantum Lovász Local Lemma (`quantum_lll_asymmetric`), from which the symmetric
`e · p · (d + 1) ≤ 1` (`quantum_lll_symmetric_kQSAT`) and rational `4 · p · d ≤ 1`
(`quantum_lll_symmetric_rational`) criteria follow immediately.

## Main definitions

* `Cslib.Quantum.relDim`: normalized complex dimension `finrank ℂ V / q ^ n` of a subspace of
  `EuclideanSpace ℂ (QuditConfig n q)`.
* `Cslib.Quantum.liftSubspace`, `Cslib.Quantum.liftLocal`: lifting local subspaces from a
  subsystem `S ⊆ Fin n` to the full `n`-qudit register or to a larger subsystem `T ⊇ S`.
* `Cslib.Quantum.QuantumSATInstance`: local projector frustration-free instance on `n` qudits of
  local dimension `q` with `m` constraints.
* `Cslib.Quantum.QuantumSATInstance.badProj`, `Cslib.Quantum.QuantumSATInstance.goodSubspace`,
  `Cslib.Quantum.QuantumSATInstance.solutionSubspace`, `Cslib.Quantum.QuantumSATInstance.relCodim`,
  `Cslib.Quantum.QuantumSATInstance.conflictNeighbors`,
  `Cslib.Quantum.QuantumSATInstance.IsFrustrationFree`.

## Main results

* `Cslib.Quantum.finrank_liftSubspace`, `Cslib.Quantum.relDim_liftSubspace`: exact dimension and
  relative dimension of a lifted subspace.
* `Cslib.Quantum.codeSubspace_liftOp`: `codeSubspace (liftOp S P_loc)` equals
  `liftSubspace S (LinearMap.range P_loc.mulVecLin)`.
* `Cslib.Quantum.trace_liftOp_mul_of_disjoint`,
  `Cslib.Quantum.relDim_liftSubspace_inf_of_disjoint`: disjoint-support trace factorization and
  subspace intersection factorization.
* `Cslib.Quantum.quantum_lll_inductive`: division-free inductive relative-dimension lower bound.
* `Cslib.Quantum.quantum_lll_asymmetric`: the asymmetric Quantum Lovász Local Lemma
  ([Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012]).
* `Cslib.Quantum.quantum_lll_symmetric_kQSAT`: symmetric criterion `e · p · (d + 1) ≤ 1`
  (covering both `d = 0` and `1 ≤ d`).
* `Cslib.Quantum.quantum_lll_symmetric_rational`: rational symmetric criterion `4 · p · d ≤ 1`.

## References

* [A. Ambainis, J. Kempe, O. Sattath, *A Quantum Lovász Local Lemma*][AmbainisKempeSattath2012],
  Journal of the ACM 59(5), 24:1–24:24, 2012.
-/

public section

namespace Cslib.Quantum

open Matrix Finset Cslib.Quantum.ErrorCorrection

/-! ### Relative dimension and subspace modular law -/

section RelativeDimension

variable {n q : ℕ}

/-- Relative complex dimension `dim_ℂ(V) / q^n` of a subspace `V` of the `n`-qudit Hilbert space. -/
noncomputable def relDim (V : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) : ℝ :=
  (Module.finrank ℂ V : ℝ) / (q : ℝ) ^ n

theorem relDim_eq (V : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) :
    relDim V = (Module.finrank ℂ V : ℝ) / (q : ℝ) ^ n := by
  rfl

/-- The complex dimension of the `n`-qudit register is `q^n`. -/
theorem finrank_quditSpace (n q : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ (QuditConfig n q)) = q ^ n := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem relDim_nonneg (V : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) :
    0 ≤ relDim V :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem relDim_mono {V W : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))} (hVW : V ≤ W) :
    relDim V ≤ relDim W :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono hVW))
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem relDim_top (hq : 1 ≤ q) :
    relDim (⊤ : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) = 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ n :=
    pow_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq) n
  rw [relDim_eq, finrank_top, finrank_quditSpace, Nat.cast_pow, div_self (ne_of_gt hqpos)]

theorem relDim_le_one (hq : 1 ≤ q)
    (V : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) :
    relDim V ≤ 1 := by
  calc relDim V ≤ relDim (⊤ : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) :=
        relDim_mono le_top
    _ = 1 := relDim_top hq

theorem relDim_pos_iff (hq : 1 ≤ q)
    (V : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) :
    0 < relDim V ↔ 0 < Module.finrank ℂ V := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ n :=
    pow_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq) n
  rw [relDim_eq, div_pos_iff_of_pos_right hqpos, Nat.cast_pos]

/-- **Subspace modular law** in relative-dimension form: for `X, Y ≤ Z`,
`relDim Y - relDim (X ⊓ Y) ≤ relDim Z - relDim X`. -/
theorem relDim_sub_relDim_inf_le
    {X Y Z : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))}
    (hXZ : X ≤ Z) (hYZ : Y ≤ Z) :
    relDim Y - relDim (X ⊓ Y) ≤ relDim Z - relDim X := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hsup : Module.finrank ℂ ↥(X ⊔ Y) ≤ Module.finrank ℂ Z :=
    Submodule.finrank_mono (sup_le hXZ hYZ)
  have hnat : Module.finrank ℂ Y + Module.finrank ℂ X ≤
      Module.finrank ℂ Z + Module.finrank ℂ ↥(X ⊓ Y) := by omega
  have hreal : (Module.finrank ℂ Y : ℝ) - (Module.finrank ℂ ↥(X ⊓ Y) : ℝ) ≤
      (Module.finrank ℂ Z : ℝ) - (Module.finrank ℂ X : ℝ) := by
    cast_linarith [hnat]
  rw [relDim_eq, relDim_eq, relDim_eq, relDim_eq, ← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right hreal (pow_nonneg (Nat.cast_nonneg _) _)

/-- A subspace of `EuclideanSpace ℂ ι` with positive complex dimension contains a unit vector. -/
theorem exists_unit_vector_of_finrank_pos {ι : Type*} [Fintype ι]
    {V : Submodule ℂ (EuclideanSpace ℂ ι)} (hpos : 0 < Module.finrank ℂ V) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ ψ ∈ V := by
  have hne_bot : V ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hnorm_ne : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, V.smul_mem _ hv_mem⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ hnorm_ne]

end RelativeDimension

/-! ### Local subspaces and lifted projectors -/

section LocalSubspaces

variable {n q : ℕ}

/-- Combine configurations on a subsystem `S ⊆ Fin n` and its complement `Sᶜ` into a full
`n`-qudit configuration. -/
@[expose] def combineSplit (S : Finset (Fin n)) (u : S → Fin q)
    (w : (Sᶜ : Finset (Fin n)) → Fin q) : QuditConfig n q :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else w ⟨i, Finset.mem_compl.mpr h⟩

/-- Combine configurations on `S` and `T \ S` into a configuration on `T` (for `S ⊆ T`). -/
@[expose] def combineLocal {S T : Finset (Fin n)} (u : S → Fin q)
    (z : ((T \ S : Finset (Fin n)) → Fin q)) : T → Fin q :=
  fun i =>
    if h : i.val ∈ S then u ⟨i.val, h⟩
    else z ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, h⟩⟩

/-- Lift a local subspace `W ≤ ((S → Fin q) → ℂ)` on subsystem `S ⊆ Fin n` to the full `n`-qudit
register `EuclideanSpace ℂ (QuditConfig n q)`: vectors whose slice on `S` for every fixed
assignment outside `S` lies in `W`. -/
def liftSubspace (S : Finset (Fin n)) (W : Submodule ℂ ((S → Fin q) → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q)) where
  carrier := {ψ | ∀ w : (Sᶜ : Finset (Fin n)) → Fin q,
    (fun u : S → Fin q => ψ.ofLp (combineSplit S u w)) ∈ W}
  add_mem' := fun {ψ₁ ψ₂} h₁ h₂ w => by
    have heq : (fun u : S → Fin q => (ψ₁ + ψ₂).ofLp (combineSplit S u w)) =
        (fun u : S → Fin q => ψ₁.ofLp (combineSplit S u w)) +
        (fun u : S → Fin q => ψ₂.ofLp (combineSplit S u w)) := rfl
    rw [heq]
    exact W.add_mem (h₁ w) (h₂ w)
  zero_mem' := fun _ => by
    change (0 : (S → Fin q) → ℂ) ∈ W
    exact W.zero_mem
  smul_mem' := fun c {ψ} hψ w => by
    have heq : (fun u : S → Fin q => (c • ψ).ofLp (combineSplit S u w)) =
        c • (fun u : S → Fin q => ψ.ofLp (combineSplit S u w)) := rfl
    rw [heq]
    exact W.smul_mem c (hψ w)

/-- Lift a local subspace `W` on `S` to a larger subsystem `T` (`S ⊆ T`). -/
def liftLocal (S T : Finset (Fin n)) (W : Submodule ℂ ((S → Fin q) → ℂ)) :
    Submodule ℂ ((T → Fin q) → ℂ) where
  carrier := {v | ∀ z : (T \ S : Finset (Fin n)) → Fin q,
    (fun u : S → Fin q => v (combineLocal (S := S) (T := T) u z)) ∈ W}
  add_mem' := fun {v₁ v₂} h₁ h₂ z => by
    have heq : (fun u : S → Fin q => (v₁ + v₂) (combineLocal (S := S) (T := T) u z)) =
        (fun u : S → Fin q => v₁ (combineLocal (S := S) (T := T) u z)) +
        (fun u : S → Fin q => v₂ (combineLocal (S := S) (T := T) u z)) := rfl
    rw [heq]
    exact W.add_mem (h₁ z) (h₂ z)
  zero_mem' := fun _ => by
    change (0 : (S → Fin q) → ℂ) ∈ W
    exact W.zero_mem
  smul_mem' := fun c {v} hv z => by
    have heq : (fun u : S → Fin q => (c • v) (combineLocal (S := S) (T := T) u z)) =
        c • (fun u : S → Fin q => v (combineLocal (S := S) (T := T) u z)) := rfl
    rw [heq]
    exact W.smul_mem c (hv z)

theorem mem_liftSubspace_iff (S : Finset (Fin n)) (W : Submodule ℂ ((S → Fin q) → ℂ))
    (ψ : EuclideanSpace ℂ (QuditConfig n q)) :
    ψ ∈ liftSubspace S W ↔
      ∀ w : (Sᶜ : Finset (Fin n)) → Fin q,
        (fun u : S → Fin q => ψ.ofLp (combineSplit S u w)) ∈ W := by
  rfl

theorem mem_liftLocal_iff (S T : Finset (Fin n)) (W : Submodule ℂ ((S → Fin q) → ℂ))
    (v : (T → Fin q) → ℂ) :
    v ∈ liftLocal S T W ↔
      ∀ z : (T \ S : Finset (Fin n)) → Fin q,
        (fun u : S → Fin q => v (combineLocal (S := S) (T := T) u z)) ∈ W := by
  rfl

theorem liftSubspace_top (S : Finset (Fin n)) :
    liftSubspace S (⊤ : Submodule ℂ ((S → Fin q) → ℂ)) = ⊤ := by
  ext ψ
  simp only [mem_liftSubspace_iff, Submodule.mem_top, implies_true]

theorem liftSubspace_inf (S : Finset (Fin n)) (W₁ W₂ : Submodule ℂ ((S → Fin q) → ℂ)) :
    liftSubspace S (W₁ ⊓ W₂) = liftSubspace S W₁ ⊓ liftSubspace S W₂ := by
  ext ψ
  simp only [Submodule.mem_inf, mem_liftSubspace_iff, forall_and]

theorem liftSubspace_iInf {ι : Type*} (S : Finset (Fin n)) (I : Finset ι)
    (W : ι → Submodule ℂ ((S → Fin q) → ℂ)) :
    liftSubspace S (⨅ j ∈ I, W j) = ⨅ j ∈ I, liftSubspace S (W j) := by
  ext ψ
  simp only [mem_liftSubspace_iff, Submodule.mem_iInf]
  exact ⟨fun h j hj w => h w j hj, fun h w j hj => h j hj w⟩

/-- Monotonicity of `liftSubspace`: a subspace supported on `S ⊆ T` is also supported on `T` via
`liftLocal S T W`. -/
theorem liftSubspace_mono {S T : Finset (Fin n)} (hST : S ⊆ T)
    (W : Submodule ℂ ((S → Fin q) → ℂ)) :
    liftSubspace S W = liftSubspace T (liftLocal S T W) := by
  ext ψ
  simp only [mem_liftSubspace_iff, mem_liftLocal_iff]
  constructor
  · intro hψ w z
    let w' : (Sᶜ : Finset (Fin n)) → Fin q := fun i =>
      if hT : i.val ∈ T then
        z ⟨i.val, Finset.mem_sdiff.mpr ⟨hT, Finset.mem_compl.mp i.property⟩⟩
      else w ⟨i.val, Finset.mem_compl.mpr hT⟩
    have heq : (fun u : S → Fin q =>
          ψ.ofLp (combineSplit T (combineLocal (S := S) (T := T) u z) w)) =
        (fun u : S → Fin q => ψ.ofLp (combineSplit S u w')) := by
      funext u
      refine congrArg ψ.ofLp (funext fun i => ?_)
      by_cases hiS : i ∈ S
      · have hiT : i ∈ T := hST hiS
        simp only [combineSplit, combineLocal, hiT, hiS, dite_true]
      · by_cases hiT : i ∈ T
        · simp only [combineSplit, combineLocal, w', hiT, hiS, dite_true, dite_false]
        · simp only [combineSplit, w', hiT, hiS, dite_false]
    rw [heq]
    exact hψ w'
  · intro hψ w'
    let w : (Tᶜ : Finset (Fin n)) → Fin q := fun i =>
      w' ⟨i.val, Finset.mem_compl.mpr fun hS => Finset.mem_compl.mp i.property (hST hS)⟩
    let z : (T \ S : Finset (Fin n)) → Fin q := fun i =>
      w' ⟨i.val, Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.property).right⟩
    have heq : (fun u : S → Fin q => ψ.ofLp (combineSplit S u w')) =
        (fun u : S → Fin q =>
          ψ.ofLp (combineSplit T (combineLocal (S := S) (T := T) u z) w)) := by
      funext u
      refine congrArg ψ.ofLp (funext fun i => ?_)
      by_cases hiS : i ∈ S
      · have hiT : i ∈ T := hST hiS
        simp only [combineSplit, combineLocal, hiT, hiS, dite_true]
      · by_cases hiT : i ∈ T
        · simp only [combineSplit, combineLocal, z, hiT, hiS, dite_true, dite_false]
        · simp only [combineSplit, w, hiT, hiS, dite_false]
    rw [heq]
    exact hψ w z

/-- **Intersection closure of lifted subspaces**: any finite intersection
`⨅ j ∈ I, liftSubspace (S j) (W j)` is a lifted subspace supported on `I.biUnion S`. -/
theorem iInf_liftSubspace {ι : Type*} (I : Finset ι) (S : ι → Finset (Fin n))
    (W : (j : ι) → Submodule ℂ ((S j → Fin q) → ℂ)) :
    (⨅ j ∈ I, liftSubspace (S j) (W j)) =
      liftSubspace (I.biUnion S) (⨅ j ∈ I, liftLocal (S j) (I.biUnion S) (W j)) := by
  rw [liftSubspace_iInf]
  refine iInf_congr fun j => iInf_congr fun hj => ?_
  exact liftSubspace_mono (Finset.subset_biUnion_of_mem S hj) (W j)

private theorem combineSplit_restrict_compl (S : Finset (Fin n)) (u : S → Fin q)
    (w : (Sᶜ : Finset (Fin n)) → Fin q) :
    (fun i : (Sᶜ : Finset (Fin n)) => combineSplit S u w i.val) = w :=
  congrArg Prod.snd ((configSplitEquiv S).right_inv (u, w))

private theorem combineSplit_restrict_mem (S : Finset (Fin n)) (u : S → Fin q)
    (w : (Sᶜ : Finset (Fin n)) → Fin q) :
    (fun i : S => combineSplit S u w i.val) = u :=
  congrArg Prod.fst ((configSplitEquiv S).right_inv (u, w))

private theorem liftSubspaceEquiv_invFun_mem (S : Finset (Fin n))
    (W : Submodule ℂ ((S → Fin q) → ℂ)) (g : ((Sᶜ : Finset (Fin n)) → Fin q) → W) :
    (WithLp.toLp 2 fun x : Fin n → Fin q => (g (fun i => x i.val)).val (fun i => x i.val)) ∈
      liftSubspace S W := by
  intro w
  have heq : (fun u : S → Fin q =>
        (g (fun i : (Sᶜ : Finset (Fin n)) => combineSplit S u w i.val)).val
          (fun i : S => combineSplit S u w i.val)) = (g w).val := by
    funext u
    rw [combineSplit_restrict_compl, combineSplit_restrict_mem]
  simpa only [WithLp.ofLp_toLp, heq] using (g w).property

private theorem liftSubspaceEquiv_left_inv (S : Finset (Fin n))
    (W : Submodule ℂ ((S → Fin q) → ℂ)) (ψ : liftSubspace S W) :
    (⟨WithLp.toLp 2 fun x : Fin n → Fin q =>
        ψ.val.ofLp (combineSplit S (fun i => x i.val) (fun i => x i.val)),
      liftSubspaceEquiv_invFun_mem S W
        (fun w => ⟨fun u => ψ.val.ofLp (combineSplit S u w), ψ.property w⟩)⟩ :
      liftSubspace S W) = ψ := by
  ext x
  change ψ.val.ofLp (combineSplit S (fun i => x i.val) (fun i => x i.val)) = ψ.val.ofLp x
  have hx : combineSplit S (fun i => x i.val) (fun i => x i.val) = x :=
    (configSplitEquiv S).left_inv x
  rw [hx]

private theorem liftSubspaceEquiv_right_inv (S : Finset (Fin n))
    (W : Submodule ℂ ((S → Fin q) → ℂ)) (g : ((Sᶜ : Finset (Fin n)) → Fin q) → W) :
    (fun w =>
      (⟨fun u => (g (fun i : (Sᶜ : Finset (Fin n)) => combineSplit S u w i.val)).val
          (fun i : S => combineSplit S u w i.val),
        liftSubspaceEquiv_invFun_mem S W g w⟩ : W)) = g := by
  funext w
  ext u
  dsimp only
  rw [combineSplit_restrict_compl, combineSplit_restrict_mem]

/-- Linear equivalence identifying `liftSubspace S W` with `((Sᶜ) → Fin q) → W`. -/
private noncomputable def liftSubspaceEquiv (S : Finset (Fin n))
    (W : Submodule ℂ ((S → Fin q) → ℂ)) :
    liftSubspace S W ≃ₗ[ℂ] (((Sᶜ : Finset (Fin n)) → Fin q) → W) where
  toFun ψ w := ⟨fun u => ψ.val.ofLp (combineSplit S u w), ψ.property w⟩
  invFun g :=
    ⟨WithLp.toLp 2 fun x => (g (fun i => x i.val)).val (fun i => x i.val),
      liftSubspaceEquiv_invFun_mem S W g⟩
  map_add' _ _ := funext fun _ => Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := funext fun _ => Subtype.ext (funext fun _ => rfl)
  left_inv := liftSubspaceEquiv_left_inv S W
  right_inv := liftSubspaceEquiv_right_inv S W

/-- Exact complex dimension of a lifted subspace:
`finrank ℂ (liftSubspace S W) = q ^ (n - S.card) * finrank ℂ W`. -/
theorem finrank_liftSubspace (S : Finset (Fin n)) (W : Submodule ℂ ((S → Fin q) → ℂ)) :
    Module.finrank ℂ (liftSubspace S W) = q ^ (n - S.card) * Module.finrank ℂ W := by
  rw [LinearEquiv.finrank_eq (liftSubspaceEquiv S W), Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- Exact relative dimension of a lifted subspace:
`relDim (liftSubspace S W) = finrank ℂ W / q ^ S.card`. -/
theorem relDim_liftSubspace (hq : 1 ≤ q) (S : Finset (Fin n))
    (W : Submodule ℂ ((S → Fin q) → ℂ)) :
    relDim (liftSubspace S W) = (Module.finrank ℂ W : ℝ) / (q : ℝ) ^ S.card := by
  have hS : S.card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - S.card) * (q : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  rw [relDim_eq, finrank_liftSubspace, Nat.cast_mul, Nat.cast_pow, hpow,
    mul_div_mul_left _ _ (ne_of_gt (pow_pos hqpos (n - S.card)))]

theorem liftOp_sub (S : Finset (Fin n)) (A B : Matrix (S → Fin q) (S → Fin q) ℂ) :
    liftOp S (A - B) = liftOp S A - liftOp S B := by
  ext x y
  simp only [liftOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem one_sub_liftOp (S : Finset (Fin n)) (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    1 - liftOp S A = liftOp S (1 - A) := by
  rw [liftOp_sub, liftOp_one]

/-- Lifting an orthogonal code projector on `S` yields an orthogonal code projector on `Fin n`. -/
theorem isCodeProjector_liftOp (S : Finset (Fin n))
    {P : Matrix (S → Fin q) (S → Fin q) ℂ} (hP : IsCodeProjector P) :
    IsCodeProjector (liftOp S P) where
  isHermitian := by
    rw [IsHermitian, liftOp_conjTranspose, hP.conjTranspose_eq]
  idempotent := by
    rw [liftOp_mul, hP.idempotent]

/-- Action of `liftOp S A` on a vector, evaluated on a split configuration `combineSplit S u₀ w`. -/
theorem liftOp_mulVec_combineSplit (S : Finset (Fin n))
    (A : Matrix (S → Fin q) (S → Fin q) ℂ) (v : QuditConfig n q → ℂ)
    (u₀ : S → Fin q) (w : (Sᶜ : Finset (Fin n)) → Fin q) :
    (liftOp S A *ᵥ v) (combineSplit S u₀ w) =
      (A *ᵥ (fun u : S → Fin q => v (combineSplit S u w))) u₀ := by
  simp only [mulVec, dotProduct]
  rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single w]
  · change liftOp S A (combineSplit S u₀ w) (combineSplit S u w) * v (combineSplit S u w) =
      A u₀ u * v (combineSplit S u w)
    rw [liftOp_apply]
    have hout : ∀ i, i ∉ S → combineSplit S u₀ w i = combineSplit S u w i := by
      intro i hi
      simp only [combineSplit, hi, dite_false]
    have h1 : (fun i : S => combineSplit S u₀ w i.val) = u₀ := by
      funext i; simp only [combineSplit, i.property, dite_true]
    have h2 : (fun i : S => combineSplit S u w i.val) = u := by
      funext i; simp only [combineSplit, i.property, dite_true]
    split_ifs
    rw [h1, h2]
  · intro w' _ hww'
    change liftOp S A (combineSplit S u₀ w) (combineSplit S u w') * v (combineSplit S u w') = 0
    have hne : ¬ ∀ i, i ∉ S → combineSplit S u₀ w i = combineSplit S u w' i := by
      intro h
      apply hww'
      funext i
      have hi : i.val ∉ S := Finset.mem_compl.mp i.property
      have h' := h i.val hi
      simpa only [combineSplit, hi, dite_false] using h'.symm
    simp only [liftOp_apply, hne, ite_false, zero_mul]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- The code subspace of a lifted orthogonal projector `liftOp S P` coincides with the lifted
subspace of `LinearMap.range P.mulVecLin`. -/
theorem codeSubspace_liftOp (S : Finset (Fin n))
    {P : Matrix (S → Fin q) (S → Fin q) ℂ} (hP : IsCodeProjector P) :
    codeSubspace (liftOp S P) = liftSubspace S (LinearMap.range P.mulVecLin) := by
  have hliftP : IsCodeProjector (liftOp S P) := isCodeProjector_liftOp S hP
  ext ψ
  rw [hliftP.mem_codeSubspace_iff, mem_liftSubspace_iff]
  constructor
  · intro hψ w
    refine ⟨fun u => ψ.ofLp (combineSplit S u w), ?_⟩
    funext u₀
    rw [Matrix.mulVecLin_apply, ← liftOp_mulVec_combineSplit, hψ]
  · intro hψ
    funext x
    have hx : x = combineSplit S (fun i => x i.val) (fun i => x i.val) :=
      ((configSplitEquiv S).left_inv x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [liftOp_mulVec_combineSplit]
    obtain ⟨v, hv⟩ := hψ (fun i => x i.val)
    have hfix : P *ᵥ (fun u : S → Fin q =>
        ψ.ofLp (combineSplit S u (fun i => x i.val))) =
        (fun u : S → Fin q => ψ.ofLp (combineSplit S u (fun i => x i.val))) := by
      rw [← hv, Matrix.mulVecLin_apply, mulVec_mulVec, hP.idempotent]
    exact congrFun hfix (fun i => x i.val)

theorem relDim_codeSubspace_liftOp (hq : 1 ≤ q) (S : Finset (Fin n))
    {P : Matrix (S → Fin q) (S → Fin q) ℂ} (hP : IsCodeProjector P) :
    relDim (codeSubspace (liftOp S P)) = (codeDim P : ℝ) / (q : ℝ) ^ S.card := by
  rw [codeSubspace_liftOp S hP, relDim_liftSubspace hq,
    Matrix.finrank_range_mulVecLin, codeDim_eq_rank]

/-- Complementary code projectors have dimensions summing to the ambient dimension. -/
theorem codeDim_one_sub_add_codeDim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) :
    codeDim (1 - P) + codeDim P = Fintype.card ι := by
  have hsum : ((codeDim (1 - P) + codeDim P : ℕ) : ℂ) = (Fintype.card ι : ℂ) := by
    rw [Nat.cast_add, ← hP.one_sub.trace_eq_codeDim, ← hP.trace_eq_codeDim,
      trace_sub, trace_one, sub_add_cancel]
  exact Nat.cast_injective hsum

/-- A vector lies in `codeSubspace (1 - P)` iff it is annihilated by `P`. -/
theorem mem_codeSubspace_one_sub_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ codeSubspace (1 - P) ↔ P *ᵥ ψ.ofLp = 0 := by
  rw [hP.one_sub.mem_codeSubspace_iff, sub_mulVec, one_mulVec]
  constructor
  · intro h
    have hsub : ψ.ofLp - (ψ.ofLp - P *ᵥ ψ.ofLp) = 0 := by rw [h, sub_self]
    simpa only [sub_sub_cancel] using hsub
  · intro h
    rw [h, sub_zero]

/-- Relative dimension of the complementary subspace `codeSubspace (1 - liftOp S P)`. -/
theorem relDim_codeSubspace_one_sub_liftOp (hq : 1 ≤ q) (S : Finset (Fin n))
    {P : Matrix (S → Fin q) (S → Fin q) ℂ} (hP : IsCodeProjector P) :
    relDim (codeSubspace (1 - liftOp S P)) = 1 - (codeDim P : ℝ) / (q : ℝ) ^ S.card := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ S.card :=
    pow_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq) S.card
  rw [one_sub_liftOp, relDim_codeSubspace_liftOp hq S hP.one_sub]
  have hcard : Fintype.card (S → Fin q) = q ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hsum : (codeDim (1 - P) : ℝ) + (codeDim P : ℝ) = (q : ℝ) ^ S.card := by
    have hnat := codeDim_one_sub_add_codeDim hP
    rw [hcard] at hnat
    exact_mod_cast hnat
  have hsub : (codeDim (1 - P) : ℝ) = (q : ℝ) ^ S.card - (codeDim P : ℝ) := by linarith
  rw [hsub, sub_div, div_self (ne_of_gt hqpos)]

end LocalSubspaces

/-! ### Disjoint-support commutativity, trace factorization, and subspace factorization -/

section DisjointSupport

variable {n q : ℕ}

/-- Combine configurations on disjoint `S`, `T`, and `(S ∪ T)ᶜ` into an `n`-qudit configuration. -/
private def combineTri {S T : Finset (Fin n)} (u : S → Fin q) (v : T → Fin q)
    (w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q) : QuditConfig n q :=
  fun i =>
    if hS : i ∈ S then u ⟨i, hS⟩
    else if hT : i ∈ T then v ⟨i, hT⟩
    else w ⟨i, Finset.mem_compl.mpr (by simp only [Finset.mem_union, not_or]; exact ⟨hS, hT⟩)⟩

/-- Canonical tripartition bijection
`QuditConfig n q ≃ (S → Fin q) × (T → Fin q) × ((S ∪ T)ᶜ → Fin q)` for disjoint `S, T ⊆ Fin n`. -/
private def triEquiv {S T : Finset (Fin n)} (hST : Disjoint S T) :
    QuditConfig n q ≃
      (S → Fin q) × (T → Fin q) × (((S ∪ T)ᶜ : Finset (Fin n)) → Fin q) where
  toFun x := (fun i => x i.val, fun i => x i.val, fun i => x i.val)
  invFun p := combineTri p.fst p.snd.fst p.snd.snd
  left_inv x := by
    funext i
    by_cases hS : i ∈ S
    · simp only [combineTri, hS, dite_true]
    · by_cases hT : i ∈ T
      · simp only [combineTri, hS, hT, dite_false, dite_true]
      · simp only [combineTri, hS, hT, dite_false]
  right_inv p := by
    rcases p with ⟨u, v, w⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [combineTri, i.property, dite_true]
    · funext i
      have hiS : i.val ∉ S := Finset.disjoint_right.mp hST i.property
      simp only [combineTri, hiS, i.property, dite_false, dite_true]
    · funext i
      have hnotU : i.val ∉ S ∪ T := Finset.mem_compl.mp i.property
      have hiS : i.val ∉ S := fun h => hnotU (Finset.mem_union_left T h)
      have hiT : i.val ∉ T := fun h => hnotU (Finset.mem_union_right S h)
      simp only [combineTri, hiS, hiT, dite_false]

/-- Trace factorization on disjoint supports:
`Tr(liftOp S A * liftOp T B) = Tr(A) * Tr(B) * q ^ (n - S.card - T.card)`. -/
theorem trace_liftOp_mul_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (A : Matrix (S → Fin q) (S → Fin q) ℂ) (B : Matrix (T → Fin q) (T → Fin q) ℂ) :
    (liftOp S A * liftOp T B).trace =
      A.trace * B.trace * (q : ℂ) ^ (n - S.card - T.card) := by
  rw [Matrix.trace, Matrix.trace, Matrix.trace]
  rw [← Fintype.sum_equiv (triEquiv hST).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hinner : ∀ u : S → Fin q,
      ∑ vw : (T → Fin q) × (((S ∪ T)ᶜ : Finset (Fin n)) → Fin q),
        Matrix.diag (liftOp S A * liftOp T B) ((triEquiv hST).symm (u, vw)) =
        Matrix.diag A u * (∑ v : T → Fin q, Matrix.diag B v) * (q : ℂ) ^ (n - S.card - T.card) := by
    intro u
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (v : T → Fin q) (w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q),
        Matrix.diag (liftOp S A * liftOp T B) ((triEquiv hST).symm (u, v, w)) =
          Matrix.diag A u * Matrix.diag B v := by
      intro v w
      change (liftOp S A * liftOp T B) (combineTri u v w) (combineTri u v w) = A u u * B v v
      rw [liftOp_mul_apply_of_disjoint hST]
      have h1 : (fun i : S => combineTri u v w i.val) = u := by
        funext i; simp only [combineTri, i.property, dite_true]
      have h2 : (fun i : T => combineTri u v w i.val) = v := by
        funext i
        have hiS : i.val ∉ S := Finset.disjoint_right.mp hST i.property
        simp only [combineTri, hiS, i.property, dite_false, dite_true]
      simp only [implies_true, ite_true, h1, h2]
    simp_rw [hterm]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      Finset.card_union_of_disjoint hST, Nat.sub_add_eq, Nat.cast_pow]
  simp_rw [hinner]
  rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- The bipartite tensor subspace of functions `M : α × β → ℂ` whose columns lie in `W₁` and
whose rows lie in `W₂`. -/
private def bipartiteTensorSubspace {α β : Type*}
    (W₁ : Submodule ℂ (α → ℂ)) (W₂ : Submodule ℂ (β → ℂ)) :
    Submodule ℂ (α × β → ℂ) where
  carrier := {M | (∀ b : β, (fun a => M (a, b)) ∈ W₁) ∧ (∀ a : α, (fun b => M (a, b)) ∈ W₂)}
  add_mem' := fun h₁ h₂ =>
    ⟨fun b => W₁.add_mem (h₁.left b) (h₂.left b), fun a => W₂.add_mem (h₁.right a) (h₂.right a)⟩
  zero_mem' := ⟨fun _ => W₁.zero_mem, fun _ => W₂.zero_mem⟩
  smul_mem' := fun c {_} hM =>
    ⟨fun b => W₁.smul_mem c (hM.left b), fun a => W₂.smul_mem c (hM.right a)⟩

/-- Exact complex dimension of `bipartiteTensorSubspace W₁ W₂`: `finrank W₁ * finrank W₂`. -/
private theorem finrank_bipartiteTensorSubspace {α β : Type*} [Finite α] [Finite β]
    (W₁ : Submodule ℂ (α → ℂ)) (W₂ : Submodule ℂ (β → ℂ)) :
    Module.finrank ℂ (bipartiteTensorSubspace W₁ W₂) =
      Module.finrank ℂ W₁ * Module.finrank ℂ W₂ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  let b₁ := Module.finBasis ℂ W₁
  obtain ⟨Q₁, hQ₁⟩ := Submodule.exists_isCompl W₁
  let π₁ : (α → ℂ) →ₗ[ℂ] W₁ := W₁.projectionOnto Q₁ hQ₁
  let φ (i : Fin (Module.finrank ℂ W₁)) : (α → ℂ) →ₗ[ℂ] ℂ := (b₁.coord i).comp π₁
  let colOf (M : bipartiteTensorSubspace W₁ W₂) (b : β) : W₁ :=
    ⟨fun a => M.val (a, b), M.property.left b⟩
  have hcol_mem (M : bipartiteTensorSubspace W₁ W₂) (i : Fin (Module.finrank ℂ W₁)) :
      (fun b : β => b₁.repr (colOf M b) i) ∈ W₂ := by
    have heq : (fun b : β => b₁.repr (colOf M b) i) =
        ∑ a : α, φ i (Pi.single a 1) • (fun b : β => M.val (a, b)) := by
      funext b
      have hcoord : b₁.repr (colOf M b) i = φ i (fun a => M.val (a, b)) := by
        change b₁.coord i (colOf M b) = b₁.coord i (π₁ (colOf M b).val)
        rw [Submodule.projectionOnto_apply_left hQ₁]
      rw [hcoord, ← (Pi.basisFun ℂ α).sum_repr (fun a => M.val (a, b)), map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Pi.basisFun_apply, mul_comm]
    rw [heq]
    exact W₂.sum_mem fun a _ => W₂.smul_mem _ (M.property.right a)
  let toSub (g : Fin (Module.finrank ℂ W₁) → W₂) : bipartiteTensorSubspace W₁ W₂ :=
    ⟨fun p => ∑ i, (g i).val p.snd * (b₁ i).val p.fst,
      ⟨fun b => by
        have hcol : (fun a => ∑ i, (g i).val b * (b₁ i).val a) =
            ∑ i, (g i).val b • (b₁ i).val := by
          funext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact hcol ▸ W₁.sum_mem fun i _ => W₁.smul_mem _ (b₁ i).property,
       fun a => by
        have hrow : (fun b => ∑ i, (g i).val b * (b₁ i).val a) =
            ∑ i, (b₁ i).val a • (g i).val := by
          funext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        exact hrow ▸ W₂.sum_mem fun i _ => W₂.smul_mem _ (g i).property⟩⟩
  let e : bipartiteTensorSubspace W₁ W₂ ≃ₗ[ℂ] (Fin (Module.finrank ℂ W₁) → W₂) :=
    { toFun := fun M i => ⟨fun b => b₁.repr (colOf M b) i, hcol_mem M i⟩
      invFun := toSub
      map_add' := fun M₁ M₂ => funext fun i => Subtype.ext <| funext fun b => by
        change b₁.repr (colOf M₁ b + colOf M₂ b) i = _
        rw [map_add, add_apply]; rfl
      map_smul' := fun r M => funext fun i => Subtype.ext <| funext fun b => by
        change b₁.repr (r • colOf M b) i = _
        rw [map_smul, smul_apply]; rfl
      left_inv := fun M => Subtype.ext <| funext fun ⟨a, b⟩ => by
        have h := congrFun (congrArg Subtype.val (b₁.sum_repr (colOf M b))) a
        simpa only [toSub, colOf, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using h
      right_inv := fun g => funext fun i => Subtype.ext <| funext fun b => by
        have hcol : colOf (toSub g) b = ∑ j, (g j).val b • b₁ j :=
          Subtype.ext <| funext fun a => by
            simp only [toSub, colOf, Submodule.coe_sum, Submodule.coe_smul_of_tower,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change b₁.coord i (colOf (toSub g) b) = (g i).val b
        rw [hcol, map_sum, Finset.sum_eq_single i]
        · rw [map_smul, Module.Basis.coord_apply, b₁.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro j _ hj
          rw [map_smul, Module.Basis.coord_apply, b₁.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hj), smul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Exact complex dimension of the intersection of two subspaces lifted from disjoint subsystems:
`finrank (liftSubspace S W₁ ⊓ liftSubspace T W₂)` equals
`q ^ (n - S.card - T.card) * finrank W₁ * finrank W₂`. -/
theorem finrank_liftSubspace_inf_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (W₁ : Submodule ℂ ((S → Fin q) → ℂ)) (W₂ : Submodule ℂ ((T → Fin q) → ℂ)) :
    Module.finrank ℂ ↥(liftSubspace S W₁ ⊓ liftSubspace T W₂) =
      q ^ (n - S.card - T.card) * Module.finrank ℂ W₁ * Module.finrank ℂ W₂ := by
  have htri_S (u : S → Fin q) (v : T → Fin q) (w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q) :
      (fun i : S => combineTri u v w i.val) = u :=
    funext fun i => by simp only [combineTri, i.property, dite_true]
  have htri_T (u : S → Fin q) (v : T → Fin q) (w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q) :
      (fun i : T => combineTri u v w i.val) = v :=
    funext fun i => by
      simp only [combineTri, Finset.disjoint_right.mp hST i.property, i.property, dite_false,
        dite_true]
  have htri_C (u : S → Fin q) (v : T → Fin q) (w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q) :
      (fun i : ((S ∪ T)ᶜ : Finset (Fin n)) => combineTri u v w i.val) = w :=
    funext fun i => by
      have hnotU := Finset.mem_compl.mp i.property
      have hiS : i.val ∉ S := fun h => hnotU (Finset.mem_union_left T h)
      have hiT : i.val ∉ T := fun h => hnotU (Finset.mem_union_right S h)
      simp only [combineTri, hiS, hiT, dite_false]
  let e : ↥(liftSubspace S W₁ ⊓ liftSubspace T W₂) ≃ₗ[ℂ]
      ((((S ∪ T)ᶜ : Finset (Fin n)) → Fin q) → bipartiteTensorSubspace W₁ W₂) :=
    { toFun := fun ψ w =>
        ⟨fun p => ψ.val.ofLp (combineTri p.fst p.snd w),
          ⟨fun v => by
            let w₁ : (Sᶜ : Finset (Fin n)) → Fin q := fun i =>
              if hT : i.val ∈ T then v ⟨i.val, hT⟩
              else w ⟨i.val, Finset.mem_compl.mpr <| by
                simp only [Finset.mem_union, not_or]; exact ⟨Finset.mem_compl.mp i.property, hT⟩⟩
            have heq (u : S → Fin q) : combineTri u v w = combineSplit S u w₁ := funext fun i => by
              by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
                simp only [combineTri, combineSplit, w₁, hS, hT, dite_true, dite_false]
            simpa only [heq] using ψ.property.left w₁,
           fun u => by
            let w₂ : (Tᶜ : Finset (Fin n)) → Fin q := fun i =>
              if hS : i.val ∈ S then u ⟨i.val, hS⟩
              else w ⟨i.val, Finset.mem_compl.mpr <| by
                simp only [Finset.mem_union, not_or]; exact ⟨hS, Finset.mem_compl.mp i.property⟩⟩
            have heq (v : T → Fin q) : combineTri u v w = combineSplit T v w₂ := funext fun i => by
              by_cases hS : i ∈ S
              · simp only [combineTri, combineSplit, w₂, hS, Finset.disjoint_left.mp hST hS,
                  dite_true, dite_false]
              · by_cases hT : i ∈ T <;>
                  simp only [combineTri, combineSplit, w₂, hS, hT, dite_true, dite_false]
            simpa only [heq] using ψ.property.right w₂⟩⟩
      invFun := fun g =>
        ⟨WithLp.toLp 2 fun x =>
            (g (fun i => x i.val)).val (fun i => x i.val, fun i => x i.val),
          ⟨fun w₁ => by
            let v : T → Fin q := fun i =>
              w₁ ⟨i.val, Finset.mem_compl.mpr (Finset.disjoint_right.mp hST i.property)⟩
            let w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q := fun i =>
              w₁ ⟨i.val, Finset.mem_compl.mpr fun hS =>
                Finset.mem_compl.mp i.property (Finset.mem_union_left T hS)⟩
            have hcs (u : S → Fin q) : combineSplit S u w₁ = combineTri u v w := funext fun i => by
              by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
                simp only [combineSplit, combineTri, v, w, hS, hT, dite_true, dite_false]
            simpa only [WithLp.ofLp_toLp, hcs, htri_S, htri_T, htri_C] using (g w).property.left v,
           fun w₂ => by
            let u : S → Fin q := fun i =>
              w₂ ⟨i.val, Finset.mem_compl.mpr (Finset.disjoint_left.mp hST i.property)⟩
            let w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q := fun i =>
              w₂ ⟨i.val, Finset.mem_compl.mpr fun hT =>
                Finset.mem_compl.mp i.property (Finset.mem_union_right S hT)⟩
            have hcs (v : T → Fin q) : combineSplit T v w₂ = combineTri u v w := funext fun i => by
              by_cases hS : i ∈ S
              · simp only [combineSplit, combineTri, u, hS, Finset.disjoint_left.mp hST hS,
                  dite_true, dite_false]
              · by_cases hT : i ∈ T <;>
                  simp only [combineSplit, combineTri, w, hS, hT, dite_true, dite_false]
            simpa only [WithLp.ofLp_toLp, hcs, htri_S, htri_T, htri_C] using
              (g w).property.right u⟩⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => funext fun _ => Subtype.ext rfl
      left_inv := fun ψ => by
        ext x
        exact congrArg ψ.val.ofLp ((triEquiv hST).left_inv x)
      right_inv := fun g => funext fun w => Subtype.ext <| funext fun ⟨u, v⟩ => by
        change (g _).val _ = (g w).val (u, v)
        rw [htri_C, htri_S, htri_T] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin, Finset.card_union_of_disjoint hST, Nat.sub_add_eq,
    finrank_bipartiteTensorSubspace, Nat.mul_assoc]

/-- **Disjoint-support subspace intersection factorization**: for disjoint `S, T ⊆ Fin n`,
`relDim (liftSubspace S W₁ ⊓ liftSubspace T W₂)` equals
`relDim (liftSubspace S W₁) * relDim (liftSubspace T W₂)`. -/
theorem relDim_liftSubspace_inf_of_disjoint (hq : 1 ≤ q) {S T : Finset (Fin n)}
    (hST : Disjoint S T) (W₁ : Submodule ℂ ((S → Fin q) → ℂ))
    (W₂ : Submodule ℂ ((T → Fin q) → ℂ)) :
    relDim (liftSubspace S W₁ ⊓ liftSubspace T W₂) =
      relDim (liftSubspace S W₁) * relDim (liftSubspace T W₂) := by
  have hcard : S.card + T.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hST]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (S ∪ T)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hpow : (q : ℝ) ^ n =
      (q : ℝ) ^ (n - S.card - T.card) * ((q : ℝ) ^ S.card * (q : ℝ) ^ T.card) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [relDim_eq, finrank_liftSubspace_inf_of_disjoint hST, relDim_liftSubspace hq,
    relDim_liftSubspace hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hpow, mul_assoc,
    mul_div_mul_left _ _ (ne_of_gt (pow_pos hqpos (n - S.card - T.card))),
    mul_div_mul_comm]

end DisjointSupport

/-! ### Quantum `k`-SAT and the Ambainis–Kempe–Sattath Quantum Lovász Local Lemma -/

section QuantumLLL

/-- A quantum `k`-SAT (local projector frustration-free) instance on `n` qudits of local dimension
`q` with `m` local bad-subspace constraints ([Ambainis, Kempe, and
Sattath][AmbainisKempeSattath2012]). -/
structure QuantumSATInstance (n q m : ℕ) where
  /-- The subset of qudits on which constraint `i` acts nontrivially. -/
  supp : Fin m → Finset (Fin n)
  /-- The local bad-subspace orthogonal projector on `supp i`. -/
  badLocal : (i : Fin m) → Matrix (supp i → Fin q) (supp i → Fin q) ℂ
  /-- Each local constraint is an orthogonal projector. -/
  isProj : ∀ i, IsCodeProjector (badLocal i)

namespace QuantumSATInstance

variable {n q m : ℕ}

/-- The lifted bad-subspace projector `Q_i = liftOp (supp i) (badLocal i)` on the full register. -/
@[expose] def badProj (inst : QuantumSATInstance n q m) (i : Fin m) : QuditOp n q :=
  liftOp (inst.supp i) (inst.badLocal i)

/-- The satisfying ("good") subspace `ker (badProj i) = range (1 - badProj i)` of constraint `i`. -/
noncomputable def goodSubspace (inst : QuantumSATInstance n q m) (i : Fin m) :
    Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q)) :=
  codeSubspace (1 - inst.badProj i)

/-- The joint satisfying subspace `⨅ i, goodSubspace i` of all constraints. -/
noncomputable def solutionSubspace (inst : QuantumSATInstance n q m) :
    Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q)) :=
  ⨅ i : Fin m, inst.goodSubspace i

/-- The relative codimension (local failure probability) `rank(badLocal i) / q ^ |supp i|`. -/
noncomputable def relCodim (inst : QuantumSATInstance n q m) (i : Fin m) : ℝ :=
  (codeDim (inst.badLocal i) : ℝ) / (q : ℝ) ^ (inst.supp i).card

/-- The dependency neighborhood of constraint `i`: all distinct constraints whose supports overlap
`supp i`. -/
def conflictNeighbors (inst : QuantumSATInstance n q m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (inst.supp i) (inst.supp j)

/-- An instance is **frustration-free** if there exists a unit state simultaneously annihilated by
every local bad projector. -/
@[expose] def IsFrustrationFree (inst : QuantumSATInstance n q m) : Prop :=
  ∃ ψ : EuclideanSpace ℂ (QuditConfig n q), ‖ψ‖ = 1 ∧ ∀ i : Fin m, inst.badProj i *ᵥ ψ.ofLp = 0

theorem badProj_isCodeProjector (inst : QuantumSATInstance n q m) (i : Fin m) :
    IsCodeProjector (inst.badProj i) :=
  isCodeProjector_liftOp (inst.supp i) (inst.isProj i)

theorem mem_goodSubspace_iff (inst : QuantumSATInstance n q m) (i : Fin m)
    (ψ : EuclideanSpace ℂ (QuditConfig n q)) :
    ψ ∈ inst.goodSubspace i ↔ inst.badProj i *ᵥ ψ.ofLp = 0 :=
  mem_codeSubspace_one_sub_iff (inst.badProj_isCodeProjector i) ψ

theorem mem_solutionSubspace_iff (inst : QuantumSATInstance n q m)
    (ψ : EuclideanSpace ℂ (QuditConfig n q)) :
    ψ ∈ inst.solutionSubspace ↔ ∀ i : Fin m, inst.badProj i *ᵥ ψ.ofLp = 0 := by
  simp only [solutionSubspace, Submodule.mem_iInf, mem_goodSubspace_iff]

theorem goodSubspace_eq_liftSubspace (inst : QuantumSATInstance n q m) (i : Fin m) :
    inst.goodSubspace i =
      liftSubspace (inst.supp i) (LinearMap.range (1 - inst.badLocal i).mulVecLin) := by
  rw [goodSubspace, badProj, one_sub_liftOp, codeSubspace_liftOp _ (inst.isProj i).one_sub]

theorem iInf_goodSubspace_eq_liftSubspace (inst : QuantumSATInstance n q m) (I : Finset (Fin m)) :
    (⨅ j ∈ I, inst.goodSubspace j) =
      liftSubspace (I.biUnion inst.supp)
        (⨅ j ∈ I, liftLocal (inst.supp j) (I.biUnion inst.supp)
          (LinearMap.range (1 - inst.badLocal j).mulVecLin)) := by
  have hcongr : (⨅ j ∈ I, inst.goodSubspace j) =
      ⨅ j ∈ I, liftSubspace (inst.supp j)
        (LinearMap.range (1 - inst.badLocal j).mulVecLin) :=
    iInf_congr fun j => iInf_congr fun _ => inst.goodSubspace_eq_liftSubspace j
  rw [hcongr]
  exact iInf_liftSubspace I inst.supp (fun j => LinearMap.range (1 - inst.badLocal j).mulVecLin)

theorem relDim_goodSubspace (hq : 1 ≤ q) (inst : QuantumSATInstance n q m) (i : Fin m) :
    relDim (inst.goodSubspace i) = 1 - inst.relCodim i :=
  relDim_codeSubspace_one_sub_liftOp hq (inst.supp i) (inst.isProj i)

theorem isFrustrationFree_iff_finrank_pos (inst : QuantumSATInstance n q m) :
    inst.IsFrustrationFree ↔ 0 < Module.finrank ℂ inst.solutionSubspace := by
  constructor
  · rintro ⟨ψ, hψ_norm, hψ_zero⟩
    have hmem : ψ ∈ inst.solutionSubspace := (inst.mem_solutionSubspace_iff ψ).mpr hψ_zero
    have hne : ψ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hψ_norm
      exact zero_ne_one hψ_norm
    have hbot : inst.solutionSubspace ≠ ⊥ := fun h => hne ((Submodule.mem_bot ℂ).mp (h ▸ hmem))
    exact Nat.pos_of_ne_zero fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  · intro hpos
    obtain ⟨ψ, hψ_norm, hψ_mem⟩ := exists_unit_vector_of_finrank_pos hpos
    exact ⟨ψ, hψ_norm, (inst.mem_solutionSubspace_iff ψ).mp hψ_mem⟩

theorem relCodim_eq (inst : QuantumSATInstance n q m) (i : Fin m) :
    inst.relCodim i = (codeDim (inst.badLocal i) : ℝ) / (q : ℝ) ^ (inst.supp i).card := by
  unfold relCodim
  rfl

theorem mem_conflictNeighbors_iff (inst : QuantumSATInstance n q m) (i j : Fin m) :
    j ∈ inst.conflictNeighbors i ↔ j ≠ i ∧ ¬ Disjoint (inst.supp i) (inst.supp j) := by
  simp only [conflictNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

end QuantumSATInstance

variable {n q m : ℕ}

/-- Helper: if `S ⊆ T` and every `f j ∈ [0, 1]`, then `∏ j ∈ T, f j ≤ ∏ j ∈ S, f j`. -/
private theorem prod_le_prod_of_subset_of_mem_Icc {ι : Type*}
    {S T : Finset ι} (hST : S ⊆ T) {f : ι → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) :
    ∏ j ∈ T, f j ≤ ∏ j ∈ S, f j := by
  classical
  have hsplit : ∏ j ∈ T, f j = (∏ j ∈ S, f j) * ∏ j ∈ T \ S, f j := by
    rw [mul_comm, Finset.prod_sdiff hST]
  rw [hsplit]
  have hS_nonneg : 0 ≤ ∏ j ∈ S, f j := Finset.prod_nonneg fun j _ => hf0 j
  have hrest_le : ∀ U : Finset ι, ∏ j ∈ U, f j ≤ 1 := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, le_refl]
    | insert a U ha ih =>
      rw [Finset.prod_insert ha]
      calc f a * ∏ j ∈ U, f j ≤ 1 * 1 :=
            mul_le_mul (hf1 a) ih (Finset.prod_nonneg fun j _ => hf0 j) zero_le_one
        _ = 1 := mul_one 1
  calc (∏ j ∈ S, f j) * ∏ j ∈ T \ S, f j ≤ (∏ j ∈ S, f j) * 1 :=
        mul_le_mul_of_nonneg_left (hrest_le (T \ S)) hS_nonneg
    _ = ∏ j ∈ S, f j := mul_one _

/-- **Division-free AKS12 inductive bound** with respect to any dependency supergraph `Γ` covering
all overlapping pairs of constraints ([Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012]). -/
theorem quantum_lll_inductive_of_depGraph (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    (Γ : Fin m → Finset (Fin m))
    (hΓ : ∀ i j, j ≠ i → ¬ Disjoint (inst.supp i) (inst.supp j) → j ∈ Γ i)
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∀ (T : Finset (Fin m)) (i : Fin m), i ∉ T →
      (1 - x i) * relDim (⨅ j ∈ T, inst.goodSubspace j) ≤
        relDim (inst.goodSubspace i ⊓ ⨅ j ∈ T, inst.goodSubspace j) := by
  intro T
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    intro i hiT
    let T₁ : Finset (Fin m) := T.filter fun j => j ∈ Γ i
    let T₂ : Finset (Fin m) := T.filter fun j => j ∉ Γ i
    have hT_eq : T = T₁ ∪ T₂ := (Finset.filter_union_filter_not_eq (fun j => j ∈ Γ i) T).symm
    have hT₁_sub : T₁ ⊆ Γ i := fun j hj => (Finset.mem_filter.mp hj).right
    have hT₂_sub : T₂ ⊆ T := Finset.filter_subset _ T
    have hdisj_T₁T₂ : Disjoint T₁ T₂ := Finset.disjoint_filter_filter_not T T (fun j => j ∈ Γ i)
    let GT : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q)) := ⨅ j ∈ T, inst.goodSubspace j
    let GT₂ : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q)) := ⨅ j ∈ T₂, inst.goodSubspace j
    have hGT_le_GT₂ : GT ≤ GT₂ := by
      refine le_iInf₂ fun j hj => ?_
      exact iInf₂_le j (hT₂_sub hj)
    have hmod : relDim GT - relDim (inst.goodSubspace i ⊓ GT) ≤
        relDim GT₂ - relDim (inst.goodSubspace i ⊓ GT₂) := by
      have hinf_eq : (inst.goodSubspace i ⊓ GT₂) ⊓ GT = inst.goodSubspace i ⊓ GT := by
        rw [inf_assoc, inf_eq_right.mpr hGT_le_GT₂]
      have hmod₀ := relDim_sub_relDim_inf_le (X := inst.goodSubspace i ⊓ GT₂) (Y := GT) (Z := GT₂)
        inf_le_right hGT_le_GT₂
      rw [hinf_eq] at hmod₀
      exact hmod₀
    have hdisj_supp : Disjoint (inst.supp i) (T₂.biUnion inst.supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hjT : j ∈ T := (Finset.mem_filter.mp hj).left
      have hjΓ : j ∉ Γ i := (Finset.mem_filter.mp hj).right
      have hji : j ≠ i := fun heq => hiT (heq ▸ hjT)
      by_contra hnot
      exact hjΓ (hΓ i j hji hnot)
    have hfac : relDim (inst.goodSubspace i ⊓ GT₂) =
        (1 - inst.relCodim i) * relDim GT₂ := by
      rw [← inst.relDim_goodSubspace hq i, inst.goodSubspace_eq_liftSubspace i]
      change relDim (liftSubspace (inst.supp i) _ ⊓ ⨅ j ∈ T₂, inst.goodSubspace j) =
        relDim (liftSubspace (inst.supp i) _) * relDim (⨅ j ∈ T₂, inst.goodSubspace j)
      rw [inst.iInf_goodSubspace_eq_liftSubspace T₂]
      exact relDim_liftSubspace_inf_of_disjoint hq hdisj_supp _ _
    have hchain : ∀ A : Finset (Fin m), A ⊆ T₁ →
        (∏ j ∈ A, (1 - x j)) * relDim GT₂ ≤
          relDim (⨅ j ∈ T₂ ∪ A, inst.goodSubspace j) := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, one_mul, Finset.union_empty]
        exact le_refl _
      | insert a A ha ihA =>
        intro hsub
        have hA_sub : A ⊆ T₁ := (Finset.subset_insert a A).trans hsub
        have haT₁ : a ∈ T₁ := hsub (Finset.mem_insert_self a A)
        have ha_not_T₂ : a ∉ T₂ := Finset.disjoint_left.mp hdisj_T₁T₂ haT₁
        have ha_not_U : a ∉ T₂ ∪ A := by
          simp only [Finset.mem_union, not_or]
          exact ⟨ha_not_T₂, ha⟩
        have hU_sub : T₂ ∪ A ⊆ T := by
          rw [hT_eq]
          exact Finset.union_subset Finset.subset_union_right
            (hA_sub.trans Finset.subset_union_left)
        have hU_ssub : T₂ ∪ A ⊂ T :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨hU_sub, fun heq => ha_not_U (heq.symm ▸ (Finset.mem_filter.mp haT₁).left)⟩
        have hU_card : (T₂ ∪ A).card < k := by
          rw [← hcard]
          exact Finset.card_lt_card hU_ssub
        have hstep := ih (T₂ ∪ A).card hU_card (T₂ ∪ A) rfl a ha_not_U
        have h1xa : 0 ≤ 1 - x a := by linarith [(hx a).right]
        have hunion : (⨅ j ∈ T₂ ∪ insert a A, inst.goodSubspace j) =
            inst.goodSubspace a ⊓ ⨅ j ∈ T₂ ∪ A, inst.goodSubspace j := by
          rw [Finset.union_insert, Finset.iInf_insert]
        rw [hunion, Finset.prod_insert ha, mul_assoc]
        calc (1 - x a) * ((∏ j ∈ A, (1 - x j)) * relDim GT₂)
            ≤ (1 - x a) * relDim (⨅ j ∈ T₂ ∪ A, inst.goodSubspace j) :=
              mul_le_mul_of_nonneg_left (ihA hA_sub) h1xa
          _ ≤ relDim (inst.goodSubspace a ⊓ ⨅ j ∈ T₂ ∪ A, inst.goodSubspace j) := hstep
    have hT₁_bound : (∏ j ∈ T₁, (1 - x j)) * relDim GT₂ ≤ relDim GT := by
      have h := hchain T₁ (Finset.Subset.refl T₁)
      have hcomm : T₂ ∪ T₁ = T := by rw [Finset.union_comm, ← hT_eq]
      rwa [hcomm] at h
    have hP_le : (∏ j ∈ Γ i, (1 - x j)) ≤ ∏ j ∈ T₁, (1 - x j) :=
      prod_le_prod_of_subset_of_mem_Icc hT₁_sub
        (fun j => by linarith [(hx j).right]) (fun j => by linarith [(hx j).left])
    have hP_GT₂ : (∏ j ∈ Γ i, (1 - x j)) * relDim GT₂ ≤ relDim GT :=
      le_trans (mul_le_mul_of_nonneg_right hP_le (relDim_nonneg GT₂)) hT₁_bound
    have hdiff : relDim GT - relDim (inst.goodSubspace i ⊓ GT) ≤ x i * relDim GT := by
      calc relDim GT - relDim (inst.goodSubspace i ⊓ GT)
          ≤ relDim GT₂ - relDim (inst.goodSubspace i ⊓ GT₂) := hmod
        _ = inst.relCodim i * relDim GT₂ := by rw [hfac]; ring
        _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * relDim GT₂ :=
            mul_le_mul_of_nonneg_right (hcond i) (relDim_nonneg GT₂)
        _ = x i * ((∏ j ∈ Γ i, (1 - x j)) * relDim GT₂) := by ring
        _ ≤ x i * relDim GT := mul_le_mul_of_nonneg_left hP_GT₂ (hx i).left
    change (1 - x i) * relDim GT ≤ relDim (inst.goodSubspace i ⊓ GT)
    linarith

/-- **Division-free AKS12 inductive bound** on `inst.conflictNeighbors`. -/
theorem quantum_lll_inductive (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ inst.conflictNeighbors i, (1 - x j))
    (T : Finset (Fin m)) (i : Fin m) (hi : i ∉ T) :
    (1 - x i) * relDim (⨅ j ∈ T, inst.goodSubspace j) ≤
      relDim (inst.goodSubspace i ⊓ ⨅ j ∈ T, inst.goodSubspace j) :=
  quantum_lll_inductive_of_depGraph hq inst inst.conflictNeighbors
    (fun i j hne hnot => by
      simp only [QuantumSATInstance.conflictNeighbors, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hne, hnot⟩)
    x hx hcond T i hi

/-- **Asymmetric Quantum Lovász Local Lemma** for an arbitrary dependency supergraph `Γ`
([Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012]). -/
theorem quantum_lll_asymmetric_of_depGraph (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    (Γ : Fin m → Finset (Fin m))
    (hΓ : ∀ i j, j ≠ i → ¬ Disjoint (inst.supp i) (inst.supp j) → j ∈ Γ i)
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    (q : ℝ) ^ n * ∏ i : Fin m, (1 - x i) ≤ (Module.finrank ℂ inst.solutionSubspace : ℝ) ∧
      0 < Module.finrank ℂ inst.solutionSubspace ∧ inst.IsFrustrationFree := by
  have hind := quantum_lll_inductive_of_depGraph hq inst Γ hΓ x hx hcond
  have hS : ∀ S : Finset (Fin m),
      ∏ i ∈ S, (1 - x i) ≤ relDim (⨅ i ∈ S, inst.goodSubspace i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, iInf_false, iInf_top, relDim_top hq,
        le_refl]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.iInf_insert]
      have h1xa : 0 ≤ 1 - x a := by linarith [(hx a).right]
      calc (1 - x a) * ∏ i ∈ S, (1 - x i)
          ≤ (1 - x a) * relDim (⨅ i ∈ S, inst.goodSubspace i) :=
            mul_le_mul_of_nonneg_left ih h1xa
        _ ≤ relDim (inst.goodSubspace a ⊓ ⨅ i ∈ S, inst.goodSubspace i) := hind S a ha
  have huniv : ∏ i : Fin m, (1 - x i) ≤ relDim inst.solutionSubspace := by
    have h := hS Finset.univ
    simpa only [QuantumSATInstance.solutionSubspace, Finset.mem_univ, iInf_true] using h
  have hqpos : (0 : ℝ) < (q : ℝ) ^ n :=
    pow_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq) n
  have hfin_ge : (q : ℝ) ^ n * ∏ i : Fin m, (1 - x i) ≤
      (Module.finrank ℂ inst.solutionSubspace : ℝ) := by
    rw [relDim_eq] at huniv
    have hmul := mul_le_mul_of_nonneg_left huniv (le_of_lt hqpos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hqpos)] at hmul
  have hprod_pos : 0 < ∏ i : Fin m, (1 - x i) :=
    Finset.prod_pos fun i _ => by linarith [(hx i).right]
  have hfin_pos : 0 < Module.finrank ℂ inst.solutionSubspace := by
    have hreal_pos : (0 : ℝ) < (Module.finrank ℂ inst.solutionSubspace : ℝ) :=
      lt_of_lt_of_le (mul_pos hqpos hprod_pos) hfin_ge
    exact_mod_cast hreal_pos
  exact ⟨hfin_ge, hfin_pos, (inst.isFrustrationFree_iff_finrank_pos).mpr hfin_pos⟩

/-- **Asymmetric Quantum Lovász Local Lemma**
([Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012]): if there exist weights
`x : Fin m → [0, 1)` such that `relCodim i ≤ x i * ∏ j ∈ conflictNeighbors i, (1 - x j)` for every
constraint `i`, then `dim(solutionSubspace) ≥ q^n * ∏ i, (1 - x i) > 0` and the instance is
frustration-free. -/
theorem quantum_lll_asymmetric (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ inst.conflictNeighbors i, (1 - x j)) :
    (q : ℝ) ^ n * ∏ i : Fin m, (1 - x i) ≤ (Module.finrank ℂ inst.solutionSubspace : ℝ) ∧
      0 < Module.finrank ℂ inst.solutionSubspace ∧ inst.IsFrustrationFree :=
  quantum_lll_asymmetric_of_depGraph hq inst inst.conflictNeighbors
    (fun i j hne hnot => by
      simp only [QuantumSATInstance.conflictNeighbors, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hne, hnot⟩)
    x hx hcond

/-- **Symmetric Quantum Lovász Local Lemma** (`e · p · (d + 1) ≤ 1`, covering both `d = 0` and
`1 ≤ d`) ([Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012]). -/
theorem quantum_lll_symmetric_kQSAT (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    {p : ℝ} {d : ℕ}
    (hp : ∀ i, inst.relCodim i ≤ p)
    (hd : ∀ i, (inst.conflictNeighbors i).card ≤ d)
    (hlll : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < Module.finrank ℂ inst.solutionSubspace ∧ inst.IsFrustrationFree := by
  by_cases hd0 : d = 0
  · subst hd0
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have he_gt_one : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    let x : Fin m → ℝ := fun _ => (Real.exp 1)⁻¹
    have hx : ∀ i, 0 ≤ x i ∧ x i < 1 := fun _ =>
      ⟨inv_nonneg.mpr (le_of_lt he_pos), inv_lt_one_of_one_lt₀ he_gt_one⟩
    have hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ inst.conflictNeighbors i, (1 - x j) := by
      intro i
      have hempty : inst.conflictNeighbors i = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd i))
      rw [hempty, Finset.prod_empty, mul_one]
      have hp_le : p ≤ (Real.exp 1)⁻¹ := by
        have h1 : Real.exp 1 * p ≤ 1 := by
          simpa only [Nat.cast_zero, zero_add, mul_one] using hlll
        simpa only [mul_one] using (le_inv_mul_iff₀ he_pos).mpr h1
      exact le_trans (hp i) hp_le
    have hres := quantum_lll_asymmetric hq inst x hx hcond
    exact ⟨hres.right.left, hres.right.right⟩
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    let x : Fin m → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    have hx : ∀ i, 0 ≤ x i ∧ x i < 1 := fun _ => by
      refine ⟨div_nonneg zero_le_one (le_of_lt hd1_pos), ?_⟩
      rw [div_lt_one hd1_pos]
      linarith
    have h1x_eq : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by
      field_simp [ne_of_gt hd1_pos]
      ring
    have h1x_nonneg : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
      rw [h1x_eq]; exact div_nonneg (le_of_lt hd_pos) (le_of_lt hd1_pos)
    have h1x_le_one : 1 - 1 / ((d : ℝ) + 1) ≤ 1 := by
      linarith [div_nonneg zero_le_one (le_of_lt hd1_pos)]
    have hexp_inv : (Real.exp 1)⁻¹ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
      have hstep : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (d : ℝ))]
      have hpow_le : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
        calc (1 + 1 / (d : ℝ)) ^ d
            ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) hstep d
          _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_natCast_mul d (1 / (d : ℝ))).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel (ne_of_gt hd_pos)]
      have hinv_eq : (1 + 1 / (d : ℝ))⁻¹ = 1 - 1 / ((d : ℝ) + 1) := by
        rw [h1x_eq]
        field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
      have hpow_pos : (0 : ℝ) < (1 + 1 / (d : ℝ)) ^ d := pow_pos (by positivity) d
      rw [← hinv_eq, inv_pow]
      exact inv_anti₀ hpow_pos hpow_le
    have hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ inst.conflictNeighbors i, (1 - x j) := by
      intro i
      simp only [x, Finset.prod_const]
      have hpow_mono : (1 - 1 / ((d : ℝ) + 1)) ^ d ≤
          (1 - 1 / ((d : ℝ) + 1)) ^ (inst.conflictNeighbors i).card :=
        pow_le_pow_of_le_one h1x_nonneg h1x_le_one (hd i)
      have hp_le : p ≤ (1 / ((d : ℝ) + 1)) * (Real.exp 1)⁻¹ := by
        have hdenom : 0 < Real.exp 1 * ((d : ℝ) + 1) := mul_pos he_pos hd1_pos
        have hmul : p * (Real.exp 1 * ((d : ℝ) + 1)) ≤ 1 := by linarith
        calc p = (p * (Real.exp 1 * ((d : ℝ) + 1))) / (Real.exp 1 * ((d : ℝ) + 1)) := by
              field_simp [ne_of_gt he_pos, ne_of_gt hd1_pos]
          _ ≤ 1 / (Real.exp 1 * ((d : ℝ) + 1)) := div_le_div_of_nonneg_right hmul (le_of_lt hdenom)
          _ = (1 / ((d : ℝ) + 1)) * (Real.exp 1)⁻¹ := by
              field_simp [ne_of_gt he_pos, ne_of_gt hd1_pos]
      calc inst.relCodim i ≤ p := hp i
        _ ≤ (1 / ((d : ℝ) + 1)) * (Real.exp 1)⁻¹ := hp_le
        _ ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d :=
            mul_le_mul_of_nonneg_left hexp_inv (div_nonneg zero_le_one (le_of_lt hd1_pos))
        _ ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ (inst.conflictNeighbors i).card :=
            mul_le_mul_of_nonneg_left hpow_mono (div_nonneg zero_le_one (le_of_lt hd1_pos))
    have hres := quantum_lll_asymmetric hq inst x hx hcond
    exact ⟨hres.right.left, hres.right.right⟩

/-- **Rational symmetric Quantum Lovász Local Lemma** (`4 · p · d ≤ 1` for `1 ≤ d`): an elementary
exponential-free criterion obtained by choosing `x_i = 1 / (2 d)` and applying Bernoulli's
inequality. -/
theorem quantum_lll_symmetric_rational (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    {p : ℝ} {d : ℕ} (hd1 : 1 ≤ d)
    (hp : ∀ i, inst.relCodim i ≤ p)
    (hd : ∀ i, (inst.conflictNeighbors i).card ≤ d)
    (hlll : 4 * p * (d : ℝ) ≤ 1) :
    0 < Module.finrank ℂ inst.solutionSubspace ∧ inst.IsFrustrationFree := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by cast_linarith [hd1]
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  let x : Fin m → ℝ := fun _ => 1 / (2 * (d : ℝ))
  have hx : ∀ i, 0 ≤ x i ∧ x i < 1 := fun _ => by
    refine ⟨div_nonneg zero_le_one (le_of_lt h2d_pos), ?_⟩
    rw [div_lt_one h2d_pos]
    linarith
  have h1x_nonneg : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 := (div_le_one h2d_pos).mpr (by linarith)
    linarith
  have h1x_le_one : 1 - 1 / (2 * (d : ℝ)) ≤ 1 := by
    linarith [div_nonneg zero_le_one (le_of_lt h2d_pos)]
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (d : ℝ))) ^ d := by
    have ha : (-2 : ℝ) ≤ -(1 / (2 * (d : ℝ))) := by
      have : 1 / (2 * (d : ℝ)) ≤ 1 := (div_le_one h2d_pos).mpr (by linarith)
      linarith
    have h1 := one_add_mul_le_pow ha d
    have hval : 1 + (d : ℝ) * (-(1 / (2 * (d : ℝ)))) = (1 / 2 : ℝ) := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < (d : ℝ))]
      ring
    have hsub : 1 + -(1 / (2 * (d : ℝ))) = 1 - 1 / (2 * (d : ℝ)) := by ring
    rwa [hval, hsub] at h1
  have hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ inst.conflictNeighbors i, (1 - x j) := by
    intro i
    simp only [x, Finset.prod_const]
    have hpow_mono : (1 - 1 / (2 * (d : ℝ))) ^ d ≤
        (1 - 1 / (2 * (d : ℝ))) ^ (inst.conflictNeighbors i).card :=
      pow_le_pow_of_le_one h1x_nonneg h1x_le_one (hd i)
    have hp_le : p ≤ (1 / (2 * (d : ℝ))) * (1 / 2 : ℝ) := by
      have h4d_pos : (0 : ℝ) < 4 * (d : ℝ) := by linarith
      have hmul : p * (4 * (d : ℝ)) ≤ 1 := by linarith
      calc p = (p * (4 * (d : ℝ))) / (4 * (d : ℝ)) := by field_simp [ne_of_gt h4d_pos]
        _ ≤ 1 / (4 * (d : ℝ)) := div_le_div_of_nonneg_right hmul (le_of_lt h4d_pos)
        _ = (1 / (2 * (d : ℝ))) * (1 / 2 : ℝ) := by field_simp [ne_of_gt h2d_pos]; ring
    calc inst.relCodim i ≤ p := hp i
      _ ≤ (1 / (2 * (d : ℝ))) * (1 / 2 : ℝ) := hp_le
      _ ≤ (1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left hbern (div_nonneg zero_le_one (le_of_lt h2d_pos))
      _ ≤ (1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) ^ (inst.conflictNeighbors i).card :=
          mul_le_mul_of_nonneg_left hpow_mono (div_nonneg zero_le_one (le_of_lt h2d_pos))
  have hres := quantum_lll_asymmetric hq inst x hx hcond
  exact ⟨hres.right.left, hres.right.right⟩

end QuantumLLL

end Cslib.Quantum
