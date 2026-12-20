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
  rw [relDim_eq, finrank_top, finrank_quditSpace, Nat.cast_pow,
    div_self (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))]

theorem relDim_le_one (hq : 1 ≤ q)
    (V : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) :
    relDim V ≤ 1 :=
  (relDim_mono le_top).trans_eq (relDim_top hq)

theorem relDim_pos_iff (hq : 1 ≤ q)
    (V : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q))) :
    0 < relDim V ↔ 0 < Module.finrank ℂ V := by
  rw [relDim_eq, div_pos_iff_of_pos_right (pow_pos (by exact_mod_cast (by omega : 0 < q)) n),
    Nat.cast_pos]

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
  simp only [relDim_eq, ← sub_div]
  exact div_le_div_of_nonneg_right (by cast_linarith [hnat]) (by positivity)

/-- A subspace of `EuclideanSpace ℂ ι` with positive complex dimension contains a unit vector. -/
theorem exists_unit_vector_of_finrank_pos {ι : Type*} [Fintype ι]
    {V : Submodule ℂ (EuclideanSpace ℂ ι)} (hpos : 0 < Module.finrank ℂ V) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ ψ ∈ V := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : V = ⊥) =>
    Nat.ne_of_gt hpos (by rw [h, finrank_bot])
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, V.smul_mem _ hv_mem⟩
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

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
  have hcomb {w : (Tᶜ : Finset (Fin n)) → Fin q} {z : (T \ S : Finset (Fin n)) → Fin q}
      {w' : (Sᶜ : Finset (Fin n)) → Fin q}
      (hz : ∀ (i : Fin n) (hT : i ∈ T) (hS : i ∉ S),
        z ⟨i, Finset.mem_sdiff.mpr ⟨hT, hS⟩⟩ = w' ⟨i, Finset.mem_compl.mpr hS⟩)
      (hw : ∀ (i : Fin n) (hT : i ∉ T) (hS : i ∉ S),
        w ⟨i, Finset.mem_compl.mpr hT⟩ = w' ⟨i, Finset.mem_compl.mpr hS⟩)
      (u : S → Fin q) :
      combineSplit T (combineLocal (S := S) (T := T) u z) w = combineSplit S u w' := by
    funext i
    by_cases hiS : i ∈ S
    · simp only [combineSplit, combineLocal, hiS, hST hiS, dite_true]
    · by_cases hiT : i ∈ T
      · simp only [combineSplit, combineLocal, hiS, hiT, dite_true, dite_false, hz i hiT hiS]
      · simp only [combineSplit, hiS, hiT, dite_false, hw i hiT hiS]
  ext ψ
  simp only [mem_liftSubspace_iff, mem_liftLocal_iff]
  refine ⟨fun hψ w z => ?_, fun hψ w' => ?_⟩
  · let w' : (Sᶜ : Finset (Fin n)) → Fin q := fun i =>
      if hT : i.val ∈ T then
        z ⟨i.val, Finset.mem_sdiff.mpr ⟨hT, Finset.mem_compl.mp i.property⟩⟩
      else w ⟨i.val, Finset.mem_compl.mpr hT⟩
    simpa only [hcomb (w := w) (z := z) (w' := w')
      (fun i hT _ => by simp only [w', hT, dite_true])
      (fun i hT _ => by simp only [w', hT, dite_false])] using hψ w'
  · let w : (Tᶜ : Finset (Fin n)) → Fin q := fun i =>
      w' ⟨i.val, Finset.mem_compl.mpr fun hS => Finset.mem_compl.mp i.property (hST hS)⟩
    let z : (T \ S : Finset (Fin n)) → Fin q := fun i =>
      w' ⟨i.val, Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.property).2⟩
    simpa only [← hcomb (w := w) (z := z) (fun _ _ _ => rfl) (fun _ _ _ => rfl)] using hψ w z

/-- **Intersection closure of lifted subspaces**: any finite intersection
`⨅ j ∈ I, liftSubspace (S j) (W j)` is a lifted subspace supported on `I.biUnion S`. -/
theorem iInf_liftSubspace {ι : Type*} (I : Finset ι) (S : ι → Finset (Fin n))
    (W : (j : ι) → Submodule ℂ ((S j → Fin q) → ℂ)) :
    (⨅ j ∈ I, liftSubspace (S j) (W j)) =
      liftSubspace (I.biUnion S) (⨅ j ∈ I, liftLocal (S j) (I.biUnion S) (W j)) := by
  rw [liftSubspace_iInf]
  exact iInf_congr fun j => iInf_congr fun hj =>
    liftSubspace_mono (Finset.subset_biUnion_of_mem S hj) (W j)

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
      liftSubspace S W := fun w => by
  simpa only [WithLp.ofLp_toLp, combineSplit_restrict_compl, combineSplit_restrict_mem] using
    (g w).property

private theorem liftSubspaceEquiv_left_inv (S : Finset (Fin n))
    (W : Submodule ℂ ((S → Fin q) → ℂ)) (ψ : liftSubspace S W) :
    (⟨WithLp.toLp 2 fun x : Fin n → Fin q =>
        ψ.val.ofLp (combineSplit S (fun i => x i.val) (fun i => x i.val)),
      liftSubspaceEquiv_invFun_mem S W
        (fun w => ⟨fun u => ψ.val.ofLp (combineSplit S u w), ψ.property w⟩)⟩ :
      liftSubspace S W) = ψ := by
  ext x
  exact congrArg ψ.val.ofLp ((configSplitEquiv S).left_inv x)

private theorem liftSubspaceEquiv_right_inv (S : Finset (Fin n))
    (W : Submodule ℂ ((S → Fin q) → ℂ)) (g : ((Sᶜ : Finset (Fin n)) → Fin q) → W) :
    (fun w =>
      (⟨fun u => (g (fun i : (Sᶜ : Finset (Fin n)) => combineSplit S u w i.val)).val
          (fun i : S => combineSplit S u w i.val),
        liftSubspaceEquiv_invFun_mem S W g w⟩ : W)) = g :=
  funext fun w => Subtype.ext <| funext fun u => by
    simp only [combineSplit_restrict_compl, combineSplit_restrict_mem]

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
  have hS : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [relDim_eq, finrank_liftSubspace, Nat.cast_mul, Nat.cast_pow,
    show (q : ℝ) ^ n = (q : ℝ) ^ (n - S.card) * (q : ℝ) ^ S.card by
      rw [← pow_add, Nat.sub_add_cancel hS],
    mul_div_mul_left _ _ (pow_ne_zero _ hq0)]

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
    IsCodeProjector (liftOp S P) :=
  ⟨by rw [IsHermitian, liftOp_conjTranspose, hP.conjTranspose_eq],
   by rw [liftOp_mul, hP.idempotent]⟩

/-- Action of `liftOp S A` on a vector, evaluated on a split configuration `combineSplit S u₀ w`. -/
theorem liftOp_mulVec_combineSplit (S : Finset (Fin n))
    (A : Matrix (S → Fin q) (S → Fin q) ℂ) (v : QuditConfig n q → ℂ)
    (u₀ : S → Fin q) (w : (Sᶜ : Finset (Fin n)) → Fin q) :
    (liftOp S A *ᵥ v) (combineSplit S u₀ w) =
      (A *ᵥ (fun u : S → Fin q => v (combineSplit S u w))) u₀ := by
  simp only [mulVec, dotProduct]
  rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · change liftOp S A (combineSplit S u₀ w) (combineSplit S u w) * v (combineSplit S u w) =
      A u₀ u * v (combineSplit S u w)
    rw [liftOp_apply, ite_eq_left fun i hi => by simp only [combineSplit, hi, dite_false],
      combineSplit_restrict_mem, combineSplit_restrict_mem]
  · intro w' _ hww'
    change liftOp S A (combineSplit S u₀ w) (combineSplit S u w') * _ = 0
    rw [liftOp_apply, ite_eq_right fun h => hww' <| funext fun i => by
      simpa only [combineSplit, Finset.mem_compl.mp i.property, dite_false] using
        (h i.val (Finset.mem_compl.mp i.property)).symm, zero_mul]

/-- The code subspace of a lifted orthogonal projector `liftOp S P` coincides with the lifted
subspace of `LinearMap.range P.mulVecLin`. -/
theorem codeSubspace_liftOp (S : Finset (Fin n))
    {P : Matrix (S → Fin q) (S → Fin q) ℂ} (hP : IsCodeProjector P) :
    codeSubspace (liftOp S P) = liftSubspace S (LinearMap.range P.mulVecLin) := by
  ext ψ
  rw [(isCodeProjector_liftOp S hP).mem_codeSubspace_iff, mem_liftSubspace_iff]
  refine ⟨fun hψ w => ⟨fun u => ψ.ofLp (combineSplit S u w), funext fun u₀ => by
      rw [Matrix.mulVecLin_apply, ← liftOp_mulVec_combineSplit, hψ]⟩,
    fun hψ => funext fun x => ?_⟩
  have hx : combineSplit S (fun i => x i.val) (fun i => x i.val) = x :=
    (configSplitEquiv S).left_inv x
  obtain ⟨v, hv⟩ := hψ (fun i => x i.val)
  calc (liftOp S P *ᵥ ψ.ofLp) x
      = (P *ᵥ (fun u => ψ.ofLp (combineSplit S u (fun i => x i.val)))) (fun i => x i.val) := by
        conv_lhs => rw [← hx]
        rw [liftOp_mulVec_combineSplit]
    _ = (P *ᵥ (P *ᵥ v)) (fun i => x i.val) := by rw [← hv]; rfl
    _ = ψ.ofLp x := by
        rw [mulVec_mulVec, hP.idempotent, ← Matrix.mulVecLin_apply, hv]
        exact congrArg ψ.ofLp hx

theorem relDim_codeSubspace_liftOp (hq : 1 ≤ q) (S : Finset (Fin n))
    {P : Matrix (S → Fin q) (S → Fin q) ℂ} (hP : IsCodeProjector P) :
    relDim (codeSubspace (liftOp S P)) = (codeDim P : ℝ) / (q : ℝ) ^ S.card := by
  rw [codeSubspace_liftOp S hP, relDim_liftSubspace hq,
    Matrix.finrank_range_mulVecLin, codeDim_eq_rank]

/-- Complementary code projectors have dimensions summing to the ambient dimension. -/
theorem codeDim_one_sub_add_codeDim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) :
    codeDim (1 - P) + codeDim P = Fintype.card ι :=
  Nat.cast_injective (R := ℂ) <| by
    rw [Nat.cast_add, ← hP.one_sub.trace_eq_codeDim, ← hP.trace_eq_codeDim, trace_sub, trace_one,
      sub_add_cancel]

/-- A vector lies in `codeSubspace (1 - P)` iff it is annihilated by `P`. -/
theorem mem_codeSubspace_one_sub_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ codeSubspace (1 - P) ↔ P *ᵥ ψ.ofLp = 0 := by
  rw [hP.one_sub.mem_codeSubspace_iff, sub_mulVec, one_mulVec, sub_eq_self]

/-- Relative dimension of the complementary subspace `codeSubspace (1 - liftOp S P)`. -/
theorem relDim_codeSubspace_one_sub_liftOp (hq : 1 ≤ q) (S : Finset (Fin n))
    {P : Matrix (S → Fin q) (S → Fin q) ℂ} (hP : IsCodeProjector P) :
    relDim (codeSubspace (1 - liftOp S P)) = 1 - (codeDim P : ℝ) / (q : ℝ) ^ S.card := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (codeDim (1 - P) : ℝ) + (codeDim P : ℝ) = (q : ℝ) ^ S.card := by
    exact_mod_cast (codeDim_one_sub_add_codeDim hP).trans (by simp)
  rw [one_sub_liftOp, relDim_codeSubspace_liftOp hq S hP.one_sub,
    show (codeDim (1 - P) : ℝ) = (q : ℝ) ^ S.card - codeDim P by linarith,
    sub_div, div_self (pow_ne_zero _ hq0)]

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
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Fintype.sum_equiv (triEquiv hST).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm (u : S → Fin q) (v : T → Fin q) (w : ((S ∪ T)ᶜ : Finset (Fin n)) → Fin q) :
      (liftOp S A * liftOp T B) ((triEquiv hST).symm (u, v, w))
        ((triEquiv hST).symm (u, v, w)) = A u u * B v v := by
    change (liftOp S A * liftOp T B) (combineTri u v w) (combineTri u v w) = A u u * B v v
    have h1 : (fun i : S => combineTri u v w i.val) = u :=
      congrArg Prod.fst ((triEquiv hST).right_inv (u, v, w))
    have h2 : (fun i : T => combineTri u v w i.val) = v :=
      congrArg (Prod.fst ∘ Prod.snd) ((triEquiv hST).right_inv (u, v, w))
    rw [liftOp_mul_apply_of_disjoint hST, ite_eq_left fun _ _ => rfl, h1, h2]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Finset.card_union_of_disjoint hST,
    Nat.sub_add_eq, Nat.cast_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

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
  let φ (i : Fin (Module.finrank ℂ W₁)) : (α → ℂ) →ₗ[ℂ] ℂ :=
    (b₁.coord i).comp (W₁.projectionOnto Q₁ hQ₁)
  have hφ (i : Fin (Module.finrank ℂ W₁)) (v : W₁) : φ i v.val = b₁.repr v i := by
    change b₁.coord i (W₁.projectionOnto Q₁ hQ₁ v.val) = _
    rw [Submodule.projectionOnto_apply_left hQ₁]
    rfl
  let e : bipartiteTensorSubspace W₁ W₂ ≃ₗ[ℂ] (Fin (Module.finrank ℂ W₁) → W₂) :=
    { toFun := fun M i => ⟨fun b => φ i (fun a => M.val (a, b)), by
        have heq : (fun b => φ i (fun a => M.val (a, b))) =
            ∑ a : α, φ i (Pi.single a 1) • (fun b => M.val (a, b)) := funext fun b => by
          rw [← (Pi.basisFun ℂ α).sum_repr (fun a => M.val (a, b)), map_sum]
          simp [Pi.basisFun_apply, mul_comm]
        exact heq ▸ W₂.sum_mem fun a _ => W₂.smul_mem _ (M.property.2 a)⟩
      invFun := fun g => ⟨fun p => ∑ i, (g i).val p.2 * (b₁ i).val p.1,
        ⟨fun b => by
          have hcol : (fun a => ∑ i, (g i).val b * (b₁ i).val a) =
              ∑ i, (g i).val b • (b₁ i).val := funext fun _ => by simp [smul_eq_mul]
          exact hcol ▸ W₁.sum_mem fun i _ => W₁.smul_mem ((g i).val b) (b₁ i).property,
         fun a => by
          have hrow : (fun b => ∑ i, (g i).val b * (b₁ i).val a) =
              ∑ i, (b₁ i).val a • (g i).val := funext fun _ => by simp [smul_eq_mul, mul_comm]
          exact hrow ▸ W₂.sum_mem fun i _ => W₂.smul_mem ((b₁ i).val a) (g i).property⟩⟩
      map_add' := fun _ _ => funext fun i => Subtype.ext <| funext fun _ => map_add (φ i) _ _
      map_smul' := fun _ _ => funext fun i => Subtype.ext <| funext fun _ => map_smul (φ i) _ _
      left_inv := fun M => Subtype.ext <| funext fun ⟨a, b⟩ => by
        simpa only [hφ _ ⟨_, M.property.1 b⟩, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun (congrArg Subtype.val (b₁.sum_repr ⟨fun a => M.val (a, b), M.property.1 b⟩)) a
      right_inv := fun g => funext fun i => Subtype.ext <| funext fun b => by
        dsimp only
        have hcol : (fun a => ∑ j, (g j).val b * (b₁ j).val a) =
            ∑ j, (g j).val b • (b₁ j).val := funext fun _ => by simp [smul_eq_mul]
        rw [hcol, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [map_smul, hφ, b₁.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · intro j _ hj
          rw [map_smul, hφ, b₁.repr_self, Finsupp.single_eq_of_ne (Ne.symm hj), smul_zero] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Exact complex dimension of the intersection of two subspaces lifted from disjoint subsystems:
`finrank (liftSubspace S W₁ ⊓ liftSubspace T W₂)` equals
`q ^ (n - S.card - T.card) * finrank W₁ * finrank W₂`. -/
theorem finrank_liftSubspace_inf_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (W₁ : Submodule ℂ ((S → Fin q) → ℂ)) (W₂ : Submodule ℂ ((T → Fin q) → ℂ)) :
    Module.finrank ℂ ↥(liftSubspace S W₁ ⊓ liftSubspace T W₂) =
      q ^ (n - S.card - T.card) * Module.finrank ℂ W₁ * Module.finrank ℂ W₂ := by
  let eST : (S → Fin q) × (T → Fin q) ≃ ((S ∪ T : Finset (Fin n)) → Fin q) :=
    { toFun := fun p i =>
        if hS : i.val ∈ S then p.1 ⟨i.val, hS⟩
        else p.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hS⟩
      invFun := fun x =>
        (fun i => x ⟨i.val, Finset.mem_union_left T i.property⟩,
         fun i => x ⟨i.val, Finset.mem_union_right S i.property⟩)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp [i.property])
        (funext fun i => by simp [Finset.disjoint_right.mp hST i.property])
      right_inv := fun _ => funext fun i => by by_cases hS : i.val ∈ S <;> simp [hS] }
  let E := LinearEquiv.funCongrLeft ℂ ℂ eST
  have hmap : Submodule.map E.symm.toLinearMap (bipartiteTensorSubspace W₁ W₂) =
      liftLocal S (S ∪ T) W₁ ⊓ liftLocal T (S ∪ T) W₂ := by
    ext v
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_inf, mem_liftLocal_iff,
      mem_liftLocal_iff]
    change ((∀ b, (fun a => v (eST (a, b))) ∈ W₁) ∧ (∀ a, (fun b => v (eST (a, b))) ∈ W₂)) ↔ _
    refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun z => ?_, fun z => ?_⟩, fun ⟨h₁, h₂⟩ => ⟨fun b => ?_, fun a => ?_⟩⟩
    · simpa only [show ∀ u, combineLocal (S := S) (T := S ∪ T) u z =
          eST (u, fun i => z ⟨i.val, Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right S i.property, Finset.disjoint_right.mp hST i.property⟩⟩)
        from fun _ => funext fun i => by by_cases hS : i.val ∈ S <;> simp [combineLocal, eST, hS]]
        using h₁ _
    · simpa only [show ∀ u, combineLocal (S := T) (T := S ∪ T) u z =
          eST (fun i => z ⟨i.val, Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left T i.property, Finset.disjoint_left.mp hST i.property⟩⟩, u)
        from fun _ => funext fun i => by
          by_cases hS : i.val ∈ S
          · simp [combineLocal, eST, hS, Finset.disjoint_left.mp hST hS]
          · simp [combineLocal, eST, hS, (Finset.mem_union.mp i.property).resolve_left hS]]
        using h₂ _
    · simpa only [show ∀ a, eST (a, b) = combineLocal (S := S) (T := S ∪ T) a
          (fun i => b ⟨i.val, (Finset.mem_union.mp (Finset.mem_sdiff.mp i.property).1).resolve_left
            (Finset.mem_sdiff.mp i.property).2⟩)
        from fun _ => funext fun i => by by_cases hS : i.val ∈ S <;> simp [combineLocal, eST, hS]]
        using h₁ _
    · simpa only [show ∀ b, eST (a, b) = combineLocal (S := T) (T := S ∪ T) b
          (fun i => a ⟨i.val, (Finset.mem_union.mp (Finset.mem_sdiff.mp i.property).1).resolve_right
            (Finset.mem_sdiff.mp i.property).2⟩)
        from fun _ => funext fun i => by
          by_cases hS : i.val ∈ S
          · simp [combineLocal, eST, hS, Finset.disjoint_left.mp hST hS]
          · simp [combineLocal, eST, hS, (Finset.mem_union.mp i.property).resolve_left hS]]
        using h₂ _
  rw [liftSubspace_mono (T := S ∪ T) Finset.subset_union_left,
    liftSubspace_mono (T := S ∪ T) Finset.subset_union_right,
    ← liftSubspace_inf, finrank_liftSubspace, ← hmap, LinearEquiv.finrank_map_eq,
    finrank_bipartiteTensorSubspace, Finset.card_union_of_disjoint hST, Nat.sub_add_eq,
    Nat.mul_assoc]

/-- **Disjoint-support subspace intersection factorization**: for disjoint `S, T ⊆ Fin n`,
`relDim (liftSubspace S W₁ ⊓ liftSubspace T W₂)` equals
`relDim (liftSubspace S W₁) * relDim (liftSubspace T W₂)`. -/
theorem relDim_liftSubspace_inf_of_disjoint (hq : 1 ≤ q) {S T : Finset (Fin n)}
    (hST : Disjoint S T) (W₁ : Submodule ℂ ((S → Fin q) → ℂ))
    (W₂ : Submodule ℂ ((T → Fin q) → ℂ)) :
    relDim (liftSubspace S W₁ ⊓ liftSubspace T W₂) =
      relDim (liftSubspace S W₁) * relDim (liftSubspace T W₂) := by
  have hcard : S.card + T.card ≤ n := by
    simpa only [Finset.card_union_of_disjoint hST, Fintype.card_fin] using
      Finset.card_le_univ (S ∪ T)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [relDim_eq, finrank_liftSubspace_inf_of_disjoint hST, relDim_liftSubspace hq,
    relDim_liftSubspace hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    show (q : ℝ) ^ n = (q : ℝ) ^ (n - S.card - T.card) * ((q : ℝ) ^ S.card * (q : ℝ) ^ T.card) by
      rw [← pow_add, ← pow_add]; congr 1; omega,
    mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hq0), mul_div_mul_comm]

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
  simpa only [inst.goodSubspace_eq_liftSubspace] using
    iInf_liftSubspace I inst.supp (fun j => LinearMap.range (1 - inst.badLocal j).mulVecLin)

theorem relDim_goodSubspace (hq : 1 ≤ q) (inst : QuantumSATInstance n q m) (i : Fin m) :
    relDim (inst.goodSubspace i) = 1 - inst.relCodim i :=
  relDim_codeSubspace_one_sub_liftOp hq (inst.supp i) (inst.isProj i)

theorem isFrustrationFree_iff_finrank_pos (inst : QuantumSATInstance n q m) :
    inst.IsFrustrationFree ↔ 0 < Module.finrank ℂ inst.solutionSubspace := by
  refine ⟨fun ⟨ψ, hψ_norm, hψ_zero⟩ => Nat.pos_of_ne_zero fun h0 => ?_,
    fun hpos => let ⟨ψ, h1, h2⟩ := exists_unit_vector_of_finrank_pos hpos
      ⟨ψ, h1, (inst.mem_solutionSubspace_iff ψ).mp h2⟩⟩
  have hψ0 : ψ = 0 := (Submodule.mem_bot ℂ).mp <|
    (Submodule.finrank_eq_zero.mp h0) ▸ (inst.mem_solutionSubspace_iff ψ).mpr hψ_zero
  simp [hψ0] at hψ_norm

theorem relCodim_eq (inst : QuantumSATInstance n q m) (i : Fin m) :
    inst.relCodim i = (codeDim (inst.badLocal i) : ℝ) / (q : ℝ) ^ (inst.supp i).card := by
  rfl

theorem mem_conflictNeighbors_iff (inst : QuantumSATInstance n q m) (i j : Fin m) :
    j ∈ inst.conflictNeighbors i ↔ j ≠ i ∧ ¬ Disjoint (inst.supp i) (inst.supp j) := by
  simp only [conflictNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

end QuantumSATInstance

variable {n q m : ℕ}

/-- Telescoping lower bound across a disjoint set of constraints `A` added onto `B`. -/
private theorem prod_mul_relDim_le_iInf {inst : QuantumSATInstance n q m}
    {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i < 1) {A B : Finset (Fin m)}
    (hdisj : Disjoint A B)
    (hstep : ∀ U a, a ∈ A → U ⊆ B ∪ A → a ∉ U →
      (1 - x a) * relDim (⨅ j ∈ U, inst.goodSubspace j) ≤
        relDim (inst.goodSubspace a ⊓ ⨅ j ∈ U, inst.goodSubspace j)) :
    (∏ j ∈ A, (1 - x j)) * relDim (⨅ j ∈ B, inst.goodSubspace j) ≤
      relDim (⨅ j ∈ B ∪ A, inst.goodSubspace j) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ihA =>
    have haB : a ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a A)
    have hsub : B ∪ A ⊆ B ∪ insert a A :=
      Finset.union_subset_union_right (Finset.subset_insert a A)
    rw [Finset.union_insert, Finset.iInf_insert, Finset.prod_insert ha, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (ihA (Finset.disjoint_of_subset_left (Finset.subset_insert a A) hdisj)
        fun U b hb hU => hstep U b (Finset.mem_insert_of_mem hb) (hU.trans hsub))
      (by linarith [(hx a).2]))
      (hstep (B ∪ A) a (Finset.mem_insert_self a A) hsub (by simp [haB, ha]))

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
    let T₁ : Finset (Fin m) := T.filter (· ∈ Γ i)
    let T₂ : Finset (Fin m) := T.filter (· ∉ Γ i)
    have hT_eq : T₂ ∪ T₁ = T := by
      rw [Finset.union_comm, Finset.filter_union_filter_not_eq]
    let GT : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q)) := ⨅ j ∈ T, inst.goodSubspace j
    let GT₂ : Submodule ℂ (EuclideanSpace ℂ (QuditConfig n q)) := ⨅ j ∈ T₂, inst.goodSubspace j
    have hGT_le_GT₂ : GT ≤ GT₂ :=
      le_iInf₂ fun j hj => iInf₂_le j (Finset.filter_subset _ T hj)
    have hmod := relDim_sub_relDim_inf_le (X := inst.goodSubspace i ⊓ GT₂) (Y := GT) (Z := GT₂)
      inf_le_right hGT_le_GT₂
    rw [inf_assoc, inf_eq_right.mpr hGT_le_GT₂] at hmod
    have hdisj_supp : Disjoint (inst.supp i) (T₂.biUnion inst.supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjT, hjΓ⟩
      exact by_contra fun h => hjΓ (hΓ i j (fun heq => hiT (heq ▸ hjT)) h)
    have hfac : relDim (inst.goodSubspace i ⊓ GT₂) = (1 - inst.relCodim i) * relDim GT₂ := by
      rw [← inst.relDim_goodSubspace hq i, inst.goodSubspace_eq_liftSubspace i]
      simpa only [GT₂, inst.iInf_goodSubspace_eq_liftSubspace T₂] using
        relDim_liftSubspace_inf_of_disjoint hq hdisj_supp _ _
    have hT₁_bound : (∏ j ∈ T₁, (1 - x j)) * relDim GT₂ ≤ relDim GT := by
      have h := prod_mul_relDim_le_iInf (A := T₁) (B := T₂) hx
        (Finset.disjoint_filter_filter_not T T (· ∈ Γ i)) fun U a ha hU haU => by
          rw [hT_eq] at hU
          have hss : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr
            ⟨hU, fun heq => haU (heq.symm ▸ (Finset.mem_filter.mp ha).1)⟩
          exact ih U.card (hcard ▸ Finset.card_lt_card hss) U rfl a haU
      rwa [hT_eq] at h
    have hP_GT₂ : (∏ j ∈ Γ i, (1 - x j)) * relDim GT₂ ≤ relDim GT :=
      (mul_le_mul_of_nonneg_right (Finset.prod_le_prod_of_subset_of_le_one₀
        (fun _ hj => (Finset.mem_filter.mp hj).2)
        (fun j _ => by linarith [(hx j).2]) (fun j _ _ => by linarith [(hx j).1]))
        (relDim_nonneg GT₂)).trans hT₁_bound
    have hdiff : relDim GT - relDim (inst.goodSubspace i ⊓ GT) ≤ x i * relDim GT :=
      calc relDim GT - relDim (inst.goodSubspace i ⊓ GT)
          ≤ relDim GT₂ - relDim (inst.goodSubspace i ⊓ GT₂) := hmod
        _ = inst.relCodim i * relDim GT₂ := by rw [hfac]; ring
        _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * relDim GT₂ :=
            mul_le_mul_of_nonneg_right (hcond i) (relDim_nonneg GT₂)
        _ = x i * ((∏ j ∈ Γ i, (1 - x j)) * relDim GT₂) := by ring
        _ ≤ x i * relDim GT := mul_le_mul_of_nonneg_left hP_GT₂ (hx i).1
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
    (fun i j hne hnot => (inst.mem_conflictNeighbors_iff i j).mpr ⟨hne, hnot⟩) x hx hcond T i hi

/-- **Asymmetric Quantum Lovász Local Lemma** for an arbitrary dependency supergraph `Γ`
([Ambainis, Kempe, and Sattath][AmbainisKempeSattath2012]). -/
theorem quantum_lll_asymmetric_of_depGraph (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    (Γ : Fin m → Finset (Fin m))
    (hΓ : ∀ i j, j ≠ i → ¬ Disjoint (inst.supp i) (inst.supp j) → j ∈ Γ i)
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hcond : ∀ i, inst.relCodim i ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    (q : ℝ) ^ n * ∏ i : Fin m, (1 - x i) ≤ (Module.finrank ℂ inst.solutionSubspace : ℝ) ∧
      0 < Module.finrank ℂ inst.solutionSubspace ∧ inst.IsFrustrationFree := by
  have huniv : ∏ i : Fin m, (1 - x i) ≤ relDim inst.solutionSubspace := by
    simpa only [Finset.empty_union, Finset.notMem_empty, iInf_false, iInf_top, relDim_top hq,
      mul_one, QuantumSATInstance.solutionSubspace, Finset.mem_univ, iInf_true] using
      prod_mul_relDim_le_iInf hx (Finset.disjoint_empty_right Finset.univ) fun U a _ _ haU =>
        quantum_lll_inductive_of_depGraph hq inst Γ hΓ x hx hcond U a haU
  have hqpos : (0 : ℝ) < (q : ℝ) ^ n :=
    pow_pos (by exact_mod_cast (by omega : 0 < q)) n
  have hfin_ge : (q : ℝ) ^ n * ∏ i : Fin m, (1 - x i) ≤
      (Module.finrank ℂ inst.solutionSubspace : ℝ) := by
    rw [relDim_eq] at huniv
    simpa only [mul_div_cancel₀ _ hqpos.ne'] using mul_le_mul_of_nonneg_left huniv hqpos.le
  have hprod_pos : 0 < ∏ i : Fin m, (1 - x i) :=
    Finset.prod_pos fun i _ => by linarith [(hx i).2]
  have hfin_pos : 0 < Module.finrank ℂ inst.solutionSubspace := by
    exact_mod_cast lt_of_lt_of_le (mul_pos hqpos hprod_pos) hfin_ge
  exact ⟨hfin_ge, hfin_pos, inst.isFrustrationFree_iff_finrank_pos.mpr hfin_pos⟩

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
    (fun i j hne hnot => (inst.mem_conflictNeighbors_iff i j).mpr ⟨hne, hnot⟩) x hx hcond

/-- Symmetric specialization of `quantum_lll_asymmetric` with a constant weight `c ∈ [0, 1)`. -/
private theorem quantum_lll_symmetric_of_const (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    {p c : ℝ} {d : ℕ} (hp : ∀ i, inst.relCodim i ≤ p)
    (hd : ∀ i, (inst.conflictNeighbors i).card ≤ d)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hbound : p ≤ c * (1 - c) ^ d) :
    0 < Module.finrank ℂ inst.solutionSubspace ∧ inst.IsFrustrationFree :=
  (quantum_lll_asymmetric hq inst (fun _ => c) (fun _ => ⟨hc0, hc1⟩) fun i => by
    rw [Finset.prod_const]
    exact (hp i).trans <| hbound.trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) (hd i)) hc0).2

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
    refine quantum_lll_symmetric_of_const hq inst (c := (Real.exp 1)⁻¹) hp hd (by positivity)
      (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)) ?_
    have h1 : Real.exp 1 * p ≤ 1 := by simpa using hlll
    rw [pow_zero, mul_one]
    simpa only [mul_one] using (le_inv_mul_iff₀ (Real.exp_pos 1)).mpr h1
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    refine quantum_lll_symmetric_of_const hq inst (c := 1 / ((d : ℝ) + 1)) hp hd (by positivity)
      ((div_lt_one hd1_pos).mpr (by linarith)) ?_
    have hexp_inv : (Real.exp 1)⁻¹ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
      have hpow : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 :=
        calc (1 + 1 / (d : ℝ)) ^ d
            ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (d : ℝ))]) d
          _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_natCast_mul d (1 / (d : ℝ))).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hd_pos.ne']
      rw [show (1 : ℝ) - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ by field_simp; ring, inv_pow]
      exact inv_anti₀ (by positivity) hpow
    calc p ≤ (1 / ((d : ℝ) + 1)) * (Real.exp 1)⁻¹ := by
          rw [one_div, ← mul_inv, ← mul_one (_⁻¹), le_inv_mul_iff₀ (mul_pos hd1_pos he_pos)]
          linarith
      _ ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d := by gcongr

/-- **Rational symmetric Quantum Lovász Local Lemma** (`4 · p · d ≤ 1` for `1 ≤ d`): an elementary
exponential-free criterion obtained by choosing `x_i = 1 / (2 d)` and applying Bernoulli's
inequality. -/
theorem quantum_lll_symmetric_rational (hq : 1 ≤ q) (inst : QuantumSATInstance n q m)
    {p : ℝ} {d : ℕ} (hd1 : 1 ≤ d)
    (hp : ∀ i, inst.relCodim i ≤ p)
    (hd : ∀ i, (inst.conflictNeighbors i).card ≤ d)
    (hlll : 4 * p * (d : ℝ) ≤ 1) :
    0 < Module.finrank ℂ inst.solutionSubspace ∧ inst.IsFrustrationFree := by
  have hd_ge : (1 : ℝ) ≤ d := by cast_linarith [hd1]
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  refine quantum_lll_symmetric_of_const hq inst (c := 1 / (2 * (d : ℝ))) hp hd (by positivity)
    ((div_lt_one h2d_pos).mpr (by linarith)) ?_
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (d : ℝ))) ^ d := by
    have h1 : 1 / (2 * (d : ℝ)) ≤ 1 := (div_le_one h2d_pos).mpr (by linarith)
    have h := one_add_mul_le_pow (a := -(1 / (2 * (d : ℝ)))) (by linarith) d
    rwa [show (1 : ℝ) + (d : ℝ) * -(1 / (2 * (d : ℝ))) = 1 / 2 by field_simp; ring,
      ← sub_eq_add_neg] at h
  calc p ≤ 1 / (2 * (d : ℝ)) * (1 / 2) := by
        rw [one_div_mul_one_div]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ 1 / (2 * (d : ℝ)) * (1 - 1 / (2 * (d : ℝ))) ^ d := by gcongr

end QuantumLLL

end Cslib.Quantum
