/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Linear algebra of bit-string spaces via `ZMod 2`

Mathlib equips `Bool` with a `BooleanRing` instance (addition is `xor`, multiplication is `and`), so
`ι → Bool` and `BitString n` are `Bool`-modules, whereas field-level linear algebra (`Basis`,
`Submodule.exists_isCompl`, `Matrix.rank`, rank-nullity, and orthogonal duality) requires a `Field`
instance such as `ZMod 2`.

Building on the computable ring isomorphism `Cslib.BitString.bitEquiv : ZMod 2 ≃+* Bool`, this
module constructs the coordinatewise semilinear isomorphism `Cslib.BitString.toZModSpace`, the
induced submodule lattice isomorphism `Cslib.BitString.submoduleZModIso`, the linear-map equivalence
`Cslib.BitString.linearMapZModEquiv`, and the standard dot-product orthogonal complement
`Cslib.BitString.orthogonal`, transferring dimension, complements, rank-nullity, and dual-code
dimension between `Bool` and `ZMod 2`.

## Main definitions

* `Cslib.BitString.toZModSpace`: coordinatewise semilinear isomorphism
  `(ι → Bool) ≃ₛₗ[bitEquiv.symm.toRingHom] (ι → ZMod 2)`.
* `Cslib.BitString.submoduleZModIso`: order isomorphism
  `Submodule Bool (ι → Bool) ≃o Submodule (ZMod 2) (ι → ZMod 2)`.
* `Cslib.BitString.linearMapZModEquiv`: additive equivalence between `Bool`-linear maps and
  `(ZMod 2)`-linear maps on coordinate spaces.
* `Cslib.BitString.orthogonal`: orthogonal complement `{y | ∀ x ∈ V, x ⬝ᵥ y = 0}` under
  `dotProduct`.

## Main results

* `Cslib.BitString.finrank_submoduleZModIso`, `Cslib.BitString.natCard_submodule_bool`: preservation
  of `Module.finrank` and `Nat.card V = 2 ^ finrank Bool V`.
* `Cslib.BitString.exists_isCompl_bool`, `Cslib.BitString.exists_isCompl_submodule_bool`: complement
  existence for `Bool`-submodules of `ι → Bool`.
* `Cslib.BitString.finrank_sup_add_finrank_inf_bool`,
  `Cslib.BitString.finrank_map_add_finrank_inf_ker_bool`,
  `Cslib.BitString.finrank_range_add_finrank_ker_bool`,
  `Cslib.BitString.finrank_comap_codim_le_bool`,
  `Cslib.BitString.exists_submodule_finrank_eq_bool`: modular dimension law, rank-nullity, slice
  codimension bound, and existence of subspaces of prescribed dimension over `Bool`.
* `Cslib.BitString.linearMapZModEquiv_mulVecLin`, `Cslib.BitString.submoduleZModIso_ker`: matrix
  multiplication and kernel compatibility across `Bool` and `ZMod 2`.
* `Cslib.BitString.finrank_orthogonal_add_finrank`, `Cslib.BitString.orthogonal_orthogonal`,
  `Cslib.BitString.finrank_orthogonal_add_finrank_bool`,
  `Cslib.BitString.orthogonal_orthogonal_bool`: dual orthogonal dimension and double-orthogonal
  involution over fields and over `Bool`.
-/

public section

namespace Cslib.BitString

open Matrix Module

instance instRingHomInvPairBitEquiv :
    RingHomInvPair bitEquiv.toRingHom bitEquiv.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv bitEquiv

instance instRingHomInvPairBitEquivSymm :
    RingHomInvPair bitEquiv.symm.toRingHom bitEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm bitEquiv

/-! ### Coordinatewise and submodule isomorphisms -/

/-- Coordinatewise semilinear isomorphism `(ι → Bool) ≃ₛₗ[bitEquiv.symm] (ι → ZMod 2)`, reading
`false` as `0` and `true` as `1`. -/
@[expose] def toZModSpace (ι : Type*) :
    (ι → Bool) ≃ₛₗ[bitEquiv.symm.toRingHom] (ι → ZMod 2) where
  toFun v i := bitEquiv.symm (v i)
  invFun v i := bitEquiv (v i)
  left_inv v := funext fun i => bitEquiv.apply_symm_apply (v i)
  right_inv v := funext fun i => bitEquiv.symm_apply_apply (v i)
  map_add' u v := funext fun i => map_add bitEquiv.symm (u i) (v i)
  map_smul' c v := funext fun i => map_mul bitEquiv.symm c (v i)

@[simp]
theorem toZModSpace_apply {ι : Type*} (v : ι → Bool) (i : ι) :
    toZModSpace ι v i = bitEquiv.symm (v i) :=
  rfl

@[simp]
theorem toZModSpace_symm_apply {ι : Type*} (v : ι → ZMod 2) (i : ι) :
    (toZModSpace ι).symm v i = bitEquiv (v i) :=
  rfl

/-- `toZModSpace` intertwines standard dot products via `bitEquiv.symm`. -/
theorem toZModSpace_dotProduct {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    toZModSpace ι u ⬝ᵥ toZModSpace ι v = bitEquiv.symm (u ⬝ᵥ v) := by
  simp only [dotProduct, toZModSpace_apply, map_sum, map_mul]

/-- `toZModSpace` maps single-coordinate vectors `Pi.single i b` to `Pi.single i (bitEquiv.symm b)`.
-/
theorem toZModSpace_single {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool) :
    toZModSpace ι (Pi.single i b) = Pi.single i (bitEquiv.symm b) :=
  funext fun _ => by
    simp only [toZModSpace_apply, Pi.single_apply, apply_ite bitEquiv.symm, map_zero]

/-- Order isomorphism between `Bool`-submodules of `ι → Bool` and `(ZMod 2)`-subspaces of
`ι → ZMod 2`. -/
def submoduleZModIso (ι : Type*) :
    Submodule Bool (ι → Bool) ≃o Submodule (ZMod 2) (ι → ZMod 2) :=
  Submodule.orderIsoMapComap (toZModSpace ι)

@[simp]
theorem mem_submoduleZModIso {ι : Type*} {V : Submodule Bool (ι → Bool)} {z : ι → ZMod 2} :
    z ∈ submoduleZModIso ι V ↔ (toZModSpace ι).symm z ∈ V :=
  Submodule.mem_map_equiv V

theorem toZModSpace_mem_submoduleZModIso {ι : Type*} {V : Submodule Bool (ι → Bool)}
    {x : ι → Bool} :
    toZModSpace ι x ∈ submoduleZModIso ι V ↔ x ∈ V := by
  rw [mem_submoduleZModIso, (toZModSpace ι).symm_apply_apply]

@[simp]
theorem mem_submoduleZModIso_symm {ι : Type*} {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {x : ι → Bool} :
    x ∈ (submoduleZModIso ι).symm W ↔ toZModSpace ι x ∈ W :=
  Iff.rfl

/-- `submoduleZModIso` maps `Bool`-spans to `(ZMod 2)`-spans of the translated generators. -/
theorem submoduleZModIso_span (ι : Type*) (s : Set (ι → Bool)) :
    submoduleZModIso ι (Submodule.span Bool s) = Submodule.span (ZMod 2) (toZModSpace ι '' s) :=
  Submodule.map_span (toZModSpace ι : (ι → Bool) →ₛₗ[bitEquiv.symm.toRingHom] (ι → ZMod 2)) s

/-! ### Linear map conjugation -/

/-- Additive equivalence between `Bool`-linear maps `(ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)` and
`(ZMod 2)`-linear maps `(ι₁ → ZMod 2) →ₗ[ZMod 2] (ι₂ → ZMod 2)`. -/
def linearMapZModEquiv (ι₁ ι₂ : Type*) :
    ((ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) ≃+ ((ι₁ → ZMod 2) →ₗ[ZMod 2] (ι₂ → ZMod 2)) where
  toFun f :=
    { toFun := fun z => toZModSpace ι₂ (f ((toZModSpace ι₁).symm z))
      map_add' := fun _ _ => by simp only [map_add]
      map_smul' := fun c z => by
        rw [(toZModSpace ι₁).symm.map_smulₛₗ, map_smul, (toZModSpace ι₂).map_smulₛₗ]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, bitEquiv.symm_apply_apply,
          RingHom.id_apply] }
  invFun g :=
    { toFun := fun x => (toZModSpace ι₂).symm (g (toZModSpace ι₁ x))
      map_add' := fun _ _ => by simp only [map_add]
      map_smul' := fun c x => by
        rw [(toZModSpace ι₁).map_smulₛₗ, map_smul, (toZModSpace ι₂).symm.map_smulₛₗ]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, bitEquiv.apply_symm_apply,
          RingHom.id_apply] }
  left_inv f := LinearMap.ext fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
  right_inv g := LinearMap.ext fun z => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  map_add' f₁ f₂ := LinearMap.ext fun z => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]

@[simp]
theorem linearMapZModEquiv_apply {ι₁ ι₂ : Type*}
    (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) (z : ι₁ → ZMod 2) :
    linearMapZModEquiv ι₁ ι₂ f z = toZModSpace ι₂ (f ((toZModSpace ι₁).symm z)) := by
  rfl

theorem linearMapZModEquiv_toZModSpace {ι₁ ι₂ : Type*}
    (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) (x : ι₁ → Bool) :
    linearMapZModEquiv ι₁ ι₂ f (toZModSpace ι₁ x) = toZModSpace ι₂ (f x) := by
  rw [linearMapZModEquiv_apply, (toZModSpace ι₁).symm_apply_apply]

@[simp]
theorem linearMapZModEquiv_symm_apply {ι₁ ι₂ : Type*}
    (g : (ι₁ → ZMod 2) →ₗ[ZMod 2] (ι₂ → ZMod 2)) (x : ι₁ → Bool) :
    (linearMapZModEquiv ι₁ ι₂).symm g x = (toZModSpace ι₂).symm (g (toZModSpace ι₁ x)) := by
  rfl

theorem submoduleZModIso_map {ι₁ ι₂ : Type*} (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool))
    (V : Submodule Bool (ι₁ → Bool)) :
    submoduleZModIso ι₂ (V.map f) = (submoduleZModIso ι₁ V).map (linearMapZModEquiv ι₁ ι₂ f) :=
  ((Submodule.map_comp f (toZModSpace ι₂).toLinearMap V).symm.trans <|
    congrArg (V.map ·) (LinearMap.ext fun _ => (linearMapZModEquiv_toZModSpace f _).symm)).trans
    (Submodule.map_comp (toZModSpace ι₁).toLinearMap (linearMapZModEquiv ι₁ ι₂ f) V)

theorem submoduleZModIso_comap {ι₁ ι₂ : Type*} (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool))
    (W : Submodule Bool (ι₂ → Bool)) :
    submoduleZModIso ι₁ (W.comap f) =
      (submoduleZModIso ι₂ W).comap (linearMapZModEquiv ι₁ ι₂ f) :=
  SetLike.ext fun _ => by simp only [mem_submoduleZModIso, Submodule.mem_comap,
    linearMapZModEquiv_apply, (toZModSpace ι₂).symm_apply_apply]

@[local simp]
theorem submoduleZModIso_ker {ι₁ ι₂ : Type*} (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) :
    submoduleZModIso ι₁ (LinearMap.ker f) = LinearMap.ker (linearMapZModEquiv ι₁ ι₂ f) := by
  simpa only [Submodule.comap_bot, map_bot] using submoduleZModIso_comap f ⊥

@[local simp]
theorem submoduleZModIso_range {ι₁ ι₂ : Type*} (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) :
    submoduleZModIso ι₂ (LinearMap.range f) = LinearMap.range (linearMapZModEquiv ι₁ ι₂ f) := by
  rw [← Submodule.map_top, submoduleZModIso_map, map_top, Submodule.map_top]

/-- Conjugating `H.mulVecLin` along `toZModSpace` yields `(H.map bitEquiv.symm).mulVecLin`. -/
@[local simp]
theorem linearMapZModEquiv_mulVecLin {ι₁ ι₂ : Type*} [Fintype ι₁] (H : Matrix ι₂ ι₁ Bool) :
    linearMapZModEquiv ι₁ ι₂ H.mulVecLin = (H.map bitEquiv.symm).mulVecLin :=
  LinearMap.ext fun _ => funext fun _ => by
    simp only [linearMapZModEquiv_apply, mulVecLin_apply, mulVec, dotProduct, toZModSpace_apply,
      toZModSpace_symm_apply, Matrix.map_apply, map_sum, map_mul, bitEquiv.symm_apply_apply]

/-! ### Dimension, cardinality, complements, and rank-nullity over `Bool` -/

/-- `submoduleZModIso` preserves `Module.finrank`. -/
@[simp]
theorem finrank_submoduleZModIso {ι : Type*} (V : Submodule Bool (ι → Bool)) :
    finrank (ZMod 2) (submoduleZModIso ι V) = finrank Bool V :=
  (congrArg Cardinal.toNat <| rank_eq_of_equiv_equiv bitEquiv.symm
    ((toZModSpace ι).submoduleMap V).toAddEquiv bitEquiv.symm.bijective
    fun c v => Subtype.ext (map_smulₛₗ (toZModSpace ι) c v.val)).symm

/-- A `Bool`-submodule `V` of a finite coordinate space `ι → Bool` has `2 ^ finrank Bool V`
elements. -/
theorem natCard_submodule_bool {ι : Type*} [Finite ι] (V : Submodule Bool (ι → Bool)) :
    Nat.card V = 2 ^ finrank Bool V := by
  have eV : V ≃ submoduleZModIso ι V := ((toZModSpace ι).submoduleMap V).toEquiv
  rw [Nat.card_congr eV, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    finrank_submoduleZModIso]

/-- Every `Bool`-submodule of `ι → Bool` has a direct-sum complement. -/
theorem exists_isCompl_bool {ι : Type*} (U : Submodule Bool (ι → Bool)) :
    ∃ W : Submodule Bool (ι → Bool), IsCompl U W := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (submoduleZModIso ι U)
  exact ⟨_, by simpa using (submoduleZModIso ι).symm.isCompl_iff.mp hW⟩

/-- Relative complement existence inside a `Bool`-submodule `V` of `ι → Bool`. -/
theorem exists_isCompl_submodule_bool {ι : Type*} {K V : Submodule Bool (ι → Bool)}
    (hKV : K ≤ V) :
    ∃ U : Submodule Bool (ι → Bool), U ≤ V ∧ U ⊓ K = ⊥ ∧ U ⊔ K = V := by
  obtain ⟨W, hW⟩ := exists_isCompl_bool K
  exact ⟨V ⊓ W, inf_le_left, by rw [inf_assoc, hW.symm.inf_eq_bot, inf_bot_eq],
    by rw [sup_comm, inf_comm V W, ← sup_inf_assoc_of_le W hKV, hW.sup_eq_top, top_inf_eq]⟩

/-- Modular dimension identity for the sum and intersection of two `Bool`-submodules of `ι → Bool`.
-/
theorem finrank_sup_add_finrank_inf_bool {ι : Type*} [Finite ι]
    (U K : Submodule Bool (ι → Bool)) :
    finrank Bool ↥(U ⊔ K) + finrank Bool ↥(U ⊓ K) = finrank Bool U + finrank Bool K := by
  simp_rw [← finrank_submoduleZModIso]
  rw [map_sup, map_inf]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

/-- Rank-nullity for a `Bool`-linear map restricted to a submodule `V` of `ι₁ → Bool`. -/
theorem finrank_map_add_finrank_inf_ker_bool {ι₁ ι₂ : Type*} [Finite ι₁]
    (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) (V : Submodule Bool (ι₁ → Bool)) :
    finrank Bool ↥(V.map f) + finrank Bool ↥(V ⊓ LinearMap.ker f) = finrank Bool V := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((linearMapZModEquiv ι₁ ι₂ f).domRestrict (submoduleZModIso ι₁ V))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, ← submoduleZModIso_map, ← submoduleZModIso_ker, ← map_inf] at h
  rwa [finrank_submoduleZModIso, finrank_submoduleZModIso, finrank_submoduleZModIso] at h

/-- Rank-nullity on the full coordinate space `ι₁ → Bool`. -/
theorem finrank_range_add_finrank_ker_bool {ι₁ ι₂ : Type*} [Fintype ι₁]
    (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) :
    finrank Bool (LinearMap.range f) + finrank Bool (LinearMap.ker f) = Fintype.card ι₁ := by
  have h := finrank_map_add_finrank_inf_ker_bool f ⊤
  rwa [Submodule.map_top, top_inf_eq, ← finrank_submoduleZModIso ⊤, map_top, finrank_top,
    Module.finrank_fintype_fun_eq_card] at h

/-- Preimage codimension bound: pulling back a `Bool`-submodule `V` of `ι₂ → Bool` along any
`Bool`-linear map `f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)` increases codimension by at most `0`, i.e.
`codim (V.comap f) ≤ codim V`. -/
theorem finrank_comap_codim_le_bool {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool)) (V : Submodule Bool (ι₂ → Bool)) :
    Fintype.card ι₁ + finrank Bool V ≤ finrank Bool ↥(V.comap f) + Fintype.card ι₂ := by
  let g := (submoduleZModIso ι₂ V).mkQ.comp (linearMapZModEquiv ι₁ ι₂ f)
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := Submodule.finrank_quotient_add_finrank (submoduleZModIso ι₂ V)
  have h3 := Submodule.finrank_le (LinearMap.range g)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← submoduleZModIso_comap] at h1
  rw [finrank_submoduleZModIso, Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- Every `Bool`-submodule `V` of `ι → Bool` of dimension at least `k` contains a `k`-dimensional
`Bool`-submodule. -/
theorem exists_submodule_finrank_eq_bool {ι : Type*} [Finite ι]
    (V : Submodule Bool (ι → Bool)) (k : ℕ) (hk : k ≤ finrank Bool V) :
    ∃ U : Submodule Bool (ι → Bool), U ≤ V ∧ finrank Bool U = k := by
  let B := Module.finBasis (ZMod 2) (submoduleZModIso ι V)
  refine ⟨(submoduleZModIso ι).symm
      ((Submodule.span (ZMod 2) (Set.range (B ∘ Fin.castLE (finrank_submoduleZModIso V ▸ hk)))).map
        (submoduleZModIso ι V).subtype),
    (submoduleZModIso ι).le_iff_le.mp (by simpa using Submodule.map_subtype_le _ _), ?_⟩
  rw [← finrank_submoduleZModIso, (submoduleZModIso ι).apply_symm_apply,
    Submodule.finrank_map_subtype_eq,
    finrank_span_eq_card (B.linearIndependent.comp _ (Fin.castLE_injective _)), Fintype.card_fin]

/-! ### Orthogonal complement (dual code) over fields and `Bool` -/

section Orthogonal

/-- The standard dot-product orthogonal complement (dual code) `{y | ∀ x ∈ V, x ⬝ᵥ y = 0}` of a
submodule `V` of `ι → R`. -/
def orthogonal {R ι : Type*} [CommRing R] [Fintype ι] (V : Submodule R (ι → R)) :
    Submodule R (ι → R) where
  carrier := {y | ∀ x ∈ V, x ⬝ᵥ y = 0}
  zero_mem' x _ := dotProduct_zero x
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [dotProduct_add, hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' c y hy x hx := by rw [dotProduct_smul, hy x hx, smul_zero]

@[simp]
theorem mem_orthogonal {R ι : Type*} [CommRing R] [Fintype ι] {V : Submodule R (ι → R)}
    {y : ι → R} :
    y ∈ orthogonal V ↔ ∀ x ∈ V, x ⬝ᵥ y = 0 :=
  Iff.rfl

theorem le_orthogonal_orthogonal {R ι : Type*} [CommRing R] [Fintype ι]
    (V : Submodule R (ι → R)) :
    V ≤ orthogonal (orthogonal V) := fun x hx y hy => dotProduct_comm x y ▸ hy x hx

/-- Over any commutative ring, the orthogonal complement of the row space `range Hᵀ.mulVecLin` is
the kernel `ker H.mulVecLin`. -/
theorem orthogonal_range_transpose_mulVecLin {R κ ι : Type*} [CommRing R] [Fintype κ] [Fintype ι]
    (H : Matrix κ ι R) :
    orthogonal (LinearMap.range H.transpose.mulVecLin) = LinearMap.ker H.mulVecLin := by
  ext y
  classical
  simp only [mem_orthogonal, LinearMap.mem_range, mulVecLin_apply, forall_exists_index,
    forall_apply_eq_imp_iff, mulVec_transpose, ← dotProduct_mulVec, LinearMap.mem_ker]
  exact ⟨fun h => funext fun i => by simpa using h (Pi.single i 1), fun h _ => by simp [h]⟩

/-- Over a field `K`, `dim K (orthogonal W) + dim K W = |ι|`. -/
theorem finrank_orthogonal_add_finrank {K ι : Type*} [Field K] [Fintype ι]
    (W : Submodule K (ι → K)) :
    finrank K (orthogonal W) + finrank K W = Fintype.card ι := by
  let b := Module.finBasis K W
  let M : Matrix (Fin (finrank K W)) ι K := Matrix.of fun i j => (b i).val j
  have hrange : LinearMap.range M.transpose.mulVecLin = W := by
    rw [show M.transpose.mulVecLin = W.subtype.comp (Fintype.linearCombination K b) from
      LinearMap.ext fun _ => funext fun _ => by
        simp [M, mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]]
    simp [LinearMap.range_comp, Fintype.range_linearCombination, b.span_eq]
  have h := Matrix.rank_add_finrank_ker_mulVecLin M
  rwa [← rank_transpose, ← finrank_range_mulVecLin, hrange,
    ← orthogonal_range_transpose_mulVecLin, hrange, add_comm] at h

/-- Over a field `K`, the double orthogonal complement of a subspace `W` of `ι → K` is `W`. -/
@[simp]
theorem orthogonal_orthogonal {K ι : Type*} [Field K] [Fintype ι] (W : Submodule K (ι → K)) :
    orthogonal (orthogonal W) = W :=
  (Submodule.eq_of_le_of_finrank_eq (le_orthogonal_orthogonal W) <| by
    grind [finrank_orthogonal_add_finrank W, finrank_orthogonal_add_finrank (orthogonal W)]).symm

/-- Over a field `K`, the orthogonal complement of `ker H.mulVecLin` is the row space
`range Hᵀ.mulVecLin`. -/
theorem orthogonal_ker_mulVecLin {K κ ι : Type*} [Field K] [Fintype κ] [Fintype ι]
    (H : Matrix κ ι K) :
    orthogonal (LinearMap.ker H.mulVecLin) = LinearMap.range H.transpose.mulVecLin := by
  rw [← orthogonal_range_transpose_mulVecLin, orthogonal_orthogonal]

/-- `submoduleZModIso` commutes with `orthogonal`. -/
@[local simp]
theorem submoduleZModIso_orthogonal {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool)) :
    submoduleZModIso ι (orthogonal V) = orthogonal (submoduleZModIso ι V) := by
  ext y
  obtain ⟨w, rfl⟩ := (toZModSpace ι).surjective y
  simp only [toZModSpace_mem_submoduleZModIso, mem_orthogonal]
  exact (toZModSpace ι).toEquiv.forall_congr fun _ => by
    simp only [LinearEquiv.coe_toEquiv, toZModSpace_mem_submoduleZModIso, toZModSpace_dotProduct,
      map_eq_zero_iff _ bitEquiv.symm.injective]

/-- Dual-code dimension identity over `Bool`: `dim Bool (orthogonal V) + dim Bool V = |ι|`. -/
theorem finrank_orthogonal_add_finrank_bool {ι : Type*} [Fintype ι]
    (V : Submodule Bool (ι → Bool)) :
    finrank Bool (orthogonal V) + finrank Bool V = Fintype.card ι := by
  have h := finrank_orthogonal_add_finrank (submoduleZModIso ι V)
  rwa [← submoduleZModIso_orthogonal, finrank_submoduleZModIso, finrank_submoduleZModIso] at h

/-- Double-orthogonal involution over `Bool`: `orthogonal (orthogonal V) = V`. -/
@[simp]
theorem orthogonal_orthogonal_bool {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool)) :
    orthogonal (orthogonal V) = V :=
  (submoduleZModIso ι).injective <| by simp

/-- Over `Bool`, the orthogonal complement of `ker H.mulVecLin` is the row space
`range Hᵀ.mulVecLin`. -/
theorem orthogonal_ker_mulVecLin_bool {κ ι : Type*} [Fintype κ] [Fintype ι] (H : Matrix κ ι Bool) :
    orthogonal (LinearMap.ker H.mulVecLin) = LinearMap.range H.transpose.mulVecLin :=
  (submoduleZModIso ι).injective <| by
    simp [-mulVecLin_transpose, orthogonal_ker_mulVecLin, Matrix.transpose_map]

end Orthogonal

end Cslib.BitString
