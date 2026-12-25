/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Principal Series Splitting for `SL₂(𝔽_p)` (`p ≡ 3 (mod 4)`)

Constructs the `(p + 1)`-dimensional quadratic principal series representation `Ind_B^G(χ)` of
`SL₂(𝔽_p)` for primes `p ≡ 3 (mod 4)` (`quadPrincipalSpace`, `quadPrincipalRep`), proves its
dimension is `p + 1` (`finrank_quadPrincipalSpace`) and that the equivariant symplectic
intertwiner `(sympIntertwiner p f)(x) = ∑ y, χ (x₀ y₁ - x₁ y₀) f(y)` satisfies
`T² = (-p (p - 1)²) • id` (`sympIntertwiner_sq`), and splits `quadPrincipalRep p` into two
complementary nonzero invariant eigenspaces `Wp, Wm` (`IsCompl Wp.toSubmodule Wm.toSubmodule`),
proving that the action on both `Wp` and `Wm` is faithful.
-/

public section

namespace Cslib.GroupTheory

/-- Special linear group `SL₂(𝔽_p)` over `ZMod p`. -/
abbrev SL2ZMod (p : ℕ) : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

/-- `-I` is a single commutator `[A, B]` in `SL₂(𝔽_p)` for every prime `p`. -/
theorem sl2_exists_commutator_eq_neg_one (p : ℕ) [Fact p.Prime] :
    ∃ A B : SL2ZMod p, A * B * A⁻¹ * B⁻¹ = -1 := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  let A : SL2ZMod p := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  let B : SL2ZMod p := ⟨!![a, b; b, -a], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -hab⟩
  refine ⟨A, B, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, neg_mul, one_mul]
  refine Subtype.ext ?_
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_neg]
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- Transport a representation along a linear equivalence. -/
@[expose] def transportRep {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    Representation ℂ G W where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := LinearMap.ext fun v => by
    change e (ρ 1 (e.symm v)) = v
    rw [map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply]
  map_mul' g₁ g₂ := LinearMap.ext fun v => by
    change e (ρ (g₁ * g₂) (e.symm v)) = e (ρ g₁ (e.symm (e (ρ g₂ (e.symm v)))))
    rw [LinearEquiv.symm_apply_apply, map_mul]; rfl

/-- Transporting along a linear equivalence preserves injectivity. -/
theorem transportRep_injective {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} (e : V ≃ₗ[ℂ] W)
    (hρ : Function.Injective ρ) : Function.Injective (transportRep ρ e) := fun g₁ g₂ h =>
  hρ <| LinearMap.ext fun f => e.injective <| by
    have h1 := congrArg (fun φ : W →ₗ[ℂ] W => φ (e f)) h
    change e (ρ g₁ (e.symm (e f))) = e (ρ g₂ (e.symm (e f))) at h1
    rwa [LinearEquiv.symm_apply_apply] at h1

/-- The quadratic character of `ZMod p` viewed as a complex multiplicative character. -/
@[expose] noncomputable def quadCharComplex (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- `quadCharComplex p` takes values in `{0, 1, -1}`. -/
theorem quadCharComplex_isQuadratic (p : ℕ) [Fact p.Prime] :
    (quadCharComplex p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)

/-- On nonzero elements of `ZMod p`, `quadCharComplex p` squares to `1`. -/
theorem quadCharComplex_sq (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    quadCharComplex p a * quadCharComplex p a = 1 := by
  rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h
  · exact absurd (quadraticChar_eq_zero_iff.mp h) ha
  · simp [quadCharComplex, h]
  · simp [quadCharComplex, h]

/-- For an odd prime `p`, `quadCharComplex p` is nontrivial. -/
theorem quadCharComplex_ne_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    quadCharComplex p ≠ 1 := fun h => by
  obtain ⟨a, ha⟩ :=
    quadraticChar_exists_neg_one' (F := ZMod p) ((ZMod.ringChar_zmod_n p).trans_ne hp)
  have h1 : (-1 : ℂ) = 1 := by
    simpa [quadCharComplex, ha, MulChar.one_apply a.isUnit] using
      congrFun (congrArg DFunLike.coe h) (a : ZMod p)
  norm_num at h1

private lemma quadCharComplex_neg_one_three_mod_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadCharComplex p (-1) = -1 := by
  simp [quadCharComplex, quadraticChar_neg_one ((ZMod.ringChar_zmod_n p).trans_ne (by omega)),
    ZMod.card, ZMod.χ₄_nat_three_mod_four hp4]

private lemma quadCharComplex_sum_sq {p : ℕ} [hp : Fact p.Prime] :
    ∑ c : ZMod p, quadCharComplex p c * quadCharComplex p c = (p : ℂ) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), MulChar.map_zero, mul_zero,
    zero_add, Finset.sum_congr rfl fun c hc => quadCharComplex_sq p (Finset.ne_of_mem_erase hc),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_sub hp.out.pos, Nat.cast_one]

/-- The `(p + 1)`-dimensional carrier space of the quadratic principal series representation of
`SL₂(𝔽_p)`, consisting of functions `f : (Fin 2 → ZMod p) → ℂ` satisfying
`f (c • x) = quadCharComplex p c * f x`. -/
@[expose] noncomputable def quadPrincipalSpace (p : ℕ) [Fact p.Prime] :
    Submodule ℂ ((Fin 2 → ZMod p) → ℂ) where
  carrier := {f | ∀ c x, f (c • x) = quadCharComplex p c * f x}
  add_mem' {_ _} hf hg c x := by simp [hf c x, hg c x, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} hf c x := by simp [hf c x, mul_left_comm]

/-- The quadratic principal series representation of `SL₂(𝔽_p)` on `quadPrincipalSpace p`,
acting by `(quadPrincipalRep p g f)(x) = f(g⁻¹ x)`. -/
@[expose] noncomputable def quadPrincipalRep (p : ℕ) [Fact p.Prime] :
    Representation ℂ (SL2ZMod p) (quadPrincipalSpace p) where
  toFun g :=
    { toFun f := ⟨fun x => f.val (g⁻¹.val.mulVec x), fun c x => by
        change f.val (g⁻¹.val.mulVec (c • x)) = _
        rw [Matrix.mulVec_smul, f.prop]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun _ => Subtype.ext <| funext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext <| funext fun _ => by
    simp [Matrix.mulVec_mulVec]

/-- For every prime `p ≡ 3 (mod 4)`, `-I ∈ SL₂(𝔽_p)` acts as `-id` on `quadPrincipalSpace p`. -/
theorem quadPrincipalRep_neg_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (f : quadPrincipalSpace p) : quadPrincipalRep p (-1) f = -f :=
  Subtype.ext <| funext fun x => by
    have hmv : ((-1 : SL2ZMod p)⁻¹.val).mulVec x = (-1 : ZMod p) • x :=
      funext fun i => by fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    change f.val _ = -f.val x
    rw [hmv, f.prop, quadCharComplex_neg_one_three_mod_four hp4, neg_one_mul]

/-- The `SL₂(𝔽_p)`-equivariant symplectic intertwiner
`(sympIntertwiner p f)(x) = ∑ y, quadCharComplex p (x 0 * y 1 - x 1 * y 0) * f y`
on `quadPrincipalSpace p`. -/
@[expose] noncomputable def sympIntertwiner (p : ℕ) [Fact p.Prime] :
    quadPrincipalSpace p →ₗ[ℂ] quadPrincipalSpace p where
  toFun f := ⟨fun x => ∑ y, quadCharComplex p (x 0 * y 1 - x 1 * y 0) * f.val y, fun c x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show (c • x) 0 * y 1 - (c • x) 1 * y 0 = c * (x 0 * y 1 - x 1 * y 0) by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring, map_mul, mul_assoc]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| funext fun _ => by
    sum_ring [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- The symplectic intertwiner commutes with the action of `quadPrincipalRep p`. -/
theorem sympIntertwiner_comm {p : ℕ} [Fact p.Prime] (g : SL2ZMod p)
    (f : quadPrincipalSpace p) :
    sympIntertwiner p (quadPrincipalRep p g f) = quadPrincipalRep p g (sympIntertwiner p f) :=
  Subtype.ext <| funext fun x => by
    have hmul (h : SL2ZMod p) (v) : h⁻¹.val.mulVec (h.val.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    refine (Fintype.sum_equiv ⟨g.val.mulVec, g⁻¹.val.mulVec, hmul g,
      fun v => by simpa only [inv_inv] using hmul g⁻¹ v⟩ _ _ fun y => ?_).symm
    have hω : (g⁻¹.val.mulVec x) 0 * y 1 - (g⁻¹.val.mulVec x) 1 * y 0 =
        x 0 * (g.val.mulVec y) 1 - x 1 * (g.val.mulVec y) 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    exact congrArg₂ (· * ·) (congrArg (quadCharComplex p) hω) (congrArg f.val (hmul g y).symm)

private noncomputable def e0Vec (p : ℕ) [Fact p.Prime] : quadPrincipalSpace p :=
  ⟨fun y => if y 0 = 0 then quadCharComplex p (y 1) else 0, fun c y => by
    by_cases hc : c = 0
    · subst hc
      simp [MulChar.map_zero]
    · by_cases hy : y 0 = 0 <;> simp [hc, hy, map_mul]⟩

private def lineMat (p : ℕ) (y : ZMod p) : SL2ZMod p :=
  ⟨!![0, 1; -1, y], by simp [Matrix.det_fin_two]⟩

private noncomputable def lineVec (p : ℕ) [Fact p.Prime] (y : ZMod p) : quadPrincipalSpace p :=
  quadPrincipalRep p (lineMat p y) (e0Vec p)

private lemma e0Vec_apply_zero (p : ℕ) [Fact p.Prime] : (e0Vec p).val ![0, 1] = 1 := by
  simp [e0Vec]

private lemma e0Vec_apply_one (p : ℕ) [Fact p.Prime] (z : ZMod p) : (e0Vec p).val ![1, z] = 0 := by
  simp [e0Vec]

private lemma lineVec_apply_zero (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    (lineVec p y).val ![0, 1] = 0 := by
  change (e0Vec p).val ((lineMat p y)⁻¹.val.mulVec ![0, 1]) = 0
  have hmv : (lineMat p y)⁻¹.val.mulVec ![0, 1] = ![-1, 0] := funext fun i => by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> simp [lineMat, Matrix.mulVec, dotProduct, Matrix.adjugate_fin_two]
  rw [hmv]
  simp [e0Vec]

private lemma lineVec_apply_one (p : ℕ) [Fact p.Prime] (y z : ZMod p) :
    (lineVec p y).val ![1, z] = if y = z then 1 else 0 := by
  change (e0Vec p).val ((lineMat p y)⁻¹.val.mulVec ![1, z]) = _
  have hmv : (lineMat p y)⁻¹.val.mulVec ![1, z] = ![y - z, 1] := funext fun i => by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> simp [lineMat, Matrix.mulVec, dotProduct, Matrix.adjugate_fin_two,
      sub_eq_add_neg]
  rw [hmv]
  simp [e0Vec, sub_eq_zero]

private noncomputable def lineEval (p : ℕ) [Fact p.Prime] :
    quadPrincipalSpace p →ₗ[ℂ] (Option (ZMod p) → ℂ) where
  toFun f := Option.elim' (f.val ![0, 1]) (fun y => f.val ![1, y])
  map_add' _ _ := funext fun o => by cases o <;> rfl
  map_smul' _ _ := funext fun o => by cases o <;> rfl

private lemma lineEval_injective (p : ℕ) [Fact p.Prime] : Function.Injective (lineEval p) :=
  fun f g h => Subtype.ext <| funext fun x => by
    have h0 : f.val ![0, 1] = g.val ![0, 1] := congrFun h none
    have h1 (y : ZMod p) : f.val ![1, y] = g.val ![1, y] := congrFun h (some y)
    by_cases hx : x 0 = 0
    · rw [show x = x 1 • ![0, 1] from funext fun i => by fin_cases i <;> simp [hx],
        f.prop, g.prop, h0]
    · rw [show x = x 0 • ![1, (x 0)⁻¹ * x 1] from funext fun i => by fin_cases i <;> simp [hx],
        f.prop, g.prop, h1]

private lemma lineEval_basisSum (p : ℕ) [Fact p.Prime] (u : Option (ZMod p) → ℂ) :
    lineEval p (u none • e0Vec p + ∑ y : ZMod p, u (some y) • lineVec p y) = u := by
  funext o
  cases o with
  | none =>
    simp [lineEval, e0Vec_apply_zero, lineVec_apply_zero]
  | some z =>
    simp [lineEval, e0Vec_apply_one, lineVec_apply_one]

/-- The quadratic principal series space `quadPrincipalSpace p` has complex dimension `p + 1`. -/
theorem finrank_quadPrincipalSpace (p : ℕ) [Fact p.Prime] :
    Module.finrank ℂ (quadPrincipalSpace p) = p + 1 := by
  have hbi : Function.Bijective (lineEval p) :=
    ⟨lineEval_injective p, fun u => ⟨_, lineEval_basisSum p u⟩⟩
  simpa [ZMod.card] using (LinearEquiv.ofBijective (lineEval p) hbi).finrank_eq

private lemma sympIntertwiner_e0 {p : ℕ} [Fact p.Prime] (x : Fin 2 → ZMod p) :
    (sympIntertwiner p (e0Vec p)).val x = ((p : ℂ) - 1) * quadCharComplex p (x 0) := by
  rw [show (sympIntertwiner p (e0Vec p)).val x =
      ∑ q : ZMod p × ZMod p, quadCharComplex p (x 0 * q.2 - x 1 * q.1) *
        (if q.1 = 0 then quadCharComplex p q.2 else 0) from
    Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun _ => rfl, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : ZMod p) (fun a _ ha => by simp [ha]) (by simp),
    ← quadCharComplex_sum_sq]
  sum_ring [mul_zero, sub_zero, ↓reduceIte, map_mul]

private lemma sympIntertwiner_sq_e0 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    sympIntertwiner p (sympIntertwiner p (e0Vec p)) =
      (-(p : ℂ) * ((p : ℂ) - 1) ^ 2) • e0Vec p := Subtype.ext <| funext fun x => by
  rw [show (sympIntertwiner p (sympIntertwiner p (e0Vec p))).val x =
      ∑ q : ZMod p × ZMod p, quadCharComplex p (x 0 * q.2 - x 1 * q.1) *
        (((p : ℂ) - 1) * quadCharComplex p q.1) from
    Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun y => congrArg _ (sympIntertwiner_e0 y),
    Fintype.sum_prod_type]
  by_cases hx0 : x 0 = 0
  · simp only [hx0, zero_mul, zero_sub, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, e0Vec, ↓reduceIte]
    rw [show ∑ y₀ : ZMod p, (p : ℂ) *
          (quadCharComplex p (-(x 1 * y₀)) * (((p : ℂ) - 1) * quadCharComplex p y₀)) =
        (∑ y₀ : ZMod p, quadCharComplex p y₀ * quadCharComplex p y₀) *
          ((p : ℂ) * ((p : ℂ) - 1) * quadCharComplex p (-1) * quadCharComplex p (x 1)) by
        sum_ring [fun y₀ => show -(x 1 * y₀) = (-1) * x 1 * y₀ by ring, map_mul],
      quadCharComplex_sum_sq, quadCharComplex_neg_one_three_mod_four hp4]
    ring
  · have hsum0 : ∑ a : ZMod p, quadCharComplex p a = 0 := by
      simpa [quadCharComplex, ← Int.cast_sum] using congrArg (Int.cast (R := ℂ))
        (quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).trans_ne (by omega)))
    have h0 (y₀ : ZMod p) : ∑ y₁, quadCharComplex p (x 0 * y₁ - x 1 * y₀) = 0 :=
      (Fintype.sum_equiv ((Equiv.mulLeft₀ (x 0) hx0).trans (Equiv.subRight (x 1 * y₀))) _ _
        (fun _ => rfl)).trans hsum0
    simp [← Finset.sum_mul, h0, e0Vec, hx0]

/-- For every prime `p ≡ 3 (mod 4)`, the symplectic intertwiner satisfies
`T² = (-p (p - 1)²) • id` on `quadPrincipalSpace p`. -/
theorem sympIntertwiner_sq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (f : quadPrincipalSpace p) :
    sympIntertwiner p (sympIntertwiner p f) = (-(p : ℂ) * ((p : ℂ) - 1) ^ 2) • f := by
  have hf : f = f.val ![0, 1] • e0Vec p + ∑ y : ZMod p, f.val ![1, y] • lineVec p y :=
    lineEval_injective p (lineEval_basisSum p (lineEval p f)).symm
  have hline (y : ZMod p) : sympIntertwiner p (sympIntertwiner p (lineVec p y)) =
      (-(p : ℂ) * ((p : ℂ) - 1) ^ 2) • lineVec p y := by
    rw [lineVec, sympIntertwiner_comm, sympIntertwiner_comm, sympIntertwiner_sq_e0 hp4, map_smul]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [map_add, map_sum, map_smul, sympIntertwiner_sq_e0 hp4, hline, smul_add,
    Finset.smul_sum, smul_comm (-(p : ℂ) * ((p : ℂ) - 1) ^ 2)]

private noncomputable def eigenspaceSubrep {p : ℕ} [Fact p.Prime] (μ : ℂ) :
    Subrepresentation (quadPrincipalRep p) where
  toSubmodule := LinearMap.ker (sympIntertwiner p - μ • LinearMap.id)
  apply_mem_toSubmodule g _ hf := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hf ⊢
    rw [sympIntertwiner_comm, ← map_smul, ← map_sub, hf, map_zero]

private lemma add_smul_e0_mem_eigenspace {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {α : ℂ} (hαsq : α ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2) :
    sympIntertwiner p (e0Vec p) + α • e0Vec p ∈ (eigenspaceSubrep (p := p) α).toSubmodule := by
  change sympIntertwiner p (sympIntertwiner p (e0Vec p) + α • e0Vec p) -
    α • (sympIntertwiner p (e0Vec p) + α • e0Vec p) = 0
  rw [map_add, map_smul, sympIntertwiner_sq_e0 hp4, ← hαsq, sq, mul_smul, smul_add]
  abel

private lemma eigenspace_injective {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {α : ℂ} (hαsq : α ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2) (hαne : α ≠ 0) :
    Function.Injective (eigenspaceSubrep (p := p) α).toRepresentation := by
  let Wp := eigenspaceSubrep (p := p) α
  let vp : quadPrincipalSpace p := sympIntertwiner p (e0Vec p) + α • e0Vec p
  have hvp_mem : vp ∈ Wp.toSubmodule := add_smul_e0_mem_eigenspace hp4 hαsq
  have hvp01 : vp.val ![0, 1] = α := by
    simp only [vp, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sympIntertwiner_e0]
    simp [e0Vec, MulChar.map_zero]
  refine (injective_iff_map_eq_one _).mpr fun g hg => inv_eq_one.mp ?_
  set k := g⁻¹
  have hg_fix {w : quadPrincipalSpace p} (hw : w ∈ Wp.toSubmodule) :
      quadPrincipalRep p g w = w :=
    congrArg (fun φ : Wp.toSubmodule →ₗ[ℂ] Wp.toSubmodule => (φ ⟨w, hw⟩).val) hg
  have hzero (h : SL2ZMod p) : ((h⁻¹ * k * h).val.mulVec ![0, 1]) 0 = 0 := by
    have hfix : vp.val ((h⁻¹ * k * h).val.mulVec ![0, 1]) = α := by
      have hrep : quadPrincipalRep p (h⁻¹ * g * h) vp = vp := by
        rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
          hg_fix (Wp.apply_mem_toSubmodule h hvp_mem), ← mul_apply_eq_comp, ← map_mul,
          inv_mul_cancel, map_one, one_apply_eq_self]
      have h1 : vp.val ((h⁻¹ * g * h)⁻¹.val.mulVec ![0, 1]) = vp.val ![0, 1] :=
        congrFun (congrArg Subtype.val hrep) ![0, 1]
      simpa only [k, mul_inv_rev, inv_inv, mul_assoc, hvp01] using h1
    by_contra hx0
    have hv := congrArg (· ^ 2) hfix
    simp only [vp, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sympIntertwiner_e0] at hv
    simp only [e0Vec, hx0, ↓reduceIte, mul_zero, add_zero, mul_pow,
      sq (quadCharComplex p _), quadCharComplex_sq p hx0, mul_one, hαsq] at hv
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1) :
      (p : ℂ) ≠ 1))) (by exact_mod_cast (by omega : p + 1 ≠ 0) : (p : ℂ) + 1 ≠ 0)
      (by linear_combination hv)
  have hconj (a b c d : ZMod p) (hd : a * d - b * c = 1) :
      d * (k.val 0 0 * b + k.val 0 1 * d) - b * (k.val 1 0 * b + k.val 1 1 * d) = 0 := by
    let M : SL2ZMod p := ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hd⟩
    have h := hzero M
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv] at h
    simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linear_combination h
  have h01 : k.val 0 1 = 0 := by simpa using hconj 1 0 0 1 (by ring)
  have h10 : k.val 1 0 = 0 := by simpa using hconj 0 1 (-1) 0 (by ring)
  have hdiag : k.val 0 0 = k.val 1 1 :=
    sub_eq_zero.mp <| by simpa [h01, h10] using hconj 1 1 0 1 (by ring)
  have hdet : k.val 1 1 ^ 2 = 1 := by
    have h := Matrix.det_fin_two k.val ▸ k.prop
    rw [h01, h10, hdiag] at h
    linear_combination h
  have hd1 : k.val 1 1 = 1 := (sq_eq_one_iff.mp hdet).resolve_right fun hm1 => by
    have hgm1 : g = -1 := inv_injective <| Subtype.ext <| Matrix.ext fun i j => by
      change k.val i j = ((-1 : SL2ZMod p)⁻¹).val i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag, hm1]
    have hα : -vp.val ![0, 1] = vp.val ![0, 1] :=
      congrFun (congrArg Subtype.val (quadPrincipalRep_neg_one hp4 vp ▸ hgm1 ▸ hg_fix hvp_mem)) _
    exact hαne (CharZero.neg_eq_self_iff.mp (hvp01 ▸ hα))
  exact Subtype.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag, hd1]

/-- For every prime `p ≡ 3 (mod 4)`, the `(p + 1)`-dimensional quadratic principal series
representation `quadPrincipalRep p` of `SL₂(𝔽_p)` satisfies `ρ (-1) = -id` and splits as a direct
sum (`IsCompl`) of the two nonzero `±α`-eigenspaces `Wp, Wm` of `sympIntertwiner p`
(where `α² = -p (p - 1)²`), both of which are faithful subrepresentations. -/
theorem exists_quadPrincipal_eigenspace_split (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∃ (α : ℂ) (Wp Wm : Subrepresentation (quadPrincipalRep p)),
      α ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2 ∧
      Module.finrank ℂ (quadPrincipalSpace p) = p + 1 ∧
      (∀ f, quadPrincipalRep p (-1) f = -f) ∧
      Wp.toSubmodule = LinearMap.ker (sympIntertwiner p - α • LinearMap.id) ∧
      Wm.toSubmodule = LinearMap.ker (sympIntertwiner p + α • LinearMap.id) ∧
      Wp.toSubmodule ≠ ⊥ ∧ Wm.toSubmodule ≠ ⊥ ∧
      IsCompl Wp.toSubmodule Wm.toSubmodule ∧
      Function.Injective Wp.toRepresentation ∧
      Function.Injective Wm.toRepresentation := by
  obtain ⟨α, hαsq⟩ := IsAlgClosed.isSquare (-(p : ℂ) * ((p : ℂ) - 1) ^ 2)
  rw [← sq] at hαsq
  have hαsq' : α ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2 := hαsq.symm
  have hαne : α ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hαsq'
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      (pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1) : (p : ℂ) ≠ 1)))
      hαsq'.symm
  have hne_bot (β : ℂ) (hβsq : β ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2) (hβne : β ≠ 0) :
      (eigenspaceSubrep (p := p) β).toSubmodule ≠ ⊥ := fun hbot => hβne <| by
    have h0 : sympIntertwiner p (e0Vec p) + β • e0Vec p = 0 := by
      simpa [hbot] using add_smul_e0_mem_eigenspace hp4 hβsq
    have hval := congrFun (congrArg Subtype.val h0) ![0, 1]
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sympIntertwiner_e0, Submodule.coe_zero, Pi.zero_apply] at hval
    simpa [e0Vec, MulChar.map_zero] using hval
  have hneg_sq : (-α) ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2 := by rw [neg_sq, hαsq']
  refine ⟨α, eigenspaceSubrep α, eigenspaceSubrep (-α), hαsq', finrank_quadPrincipalSpace p,
    quadPrincipalRep_neg_one hp4, rfl,
    by exact congrArg LinearMap.ker (LinearMap.ext fun f => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        neg_smul α f, sub_neg_eq_add]),
    hne_bot α hαsq' hαne, hne_bot (-α) hneg_sq (neg_ne_zero.mpr hαne), ⟨?_, ?_⟩,
    eigenspace_injective hp4 hαsq' hαne, eigenspace_injective hp4 hneg_sq (neg_ne_zero.mpr hαne)⟩
  · refine disjoint_iff.mpr <| eq_bot_iff.mpr fun f ⟨hp', hm'⟩ => (smul_eq_zero.mp ?_).resolve_left
      (mul_ne_zero two_ne_zero hαne)
    have h1 : sympIntertwiner p f - α • f = 0 := hp'
    have h2 : sympIntertwiner p f + α • f = 0 := by
      change sympIntertwiner p f - (-α) • f = 0 at hm'
      rwa [neg_smul α f, sub_neg_eq_add] at hm'
    rw [mul_smul, two_smul, show α • f + α • f =
        (sympIntertwiner p f + α • f) - (sympIntertwiner p f - α • f) by abel, h1, h2, sub_self]
  · refine codisjoint_iff.mpr <| eq_top_iff.mpr fun f _ => ?_
    have h2α : (2 * α : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hαne
    have hfp : (2 * α)⁻¹ • (sympIntertwiner p f + α • f) ∈
        (eigenspaceSubrep (p := p) α).toSubmodule := by
      refine Submodule.smul_mem _ _ ?_
      change sympIntertwiner p (sympIntertwiner p f + α • f) -
        α • (sympIntertwiner p f + α • f) = 0
      rw [map_add, map_smul, sympIntertwiner_sq hp4, ← hαsq', sq, mul_smul, smul_add]
      abel
    have hfm : (2 * α)⁻¹ • (α • f - sympIntertwiner p f) ∈
        (eigenspaceSubrep (p := p) (-α)).toSubmodule := by
      refine Submodule.smul_mem _ _ ?_
      change sympIntertwiner p (α • f - sympIntertwiner p f) -
        (-α) • (α • f - sympIntertwiner p f) = 0
      rw [map_sub, map_smul, sympIntertwiner_sq hp4, ← hαsq', sq, mul_smul]
      simp only [neg_smul, sub_neg_eq_add, smul_sub]
      abel
    have hsum : (2 * α)⁻¹ • (sympIntertwiner p f + α • f) +
        (2 * α)⁻¹ • (α • f - sympIntertwiner p f) = f := by
      have hadd : (sympIntertwiner p f + α • f) + (α • f - sympIntertwiner p f) = (2 * α) • f := by
        rw [mul_smul, two_smul]
        abel
      rw [← smul_add, hadd, inv_smul_smul₀ h2α]
    exact hsum ▸ Submodule.add_mem_sup hfp hfm

private example :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (α : ℂ) (Wp Wm : Subrepresentation (quadPrincipalRep 3)),
      α ^ 2 = -12 ∧
      Module.finrank ℂ (quadPrincipalSpace 3) = 4 ∧
      IsCompl Wp.toSubmodule Wm.toSubmodule ∧
      Wp.toSubmodule ≠ ⊥ ∧ Wm.toSubmodule ≠ ⊥ ∧
      Function.Injective Wp.toRepresentation ∧
      Function.Injective Wm.toRepresentation := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨α, Wp, Wm, hα, hdim, -, -, -, hWp, hWm, hcompl, hinj_p, hinj_m⟩ :=
    exists_quadPrincipal_eigenspace_split 3 (by decide)
  have hα3 : α ^ 2 = -12 := by
    norm_num at hα
    exact hα
  exact ⟨α, Wp, Wm, hα3, hdim, hcompl, hWp, hWm, hinj_p, hinj_m⟩

end Cslib.GroupTheory
