/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.DiagramChasing
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Chain Complexes, Chain Homotopy, Long Exact Homology, and Euler–Poincaré

Nonnegatively graded `R`-module chain complexes over arbitrary `[Ring R]`, functoriality and
chain-homotopy invariance of induced homology maps, the connecting homomorphism and Long Exact
Sequence in Homology, and Euler–Poincaré characteristic conservation over fields.

## Main definitions

* `Cslib.Algebra.Homological.ModChainComplex`, `Cslib.Algebra.Homological.cyclesSubmod`,
  `Cslib.Algebra.Homological.boundariesSubmod`, `Cslib.Algebra.Homological.homologyMod`:
  nonnegatively graded chain complexes and homology modules.
* `Cslib.Algebra.Homological.ChainComplexHom`, `Cslib.Algebra.Homological.homologyMap`,
  `Cslib.Algebra.Homological.IsChainHomotopic`, `Cslib.Algebra.Homological.connectingHom`:
  chain maps, induced homology maps, chain homotopies, and connecting homomorphisms.

## Main results

* `Cslib.Algebra.Homological.homologyMap_functorial_and_homotopic`: functoriality and
  chain-homotopy invariance of `homologyMap`.
* `Cslib.Algebra.Homological.connectingHom_mk_eq`,
  `Cslib.Algebra.Homological.long_exact_homology_sequence`: Long Exact Sequence in Homology.
* `Cslib.Algebra.Homological.euler_poincare_characteristic`: rank-nullity Euler–Poincaré
  telescoping over fields.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological

open scoped BigOperators

universe u v

public section

/-- A nonnegatively graded chain complex of `R`-modules with differentials `diff n : C_{n+1} → C_n`
satisfying `diff n ∘ diff (n + 1) = 0`. -/
structure ModChainComplex (R : Type u) [Ring R] where
  /-- Degree-`n` module `C_n`. -/
  obj : ℕ → Type v
  /-- Additive group structure on each `C_n`. -/
  [instAddCommGroup : ∀ n : ℕ, AddCommGroup (obj n)]
  /-- `R`-module structure on each `C_n`. -/
  [instModule : ∀ n : ℕ, Module R (obj n)]
  /-- Degree-`n` differential `d_n : C_{n+1} →ₗ[R] C_n`. -/
  diff : ∀ n : ℕ, obj (n + 1) →ₗ[R] obj n
  /-- Chain complex boundary condition `d_n ∘ d_{n+1} = 0`. -/
  diff_comp_diff : ∀ n : ℕ, (diff n).comp (diff (n + 1)) = 0

attribute [instance] ModChainComplex.instAddCommGroup ModChainComplex.instModule

section ChainComplexDefs

variable {R : Type u} [Ring R]

/-- Cycle submodule `Z_n(C) ≤ C.obj n` (`Z_0 = ⊤`, `Z_{n+1} = ker (C.diff n)`). -/
@[expose] def cyclesSubmod (C : ModChainComplex.{u, v} R) :
    ∀ n : ℕ, Submodule R (C.obj n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.diff n)

/-- Boundary submodule `B_n(C) = range (C.diff n) ≤ C.obj n`. -/
@[expose] def boundariesSubmod (C : ModChainComplex.{u, v} R) (n : ℕ) :
    Submodule R (C.obj n) :=
  LinearMap.range (C.diff n)

/-- Degree-`n` homology `R`-module `H_n(C) = Z_n(C) ⧸ B_n(C)`. -/
@[expose] def homologyMod (C : ModChainComplex.{u, v} R) (n : ℕ) : Type v :=
  cyclesSubmod C n ⧸ (boundariesSubmod C n).comap (cyclesSubmod C n).subtype

instance instAddCommGroupHomologyMod (C : ModChainComplex.{u, v} R) (n : ℕ) :
    AddCommGroup (homologyMod C n) :=
  Submodule.Quotient.addCommGroup _

instance instModuleHomologyMod (C : ModChainComplex.{u, v} R) (n : ℕ) :
    Module R (homologyMod C n) :=
  Submodule.Quotient.module _

end ChainComplexDefs

/-- A chain map `φ : A → B` commuting with all differentials. -/
@[ext]
structure ChainComplexHom {R : Type u} [Ring R] (A B : ModChainComplex.{u, v} R) where
  /-- Degree-`n` component map `f n : A.obj n →ₗ[R] B.obj n`. -/
  f : ∀ n : ℕ, A.obj n →ₗ[R] B.obj n
  /-- Naturality square `d_n^B ∘ f_{n+1} = f_n ∘ d_n^A`. -/
  comm : ∀ n : ℕ, (B.diff n).comp (f (n + 1)) = (f n).comp (A.diff n)

end

private abbrev bdrySubmod {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R) (n : ℕ) :
    Submodule R (cyclesSubmod C n) :=
  (boundariesSubmod C n).comap (cyclesSubmod C n).subtype

private theorem boundaries_le_cycles {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R)
    (n : ℕ) : boundariesSubmod C n ≤ cyclesSubmod C n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    exact fun _ ⟨x, hx⟩ => hx ▸ LinearMap.mem_ker.mpr (LinearMap.congr_fun (C.diff_comp_diff m) x)

private def cyclesMap {R : Type u} [Ring R] {A B : ModChainComplex.{u, v} R}
    (φ : ChainComplexHom A B) (n : ℕ) : cyclesSubmod A n →ₗ[R] cyclesSubmod B n :=
  ((φ.f n).comp (cyclesSubmod A n).subtype).codRestrict (cyclesSubmod B n) fun z => by
    cases n with
    | zero => trivial
    | succ m =>
      change ((B.diff m).comp (φ.f (m + 1))) z.val = 0
      rw [φ.comm m, LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]

public section

section HomologyOps

variable {R : Type u} [Ring R]

/-- Induced `R`-linear map `H_n(φ) : H_n(A) →ₗ[R] H_n(B)` on homology. -/
def homologyMap {A B : ModChainComplex.{u, v} R} (φ : ChainComplexHom A B) (n : ℕ) :
    homologyMod A n →ₗ[R] homologyMod B n :=
  Submodule.mapQ (bdrySubmod A n) (bdrySubmod B n) (cyclesMap φ n) fun z hz => by
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hz)
    exact Submodule.mem_comap.mpr ⟨φ.f (n + 1) x,
      (LinearMap.congr_fun (φ.comm n) x).trans (congrArg (φ.f n) hx)⟩

/-- Chain homotopy between two chain maps `φ, ψ : A → B`. -/
@[expose] def IsChainHomotopic {A B : ModChainComplex.{u, v} R}
    (φ ψ : ChainComplexHom A B) : Prop :=
  ∃ s : ∀ n : ℕ, A.obj n →ₗ[R] B.obj (n + 1),
    φ.f 0 - ψ.f 0 = (B.diff 0).comp (s 0) ∧
    ∀ n : ℕ, φ.f (n + 1) - ψ.f (n + 1) =
      (B.diff (n + 1)).comp (s (n + 1)) + (s n).comp (A.diff n)

/-- Explicit action, functoriality (`id` and composition), and chain-homotopy invariance of
`homologyMap`. -/
theorem homologyMap_functorial_and_homotopic {A B C : ModChainComplex.{u, v} R}
    (φ ψ : ChainComplexHom A B) (θ : ChainComplexHom B C) :
    (∀ (n : ℕ) (z : cyclesSubmod A n),
      homologyMap φ n (Submodule.mkQ _ z) =
        Submodule.mkQ _ (⟨φ.f n z.val, by
          cases n with
          | zero => trivial
          | succ m =>
            change ((B.diff m).comp (φ.f (m + 1))) z.val = 0
            rw [φ.comm m, LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]⟩ :
          cyclesSubmod B n)) ∧
    (∀ n : ℕ, homologyMap (⟨fun _ => LinearMap.id, fun _ => rfl⟩ : ChainComplexHom A A) n =
      (LinearMap.id : homologyMod A n →ₗ[R] homologyMod A n)) ∧
    (∀ n : ℕ,
      homologyMap ⟨fun k => (θ.f k).comp (φ.f k), fun k => by
        rw [← LinearMap.comp_assoc, θ.comm k, LinearMap.comp_assoc, φ.comm k,
          ← LinearMap.comp_assoc]⟩ n =
        (homologyMap θ n).comp (homologyMap φ n)) ∧
    (IsChainHomotopic φ ψ → ∀ n : ℕ, homologyMap φ n = homologyMap ψ n) :=
  ⟨fun _ _ => rfl, fun _ => Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl),
   fun _ => Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl),
   fun ⟨s, hs0, hs⟩ n => Submodule.linearMap_qext _ (LinearMap.ext fun z => by
     change Submodule.Quotient.mk (cyclesMap φ n z) = Submodule.Quotient.mk (cyclesMap ψ n z)
     rw [Submodule.Quotient.eq, Submodule.mem_comap]
     cases n with
     | zero => exact ⟨s 0 z.val, (LinearMap.congr_fun hs0 z.val).symm⟩
     | succ m =>
       refine ⟨s (m + 1) z.val, ?_⟩
       have h := LinearMap.congr_fun (hs m) z.val
       simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
         LinearMap.mem_ker.mp z.property, map_zero, add_zero] at h
       exact h.symm)⟩

end HomologyOps

section LongExactSequence

variable {R : Type u} [Ring R] {A B C : ModChainComplex.{u, v} R}
  {ι : ChainComplexHom A B} {π : ChainComplexHom B C}

private theorem exists_diff_of_homologyMap_eq_zero (φ : ChainComplexHom A B) (n : ℕ)
    (a : cyclesSubmod A n) (h0 : homologyMap φ n (Submodule.mkQ _ a) = 0) :
    ∃ b : B.obj (n + 1), B.diff n b = φ.f n a.val :=
  LinearMap.mem_range.mp (Submodule.mem_comap.mp
    ((Submodule.Quotient.mk_eq_zero (p := bdrySubmod B n)).mp h0))

variable (hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n))

include hses

private theorem mem_cycles_of_ι_eq (n : ℕ) {a₀ : A.obj n} {b : B.obj n}
    (hb : b ∈ cyclesSubmod B n) (ha₀ : ι.f n a₀ = b) : a₀ ∈ cyclesSubmod A n := by
  cases n with
  | zero => trivial
  | succ m =>
    exact LinearMap.mem_ker.mpr ((hses m).left
      ((LinearMap.congr_fun (ι.comm m) a₀).symm.trans
        (by rw [LinearMap.comp_apply, ha₀, LinearMap.mem_ker.mp hb, map_zero])))

private theorem connecting_lift_exists (n : ℕ) (c : cyclesSubmod C (n + 1)) :
    ∃ z : B.obj (n + 1) × cyclesSubmod A n,
      π.f (n + 1) z.fst = c.val ∧ ι.f n z.snd.val = B.diff n z.fst := by
  obtain ⟨b, hb⟩ := (hses (n + 1)).right.right c.val
  obtain ⟨a₀, ha₀⟩ := ((hses n).right.left (B.diff n b)).mp
    ((LinearMap.congr_fun (π.comm n) b).symm.trans
      (by rw [LinearMap.comp_apply, hb, LinearMap.mem_ker.mp c.property]))
  exact ⟨(b, ⟨a₀, mem_cycles_of_ι_eq hses n (boundaries_le_cycles B n ⟨b, rfl⟩) ha₀⟩), hb, ha₀⟩

private noncomputable def connectingLift (n : ℕ) (c : cyclesSubmod C (n + 1)) :
    B.obj (n + 1) × cyclesSubmod A n :=
  Classical.choose (connecting_lift_exists hses n c)

private theorem connectingLift_spec (n : ℕ) (c : cyclesSubmod C (n + 1)) :
    π.f (n + 1) (connectingLift hses n c).fst = c.val ∧
    ι.f n (connectingLift hses n c).snd.val = B.diff n (connectingLift hses n c).fst :=
  Classical.choose_spec (connecting_lift_exists hses n c)

private theorem connecting_mk_well_defined (n : ℕ) {c c' : cyclesSubmod C (n + 1)}
    (hc : Submodule.mkQ (bdrySubmod C (n + 1)) c = Submodule.mkQ _ c')
    {b b' : B.obj (n + 1)} {a a' : cyclesSubmod A n}
    (hb : π.f (n + 1) b = c.val) (ha : ι.f n a.val = B.diff n b)
    (hb' : π.f (n + 1) b' = c'.val) (ha' : ι.f n a'.val = B.diff n b') :
    Submodule.mkQ (bdrySubmod A n) a = Submodule.mkQ _ a' := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap] at hc ⊢
  obtain ⟨c₂, hc₂⟩ := LinearMap.mem_range.mp hc
  obtain ⟨b₂, hb₂⟩ := (hses (n + 2)).right.right c₂
  obtain ⟨a₁, ha₁⟩ := ((hses (n + 1)).right.left (b - b' - B.diff (n + 1) b₂)).mp (by
    rw [map_sub, map_sub, hb, hb',
      ← show C.diff (n + 1) (π.f (n + 2) b₂) = π.f (n + 1) (B.diff (n + 1) b₂) from
        LinearMap.congr_fun (π.comm (n + 1)) b₂, hb₂, hc₂]
    exact sub_self (c.val - c'.val))
  refine ⟨a₁, (hses n).left ((LinearMap.congr_fun (ι.comm n) a₁).symm.trans ?_)⟩
  rw [LinearMap.comp_apply, ha₁, map_sub, map_sub,
    show B.diff n (B.diff (n + 1) b₂) = ((B.diff n).comp (B.diff (n + 1))) b₂ from rfl,
    B.diff_comp_diff n, LinearMap.zero_apply, sub_zero, ← ha, ← ha', ← map_sub]
  rfl

/-- Connecting homomorphism `δ_n : H_{n+1}(C) →ₗ[R] H_n(A)` of a short exact sequence of chain
complexes `0 → A → B → C → 0`. -/
noncomputable def connectingHom (n : ℕ) : homologyMod C (n + 1) →ₗ[R] homologyMod A n :=
  Submodule.liftQ (bdrySubmod C (n + 1))
    { toFun := fun c => Submodule.mkQ _ (connectingLift hses n c).snd
      map_add' := fun x y =>
        have hx := connectingLift_spec hses n x
        have hy := connectingLift_spec hses n y
        have hxy := connectingLift_spec hses n (x + y)
        (connecting_mk_well_defined hses n rfl hxy.left hxy.right
          (b' := (connectingLift hses n x).fst + (connectingLift hses n y).fst)
          (a' := (connectingLift hses n x).snd + (connectingLift hses n y).snd)
          ((map_add (π.f (n + 1)) _ _).trans (congrArg₂ (· + ·) hx.left hy.left))
          ((map_add (ι.f n) _ _).trans
            ((congrArg₂ (· + ·) hx.right hy.right).trans (map_add (B.diff n) _ _).symm))).trans
          (map_add (Submodule.mkQ _) _ _)
      map_smul' := fun r x =>
        have hx := connectingLift_spec hses n x
        have hrx := connectingLift_spec hses n (r • x)
        (connecting_mk_well_defined hses n rfl hrx.left hrx.right
          (b' := r • (connectingLift hses n x).fst) (a' := r • (connectingLift hses n x).snd)
          ((map_smul (π.f (n + 1)) r _).trans (congrArg (r • ·) hx.left))
          ((map_smul (ι.f n) r _).trans
            ((congrArg (r • ·) hx.right).trans (map_smul (B.diff n) r _).symm))).trans
          (map_smul (Submodule.mkQ _) r _) }
    (fun c hc => LinearMap.mem_ker.mpr <|
      have h0 := connectingLift_spec hses n c
      have hmk0 : Submodule.mkQ (bdrySubmod C (n + 1)) c = Submodule.mkQ _ 0 :=
        ((Submodule.Quotient.mk_eq_zero _).mpr hc).trans (map_zero _).symm
      (connecting_mk_well_defined hses n hmk0 h0.left h0.right (b' := 0) (a' := 0) (map_zero _)
        ((map_zero (ι.f n)).trans (map_zero (B.diff n)).symm)).trans (map_zero _))

/-- Explicit lift formula for `connectingHom`. -/
theorem connectingHom_mk_eq (n : ℕ) (c : cyclesSubmod C (n + 1)) (b : B.obj (n + 1))
    (a : cyclesSubmod A n) (hb : π.f (n + 1) b = c.val) (ha : ι.f n a.val = B.diff n b) :
    connectingHom hses n (Submodule.mkQ _ c) = Submodule.mkQ _ a :=
  have h := connectingLift_spec hses n c
  connecting_mk_well_defined hses n rfl h.left h.right hb ha

private theorem les_exact_B (n : ℕ) :
    Function.Exact (homologyMap ι n) (homologyMap π n) := fun q => by
  refine ⟨fun hq => ?_, fun ⟨q₀, hq₀⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c₁, hc₁⟩ := exists_diff_of_homologyMap_eq_zero π n b hq
    obtain ⟨b₁, hb₁⟩ := (hses (n + 1)).right.right c₁
    obtain ⟨a₀, ha₀⟩ := ((hses n).right.left (b.val - B.diff n b₁)).mp (by
      rw [map_sub, ← show C.diff n (π.f (n + 1) b₁) = π.f n (B.diff n b₁) from
        LinearMap.congr_fun (π.comm n) b₁, hb₁, hc₁, sub_self])
    have hb_sub : b.val - B.diff n b₁ ∈ cyclesSubmod B n :=
      (cyclesSubmod B n).sub_mem b.property (boundaries_le_cycles B n ⟨b₁, rfl⟩)
    refine ⟨Submodule.mkQ _ ⟨a₀, mem_cycles_of_ι_eq hses n hb_sub ha₀⟩, ?_⟩
    change Submodule.Quotient.mk (cyclesMap ι n ⟨a₀, _⟩) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    exact ⟨-b₁, by
      change B.diff n (-b₁) = ι.f n a₀ - b.val
      rw [map_neg, ha₀, sub_sub_cancel_left]⟩
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    rw [← hq₀]
    change Submodule.Quotient.mk (cyclesMap π n (cyclesMap ι n a)) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact ⟨0, (map_zero _).trans ((hses n).right.left.apply_apply_eq_zero a.val).symm⟩

private theorem les_exact_C (n : ℕ) :
    Function.Exact (homologyMap π (n + 1)) (connectingHom hses n) := fun q => by
  refine ⟨fun hq => ?_, fun ⟨q₀, hq₀⟩ => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨⟨b, a⟩, hb, ha⟩ := connecting_lift_exists hses n c
    obtain ⟨a₁, ha₁⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp
      ((Submodule.Quotient.mk_eq_zero (p := bdrySubmod A n)).mp
        ((connectingHom_mk_eq hses n c b a hb ha).symm.trans hq)))
    have hb_cyc : b - ι.f (n + 1) a₁ ∈ cyclesSubmod B (n + 1) := by
      rw [cyclesSubmod, LinearMap.mem_ker, map_sub,
        show B.diff n (ι.f (n + 1) a₁) = ι.f n (A.diff n a₁) from LinearMap.congr_fun (ι.comm n) a₁,
        ha₁, Submodule.coe_subtype, ha, sub_self]
    refine ⟨Submodule.mkQ _ ⟨b - ι.f (n + 1) a₁, hb_cyc⟩,
      congrArg (Submodule.mkQ _) (Subtype.ext ?_)⟩
    change π.f (n + 1) (b - ι.f (n + 1) a₁) = c.val
    rw [map_sub, hb, (hses (n + 1)).right.left.apply_apply_eq_zero, sub_zero]
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    rw [← hq₀]
    change connectingHom hses n (Submodule.mkQ _ (cyclesMap π (n + 1) b)) = 0
    exact (connectingHom_mk_eq hses n (cyclesMap π (n + 1) b) b.val 0 rfl
      ((map_zero (ι.f n)).trans (LinearMap.mem_ker.mp b.property).symm)).trans (map_zero _)

private theorem les_exact_A (n : ℕ) : Function.Exact (connectingHom hses n) (homologyMap ι n) :=
  fun q => by
  refine ⟨fun hq => ?_, fun ⟨q₀, hq₀⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, hb'⟩ := exists_diff_of_homologyMap_eq_zero ι n a hq
    have hc_cyc : π.f (n + 1) b ∈ cyclesSubmod C (n + 1) := by
      rw [cyclesSubmod, LinearMap.mem_ker,
        show C.diff n (π.f (n + 1) b) = π.f n (B.diff n b) from LinearMap.congr_fun (π.comm n) b,
        hb', (hses n).right.left.apply_apply_eq_zero]
    exact ⟨Submodule.mkQ _ ⟨π.f (n + 1) b, hc_cyc⟩,
      connectingHom_mk_eq hses n ⟨π.f (n + 1) b, hc_cyc⟩ b a rfl hb'.symm⟩
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    obtain ⟨⟨b, a⟩, hb, ha⟩ := connecting_lift_exists hses n c
    rw [← hq₀]
    change homologyMap ι n (connectingHom hses n (Submodule.mkQ _ c)) = 0
    rw [connectingHom_mk_eq hses n c b a hb ha]
    exact (Submodule.Quotient.mk_eq_zero (p := bdrySubmod B n)).mpr
      (Submodule.mem_comap.mpr ⟨b, ha.symm⟩)

/-- **Long Exact Sequence in Homology (arbitrary `[Ring R]`):** exactness at `H_n(B)`,
`H_{n+1}(C)`, and `H_n(A)`, together with surjectivity of `H_0(π)`. -/
theorem long_exact_homology_sequence :
    (∀ n : ℕ, Function.Exact (homologyMap ι n) (homologyMap π n)) ∧
    (∀ n : ℕ, Function.Exact (homologyMap π (n + 1)) (connectingHom hses n)) ∧
    (∀ n : ℕ, Function.Exact (connectingHom hses n) (homologyMap ι n)) ∧
    Function.Surjective (homologyMap π 0) :=
  ⟨les_exact_B hses, les_exact_C hses, les_exact_A hses, fun q => by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, hb⟩ := (hses 0).right.right c.val
    exact ⟨Submodule.mkQ _ ⟨b, trivial⟩, congrArg (Submodule.mkQ _) (Subtype.ext hb)⟩⟩

end LongExactSequence

/-- **Euler–Poincaré Characteristic Conservation:** rank-nullity telescoping along any finite
prefix `0 .. N` of a chain complex of finite-dimensional `K`-vector spaces, with exact truncation
term `(-1) ^ N * finrank (range (C.diff N))`. -/
theorem euler_poincare_characteristic {K : Type u} [Field K] (C : ModChainComplex.{u, v} K)
    [∀ k : ℕ, FiniteDimensional K (C.obj k)] (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (C.obj k) : ℤ)) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (homologyMod C k) : ℤ)) +
        (-1 : ℤ) ^ N * (Module.finrank K (LinearMap.range (C.diff N)) : ℤ) ∧
    (C.diff N = 0 →
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (C.obj k) : ℤ)) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (homologyMod C k) : ℤ)) := by
  have hstep : ∀ k : ℕ,
      (Module.finrank K (cyclesSubmod C k) : ℤ) =
        (Module.finrank K (homologyMod C k) : ℤ) +
          (Module.finrank K (LinearMap.range (C.diff k)) : ℤ) := fun k => by
    have hq := Submodule.finrank_quotient_add_finrank (bdrySubmod C k)
    rw [(Submodule.comapSubtypeEquivOfLe (boundaries_le_cycles C k)).finrank_eq] at hq
    exact_mod_cast hq.symm
  have hmain : ∀ M : ℕ,
      (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank K (C.obj k) : ℤ)) =
        (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank K (homologyMod C k) : ℤ)) +
          (-1 : ℤ) ^ M * (Module.finrank K (LinearMap.range (C.diff M)) : ℤ) := fun M => by
    induction M with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul]
      simpa only [show Module.finrank K (cyclesSubmod C 0) = Module.finrank K (C.obj 0) from
        finrank_top K (C.obj 0)] using hstep 0
    | succ m ih =>
      rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1), ih]
      have hobj : (Module.finrank K (C.obj (m + 1)) : ℤ) =
          (Module.finrank K (LinearMap.range (C.diff m)) : ℤ) +
            (Module.finrank K (cyclesSubmod C (m + 1)) : ℤ) := by
        exact_mod_cast (LinearMap.finrank_range_add_finrank_ker (C.diff m)).symm
      rw [hobj, hstep (m + 1), pow_succ]
      ring
  refine ⟨hmain N, fun h0 => ?_⟩
  rw [hmain N, h0, LinearMap.range_zero, finrank_bot]
  simp

end

end Cslib.Algebra.Homological
