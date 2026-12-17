/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.Basic

/-!
# Section 5 (Support): Ring-Generic Register-Program Execution & Scalar Transport

Provides execution, call-count, passivity, unit-call, and `ℤ →+* K` scalar-transport lemmas for
register programs (`RegProg`), depending only on `NoncommPowering.Basic`:
- `evalProgInAlg_{nil,cons,append}`, `numCalls_{nil,cons,append}`,
- Passivity and unit-call closure lemmas, including the type-level bypass `isPassive_shear_zero`
  (any shear targeting `R_0` is automatically passive because `OtherReg m 0` excludes `0`),
- Linear register shears (`linRegShear`, `eval_linRegShear`, `linRegShear_isPassive`),
- Scalar transport `mapProgInt` from `ℤ`-programs to arbitrary commutative rings `K`.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section ProgExecutionHelpers

/-! ### 1. Program Execution, Call Count, Passivity, and Unit-Call Closure -/

@[simp] lemma evalProgInAlg_nil {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (regs : Fin (m + 1) → A) :
    evalProgInAlg x ([] : RegProg K m) regs = regs := rfl

@[simp] lemma evalProgInAlg_cons {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (I : RegInstr K m) (P : RegProg K m) (regs : Fin (m + 1) → A) :
    evalProgInAlg x (I :: P) regs = evalProgInAlg x P (evalInstrInAlg x I regs) := rfl

@[simp] lemma evalProgInAlg_append {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (P₁ P₂ : RegProg K m) (regs : Fin (m + 1) → A) :
    evalProgInAlg x (P₁ ++ P₂) regs = evalProgInAlg x P₂ (evalProgInAlg x P₁ regs) := by
  simp [evalProgInAlg, List.foldl_append]

@[simp] lemma numCalls_nil {K : Type*} [CommRing K] {m : ℕ} :
    RegProg.numCalls ([] : RegProg K m) = 0 := rfl

@[simp] lemma numCalls_cons {K : Type*} [CommRing K] {m : ℕ} (I : RegInstr K m)
    (P : RegProg K m) :
    RegProg.numCalls (I :: P) = (if I.isCall then 1 else 0) + RegProg.numCalls P := by
  unfold RegProg.numCalls
  cases h : I.isCall <;> simp [h, Nat.add_comm]

@[simp] lemma numCalls_append {K : Type*} [CommRing K] {m : ℕ} (P₁ P₂ : RegProg K m) :
    RegProg.numCalls (P₁ ++ P₂) = RegProg.numCalls P₁ + RegProg.numCalls P₂ := by
  simp [RegProg.numCalls, List.filter_append]

lemma isPassive_append {K : Type*} [CommRing K] {m : ℕ} {P₁ P₂ : RegProg K m}
    (h₁ : P₁.IsPassive) (h₂ : P₂.IsPassive) : (P₁ ++ P₂).IsPassive := fun I hI =>
  (List.mem_append.mp hI).elim (h₁ I) (h₂ I)

lemma isUnitCall_append {K : Type*} [CommRing K] {m : ℕ} {P₁ P₂ : RegProg K m}
    (h₁ : P₁.IsUnitCall) (h₂ : P₂.IsUnitCall) : (P₁ ++ P₂).IsUnitCall := fun I hI =>
  (List.mem_append.mp hI).elim (h₁ I) (h₂ I)

/-- Any shear targeting the output register `R_0` is automatically passive: every generator
    `u : OtherReg m 0` satisfies `u.val ≠ 0` by `u.property`. -/
lemma isPassive_shear_zero {K : Type*} [CommRing K] {m : ℕ} (poly : ShearPoly K m 0) :
    RegProg.IsPassive ([RegInstr.shear 0 poly] : RegProg K m) :=
  fun _ hI => (List.mem_singleton.mp hI) ▸ fun _ _ u _ => u.property

lemma isPassive_call {K : Type*} [CommRing K] {m : ℕ} (dst : Fin (m + 1)) (lam : K) :
    RegProg.IsPassive ([RegInstr.call dst lam] : RegProg K m) :=
  fun _ hI => (List.mem_singleton.mp hI) ▸ trivial

lemma isUnitCall_shear {K : Type*} [CommRing K] {m : ℕ} (dst : Fin (m + 1))
    (poly : ShearPoly K m dst) :
    RegProg.IsUnitCall ([RegInstr.shear dst poly] : RegProg K m) :=
  fun _ hI => (List.mem_singleton.mp hI) ▸ trivial

lemma isUnitCall_call {K : Type*} [CommRing K] {m : ℕ} (dst : Fin (m + 1)) {lam : K}
    (hlam : lam = 1 ∨ lam = -1) :
    RegProg.IsUnitCall ([RegInstr.call dst lam] : RegProg K m) :=
  fun _ hI => (List.mem_singleton.mp hI) ▸ hlam

/-! ### 2. Linear Register Shears and `ℤ`-Algebra Uniqueness -/

/-- Embed work register `j : Fin d` into `OtherReg d 0 = {r : Fin (d + 1) // r ≠ 0}`. -/
@[expose] def workOtherReg {d : ℕ} (j : Fin d) : OtherReg d 0 :=
  ⟨j.succ, Fin.succ_ne_zero j⟩

/-- Single-variable linear shear `R_{dst} ← R_{dst} + c • R_{src}` (`src ≠ dst`). -/
@[expose] def linRegShear {K : Type*} [CommRing K] {m : ℕ} (dst src : Fin (m + 1)) (hne : src ≠ dst)
    (c : K) : RegInstr K m :=
  RegInstr.shear dst (MonoidAlgebra.single (FreeMonoid.of ⟨src, hne⟩) c)

lemma eval_linRegShear {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (dst src : Fin (m + 1)) (hne : src ≠ dst) (c : K) (regs : Fin (m + 1) → A) :
    evalInstrInAlg x (linRegShear dst src hne c) regs =
      Function.update regs dst (regs dst + c • regs src) := by
  simp [linRegShear, evalInstrInAlg, evalShearInAlg]

lemma linRegShear_isPassive {K : Type*} [CommRing K] {m : ℕ}
    (dst src : Fin (m + 1)) (hne : src ≠ dst) (hsrc0 : src ≠ 0) (c : K) :
    RegProg.IsPassive ([linRegShear dst src hne c] : RegProg K m) := by
  classical
  intro I hI
  rcases List.mem_singleton.mp hI with rfl
  intro w hw u hu
  have hw_eq : w = FreeMonoid.of ⟨src, hne⟩ := by
    by_contra hne_w
    rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.single_eq_of_ne hne_w] at hw
    exact hw rfl
  subst hw_eq
  rw [FreeMonoid.toList_of, List.mem_singleton] at hu
  subst hu
  exact hsrc0

private lemma algebra_int_eq {A : Type*} [Ring A] (inst1 inst2 : Algebra ℤ A) :
    inst1 = inst2 :=
  Algebra.algebra_ext inst1 inst2 fun r => by
    let f1 : ℤ →+* A := @algebraMap ℤ A _ _ inst1
    let f2 : ℤ →+* A := @algebraMap ℤ A _ _ inst2
    exact DFunLike.congr_fun (RingHom.ext_int f1 f2) r

lemma cleanlyComputesPowInAlg_int_inst {A : Type*} [Ring A] (inst : Algebra ℤ A)
    {m : ℕ} {P : RegProg ℤ m} {k : ℕ}
    (h : @CleanlyComputesPowInAlg ℤ _ A _ (Ring.toIntAlgebra A) m P k) :
    @CleanlyComputesPowInAlg ℤ _ A _ inst m P k :=
  algebra_int_eq (Ring.toIntAlgebra A) inst ▸ h

/-! ### 3. Scalar Transport `mapProgInt` Along `ℤ →+* K` -/

/-- Transport a shear polynomial `p : ShearPoly ℤ m dst` to `ShearPoly K m dst` along `ℤ →+* K`. -/
@[expose] def mapShearPolyInt (K : Type*) [CommRing K] {m : ℕ} {dst : Fin (m + 1)}
    (p : ShearPoly ℤ m dst) : ShearPoly K m dst :=
  MonoidAlgebra.lift ℤ (ShearPoly K m dst) (FreeMonoid (OtherReg m dst))
    (MonoidAlgebra.of K (FreeMonoid (OtherReg m dst))) p

/-- Scalar transport of a `ℤ`-instruction to a `K`-instruction along `ℤ →+* K`. -/
@[expose] def mapInstrInt (K : Type*) [CommRing K] {m : ℕ} : RegInstr ℤ m → RegInstr K m
  | .shear dst poly => .shear dst (mapShearPolyInt K poly)
  | .call dst lam   => .call dst (lam : K)

/-- Scalar transport of a `ℤ`-register program to a `K`-register program along `ℤ →+* K`. -/
@[expose] def mapProgInt (K : Type*) [CommRing K] {m : ℕ} (P : RegProg ℤ m) : RegProg K m :=
  P.map (mapInstrInt K)

private lemma evalShearInAlg_mapShearPolyInt (K A : Type*) [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {dst : Fin (m + 1)} (p : ShearPoly ℤ m dst) (regs : Fin (m + 1) → A) :
    evalShearInAlg (mapShearPolyInt K p) regs = evalShearInAlg p regs := by
  unfold evalShearInAlg mapShearPolyInt
  have hcomp : (MonoidAlgebra.lift K A (FreeMonoid (OtherReg m dst))
      (FreeMonoid.lift fun u => regs u.val)).toRingHom.comp
      (MonoidAlgebra.lift ℤ (ShearPoly K m dst) (FreeMonoid (OtherReg m dst))
        (MonoidAlgebra.of K (FreeMonoid (OtherReg m dst)))).toRingHom =
      (MonoidAlgebra.lift ℤ A (FreeMonoid (OtherReg m dst))
        (FreeMonoid.lift fun u => regs u.val)).toRingHom := by
    refine MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) ?_
    refine FreeMonoid.hom_eq fun u => ?_
    simp
  exact DFunLike.congr_fun hcomp p

lemma evalProgInAlg_mapProgInt (K A : Type*) [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} (x : A) (P : RegProg ℤ m) (regs : Fin (m + 1) → A) :
    evalProgInAlg x (mapProgInt K P) regs = evalProgInAlg x P regs := by
  induction P generalizing regs with
  | nil => rfl
  | cons I rest ih =>
    change evalProgInAlg x (mapInstrInt K I :: mapProgInt K rest) regs = _
    rw [evalProgInAlg_cons, evalProgInAlg_cons]
    have hstep : evalInstrInAlg x (mapInstrInt K I) regs = evalInstrInAlg x I regs := by
      cases I with
      | shear dst poly =>
        simp [mapInstrInt, evalInstrInAlg, evalShearInAlg_mapShearPolyInt]
      | call dst lam =>
        dsimp only [mapInstrInt, evalInstrInAlg]
        congr 2
        rw [Algebra.smul_def, Algebra.smul_def, map_intCast, eq_intCast]
    rw [hstep, ih]

lemma mapProgInt_numCalls (K : Type*) [CommRing K] {m : ℕ} (P : RegProg ℤ m) :
    RegProg.numCalls (mapProgInt K P) = RegProg.numCalls P := by
  induction P with
  | nil => rfl
  | cons I rest ih =>
    change RegProg.numCalls (mapInstrInt K I :: mapProgInt K rest) = _
    cases I <;> simp [RegInstr.isCall, mapInstrInt, ih]

lemma mapProgInt_isUnitCall (K : Type*) [CommRing K] {m : ℕ} {P : RegProg ℤ m}
    (hU : P.IsUnitCall) : (mapProgInt K P).IsUnitCall := by
  intro I hI
  rw [mapProgInt, List.mem_map] at hI
  rcases hI with ⟨J, hJ, rfl⟩
  have hJU := hU J hJ
  cases J with
  | shear _ _ => trivial
  | call dst lam =>
    rcases hJU with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

lemma mapProgInt_isPassive (K : Type*) [CommRing K] {m : ℕ} {P : RegProg ℤ m}
    (hP : P.IsPassive) : (mapProgInt K P).IsPassive := by
  classical
  intro I hI
  rw [mapProgInt, List.mem_map] at hI
  rcases hI with ⟨J, hJ, rfl⟩
  have hJP := hP J hJ
  cases J with
  | call _ _ => trivial
  | shear dst poly =>
    intro w hw u hu
    have hw_mem : w ∈ poly.coeff.support := by
      by_contra hnot
      have hmap_eq : mapShearPolyInt K poly =
          ∑ v ∈ poly.coeff.support, MonoidAlgebra.single v (poly.coeff v : K) := by
        unfold mapShearPolyInt
        rw [MonoidAlgebra.lift_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, zsmul_one]
      have hcw : (mapShearPolyInt K poly).coeff w = 0 := by
        rw [hmap_eq, MonoidAlgebra.coeff_sum, sum_apply]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with hvw
        · exact (hnot (hvw ▸ hv)).elim
        · rfl
      exact (Finsupp.mem_support_iff.mp hw) hcw
    exact hJP w hw_mem u hu

end ProgExecutionHelpers
end Cslib.Catalytic.NoncommPowering

end
