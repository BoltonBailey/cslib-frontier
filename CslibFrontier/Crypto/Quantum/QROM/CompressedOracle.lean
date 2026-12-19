/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleMulti
public import CslibFrontier.Crypto.Quantum.QROM.QuantumOracle
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Zhandry's Compressed Standard Oracle in Lean 4

This module completes and re-exports the formalization of Mark Zhandry's **Compressed Standard
Oracle** purification ([Zhandry2019], CRYPTO 2019; [CFHL2021], EUROCRYPT 2021) for any finite
additive oracle range `Y` equipped with a symmetric orthonormal character basis (`QromRange Y`,
instantiated for both `BitString m` via Walsh–Hadamard and `ZMod M` via QFT).

The underlying layers are transitively re-exported via `public import`:
* `CslibFrontier.Crypto.Quantum.QROM.CompressedOracleRange`: `QromRange`, `fourierEquiv`,
  `bitStringQromRange`, `zModQromRange`.
* `CslibFrontier.Crypto.Quantum.QROM.CompressedOracleLocal`: single-slot `localDecomp`, `phaseOpt`,
  `compPhaseStep`, and the Master Single-Slot Stability Lemma.
* `CslibFrontier.Crypto.Quantum.QROM.CompressedOracleMulti`: `OracleDB`, `dbSupport`, `JointState`,
  `decompAll`, the Recording Lemma, and joint oracle operators `stdJointOracle`, `compJointOracle`,
  `liftAdv`, `liftResp`, `compJointPhaseOracle`.

## Main definitions

* `Cslib.Crypto.QROM.uniformOracleKet`, `Cslib.Crypto.QROM.emptyOracleKet`: initial purified
  standard and compressed oracle states.
* `Cslib.Crypto.QROM.stdJointRun`, `Cslib.Crypto.QROM.compJointRun`: multi-slot purified standard
  and compressed oracle executions for a `QuantumOracleAlg`.
* `Cslib.Crypto.QROM.projDB`: projection of `JointState` onto databases satisfying a predicate
  `Bad`.

## Main results

* `Cslib.Crypto.QROM.liftResp_fourier_compJointOracle`: locality and Fourier diagonalization of
  `compJointOracle` into `compJointPhaseOracle`.
* `Cslib.Crypto.QROM.decompAll_emptyOracleKet`: `decompAll` maps the empty database to the uniform
  superposition over all oracles `H : ι → Y`.
* `Cslib.Crypto.QROM.measureProb_eq_expect_of_embedding`,
  `Cslib.Crypto.QROM.stdJointRun_eq_decompAll_compJointRun`,
  `Cslib.Crypto.QROM.stdJointRun_apply_eq`,
  `Cslib.Crypto.QROM.measureProb_stdJointRun_eq_expect`, and
  `Cslib.Crypto.QROM.measureProb_compJointRun_adv_eq_expect`: generic embedding expectation
  identity, coordinate formula, and exact unitary/marginal equivalence between the standard QROM
  and Zhandry's compressed standard oracle.
* `Cslib.Crypto.QROM.compJointOracle_ofLp_eq_zero_of_update`,
  `Cslib.Crypto.QROM.compJointRun_support_card_le`: locality vanishing and database-size invariant
  `|dbSupport D| ≤ t`.
* `Cslib.Crypto.QROM.compJointOracle_transition_norm_le` and
  `Cslib.Crypto.QROM.norm_projDB_compJointRun_le`: Global Multi-Slot Stability Lemma and iterative
  telescoping bound for arbitrary database predicates `Bad`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Locality and Fourier diagonalization of `compJointOracle` -/

section MultiSlotOracle

variable {ι Y W : Type*}

private theorem piSplitAt_symm_apply_self [DecidableEq ι] (x : ι)
    (d : Option Y) (Drest : {j : ι // j ≠ x} → Option Y) :
    (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest) x = d := by
  simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte]

private theorem update_piSplitAt_symm_eq [DecidableEq ι] (x : ι)
    (d d' : Option Y) (Drest : {j : ι // j ≠ x} → Option Y) :
    Function.update ((Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)) x d' =
      (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d', Drest) := by
  funext j
  by_cases h : j = x
  · subst h
    simp only [Function.update_self, piSplitAt_symm_apply_self]
  · simp only [Function.update_of_ne h, Equiv.piSplitAt_symm_apply, h, ↓reduceDIte]

private theorem liftResp_fourier_stdJointOracle_apply [Fintype ι] [DecidableEq ι] [Fintype Y]
    [Fintype W] [AddCommGroup Y] (R : QromRange Y) (φ : JointState ι Y W)
    (x : ι) (u : Y) (w : W) (D : OracleDB ι Y) :
    (liftResp R.fourierEquiv (stdJointOracle φ)).ofLp ((x, u, w), D) =
      (match D x with | none => (1 : ℂ) | some h => R.char u h) *
        (liftResp R.fourierEquiv φ).ofLp ((x, u, w), D) := by
  rw [liftResp_apply]
  cases hD : D x with
  | none =>
    have hvec : (WithLp.toLp 2 fun y' => (stdJointOracle φ).ofLp ((x, y', w), D)) =
        WithLp.toLp 2 fun y' => φ.ofLp ((x, y', w), D) := by
      ext y'
      exact stdJointOracle_apply_none φ x y' w D hD
    rw [hvec, one_mul, liftResp_apply]
  | some h =>
    have hvec : (WithLp.toLp 2 fun y' => (stdJointOracle φ).ofLp ((x, y', w), D)) =
        addStep h (WithLp.toLp 2 fun y' => φ.ofLp ((x, y', w), D)) := by
      ext y'
      rw [stdJointOracle_apply_some φ x y' w D hD, addStep_apply]
    rw [hvec, R.fourierEquiv_addStep, liftResp_apply]

private theorem decompList_stdJointOracle_comm [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (l : List ι) (x : ι) (hx : x ∉ l)
    (φ : JointState ι Y W) (y : Y) (w : W) (D : OracleDB ι Y) :
    (decompList l (stdJointOracle φ)).ofLp ((x, y, w), D) =
      (stdJointOracle (decompList l φ)).ofLp ((x, y, w), D) := by
  have hslot (z : ι) (χ : JointState ι Y W) (hzx : z ≠ x) (D' : OracleDB ι Y) :
      (decompSlot z (stdJointOracle χ)).ofLp ((x, y, w), D') =
        (stdJointOracle (decompSlot z χ)).ofLp ((x, y, w), D') := by
    cases hD : D' x with
    | none =>
      rw [stdJointOracle_apply_none _ x y w D' hD, decompSlot_apply, decompSlot_apply]
      refine congrArg (fun v => (localDecomp Y v).ofLp (D' z)) ?_
      ext d
      exact stdJointOracle_apply_none χ x y w (Function.update D' z d)
        (by rw [Function.update_of_ne hzx.symm, hD])
    | some h =>
      rw [stdJointOracle_apply_some _ x y w D' hD, decompSlot_apply, decompSlot_apply]
      refine congrArg (fun v => (localDecomp Y v).ofLp (D' z)) ?_
      ext d
      exact stdJointOracle_apply_some χ x y w (Function.update D' z d)
        (by rw [Function.update_of_ne hzx.symm, hD])
  induction l generalizing φ with
  | nil => simp only [decompList_nil]
  | cons z zs ih =>
    have hzx : z ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxs : x ∉ zs := fun h => hx (List.mem_cons_of_mem z h)
    simp only [decompList_cons]
    rw [decompList_eq_of_eq_on_adv zs (fun D' => hslot z φ hzx D') D, ih hxs (decompSlot z φ)]

private theorem compJointOracle_apply_eq_local [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (ψ : JointState ι Y W)
    (x : ι) (y : Y) (w : W) (D : OracleDB ι Y) :
    (compJointOracle ψ).ofLp ((x, y, w), D) =
      (decompSlot x (stdJointOracle (decompSlot x ψ))).ofLp ((x, y, w), D) := by
  rw [compJointOracle_eq, decompAll_eq_decompSlot_comp_decompRest x, decompSlot_apply,
    decompSlot_apply]
  refine congrArg (fun v => (localDecomp Y v).ofLp (D x)) ?_
  ext d
  have hnotmem : x ∉ ((univ : Finset ι).erase x).toList := by
    simp only [Finset.mem_toList, mem_erase, ne_eq, not_true_eq_false, false_and,
      not_false_eq_true]
  rw [decompRest_eq_decompList, decompList_stdJointOracle_comm _ x hnotmem,
    decompAll_eq_decompRest_comp_decompSlot x, decompRest_eq_decompList, decompList_involutive]

/-- **Locality & Fourier diagonalization of `compJointOracle`**:
`liftResp (R.fourierEquiv) ∘ compJointOracle = compJointPhaseOracle R ∘ liftResp (R.fourierEquiv)`.
-/
theorem liftResp_fourier_compJointOracle [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y] (R : QromRange Y) (ψ : JointState ι Y W) :
    liftResp R.fourierEquiv (compJointOracle ψ) =
      compJointPhaseOracle R (liftResp R.fourierEquiv ψ) := by
  ext ⟨⟨x, u, w⟩, D⟩
  have hlocal :
      (liftResp R.fourierEquiv (compJointOracle ψ)).ofLp ((x, u, w), D) =
        (liftResp R.fourierEquiv (decompSlot x (stdJointOracle (decompSlot x ψ)))).ofLp
          ((x, u, w), D) := by
    rw [liftResp_apply, liftResp_apply]
    refine congrArg (fun v => (R.fourierEquiv v).ofLp u) ?_
    ext y'
    exact compJointOracle_apply_eq_local ψ x y' w D
  rw [hlocal, liftResp_decompSlot_comm, decompSlot_apply, compJointPhaseOracle_apply,
    compPhaseStep_eq]
  refine congrArg (fun v => (localDecomp Y v).ofLp (D x)) ?_
  ext d
  rw [liftResp_fourier_stdJointOracle_apply, liftResp_decompSlot_comm, decompSlot_apply]
  simp only [Function.update_self]
  cases d with
  | none =>
    simp only [one_mul, phaseOpt_apply_none]
    refine congrArg (fun v => (localDecomp Y v).ofLp none) ?_
    ext d'
    simp only [Function.update_idem]
  | some h =>
    simp only [phaseOpt_apply_some]
    refine congrArg (R.char u h * ·) ?_
    refine congrArg (fun v => (localDecomp Y v).ofLp (some h)) ?_
    ext d'
    simp only [Function.update_idem]

/-! ### Purified Runs, Support Bound, Global Stability, and Exact QROM Marginal -/

/-- Uniform superposition `|U⟩ = |Y|^{-|ι|/2} ∑_{H : ι → Y} |some ∘ H⟩` over all random oracles. -/
noncomputable def uniformOracleKet [Fintype ι] [Fintype Y] (init : ValueState ι Y W) :
    JointState ι Y W :=
  WithLp.toLp 2 fun (a, D) =>
    if ∀ x : ι, (D x).isSome then
      (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * init.ofLp a
    else 0

/-- Coordinate evaluation of `uniformOracleKet init`. -/
@[simp] theorem uniformOracleKet_apply [Fintype ι] [Fintype Y] (init : ValueState ι Y W)
    (a : ι × Y × W) (D : OracleDB ι Y) :
    (uniformOracleKet init).ofLp (a, D) =
      if ∀ x : ι, (D x).isSome then
        (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * init.ofLp a
      else 0 := by
  rfl

/-- Initial compressed-oracle state `|init⟩ ⊗ |fun _ => none⟩` (empty database). -/
noncomputable def emptyOracleKet [Fintype ι] [DecidableEq Y] (init : ValueState ι Y W) :
    JointState ι Y W :=
  WithLp.toLp 2 fun (a, D) =>
    if D = fun _ => none then init.ofLp a else 0

/-- Coordinate evaluation of `emptyOracleKet init`. -/
@[simp] theorem emptyOracleKet_apply [Fintype ι] [DecidableEq Y] (init : ValueState ι Y W)
    (a : ι × Y × W) (D : OracleDB ι Y) :
    (emptyOracleKet init).ofLp (a, D) = if D = fun _ => none then init.ofLp a else 0 := by
  rfl

private theorem norm_emptyOracleKet [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] (init : ValueState ι Y W) :
    ‖emptyOracleKet init‖ = ‖init‖ :=
  norm_fixedSndKet init (fun _ => none)

private theorem emptyOracleKet_eq_prodState [Fintype ι] [DecidableEq Y]
    (init : ValueState ι Y W) :
    emptyOracleKet init =
      Cslib.Quantum.prodState init (Cslib.Quantum.CompressedOracle.initDB fun _ : ι => Y) := by
  classical
  ext ⟨a, D⟩
  simp only [emptyOracleKet_apply, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.CompressedOracle.initDB, PiLp.single_apply, mul_ite, mul_one, mul_zero]

private theorem uniformOracleKet_eq_prodState [Fintype ι] [Fintype Y]
    (init : ValueState ι Y W) :
    uniformOracleKet init =
      Cslib.Quantum.prodState init
        (Cslib.Quantum.CompressedOracle.uniformTable fun _ : ι => Y) := by
  classical
  ext ⟨a, D⟩
  simp only [uniformOracleKet_apply, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.CompressedOracle.uniformTable]
  by_cases hD : ∀ x : ι, (D x).isSome
  · rw [ite_eq_left hD]
    have hprod : ∏ x : ι, (uniformSome Y).ofLp (D x) =
        (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
      have hfac (x : ι) : (uniformSome Y).ofLp (D x) =
          (((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) := by
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hD x)
        rw [hy, uniformSome_apply_some]
      simp only [hfac, ← Complex.ofReal_prod, Finset.prod_inv_distrib]
      rw [← Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _, Finset.prod_const, Finset.card_univ]
    rw [hprod, mul_comm]
  · rw [ite_eq_right hD]
    push Not at hD
    obtain ⟨x, hx⟩ := hD
    have hx' : D x = none := Option.not_isSome_iff_eq_none.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx', uniformSome_apply_none]), mul_zero]

/-- Applying `decompAll` to the empty-database initial state `emptyOracleKet init` produces the
exact uniform superposition `uniformOracleKet init` over all random oracles `H : ι → Y`. -/
theorem decompAll_emptyOracleKet [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [Nonempty Y] (init : ValueState ι Y W) :
    decompAll (emptyOracleKet init) = uniformOracleKet init := by
  classical
  suffices h : decompAll (uniformOracleKet init) = emptyOracleKet init by
    rw [← h, decompAll_involutive]
  rw [decompAll_eq_FAllD, uniformOracleKet_eq_prodState, emptyOracleKet_eq_prodState]
  ext ⟨a, D⟩
  rw [Cslib.Quantum.CompressedOracle.FAllD, Matrix.ofLp_toLpLin,
    Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec, Cslib.Quantum.prodState_apply]
  have hF := congrArg (fun v => v.ofLp D)
    (Cslib.Quantum.CompressedOracle.FAll_uniformTable (V := fun _ : ι => Y))
  simpa only [Matrix.ofLp_toLpLin] using congrArg (init.ofLp a * ·) hF

/-- Execute `A` in the purified standard QROM for `t` queries starting from `uniformOracleKet`. -/
noncomputable def stdJointRun [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) : ℕ → JointState ι Y W
  | 0 => liftAdv (A.unitary 0) (uniformOracleKet A.init)
  | t + 1 => liftAdv (A.unitary (t + 1)) (stdJointOracle (stdJointRun A t))

/-- Execute `A` in Zhandry's compressed oracle for `t` queries starting from `emptyOracleKet`. -/
noncomputable def compJointRun [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y] (A : QuantumOracleAlg ι Y W) : ℕ → JointState ι Y W
  | 0 => liftAdv (A.unitary 0) (emptyOracleKet A.init)
  | t + 1 => liftAdv (A.unitary (t + 1)) (compJointOracle (compJointRun A t))

/-- Compressed-oracle execution preserves norms. -/
theorem norm_compJointRun [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y] (A : QuantumOracleAlg ι Y W) (t : ℕ) :
    ‖compJointRun A t‖ = ‖A.init‖ := by
  induction t with
  | zero => rw [compJointRun, LinearIsometry.norm_map, norm_emptyOracleKet]
  | succ t ih => rw [compJointRun, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

/-- **Exact Standard-QROM ↔ Compressed-Oracle Equivalence**:
`stdJointRun A t = decompAll (compJointRun A t)` for every `t : ℕ`. -/
theorem stdJointRun_eq_decompAll_compJointRun [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (A : QuantumOracleAlg ι Y W) (t : ℕ) :
    stdJointRun A t = decompAll (compJointRun A t) := by
  induction t with
  | zero =>
    rw [stdJointRun, compJointRun, ← decompAll_emptyOracleKet, liftAdv_decompAll_comm]
  | succ t ih =>
    rw [stdJointRun, compJointRun, ih, compJointOracle_eq, ← liftAdv_decompAll_comm,
      decompAll_involutive]

/-- Coordinate amplitude formula for `stdJointRun A k` at basis state `(a, D)`. -/
theorem stdJointRun_apply_eq [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddCommGroup Y] (A : QuantumOracleAlg ι Y W) (k : ℕ) (a : ι × Y × W) (D : OracleDB ι Y) :
    (stdJointRun A k).ofLp (a, D) =
      if h : ∀ x : ι, (D x).isSome then
        (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          (A.runAt addStep (fun x => (D x).get (h x)) k).ofLp a
      else 0 := by
  induction k generalizing a with
  | zero =>
    rw [stdJointRun, liftAdv_apply]
    by_cases h : ∀ x : ι, (D x).isSome
    · have hvec : (WithLp.toLp 2 fun a' => (uniformOracleKet A.init).ofLp (a', D)) =
          (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) • A.init := by
        ext a'
        simp only [uniformOracleKet, h, implies_true, ↓reduceIte, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul]
      rw [hvec, map_smul]
      simp only [h, implies_true, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        QuantumOracleAlg.runAt, runValue]
    · have hvec : (WithLp.toLp 2 fun a' => (uniformOracleKet A.init).ofLp (a', D)) = 0 := by
        ext a'
        simp only [uniformOracleKet, h, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      rw [hvec, map_zero]
      simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]
  | succ k ih =>
    rw [stdJointRun, liftAdv_apply]
    by_cases h : ∀ x : ι, (D x).isSome
    · let H : ι → Y := fun x => (D x).get (h x)
      have hvec : (WithLp.toLp 2 fun a' => (stdJointOracle (stdJointRun A k)).ofLp (a', D)) =
          (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) •
            valueOracle addStep H (A.runAt addStep H k) := by
        ext ⟨x, y, w⟩
        have hDx : D x = some (H x) := (Option.some_get (h x)).symm
        rw [stdJointOracle_apply_some _ x y w D hDx, ih]
        simp only [h, implies_true, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          valueOracle_apply, addStep_apply, H]
      rw [hvec, map_smul]
      simp only [h, implies_true, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        QuantumOracleAlg.runAt, runValue, H]
    · have hvec :
          (WithLp.toLp 2 fun a' => (stdJointOracle (stdJointRun A k)).ofLp (a', D)) = 0 := by
        ext ⟨x, y, w⟩
        cases hDx : D x with
        | none =>
          rw [stdJointOracle_apply_none _ x y w D hDx, ih]
          simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]
        | some v =>
          rw [stdJointOracle_apply_some _ x y w D hDx, ih]
          simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]
      rw [hvec, map_zero]
      simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]

/-- Generic Born-probability to uniform-expectation identity for a purified state supported on the
image of an injective embedding `emb : Ω → β` with uniform squared-amplitude factor `|Ω|⁻¹`. -/
theorem measureProb_eq_expect_of_embedding {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω]
    (ψ : EuclideanSpace ℂ (α × β)) (emb : Ω → β) (hinj : Function.Injective emb)
    (run : Ω → EuclideanSpace ℂ α) (E : α → Ω → Prop)
    [DecidablePred fun p : α × β => ∃ ω : Ω, p.2 = emb ω ∧ E p.1 ω]
    [∀ ω, DecidablePred fun a => E a ω]
    (hamp : ∀ ω a, ‖ψ.ofLp (a, emb ω)‖ ^ 2 = (Fintype.card Ω : ℝ)⁻¹ * ‖(run ω).ofLp a‖ ^ 2) :
    measureProb ψ (univ.filter fun p : α × β => ∃ ω : Ω, p.2 = emb ω ∧ E p.1 ω) =
      𝔼 ω : Ω, measureProb (run ω) (univ.filter fun a => E a ω) := by
  classical
  rw [measureProb, sum_filter, Fintype.sum_prod_type_right (f := fun p : α × β => _),
    ← sum_filter_add_sum_filter_not univ (fun b : β => ∃ ω : Ω, b = emb ω),
    sum_eq_zero (s := univ.filter (fun b : β => ¬ ∃ ω : Ω, b = emb ω))
      (fun b hb => sum_eq_zero fun a _ =>
        ite_eq_right_iff.mpr fun ⟨ω, h1, _⟩ => ((mem_filter.mp hb).2 ⟨ω, h1⟩).elim),
    add_zero,
    show univ.filter (fun b : β => ∃ ω : Ω, b = emb ω) = univ.image emb by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image, eq_comm],
    sum_image (fun _ _ _ _ h => hinj h), Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [measureProb, sum_filter, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hiff : (∃ ω' : Ω, emb ω = emb ω' ∧ E a ω') ↔ E a ω :=
    ⟨fun ⟨_, hω', hE⟩ => hinj hω' ▸ hE, fun hE => ⟨ω, rfl, hE⟩⟩
  by_cases hE : E a ω
  · simp only [hiff, hE, ↓reduceIte, hamp ω a]
  · simp only [hiff, hE, ↓reduceIte, mul_zero]

open Classical in
/-- **Exact Standard-QROM Marginal Identity**:
For any event `E : (ι × Y × W) → (ι → Y) → Prop` on the adversary's final state and oracle table,
the Born probability in `stdJointRun A t` equals the uniform expectation over all `H : ι → Y` of
`measureProb (A.runAt addStep H t) {a | E a H}`. -/
theorem measureProb_stdJointRun_eq_expect [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddCommGroup Y] (A : QuantumOracleAlg ι Y W) (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop) :
    measureProb (stdJointRun A t)
      (univ.filter fun p : (ι × Y × W) × OracleDB ι Y =>
        ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H) =
      𝔼 H : ι → Y, measureProb (A.runAt addStep H t) (univ.filter fun a => E a H) :=
  measureProb_eq_expect_of_embedding (stdJointRun A t)
    (fun H : ι → Y => (Option.some ∘ H : OracleDB ι Y))
    (fun _ _ hH => funext fun x => Option.some.inj (congrFun hH x))
    (fun H => A.runAt addStep H t) E fun H a => by
      have hcard : (Fintype.card (ι → Y) : ℝ) = (Fintype.card Y : ℝ) ^ Fintype.card ι := by
        rw [Fintype.card_fun, Nat.cast_pow]
      have hpos : (0 : ℝ) ≤ (Fintype.card Y : ℝ) ^ Fintype.card ι := by positivity
      simp only [stdJointRun_apply_eq A t a (Option.some ∘ H), Function.comp_apply,
        Option.isSome_some, implies_true, ↓reduceDIte, Option.get_some, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos, hcard]

/-- **Exact Single-Channel Adversary-Register Marginal Identity**: Born probability of any
adversary-register predicate `P` in `compJointRun A t` equals the uniform expectation over random
oracles `H : ι → Y`. -/
theorem measureProb_compJointRun_adv_eq_expect
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] :
    measureProb (compJointRun A t) (univ.filter fun p => P p.1) =
      𝔼 H : ι → Y, measureProb (A.runAt addStep H t) (univ.filter P) := by
  classical
  have hcomp_std :
      measureProb (compJointRun A t) (univ.filter fun p => P p.1) =
        measureProb (stdJointRun A t) (univ.filter fun p => P p.1) := by
    rw [← norm_projOutcomes_sq, ← norm_projOutcomes_sq, stdJointRun_eq_decompAll_compJointRun,
      decompAll_comm_projAdv P, decompAll.norm_map]
  have hstd_eq :
      measureProb (stdJointRun A t) (univ.filter fun p => P p.1) =
        measureProb (stdJointRun A t)
          (univ.filter fun p : (ι × Y × W) × OracleDB ι Y =>
            ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ P p.1) := by
    rw [measureProb, measureProb, sum_filter, sum_filter]
    refine sum_congr rfl fun ⟨a, D⟩ _ => ?_
    by_cases hfull : ∀ x : ι, (D x).isSome
    · have hiff : (∃ H : ι → Y, D = Option.some ∘ H ∧ P a) ↔ P a :=
        ⟨fun ⟨_, _, hP⟩ => hP, fun hP =>
          ⟨fun x => (D x).get (hfull x), funext fun x => (Option.some_get (hfull x)).symm, hP⟩⟩
      simp only [hiff]
    · have h0 : (stdJointRun A t).ofLp (a, D) = 0 := by
        simp only [stdJointRun_apply_eq, hfull, ↓reduceDIte]
      simp only [h0, norm_zero, zero_pow two_ne_zero, ite_self]
  rw [hcomp_std, hstd_eq]
  have h := measureProb_stdJointRun_eq_expect A t (fun a _ => P a)
  refine (congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])).trans
    (h.trans (expect_congr rfl fun _ _ =>
      congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])))

/-- Locality vanishing for `compJointOracle`: if `ψ` vanishes on every database update at slot `x`
and every query-response register value `y'`, then `compJointOracle ψ` vanishes at `((x, y, w), D)`.
-/
theorem compJointOracle_ofLp_eq_zero_of_update [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (ψ : JointState ι Y W)
    (x : ι) (y : Y) (w : W) (D : OracleDB ι Y)
    (h0 : ∀ (d : Option Y) (y' : Y), ψ.ofLp ((x, y', w), Function.update D x d) = 0) :
    (compJointOracle ψ).ofLp ((x, y, w), D) = 0 := by
  rw [compJointOracle_apply_eq_local, decompSlot_apply]
  have hslice_zero :
      (WithLp.toLp 2 fun d : Option Y =>
        (stdJointOracle (decompSlot x ψ)).ofLp ((x, y, w), Function.update D x d)) = 0 := by
    ext d
    have hinner (y' : Y) : (decompSlot x ψ).ofLp ((x, y', w), Function.update D x d) = 0 := by
      rw [decompSlot_apply]
      have hv : (WithLp.toLp 2 fun d' : Option Y =>
          ψ.ofLp ((x, y', w), Function.update (Function.update D x d) x d')) = 0 := by
        ext d'
        change ψ.ofLp ((x, y', w), Function.update (Function.update D x d) x d') = 0
        rw [Function.update_idem]
        exact h0 d' y'
      rw [hv, map_zero]
      rfl
    cases d with
    | none =>
      rw [stdJointOracle_apply_none _ x y w _ (Function.update_self x none D)]
      exact hinner y
    | some h =>
      rw [stdJointOracle_apply_some _ x y w _ (Function.update_self x (some h) D)]
      exact hinner (y - h)
  rw [hslice_zero, map_zero]
  rfl

private theorem compJointOracle_support_card_le [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (ψ : JointState ι Y W) (t : ℕ)
    (hψ : ∀ a D, (dbSupport D).card > t → ψ.ofLp (a, D) = 0)
    (x : ι) (y : Y) (w : W) (D : OracleDB ι Y) (hcard : (dbSupport D).card > t + 1) :
    (compJointOracle ψ).ofLp ((x, y, w), D) = 0 :=
  compJointOracle_ofLp_eq_zero_of_update ψ x y w D fun d y' =>
    hψ (x, y', w) (Function.update D x d) (card_dbSupport_update_gt x d hcard)

/-- **Database-Size Invariant (`compJointRun_support_card_le`)**:
After `t` compressed-oracle queries, every basis state `(a, D)` with nonzero amplitude in
`compJointRun A t` has `(dbSupport D).card ≤ t`. -/
theorem compJointRun_support_card_le [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y] (A : QuantumOracleAlg ι Y W) (t : ℕ) :
    ∀ a D, (dbSupport D).card > t → (compJointRun A t).ofLp (a, D) = 0 := by
  induction t with
  | zero =>
    intro a D hcard
    rw [compJointRun, liftAdv_apply]
    have hne : D ≠ fun _ => none := by
      intro hD
      rw [hD, dbSupport_empty, card_empty] at hcard
      omega
    have hvec : (WithLp.toLp 2 fun a' => (emptyOracleKet A.init).ofLp (a', D)) = 0 := by
      ext a'
      simp only [emptyOracleKet, hne, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hvec, map_zero]
    rfl
  | succ t ih =>
    intro a D hcard
    rw [compJointRun, liftAdv_apply]
    have hvec :
        (WithLp.toLp 2 fun a' => (compJointOracle (compJointRun A t)).ofLp (a', D)) = 0 := by
      ext ⟨x', y', w'⟩
      exact compJointOracle_support_card_le (compJointRun A t) t ih x' y' w' D hcard
    rw [hvec, map_zero]
    rfl

/-- Projection of `JointState` onto databases satisfying a predicate `Bad : OracleDB ι Y → Prop`. -/
@[expose] noncomputable def projDB (Bad : OracleDB ι Y → Prop) [DecidablePred Bad] :
    JointState ι Y W →ₗ[ℂ] JointState ι Y W :=
  projOutcomes fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2

private theorem compJointPhaseOracle_fiber_le [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (R : QromRange Y) (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hstable : ∀ (x : ι) (D : OracleDB ι Y), (dbSupport D).card ≤ k →
      ∃ F : Finset Y, (F.card : ℝ) ≤ B ∧
        ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D x d)) ∨
         (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D x d))))
    (ψF : JointState ι Y W)
    (hnotBadF : ∀ a D, Bad D → ψF.ofLp (a, D) = 0)
    (hcardF : ∀ a D, (dbSupport D).card > k → ψF.ofLp (a, D) = 0)
    (x : ι) (u : Y) (w : W) (Drest : {j : ι // j ≠ x} → Option Y) :
    (∑ d : Option Y, if Bad ((Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)) then
        ‖(compJointPhaseOracle R ψF).ofLp
          ((x, u, w), (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest))‖ ^ 2
      else 0) ≤
      6 * B / (Fintype.card Y : ℝ) *
        ∑ d : Option Y,
          ‖ψF.ofLp ((x, u, w),
            (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest))‖ ^ 2 := by
  let toD : Option Y → OracleDB ι Y :=
    fun d => (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)
  let slice : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d => ψF.ofLp ((x, u, w), toD d)
  have happly (d : Option Y) :
      (compJointPhaseOracle R ψF).ofLp ((x, u, w), toD d) = (compPhaseStep R u slice).ofLp d := by
    rw [compJointPhaseOracle_apply, show toD d x = d from piSplitAt_symm_apply_self x d Drest]
    refine congrArg (fun v => (compPhaseStep R u v).ofLp d) ?_
    ext d'
    simp only [slice, toD, update_piSplitAt_symm_eq]
  by_cases hDrest_big : (dbSupport (toD none)).card > k
  · have hslice0 : slice = 0 := by
      ext d
      have hsub : dbSupport (toD none) ⊆ dbSupport (toD d) := fun j hj => by
        simp only [dbSupport, mem_filter, mem_univ, true_and] at hj ⊢
        by_cases hjx : j = x
        · subst hjx
          simp only [toD, piSplitAt_symm_apply_self, ne_eq, not_true_eq_false] at hj
        · simpa only [toD, Equiv.piSplitAt_symm_apply, hjx, ↓reduceDIte] using hj
      exact hcardF (x, u, w) (toD d) (lt_of_lt_of_le hDrest_big (card_le_card hsub))
    rw [sum_eq_zero fun d _ => by simp [toD, happly d, hslice0]]
    positivity
  · push Not at hDrest_big
    obtain ⟨F, hFcard, hFstab⟩ := hstable x (toD none) hDrest_big
    simp_rw [show ∀ d, Function.update (toD none) x d = toD d from
      fun d => update_piSplitAt_symm_eq x none d Drest] at hFstab
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (compPhaseStep_transition_norm_le R (fun d => Bad (toD d)) F hFstab u slice
        (fun d hP => hnotBadF (x, u, w) (toD d) hP)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter,
      EuclideanSpace.norm_sq_eq] at hsq
    have hscale :
        6 * (F.card : ℝ) / (Fintype.card Y : ℝ) * ∑ d : Option Y, ‖slice.ofLp d‖ ^ 2 ≤
          6 * B / (Fintype.card Y : ℝ) * ∑ d : Option Y, ‖slice.ofLp d‖ ^ 2 := by gcongr
    simpa only [toD, happly, slice] using hsq.trans hscale

/-- **Global Multi-Slot Compressed-Oracle Stability Lemma**:
Suppose `Bad : OracleDB ι Y → Prop` has the property that for every query input `x : ι` and every
database `D` with `(dbSupport D).card ≤ k`, there exists a sensitive set `F : Finset Y` of size
`F.card ≤ B` such that `Bad (Function.update D x ·)` is constant outside `some '' F`.
Then for every state `ψ` supported on `{D | ¬ Bad D ∧ (dbSupport D).card ≤ k}`,
`‖projDB Bad (compJointOracle ψ)‖ ≤ √(6 * B / |Y|) * ‖ψ‖`. -/
theorem compJointOracle_transition_norm_le [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y]
    (R : QromRange Y) (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (k : ℕ) (B : ℝ)
    (hstable : ∀ (x : ι) (D : OracleDB ι Y), (dbSupport D).card ≤ k →
      ∃ F : Finset Y, (F.card : ℝ) ≤ B ∧
        ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D x d)) ∨
         (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D x d))))
    (ψ : JointState ι Y W)
    (hnotBad : ∀ a D, Bad D → ψ.ofLp (a, D) = 0)
    (hcard : ∀ a D, (dbSupport D).card > k → ψ.ofLp (a, D) = 0) :
    ‖projDB Bad (compJointOracle ψ)‖ ≤
      Real.sqrt (6 * B / (Fintype.card Y : ℝ)) * ‖ψ‖ := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨x₀⟩ := hι
    obtain ⟨F₀, hF₀, _⟩ := hstable x₀ (fun _ => none) (by simp only [dbSupport_empty, card_empty,
      Nat.zero_le])
    have hB : 0 ≤ B := le_trans (Nat.cast_nonneg _) hF₀
    let ψF := liftResp R.fourierEquiv ψ
    obtain ⟨Uresp, hUresp⟩ := liftResp_eq_liftAdv_exists (ι := ι) (W := W) R.fourierEquiv
    have hnorm_lhs :
        ‖projDB Bad (compJointOracle ψ)‖ = ‖projDB Bad (compJointPhaseOracle R ψF)‖ := by
      rw [← (liftResp R.fourierEquiv).norm_map, hUresp, projDB, liftAdv,
        ← projOutcomes_snd_liftLeftIso_comm, ← liftAdv, ← hUresp,
        liftResp_fourier_compJointOracle]
    have hvanish (D : OracleDB ι Y) (hD : ∀ a, ψ.ofLp (a, D) = 0) : ∀ a, ψF.ofLp (a, D) = 0 :=
      fun ⟨x, u, w⟩ => by
        rw [liftResp_apply]
        have hvec : (WithLp.toLp 2 fun y' => ψ.ofLp ((x, y', w), D)) = 0 := by
          ext y'
          exact hD (x, y', w)
        rw [hvec, map_zero]
        rfl
    rw [hnorm_lhs, ← (liftResp R.fourierEquiv).norm_map ψ]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), projDB, norm_projOutcomes_sq, measureProb,
      sum_filter, Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => _)]
    conv_rhs =>
      rw [EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => _), mul_sum]
    refine sum_le_sum fun ⟨x, u, w⟩ _ => ?_
    rw [← (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm.sum_comp, Fintype.sum_prod_type_right]
    conv_rhs =>
      rw [← (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm.sum_comp,
        Fintype.sum_prod_type_right, mul_sum]
    exact sum_le_sum fun Drest _ => compJointPhaseOracle_fiber_le R Bad k B hB hstable ψF
      (fun a D h => hvanish D (fun a' => hnotBad a' D h) a)
      (fun a D h => hvanish D (fun a' => hcard a' D h) a) x u w Drest
  · have hzero : projDB Bad (compJointOracle ψ) = 0 := by
      ext ⟨⟨x, _, _⟩, _⟩
      exact (hι ⟨x⟩).elim
    rw [hzero, norm_zero]
    positivity

/-- **Iterative Telescoping Compressed-Oracle Bound**:
If `Bad` is false on the empty database `fun _ => none` and step `t` has stability budget `B t`
on databases of size `≤ t`, then for any `q`-query algorithm `A`,
`‖projDB Bad (compJointRun A q)‖ ≤ (∑ t ∈ range q, √(6 * B t / |Y|)) * ‖A.init‖`. -/
theorem norm_projDB_compJointRun_le [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y]
    (R : QromRange Y) (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (hinit_notBad : ¬ Bad (fun _ => none))
    (B : ℕ → ℝ)
    (hstable : ∀ (t : ℕ) (x : ι) (D : OracleDB ι Y), (dbSupport D).card ≤ t →
      ∃ F : Finset Y, (F.card : ℝ) ≤ B t ∧
        ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D x d)) ∨
         (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D x d))))
    (A : QuantumOracleAlg ι Y W) (q : ℕ) :
    ‖projDB Bad (compJointRun A q)‖ ≤
      (∑ t ∈ range q, Real.sqrt (6 * B t / (Fintype.card Y : ℝ))) * ‖A.init‖ := by
  induction q with
  | zero =>
    rw [compJointRun, projDB, liftAdv, projOutcomes_snd_liftLeftIso_comm, LinearIsometry.norm_map,
      sum_range_zero, zero_mul]
    have h0 : projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2)
        (emptyOracleKet A.init) = 0 := by
      ext ⟨a, D⟩
      rw [projOutcomes_apply]
      by_cases hD : D = fun _ => none
      · subst hD
        simp only [hinit_notBad, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      · simp only [emptyOracleKet, hD, ↓reduceIte, ite_self, WithLp.ofLp_zero, Pi.zero_apply]
    rw [h0, norm_zero]
  | succ q ih =>
    rw [compJointRun, projDB, liftAdv, projOutcomes_snd_liftLeftIso_comm, LinearIsometry.norm_map,
      sum_range_succ, add_mul]
    have htr := compJointOracle_transition_norm_le R Bad q (B q) (hstable q)
      (projOutcomes (fun p => ¬ Bad p.2) (compJointRun A q))
      (fun a D hBad => by simp only [projOutcomes_apply, hBad, not_true_eq_false, ↓reduceIte])
      (fun a D hc => by
        simp only [projOutcomes_apply]
        split_ifs
        · rfl
        · exact compJointRun_support_card_le A q a D hc)
    have hstep := norm_projOutcomes_iso_step_le (fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2)
      compJointOracle.toLinearIsometry (compJointRun A q) (Real.sqrt_nonneg _)
      (by simpa only [projDB, LinearIsometryEquiv.coe_toLinearIsometry] using htr)
    rw [norm_compJointRun, LinearIsometryEquiv.coe_toLinearIsometry] at hstep
    rw [projDB] at ih
    linarith

end MultiSlotOracle

/-! ### Non-vacuity witness -/

-- Non-vacuous 1-query compressed-oracle witness over `ι = Unit`, `Y = BitString 3` (`|Y| = 8`):
-- proves exact equivalence (`stdJointRun = decompAll (compJointRun)`), database-size invariant,
-- and strict `0 < ‖projDB Bad (compJointRun A 1)‖ ≤ √(6 / 8) < 1` for `Bad D := D () = some 0`.
private example :
    let A : QuantumOracleAlg Unit (Cslib.BitString 3) Unit :=
      { queries := 1
        init := ket ((), (0 : Cslib.BitString 3), ())
        unitary := fun _ => LinearIsometry.id }
    let Bad : OracleDB Unit (Cslib.BitString 3) → Prop := fun D => D () = some 0
    stdJointRun A 1 = decompAll (compJointRun A 1) ∧
      (∀ a D, (dbSupport D).card > 1 → (compJointRun A 1).ofLp (a, D) = 0) ∧
      0 < ‖projDB Bad (compJointRun A 1)‖ ∧
      ‖projDB Bad (compJointRun A 1)‖ < 1 := by
  intro A Bad
  have hnorm_init : ‖A.init‖ = 1 := norm_ket _
  have hcardY : (Fintype.card (Cslib.BitString 3) : ℝ) = 8 := by norm_num [Cslib.BitString.card]
  have hle : ‖projDB Bad (compJointRun A 1)‖ ≤ Real.sqrt (6 * 1 / (8 : ℝ)) := by
    have h := norm_projDB_compJointRun_le (bitStringQromRange 3) Bad (by simp [Bad])
      (fun _ => 1)
      (fun _ x D _ => ⟨{0}, by simp, Or.inl fun d hd hBad => by
        have hx : x = () := rfl
        subst hx
        simp only [Bad, Function.update_self] at hBad
        exact hd 0 (mem_singleton_self 0) hBad⟩) A 1
    simpa [hnorm_init, hcardY] using h
  have hlt1 : ‖projDB Bad (compJointRun A 1)‖ < 1 :=
    hle.trans_lt ((Real.sqrt_lt' zero_lt_one).mpr (by norm_num))
  have hpos : 0 < ‖projDB Bad (compJointRun A 1)‖ := by
    have hentry :
        (projDB Bad (compJointRun A 1)).ofLp (((), 0, ()), fun _ => some 0) ≠ 0 := by
      have hdecomp : compJointRun A 1 = decompAll (stdJointRun A 1) := by
        rw [stdJointRun_eq_decompAll_compJointRun, decompAll_involutive]
      have hval : (compJointRun A 1).ofLp (((), 0, ()), fun _ => some 0) =
          (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ((1 - (8 : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [hdecomp, decompAll_eq_decompRest_comp_decompSlot (), decompRest_eq_decompList]
        have hrest : (univ : Finset Unit).erase () = ∅ := by decide
        rw [hrest, Finset.toList_empty, decompList_nil, decompSlot_apply]
        have hslice :
            (WithLp.toLp 2 fun d : Option (Cslib.BitString 3) =>
              (stdJointRun A 1).ofLp (((), 0, ()), Function.update (fun _ => some 0) () d)) =
            (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) • ket (some (0 : Cslib.BitString 3)) := by
          ext d
          rw [stdJointRun_apply_eq]
          cases d with
          | none => simp [Function.update_self]
          | some y =>
            have hupd : Function.update (fun _ : Unit => some (0 : Cslib.BitString 3)) () (some y) =
                fun _ => some y := funext fun u => by
              cases u
              simp
            rw [hupd]
            have hrun : (A.runAt addStep (fun _ => y) 1).ofLp ((), 0, ()) =
                if (0 : Cslib.BitString 3) - y = 0 then 1 else 0 := by
              simp [QuantumOracleAlg.runAt, runValue, A, valueOracle_apply, addStep_apply,
                ket_apply]
            simp [hrun, ket_apply]
        rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        simp only [localDecomp_ket_some, WithLp.ofLp_add, Pi.add_apply, ket_apply, ↓reduceIte,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, decompDiff_eq, WithLp.ofLp_sub,
          Pi.sub_apply, reduceCtorEq, uniformSome_apply_some, zero_sub, mul_neg, hcardY]
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
          ← sub_eq_add_neg, Complex.ofReal_sub, Complex.ofReal_one]
      rw [projDB, projOutcomes_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h), hval]
      have h1 : (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ≠ 0 := by positivity
      have h2 : ((1 - (8 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by norm_num
      exact mul_ne_zero h1 h2
    exact norm_pos_iff.mpr fun h0 => hentry (by simp [h0])
  exact ⟨stdJointRun_eq_decompAll_compJointRun A 1, compJointRun_support_card_le A 1, hpos, hlt1⟩

end Cslib.Crypto.QROM
