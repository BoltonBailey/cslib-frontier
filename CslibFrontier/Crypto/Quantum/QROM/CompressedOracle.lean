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
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021 (full version
  `arXiv:2010.11658v4`: Sections 4.1-4.3, PDF pp. 9-12; Section 5.1, Lemma 5.6 and Remark 5.8,
  PDF pp. 14-15; Section 5.2.1, Theorem 5.17, PDF p. 17).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Locality and Fourier diagonalization of `compJointOracle` -/

section MultiSlotOracle

variable {ι Y W : Type*}

private theorem liftResp_fourier_stdJointOracle_apply [Fintype ι] [DecidableEq ι] [Fintype Y]
    [Fintype W] [AddCommGroup Y] (R : QromRange Y) (φ : JointState ι Y W)
    (x : ι) (u : Y) (w : W) (D : OracleDB ι Y) :
    (liftResp R.fourierEquiv (stdJointOracle φ)).ofLp ((x, u, w), D) =
      (match D x with | none => (1 : ℂ) | some h => R.char u h) *
        (liftResp R.fourierEquiv φ).ofLp ((x, u, w), D) := by
  rw [liftResp_apply]
  cases hD : D x with
  | none => simp [hD]
  | some h =>
    rw [show (WithLp.toLp 2 fun y' => (stdJointOracle φ).ofLp ((x, y', w), D)) =
        addStep h (WithLp.toLp 2 fun y' => φ.ofLp ((x, y', w), D)) from
      PiLp.ext fun _ => by simp [hD], R.fourierEquiv_addStep, liftResp_apply]

private theorem decompList_stdJointOracle_comm [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (l : List ι) (x : ι) (hx : x ∉ l)
    (φ : JointState ι Y W) (y : Y) (w : W) (D : OracleDB ι Y) :
    (decompList l (stdJointOracle φ)).ofLp ((x, y, w), D) =
      (stdJointOracle (decompList l φ)).ofLp ((x, y, w), D) := by
  induction l generalizing φ with
  | nil => simp only [decompList_nil]
  | cons z zs ih =>
    have hzx : z ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    simp only [decompList_cons]
    rw [decompList_eq_of_eq_on_adv zs (ψ₂ := stdJointOracle (decompSlot z φ)) (fun D' => by
      cases hD : D' x <;> simp [hD, Function.update_of_ne hzx.symm]) D,
      ih (fun h => hx (List.mem_cons_of_mem z h)) (decompSlot z φ)]

private theorem compJointOracle_apply_eq_local [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (ψ : JointState ι Y W)
    (x : ι) (y : Y) (w : W) (D : OracleDB ι Y) :
    (compJointOracle ψ).ofLp ((x, y, w), D) =
      (decompSlot x (stdJointOracle (decompSlot x ψ))).ofLp ((x, y, w), D) := by
  rw [compJointOracle_eq, decompAll_eq_decompSlot_comp_decompRest x, decompSlot_apply,
    decompSlot_apply]
  refine congrArg (fun v => (localDecomp Y v).ofLp (D x)) ?_
  ext d
  rw [decompRest_eq_decompList, decompList_stdJointOracle_comm _ x (by simp),
    decompAll_eq_decompRest_comp_decompSlot x, decompRest_eq_decompList, decompList_involutive]

/-- **Locality & Fourier diagonalization of `compJointOracle`**:
`liftResp (R.fourierEquiv) ∘ compJointOracle = compJointPhaseOracle R ∘ liftResp (R.fourierEquiv)`.
-/
theorem liftResp_fourier_compJointOracle [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y] (R : QromRange Y) (ψ : JointState ι Y W) :
    liftResp R.fourierEquiv (compJointOracle ψ) =
      compJointPhaseOracle R (liftResp R.fourierEquiv ψ) := by
  ext ⟨⟨x, u, w⟩, D⟩
  have hlocal : (liftResp R.fourierEquiv (compJointOracle ψ)).ofLp ((x, u, w), D) =
      (liftResp R.fourierEquiv (decompSlot x (stdJointOracle (decompSlot x ψ)))).ofLp
        ((x, u, w), D) := by
    simp only [liftResp_apply, compJointOracle_apply_eq_local]
  rw [hlocal, liftResp_decompSlot_comm, decompSlot_apply, compJointPhaseOracle_apply,
    compPhaseStep_eq]
  refine congrArg (fun v => (localDecomp Y v).ofLp (D x)) ?_
  ext d
  rw [liftResp_fourier_stdJointOracle_apply, liftResp_decompSlot_comm]
  cases d <;> simp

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
  simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.CompressedOracle.initDB, mul_ite]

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
  · simp only [hD, implies_true, ↓reduceIte,
      show ∀ x, (uniformSome Y).ofLp (D x) = (((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) from
        fun x => by rw [← Option.some_get (hD x), uniformSome_apply_some],
      ← Complex.ofReal_prod, Finset.prod_inv_distrib]
    rw [← Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _, Finset.prod_const, Finset.card_univ,
      mul_comm]
  · obtain ⟨x, hx⟩ := not_forall.mp hD
    simp [hD, Finset.prod_eq_zero (f := fun x => (uniformSome Y).ofLp (D x)) (mem_univ x)
      (by rw [Option.not_isSome_iff_eq_none.mp hx, uniformSome_apply_none])]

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
  simpa [Cslib.Quantum.CompressedOracle.FAllD, Cslib.Quantum.kronecker_mulVec_prodState,
    Cslib.Quantum.prodState_apply] using congrArg (fun v => init.ofLp a * v.ofLp D)
    (Cslib.Quantum.CompressedOracle.FAll_uniformTable (V := fun _ : ι => Y))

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
  | zero => rw [stdJointRun, compJointRun, ← decompAll_emptyOracleKet, liftAdv_decompAll_comm]
  | succ t ih => rw [stdJointRun, compJointRun, ih, compJointOracle_eq, ← liftAdv_decompAll_comm,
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
    split_ifs with h
    · rw [show (WithLp.toLp 2 fun a' => (uniformOracleKet A.init).ofLp (a', D)) =
          (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) • A.init from
        PiLp.ext fun _ => by simp [h]]
      simp [QuantumOracleAlg.runAt, runValue]
    · simp [h, show (WithLp.toLp 2 fun _ : ι × Y × W => (0 : ℂ)) = 0 from rfl]
  | succ k ih =>
    rw [stdJointRun, liftAdv_apply]
    split_ifs with h
    · rw [show (WithLp.toLp 2 fun a' => (stdJointOracle (stdJointRun A k)).ofLp (a', D)) =
          (((Real.sqrt ((Fintype.card Y : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) •
            valueOracle addStep (fun x => (D x).get (h x))
              (A.runAt addStep (fun x => (D x).get (h x)) k) from
        PiLp.ext fun ⟨x, y, w⟩ => by
          simp [stdJointOracle_apply_some _ x y w D (Option.some_get (h x)).symm, ih, h]]
      simp [QuantumOracleAlg.runAt, runValue]
    · rw [show (WithLp.toLp 2 fun a' => (stdJointOracle (stdJointRun A k)).ofLp (a', D)) = 0 from
        PiLp.ext fun ⟨x, y, w⟩ => by cases hDx : D x <;> simp [hDx, ih, h]]
      simp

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
    ← sum_subset (subset_univ (univ.image emb)), sum_image fun _ _ _ _ h => hinj h,
    Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, mul_sum]
  · refine sum_congr rfl fun ω _ => ?_
    rw [measureProb, sum_filter, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases hE : E a ω <;> simp [hinj.eq_iff, hE, hamp]
  · exact fun b _ hb => sum_eq_zero fun a _ => by
      simp [show ¬ ∃ ω, b = emb ω ∧ E a ω from
        fun ⟨ω, h1, _⟩ => hb (mem_image.mpr ⟨ω, mem_univ _, h1.symm⟩)]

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
  measureProb_eq_expect_of_embedding (stdJointRun A t) (Option.some ∘ ·)
    (fun _ _ hH => funext fun x => Option.some.inj (congrFun hH x))
    (fun H => A.runAt addStep H t) E fun H a => by
      simp [stdJointRun_apply_eq, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Fintype.card Y : ℝ) ^ Fintype.card ι)]

/-- **Exact Single-Channel Adversary-Register Marginal Identity**: Born probability of any
adversary-register predicate `P` in `compJointRun A t` equals the uniform expectation over random
oracles `H : ι → Y`. -/
theorem measureProb_compJointRun_adv_eq_expect
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] :
    measureProb (compJointRun A t) (univ.filter fun p => P p.1) =
      𝔼 H : ι → Y, measureProb (A.runAt addStep H t) (univ.filter P) := by
  classical
  rw [← norm_projOutcomes_sq, ← decompAll.norm_map, ← decompAll_comm_projAdv,
    ← stdJointRun_eq_decompAll_compJointRun, norm_projOutcomes_sq]
  refine (?_ : _ = _).trans ((measureProb_stdJointRun_eq_expect A t fun a _ => P a).trans ?_)
  · rw [measureProb, measureProb, sum_filter, sum_filter]
    refine sum_congr rfl fun ⟨a, D⟩ _ => ?_
    by_cases hfull : ∀ x : ι, (D x).isSome
    · have hH : ∃ H : ι → Y, D = Option.some ∘ H :=
        ⟨fun x => (D x).get (hfull x), funext fun x => (Option.some_get (hfull x)).symm⟩
      by_cases hP : P a <;> simp [hP, hH]
    · simp [stdJointRun_apply_eq, hfull]
  · exact expect_congr rfl fun _ _ =>
      congrArg _ (Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and])

/-- Locality vanishing for `compJointOracle`: if `ψ` vanishes on every database update at slot `x`
and every query-response register value `y'`, then `compJointOracle ψ` vanishes at `((x, y, w), D)`.
-/
theorem compJointOracle_ofLp_eq_zero_of_update [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y] (ψ : JointState ι Y W)
    (x : ι) (y : Y) (w : W) (D : OracleDB ι Y)
    (h0 : ∀ (d : Option Y) (y' : Y), ψ.ofLp ((x, y', w), Function.update D x d) = 0) :
    (compJointOracle ψ).ofLp ((x, y, w), D) = 0 := by
  rw [compJointOracle_apply_eq_local, decompSlot_apply]
  suffices hslice : (WithLp.toLp 2 fun d =>
      (stdJointOracle (decompSlot x ψ)).ofLp ((x, y, w), Function.update D x d)) = 0 by
    simp [hslice]
  ext (_ | h) <;>
    simp [h0, show (WithLp.toLp 2 fun _ : Option Y => (0 : ℂ)) = 0 from rfl]

/-- **Database-Size Invariant (`compJointRun_support_card_le`)**:
After `t` compressed-oracle queries, every basis state `(a, D)` with nonzero amplitude in
`compJointRun A t` has `(dbSupport D).card ≤ t`. -/
theorem compJointRun_support_card_le [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype W] [AddCommGroup Y] (A : QuantumOracleAlg ι Y W) (t : ℕ) :
    ∀ a D, (dbSupport D).card > t → (compJointRun A t).ofLp (a, D) = 0 := by
  induction t with
  | zero =>
    intro a D hcard
    have hne : D ≠ fun _ => none := fun hD => by simp [hD, dbSupport_empty] at hcard
    simp [compJointRun, hne, show (WithLp.toLp 2 fun _ : ι × Y × W => (0 : ℂ)) = 0 from rfl]
  | succ t ih =>
    intro a D hcard
    have h0 (a' : ι × Y × W) : (compJointOracle (compJointRun A t)).ofLp (a', D) = 0 :=
      compJointOracle_ofLp_eq_zero_of_update _ a'.1 a'.2.1 a'.2.2 D fun d y' =>
        ih _ _ (card_dbSupport_update_gt a'.1 d hcard)
    simp [compJointRun, h0, show (WithLp.toLp 2 fun _ : ι × Y × W => (0 : ℂ)) = 0 from rfl]

/-- Projection of `JointState` onto databases satisfying a predicate `Bad : OracleDB ι Y → Prop`. -/
@[expose] noncomputable def projDB (Bad : OracleDB ι Y → Prop) [DecidablePred Bad] :
    JointState ι Y W →ₗ[ℂ] JointState ι Y W :=
  projOutcomes fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2

private theorem compJointPhaseOracle_fiber_le [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (R : QromRange Y) (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (k : ℕ) (B : ℝ)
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
  let toD d : OracleDB ι Y := (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm (d, Drest)
  let slice : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d => ψF.ofLp ((x, u, w), toD d)
  have hupd d d' : Function.update (toD d) x d' = toD d' := funext fun j => by
    by_cases h : j = x <;> simp [toD, Equiv.piSplitAt_symm_apply, h]
  have happly d : (compJointPhaseOracle R ψF).ofLp ((x, u, w), toD d) =
      (compPhaseStep R u slice).ofLp d := by
    simp [toD, slice, hupd, Equiv.piSplitAt_symm_apply]
  change (∑ d, if Bad (toD d) then
      ‖(compJointPhaseOracle R ψF).ofLp ((x, u, w), toD d)‖ ^ 2 else 0) ≤
    6 * B / (Fintype.card Y : ℝ) * ∑ d, ‖slice.ofLp d‖ ^ 2
  simp_rw [happly]
  by_cases hbig : (dbSupport (toD none)).card > k
  · have hslice0 : slice = 0 := PiLp.ext fun d =>
      hcardF (x, u, w) (toD d) <| hbig.trans_le <| card_le_card fun j hj => by
        by_cases hjx : j = x <;> simp_all [dbSupport, toD, Equiv.piSplitAt_symm_apply]
    simp only [hslice0, map_zero, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      ite_self, sum_const_zero, mul_zero, le_refl]
  · obtain ⟨F, hFcard, hFstab⟩ := hstable x (toD none) (not_lt.mp hbig)
    simp_rw [hupd] at hFstab
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (compPhaseStep_transition_norm_le R (fun d => Bad (toD d)) F hFstab u slice
        fun d hP => hnotBadF (x, u, w) (toD d) hP) 2
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter,
      EuclideanSpace.norm_sq_eq] at hsq
    exact hsq.trans (by gcongr)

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
  rcases isEmpty_or_nonempty ι with hι | hne
  · rw [show projDB Bad (compJointOracle ψ) = 0 from PiLp.ext fun ⟨⟨x, _⟩, _⟩ => hι.elim x,
      norm_zero]
    positivity
  obtain ⟨F₀, hF₀, _⟩ := hstable hne.some (fun _ => none) (by simp [dbSupport_empty])
  have hB : 0 ≤ B := le_trans (Nat.cast_nonneg _) hF₀
  let ψF := liftResp R.fourierEquiv ψ
  obtain ⟨Uresp, hUresp⟩ := liftResp_eq_liftAdv_exists (ι := ι) (W := W) R.fourierEquiv
  have hvanish (D : OracleDB ι Y) (hD : ∀ a, ψ.ofLp (a, D) = 0) : ∀ a, ψF.ofLp (a, D) = 0 :=
    fun ⟨x, u, w⟩ => by simp [ψF, hD, show (WithLp.toLp 2 fun _ : Y => (0 : ℂ)) = 0 from rfl]
  rw [show ‖projDB Bad (compJointOracle ψ)‖ = ‖projDB Bad (compJointPhaseOracle R ψF)‖ by
      rw [← (liftResp R.fourierEquiv).norm_map, hUresp, projDB, liftAdv,
        ← projOutcomes_snd_liftLeftIso_comm, ← liftAdv, ← hUresp, liftResp_fourier_compJointOracle],
    ← (liftResp R.fourierEquiv).norm_map ψ]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), projDB, norm_projOutcomes_sq, measureProb, sum_filter,
    Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => _), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => ‖ψF.ofLp p‖ ^ 2), mul_sum]
  refine sum_le_sum fun ⟨x, u, w⟩ _ => ?_
  simp_rw [← (Equiv.piSplitAt x (fun _ : ι => Option Y)).symm.sum_comp, Fintype.sum_prod_type_right]
  rw [mul_sum]
  exact sum_le_sum fun Drest _ => compJointPhaseOracle_fiber_le R Bad k B hstable ψF
    (fun a D h => hvanish D (fun a' => hnotBad a' D h) a)
    (fun a D h => hvanish D (fun a' => hcard a' D h) a) x u w Drest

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
      sum_range_zero, zero_mul,
      show projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2) (emptyOracleKet A.init) =
          0 from PiLp.ext fun ⟨_, D⟩ => by
            by_cases hD : D = fun _ => none <;> simp [hD, hinit_notBad],
      norm_zero]
  | succ q ih =>
    rw [compJointRun, projDB, liftAdv, projOutcomes_snd_liftLeftIso_comm, LinearIsometry.norm_map,
      sum_range_succ, add_mul]
    have htr := compJointOracle_transition_norm_le R Bad q (B q) (hstable q)
      (projOutcomes (fun p => ¬ Bad p.2) (compJointRun A q))
      (fun _ _ hBad => by simp [hBad])
      (fun _ _ hc => by simp [compJointRun_support_card_le A q _ _ hc])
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
  have hcardY : (Fintype.card (Cslib.BitString 3) : ℝ) = 8 := by norm_num [Cslib.BitString.card]
  have hle : ‖projDB Bad (compJointRun A 1)‖ ≤ Real.sqrt (6 * 1 / (8 : ℝ)) := by
    have h := norm_projDB_compJointRun_le (bitStringQromRange 3) Bad (by simp [Bad])
      (fun _ => 1)
      (fun _ x D _ => ⟨{0}, by simp, Or.inl fun d hd hBad =>
        hd 0 (mem_singleton_self 0) (by simpa [Bad, Subsingleton.elim x ()] using hBad)⟩) A 1
    simpa [A, hcardY] using h
  have hlt1 : ‖projDB Bad (compJointRun A 1)‖ < 1 :=
    hle.trans_lt ((Real.sqrt_lt' zero_lt_one).mpr (by norm_num))
  have hpos : 0 < ‖projDB Bad (compJointRun A 1)‖ := by
    have hval : (compJointRun A 1).ofLp (((), 0, ()), fun _ => some 0) =
        (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ((1 - (8 : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hdecomp : compJointRun A 1 = decompAll (stdJointRun A 1) := by
        rw [stdJointRun_eq_decompAll_compJointRun, decompAll_involutive]
      rw [hdecomp, decompAll_eq_decompRest_comp_decompSlot (), decompRest_eq_decompList,
        show (univ : Finset Unit).erase () = ∅ by decide, Finset.toList_empty, decompList_nil,
        decompSlot_apply,
        show (WithLp.toLp 2 fun d : Option (Cslib.BitString 3) =>
            (stdJointRun A 1).ofLp (((), 0, ()), Function.update (fun _ => some 0) () d)) =
            (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) • ket (some (0 : Cslib.BitString 3)) by
          ext (_ | y)
          · simp [stdJointRun_apply_eq]
          · simp [stdJointRun_apply_eq, QuantumOracleAlg.runAt, runValue, A],
        map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp [localDecomp_ket_some, decompDiff_eq, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8), sub_eq_add_neg]
    refine norm_pos_iff.mpr fun h0 => ?_
    have hentry : (projDB Bad (compJointRun A 1)).ofLp (((), 0, ()), fun _ => some 0) = 0 := by
      simp [h0]
    rw [projDB, projOutcomes_apply, ite_eq_left (rfl : Bad fun _ => some 0), hval] at hentry
    exact mul_ne_zero (by positivity) (by norm_num) hentry
  exact ⟨stdJointRun_eq_decompAll_compJointRun A 1, compJointRun_support_card_le A 1, hpos, hlt1⟩

end Cslib.Crypto.QROM
