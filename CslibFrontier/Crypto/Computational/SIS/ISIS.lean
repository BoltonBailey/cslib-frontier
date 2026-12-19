/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Foundations.Data.List.OfFnInsertNth
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Concrete and Uniform Family-Level ISIS ↔ SIS Reductions

Concrete `ProbComp`-level reductions between the inhomogeneous short integer solution game
(`isisGame`) and the homogeneous short integer solution game (`sisGame`) over
`Matrix (Fin k) (Fin m) (ZMod q)`, together with family-level uniform strict probabilistic
polynomial-time (`SISParams.Solver.IsPPT` / `SISParams.ISISSolver.IsPPT`) efficiency certificates
over the infinite input domains `SISParams.Input` and `SISParams.ISISInput`, following
[JacksonMiller2026], Lemma 14 (p. 24, Eqs. (71)–(77)).

## Main definitions

* `Cslib.Crypto.SIS.isisGame`, `Cslib.Crypto.SIS.sisGame`: general `q`-ary ISIS and SIS `Game`s
  over `ProbComp` solvers, parameterized by an arbitrary shortness predicate
  `isShort : (Fin m → ℤ) → Bool` (accommodating both `ℓ_∞` and `ℓ₂` norms).
* `Cslib.Crypto.SIS.insertColEquiv`: bijection inserting a scaled column `u⁻¹ • t` into a `k × m`
  matrix over `ZMod q`.
* `Cslib.Crypto.SIS.isisToSisSolver`: lifts an ISIS solver on `k × m` to a SIS solver on
  `k × (m + 1)`.
* `Cslib.Crypto.SIS.nonzeroInterval`, `Cslib.Crypto.SIS.sisToIsisSolver`,
  `Cslib.Crypto.SIS.sisToIsisMatch`: prime-modulus reduction from SIS on `k × (m + 1)` to ISIS on
  `k × m` by guessing a nonzero coordinate `(j, z) ∈ Fin (m + 1) × ([-γ, γ] \ {0})`.
* `Cslib.Crypto.SISParams.succCols`, `Cslib.Crypto.SISParams.ISISInput`,
  `Cslib.Crypto.SISParams.encISISInput`, `Cslib.Crypto.SISParams.ISISSolver`,
  `Cslib.Crypto.SISParams.ISISSolver.IsPPT`: family-level ISIS solver interface extending canonical
  `SISParams` on `SIS.encodeMatrix`, `SIS.encodeResidueVec`, and `SIS.encodeVec`.

## Main results

* `Cslib.Crypto.SIS.sisGame_infNorm_eq_eval_sisExperiment`: exact bridge identifying `ℓ_∞`
  `sisGame` with `ProbComp.eval (sisExperiment q β S)`.
* `Cslib.Crypto.SIS.isisGame_le_sisGame`, `Cslib.Crypto.SIS.isPPT_isisToSisSolver`,
  `Cslib.Crypto.SIS.isis_negligible_of_sis`: exact ISIS ≤ SIS reduction (Eq. (71)), uniform
  family-level strict PPT efficiency certificate over `P.succCols.Input`, and asymptotic
  negligibility of `ℓ_∞`-ISIS under `SIS P.succCols`.
* `Cslib.Crypto.SIS.isisGame_sisToIsisSolver_eq`,
  `Cslib.Crypto.SIS.sisGame_le_two_gamma_mul_isisGame`,
  `Cslib.Crypto.SIS.isPPT_sisToIsisSolver`: exact `PMF` reindexing law (Eqs. (72)–(76)),
  prime-modulus `(2 γ (m + 1))⁻¹ · Pr[sisGame] ≤ Pr[isisGame]` reduction (Eqs. (71)–(77)), and
  uniform family-level exact fair-coin strict PPT certificate over `P.ISISInput` (using explicit
  bit-string decoding and square-and-multiply modular inversion `powMod`).

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14), Lemma 14, p. 24.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix Cslib.Probability.PMF

/-! ### Family-Level ISIS Input and Solver Interface on `SISParams` -/

namespace SISParams

/-- Parameter family obtained from `P` by adding one matrix column (`m' κ = P.m κ + 1`). -/
abbrev succCols (P : SISParams) : SISParams where
  n := P.n
  m κ := P.m κ + 1
  q := P.q
  β := P.β
  hq := P.hq

/-- Input of a family-level ISIS solver for `P`: security parameter `κ`, matrix
`A ∈ ℤ_q^{n × m}`, and target syndrome `t ∈ ℤ_q^n`. -/
structure ISISInput (P : SISParams) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Public `n × m` matrix over `ZMod q`. -/
  matrix : Matrix (Fin (P.n secParam)) (Fin (P.m secParam)) (ZMod (P.q secParam))
  /-- Target syndrome vector in `ℤ_q^n`. -/
  target : Fin (P.n secParam) → ZMod (P.q secParam)

/-- The words read by an ISIS solver: unary security parameter, encoded matrix, and encoded
target syndrome. -/
@[expose] def ISISInput.words {P : SISParams} (x : P.ISISInput) : ℕ × List Bool × List Bool :=
  (x.secParam, SIS.encodeMatrix x.matrix, SIS.encodeResidueVec x.target)

/-- An ISIS input is determined by its words. -/
theorem ISISInput.words_injective {P : SISParams} :
    Function.Injective (ISISInput.words (P := P)) := by
  rintro ⟨κ, A, t⟩ ⟨κ', B, u⟩ h
  simp only [ISISInput.words, Prod.mk.injEq] at h
  obtain ⟨rfl, hA, ht⟩ := h
  rw [SIS.encodeMatrix_injective hA, SIS.encodeResidueVec_injective ht]

/-- Encoding of a family-level ISIS input `P.ISISInput`: delimited unary security parameter
`secParam` (`encUnary`) followed by delimited encoded matrix `SIS.encodeMatrix matrix` and encoded
target syndrome `SIS.encodeResidueVec target` (`encProd encUnary (encProd encBits encBits)`, in
order `secParam`, `matrix`, `target`; see `encISISInput_apply`). -/
@[expose] def encISISInput (P : SISParams) : P.ISISInput ↪ List Bool :=
  (⟨ISISInput.words, ISISInput.words_injective⟩ : P.ISISInput ↪ _).trans
    (encProd encUnary (encProd encBits encBits))

/-- Layout of `P.encISISInput`. -/
theorem encISISInput_apply (P : SISParams) (x : P.ISISInput) :
    P.encISISInput x =
      encProd encUnary (encProd encBits encBits)
        (x.secParam, SIS.encodeMatrix x.matrix, SIS.encodeResidueVec x.target) :=
  rfl

/-- A family-level ISIS solver for `P`. -/
abbrev ISISSolver (P : SISParams) : Type :=
  (κ : ℕ) → Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)) →
    (Fin (P.n κ) → ZMod (P.q κ)) → ProbComp (Fin (P.m κ) → ℤ)

/-- A family-level ISIS solver is uniform strict PPT when one strict PPT machine reads
`P.encISISInput` and writes the canonical `SIS.encodeVec` output. -/
@[expose] def ISISSolver.IsPPT {P : SISParams} (A : P.ISISSolver) : Prop :=
  IsPPTOn P.encISISInput encBits fun x => SIS.encodeVec <$> A x.secParam x.matrix x.target

end SISParams

namespace SIS

/-! ### General `q`-ary ISIS and SIS Games -/

/-- General `q`-ary ISIS game on `Matrix (Fin k) (Fin m) (ZMod q)` with short-vector predicate
`isShort : (Fin m → ℤ) → Bool`. -/
@[expose] noncomputable def isisGame (q k m : ℕ) [NeZero q]
    (isShort : (Fin m → ℤ) → Bool)
    (A_isis : Matrix (Fin k) (Fin m) (ZMod q) → (Fin k → ZMod q) → ProbComp (Fin m → ℤ)) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
    (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun t =>
      (A_isis A t).eval.map fun x =>
        decide (A *ᵥ (Int.cast ∘ x) = t) && isShort x

/-- General `q`-ary SIS game on `Matrix (Fin k) (Fin m) (ZMod q)` with short-vector predicate
`isShort : (Fin m → ℤ) → Bool`. -/
@[expose] noncomputable def sisGame (q k m : ℕ) [NeZero q]
    (isShort : (Fin m → ℤ) → Bool)
    (B_sis : Matrix (Fin k) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
    (B_sis A).eval.map fun x =>
      decide (InKernelLattice A x ∧ x ≠ 0) && isShort x

/-- For the `ℓ_∞` shortness predicate `∀ i, |x i| ≤ β`, `sisGame` coincides exactly with
`ProbComp.eval (sisExperiment q β S)` from `CslibFrontier.Crypto.Computational.SIS.Basic`. -/
theorem sisGame_infNorm_eq_eval_sisExperiment (q k m β : ℕ) [NeZero q]
    (S : Matrix (Fin k) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) :
    sisGame q k m (fun x => decide (∀ i, |x i| ≤ (β : ℤ))) S =
      (sisExperiment q β S).eval := by
  simp only [sisGame, sisExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map]
  refine congrArg (PMF.uniformOfFintype _).bind (funext fun A =>
    congrArg (S A).eval.bind (funext fun x => congrArg PMF.pure ?_))
  apply Bool.eq_iff_iff.mpr
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [SIS.IsSolution]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-! ### Column-Insertion Bijection and ISIS ≤ SIS Reduction -/

/-- Bijection inserting scaled column `u⁻¹ • t` at column index `j` of a `k × m` matrix over
`ZMod q`. Used in both directions of the ISIS ↔ SIS equivalence. -/
@[expose] def insertColEquiv {q k m : ℕ} (j : Fin (m + 1)) (u : (ZMod q)ˣ) :
    (Matrix (Fin k) (Fin m) (ZMod q) × (Fin k → ZMod q)) ≃
      Matrix (Fin k) (Fin (m + 1)) (ZMod q) where
  toFun p r := j.insertNth (u.inv * p.2 r) (p.1 r)
  invFun M := (fun r => j.removeNth (M r), fun r => u.val * M r j)
  left_inv p := Prod.ext
    (by ext r c; simp [Fin.removeNth, Fin.insertNth_apply_succAbove])
    (by ext r; simp [Fin.insertNth_apply_same, ← mul_assoc])
  right_inv M := by
    ext r c
    refine Fin.succAboveCases j ?_ ?_ c
    · simp [Fin.insertNth_apply_same, ← mul_assoc]
    · intro i; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]

/-- Entrywise evaluation of `insertColEquiv j u (A, t)`. -/
@[simp, scoped grind =] theorem insertColEquiv_apply {q k m : ℕ} (j : Fin (m + 1)) (u : (ZMod q)ˣ)
    (A : Matrix (Fin k) (Fin m) (ZMod q)) (t : Fin k → ZMod q) (r : Fin k) (c : Fin (m + 1)) :
    insertColEquiv j u (A, t) r c = j.insertNth (α := fun _ => ZMod q) (u.inv * t r) (A r) c := rfl

private theorem insertColEquiv_mulVec_iff {q k m : ℕ} (j : Fin (m + 1)) (u : (ZMod q)ˣ)
    (A : Matrix (Fin k) (Fin m) (ZMod q)) (t : Fin k → ZMod q) (x : Fin (m + 1) → ℤ) :
    A *ᵥ (Int.cast ∘ j.removeNth x) = t ↔
      insertColEquiv j u (A, t) *ᵥ (Int.cast ∘ x) =
        (fun r => ((x j : ZMod q) + u.val) * insertColEquiv j u (A, t) r j) := by
  have hmul : insertColEquiv j u (A, t) *ᵥ (Int.cast ∘ x) =
      (fun r => (x j : ZMod q) * (u.inv * t r)) + A *ᵥ (Int.cast ∘ j.removeNth x) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Function.comp_apply]
    rw [Fin.sum_univ_succAbove _ j]
    simp only [insertColEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, Fin.removeNth, mul_comm]
  have hrhs : (fun r => ((x j : ZMod q) + u.val) * insertColEquiv j u (A, t) r j) =
      (fun r => (x j : ZMod q) * (u.inv * t r)) + t := by
    ext r
    simp only [insertColEquiv_apply, Fin.insertNth_apply_same, Pi.add_apply, add_mul,
      ← mul_assoc u.val, u.val_inv, one_mul]
  rw [hmul, hrhs]
  exact ⟨fun h => by rw [h], fun h => add_left_cancel h⟩

/-- Solver turning an ISIS solver on `k × m` into a SIS solver on `k × (m + 1)` by splitting off
column `0` with coefficient `1`. -/
@[expose] def isisToSisSolver {q k m : ℕ}
    (A_isis : Matrix (Fin k) (Fin m) (ZMod q) → (Fin k → ZMod q) → ProbComp (Fin m → ℤ))
    (M : Matrix (Fin k) (Fin (m + 1)) (ZMod q)) : ProbComp (Fin (m + 1) → ℤ) :=
  let At := (insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ)).symm M
  Fin.cons (1 : ℤ) <$> A_isis At.1 At.2

private def splitFirstColPair (q : ℕ) (rows : List (List ℕ)) : List (List ℕ) × List ℕ :=
  (rows.map List.tail, rows.map fun row => (q - row.headD 0) % q)

private def consOneEncodedVec (w : List Bool) : List Bool :=
  encList encIntBin ((1 : ℤ) :: (Decoder.list Decoder.intBin).decode w)

private theorem splitFirstColPair_eq {P : SISParams} (x : P.succCols.Input) :
    let At := (insertColEquiv (0 : Fin (P.m x.secParam + 1)) (-1 : (ZMod (P.q x.secParam))ˣ)).symm
      x.matrix
    let p := splitFirstColPair (P.q x.secParam)
      (List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val)
    encList (encList encNat) p.1 = SIS.encodeMatrix At.1 ∧
      encList encNat p.2 = SIS.encodeResidueVec At.2 := by
  rcases x with ⟨κ, M⟩
  dsimp only [splitFirstColPair, SIS.encodeMatrix, SIS.encodeResidueVec]
  refine ⟨congrArg (encList (encList encNat)) ?_, congrArg (encList encNat) ?_⟩
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.ofFn_succ, List.tail_cons]
    rfl
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.ofFn_succ, List.headD_cons]
    change (P.q κ - (M ⟨i, _⟩ 0).val) % P.q κ =
      ((-1 : (ZMod (P.q κ))ˣ).val * M ⟨i, _⟩ 0).val
    rw [← ZMod.val_natCast (n := P.q κ)]
    congr 1
    rw [Nat.cast_sub (Nat.le_of_lt (ZMod.val_lt _)), ZMod.natCast_self, ZMod.natCast_zmod_val,
      zero_sub, Units.val_neg, Units.val_one, neg_mul, one_mul]

/-- **Family-level uniform strict PPT witness for `isisToSisSolver`**: when `P.q` is binary
polynomial-time, lifting any uniform strict PPT ISIS solver `A_isis : P.ISISSolver` via
`isisToSisSolver` yields a uniform strict PPT SIS solver over the infinite domain
`P.succCols.Input`. -/
theorem isPPT_isisToSisSolver {P : SISParams}
    (hq : ComputableInPolyTime P.q encUnary encNat)
    {A_isis : P.ISISSolver} (hA : A_isis.IsPPT) :
    SISParams.Solver.IsPPT (P := P.succCols) (fun κ => isisToSisSolver (A_isis κ)) := by
  have hsec := SISParams.computableInPolyTime_secParam (P := P.succCols)
  let rowsOf (x : P.succCols.Input) := List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val
  have hrows : ComputableInPolyTime rowsOf P.succCols.encInput (encList (encList encNat)) :=
    (ComputableInPolyTime.snd encUnary _).comp
      (ComputableInPolyTime.of_eq (f := fun x => (x.secParam, rowsOf x)) fun _ => rfl)
  have hsplit : ComputableInPolyTime
      (fun x : P.succCols.Input => splitFirstColPair (P.q x.secParam) (rowsOf x))
      P.succCols.encInput (encProd (encList (encList encNat)) (encList encNat)) := by
    realize_ppt [splitFirstColPair]
  have hprep : ComputableInPolyTime
      (fun x : P.succCols.Input =>
        let At := (insertColEquiv (0 : Fin (P.m x.secParam + 1))
          (-1 : (ZMod (P.q x.secParam))ˣ)).symm x.matrix
        ({ secParam := x.secParam, matrix := At.1, target := At.2 } : P.ISISInput))
      P.succCols.encInput P.encISISInput :=
    (hsec.prod (((ComputableInPolyTime.fst _ _).comp hsplit).encoding_comp.prod
      ((ComputableInPolyTime.snd _ _).comp hsplit).encoding_comp)).of_enc_eq fun x => by
        obtain ⟨h1, h2⟩ := splitFirstColPair_eq x
        simp only [SISParams.encISISInput_apply, Function.comp_apply, rowsOf, h1, h2]
  have _ := (Decoder.list Decoder.intBin).computableInPolyTime
  have hpost : ComputableInPolyTime consOneEncodedVec encBits encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun w : List Bool => (1 : ℤ) :: (Decoder.list Decoder.intBin).decode w)
      encBits (encList encIntBin)).encoding_comp
  refine ((hA.preprocess hprep).map hpost).congr fun x => ?_
  simp only [isisToSisSolver, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  refine congrArg (fun f => PMF.map f _) (funext fun z => ?_)
  simp only [consOneEncodedVec, SIS.encodeVec, Decoder.decode_enc, List.ofFn_succ,
    Fin.cons_zero, Fin.cons_succ]

private theorem uniform_insertCol_law {q k m : ℕ} [NeZero q] (j : Fin (m + 1)) (u : (ZMod q)ˣ) :
    PMF.uniformOfFintype (Matrix (Fin k) (Fin (m + 1)) (ZMod q)) =
      ((PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
        (PMF.uniformOfFintype (Fin k → ZMod q)).map (A, ·)).map
          (insertColEquiv (q := q) (k := k) (m := m) j u) := by
  rw [← PMF.uniformOfFintype_map_equiv (insertColEquiv (q := q) (k := k) (m := m) j u)]
  congr 1
  ext ⟨A, t⟩
  rw [Cslib.Probability.PMF.bind_map_prodMk_apply]
  simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]

/-- **ISIS ≤ SIS reduction** ([JacksonMiller2026], Lemma 14, first inequality, p. 24, Eq. (71)):
whenever prepending `1` preserves shortness
(`isShort_m x = true → isShort_m1 (Fin.cons 1 x) = true`), any ISIS solver yields a SIS solver with
at least the same success probability. -/
theorem isisGame_le_sisGame (q k m : ℕ) [NeZero q]
    (isShort_m : (Fin m → ℤ) → Bool) (isShort_m1 : (Fin (m + 1) → ℤ) → Bool)
    (hshort : ∀ x, isShort_m x = true → isShort_m1 (Fin.cons 1 x) = true)
    (A_isis : Matrix (Fin k) (Fin m) (ZMod q) → (Fin k → ZMod q) → ProbComp (Fin m → ℤ)) :
    Game.succProbability (isisGame q k m isShort_m A_isis) ≤
      Game.succProbability (sisGame q k (m + 1) isShort_m1 (isisToSisSolver A_isis)) := by
  rw [sisGame, uniform_insertCol_law (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ), PMF.bind_map,
    PMF.bind_bind]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [isisGame, PMF.bind_map, PMF.bind_apply]
  refine tsum_le_tsum fun A => mul_le_mul_right (tsum_le_tsum fun t =>
    mul_le_mul_right ?_ _) _
  simp only [isisToSisSolver, Equiv.symm_apply_apply, ProbComp.eval_map, PMF.map_comp,
    Function.comp_def, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hwin : (decide ((A *ᵥ fun x_1 => (x x_1 : ZMod q)) = t) && isShort_m x) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
    have hrem : (0 : Fin (m + 1)).removeNth (Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) = x := by
      ext i; simp [Fin.removeNth]
    have hmul0 : InKernelLattice (insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) (A, t))
        (Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) := by
      have hiff := (insertColEquiv_mulVec_iff (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) A t
        (Fin.cons (1 : ℤ) x)).mp (by rw [hrem]; exact hwin'.1)
      simpa [InKernelLattice, Units.val_neg, ← Pi.zero_def] using hiff
    have hne0 : Fin.cons (α := fun _ => ℤ) (1 : ℤ) x ≠ 0 := fun h0 => by
      have := congrFun h0 (0 : Fin (m + 1))
      simp at this
    have hrhs : (decide (InKernelLattice
        (insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) (A, t))
        (Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) ∧
        Fin.cons (α := fun _ => ℤ) (1 : ℤ) x ≠ 0) &&
        isShort_m1 (Fin.cons (α := fun _ => ℤ) 1 x)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hmul0, hne0⟩, hshort x hwin'.2⟩
    rw [hwin, hrhs]
  · rw [Bool.eq_false_iff.mpr hwin]
    simp

/-- **Asymptotic `ℓ_∞`-ISIS hardness under `SIS P.succCols`**: when `P.q` is binary
polynomial-time and `1 ≤ P.β κ`, every uniform strict PPT `A_isis : P.ISISSolver` has negligible
advantage in `ℓ_∞`-`isisGame`. -/
theorem isis_negligible_of_sis {P : SISParams}
    (hq : ComputableInPolyTime P.q encUnary encNat)
    (hβ : ∀ κ, 1 ≤ P.β κ) (hSIS : SIS P.succCols)
    (A_isis : P.ISISSolver) (hA : A_isis.IsPPT) :
    Negligible fun κ =>
      Game.succProbability
        (isisGame (P.q κ) (P.n κ) (P.m κ)
          (fun x => decide (∀ i, |x i| ≤ (P.β κ : ℤ))) (A_isis κ)) := by
  have h := hSIS _ (isPPT_isisToSisSolver hq hA)
  dsimp only [SISParams.succCols] at h
  refine negligible_of_le h fun κ => ?_
  rw [← sisGame_infNorm_eq_eval_sisExperiment]
  exact isisGame_le_sisGame (P.q κ) (P.n κ) (P.m κ) _ _ (fun x hx => by
    simp only [decide_eq_true_eq] at hx ⊢
    exact Fin.cases (by simpa using hβ κ) (fun i => hx i)) (A_isis κ)

/-! ### Prime-Modulus SIS ≤ `2 γ (m + 1)` · ISIS Reduction -/

/-- Nonzero integers in `[-γ, γ]` as a `Finset ℤ` of exact cardinality `2 * γ`. -/
@[expose] def nonzeroInterval (γ : ℕ) : Finset ℤ :=
  (Finset.Icc (-(γ : ℤ)) (γ : ℤ)).erase 0

/-- Exact cardinality of `nonzeroInterval γ`. -/
@[simp, scoped grind =] theorem card_nonzeroInterval (γ : ℕ) :
    (nonzeroInterval γ).card = 2 * γ := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(γ : ℤ)) (γ : ℤ) := Finset.mem_Icc.mpr (by omega)
  rw [nonzeroInterval, Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

/-- Any element of `nonzeroInterval γ` with `γ < q` and `q` prime is a unit in `ZMod q`. -/
theorem isUnit_zmod_of_mem_nonzeroInterval {q γ : ℕ} (hq : Nat.Prime q) (hγ : γ < q)
    {z : ℤ} (hz : z ∈ nonzeroInterval γ) : IsUnit (z : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hmem : z ≠ 0 ∧ -(γ : ℤ) ≤ z ∧ z ≤ (γ : ℤ) := by
    simpa [nonzeroInterval, Finset.mem_erase, Finset.mem_Icc] using hz
  have hnz : (z : ZMod q) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h0
    have habs : z.natAbs = q * k.natAbs := by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    have hkne : k ≠ 0 := fun h => hmem.1 (by simp [hk, h])
    have hge : q ≤ z.natAbs := by
      rw [habs]; exact Nat.le_mul_of_pos_right q (Int.natAbs_pos.mpr hkne)
    omega
  exact isUnit_iff_ne_zero.mpr hnz

/-- Nonemptiness of `nonzeroInterval γ` for `0 < γ`. -/
theorem nonzeroInterval_nonempty {γ : ℕ} (hγ0 : 0 < γ) : (nonzeroInterval γ).Nonempty :=
  Finset.ne_empty_iff_nonempty.mp fun hemp => by
    have hcard := card_nonzeroInterval γ
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- Solver turning a SIS solver on `k × (m + 1)` into an ISIS solver on `k × m` over prime `q` by
embedding `(-z)⁻¹ • t` at a uniformly random column `j` and uniform `z ∈ [-γ, γ] \ {0}`
([JacksonMiller2026], Lemma 14, second inequality, p. 24). -/
@[expose] noncomputable def sisToIsisSolver (q k m γ : ℕ) (hq : Nat.Prime q) (hγ0 : 0 < γ)
    (hγq : γ < q)
    (B_sis : Matrix (Fin k) (Fin (m + 1)) (ZMod q) → ProbComp (Fin (m + 1) → ℤ))
    (A : Matrix (Fin k) (Fin m) (ZMod q)) (t : Fin k → ZMod q) : ProbComp (Fin m → ℤ) :=
  letI : Nonempty {z : ℤ // z ∈ nonzeroInterval γ} :=
    let ⟨z, hz⟩ := nonzeroInterval_nonempty hγ0
    ⟨⟨z, hz⟩⟩
  do
    let j ← ProbComp.uniform (Fin (m + 1))
    let z ← ProbComp.uniform {z : ℤ // z ∈ nonzeroInterval γ}
    let u : (ZMod q)ˣ := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq z.property).unit
    j.removeNth <$> B_sis (insertColEquiv j u (A, t))

/-- Explicit computable bijection `BitString a ≃ Fin n` when `n = 2 ^ a`. -/
private def bitStringFinEquiv {n a : ℕ} (hn : n = 2 ^ a) : BitString a ≃ Fin n where
  toFun w := ⟨Cslib.BitString.binaryValue (List.ofFn w), by
    simpa [hn] using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn w)⟩
  invFun j i := (Cslib.BitString.binaryWord a j.val)[i.val]'(by
    rw [Cslib.BitString.length_binaryWord (hn ▸ j.isLt)]
    exact i.isLt)
  left_inv w := List.ofFn_injective <| Cslib.BitString.binaryValue_injective_of_length_eq
    (by simp) <| by
      have hwlen := Cslib.BitString.length_binaryWord
        (by simpa using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn w))
      rw [show (List.ofFn fun i : Fin a =>
          (Cslib.BitString.binaryWord a (Cslib.BitString.binaryValue (List.ofFn w)))[i.val]'(by
            rw [hwlen]; exact i.isLt)) =
          Cslib.BitString.binaryWord a (Cslib.BitString.binaryValue (List.ofFn w)) from
        List.ext_getElem (by simp [hwlen]) fun _ _ _ => by simp,
        Cslib.BitString.binaryValue_binaryWord]
  right_inv j := Fin.ext <| by
    dsimp only
    have hj : j.val < 2 ^ a := hn ▸ j.isLt
    have hwlen := Cslib.BitString.length_binaryWord hj
    rw [show (List.ofFn fun i : Fin a =>
        (Cslib.BitString.binaryWord a j.val)[i.val]'(by rw [hwlen]; exact i.isLt)) =
        Cslib.BitString.binaryWord a j.val from
      List.ext_getElem (by simp [hwlen]) fun _ _ _ => by simp,
      Cslib.BitString.binaryValue_binaryWord]

/-- Explicit computable bijection `Bool × Fin γ ≃ {z // z ∈ nonzeroInterval γ}` sending
`(sign, mag)` to `±(mag + 1)`. -/
private def boolFinNonzeroEquiv {γ : ℕ} :
    Bool × Fin γ ≃ {z : ℤ // z ∈ nonzeroInterval γ} where
  toFun p :=
    ⟨if p.1 then -((p.2.val + 1 : ℕ) : ℤ) else ((p.2.val + 1 : ℕ) : ℤ), by
      simp only [nonzeroInterval, Finset.mem_erase, Finset.mem_Icc]
      split_ifs <;> omega⟩
  invFun z :=
    (decide (z.val < 0), ⟨z.val.natAbs - 1, by
      have hmem := Finset.mem_erase.mp z.property
      have hIcc := Finset.mem_Icc.mp hmem.2
      omega⟩)
  left_inv p := by
    rcases p with ⟨s, ⟨k, hk⟩⟩
    cases s <;> simp [Fin.ext_iff] <;> omega
  right_inv z := by
    rcases z with ⟨z, hz⟩
    have hmem := Finset.mem_erase.mp hz
    have hIcc := Finset.mem_Icc.mp hmem.2
    apply Subtype.ext
    by_cases hlt : z < 0 <;> simp [hlt] <;> omega

private def insertColRows (q j uInvVal : ℕ) (rows : List (List ℕ)) (tVals : List ℕ) :
    List (List ℕ) :=
  (rows.zip tVals).map fun p => p.1.take j ++ (uInvVal * p.2 % q) :: p.1.drop j

private def buildInsertedInput {P : SISParams}
    (s : ((P.ISISInput × List Bool) × Bool) × List Bool) : P.succCols.Input :=
  let x := s.1.1.1
  let κ := x.secParam
  let q := P.q κ
  let j : Fin (P.m κ + 1) :=
    ⟨Cslib.BitString.boundedBinaryValue (P.m κ) s.1.1.2,
      Nat.lt_succ_of_le (Cslib.BitString.boundedBinaryValue_le _ _)⟩
  let mag := Cslib.BitString.binaryValue s.2
  let uVal := if s.1.2 then mag + 1 else q - (mag + 1)
  let uInv : ZMod q := (powMod q uVal (q - 2) : ℕ)
  ⟨κ, fun r => j.insertNth (uInv * x.target r) (x.matrix r)⟩

private theorem encInput_buildInsertedInput {P : SISParams}
    (s : ((P.ISISInput × List Bool) × Bool) × List Bool) :
    let x := s.1.1.1
    let κ := x.secParam
    let q := P.q κ
    let j := Cslib.BitString.boundedBinaryValue (P.m κ) s.1.1.2
    let mag := Cslib.BitString.binaryValue s.2
    let uVal := if s.1.2 then mag + 1 else q - (mag + 1)
    P.succCols.encInput (buildInsertedInput s) =
      encProd encUnary encBits
        (κ, encList (encList encNat)
          (insertColRows q j (powMod q uVal (q - 2))
            (List.ofFn fun i => List.ofFn fun c => (x.matrix i c).val)
            (List.ofFn fun i => (x.target i).val))) := by
  rcases s with ⟨⟨⟨⟨κ, A, t⟩, jBits⟩, sign⟩, magBits⟩
  dsimp only [SISParams.encInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    SISParams.Input.words, SIS.encodeMatrix, buildInsertedInput, insertColRows]
  refine congrArg (encProd encUnary encBits) (Prod.ext rfl (congrArg (encList (encList encNat)) ?_))
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip]
  let j : Fin (P.m κ + 1) := ⟨Cslib.BitString.boundedBinaryValue (P.m κ) jBits,
    Nat.lt_succ_of_le (Cslib.BitString.boundedBinaryValue_le _ _)⟩
  rw [← Cslib.List.ofFn_insertNth j]
  refine congrArg List.ofFn (funext fun c => Fin.succAboveCases j (by
    simp only [j, Fin.insertNth_apply_same, ← ZMod.val_natCast (n := P.q κ), Nat.cast_mul,
      ZMod.natCast_zmod_val]) (fun _ => by
    simp only [j, Fin.insertNth_apply_succAbove]) c)

private theorem powMod_sub_two_nonzeroUnit {q γ : ℕ} (hq : Nat.Prime q) (hγq : γ < q)
    (sign : Bool) (mag : Fin γ) :
    (powMod q (if sign then mag.val + 1 else q - (mag.val + 1)) (q - 2) : ZMod q) =
      (-(isUnit_zmod_of_mem_nonzeroInterval hq hγq
        (boolFinNonzeroEquiv (sign, mag)).property).unit).inv := by
  have : Fact q.Prime := ⟨hq⟩
  have hmag_q : mag.val + 1 ≤ q := Nat.succ_le_of_lt (mag.isLt.trans hγq)
  have hu_lt : (if sign then mag.val + 1 else q - (mag.val + 1)) < q := by
    cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hu_cast : ((if sign then mag.val + 1 else q - (mag.val + 1) : ℕ) : ZMod q) =
      (-(isUnit_zmod_of_mem_nonzeroInterval hq hγq
        (boolFinNonzeroEquiv (sign, mag)).property).unit).val := by
    cases sign <;> simp [boolFinNonzeroEquiv, Nat.cast_sub hmag_q]
  have hu_val : (-(isUnit_zmod_of_mem_nonzeroInterval hq hγq
      (boolFinNonzeroEquiv (sign, mag)).property).unit).val.val =
      (if sign then mag.val + 1 else q - (mag.val + 1)) := by
    rw [← hu_cast, ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt]
  rw [← hu_val, powMod_sub_two_zmod _ (Units.ne_zero _)]
  exact inv_eq_of_mul_eq_one_right (Units.val_inv _)

private theorem buildInsertedInput_ofFn_eq {P : SISParams} {γ a b : ℕ → ℕ}
    (hprime : ∀ κ, Nat.Prime (P.q κ)) (hγq : ∀ κ, γ κ < P.q κ)
    (hm : ∀ κ, P.m κ + 1 = 2 ^ a κ) (hγ : ∀ κ, γ κ = 2 ^ b κ)
    (x : P.ISISInput) (wJ : BitString (a x.secParam)) (sign : Bool)
    (wM : BitString (b x.secParam)) :
    let j := bitStringFinEquiv (hm x.secParam) wJ
    let z := boolFinNonzeroEquiv (sign, bitStringFinEquiv (hγ x.secParam) wM)
    let u : (ZMod (P.q x.secParam))ˣ :=
      -(isUnit_zmod_of_mem_nonzeroInterval (hprime x.secParam) (hγq x.secParam) z.property).unit
    (buildInsertedInput (((x, List.ofFn wJ), sign), List.ofFn wM)).matrix =
      insertColEquiv j u (x.matrix, x.target) := by
  rcases x with ⟨κ, A, t⟩
  have hj : (⟨Cslib.BitString.boundedBinaryValue (P.m κ) (List.ofFn wJ),
      Nat.lt_succ_of_le (Cslib.BitString.boundedBinaryValue_le _ _)⟩ : Fin (P.m κ + 1)) =
      bitStringFinEquiv (hm κ) wJ := Fin.ext <| by
    dsimp only
    rw [Cslib.BitString.boundedBinaryValue_eq]
    exact Nat.min_eq_right (Nat.lt_succ_iff.mp (bitStringFinEquiv (hm κ) wJ).isLt)
  ext r c
  dsimp only [buildInsertedInput, insertColEquiv_apply]
  rw [hj]
  exact congrArg
    (fun uInv => (bitStringFinEquiv (hm κ) wJ).insertNth (α := fun _ => ZMod (P.q κ))
      (uInv * t r) (A r) c)
    (powMod_sub_two_nonzeroUnit (hprime κ) (hγq κ) sign (bitStringFinEquiv (hγ κ) wM))

private theorem computableInPolyTime_insertColRows :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ) × (List (List ℕ) × List ℕ) =>
        insertColRows x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
      (encProd (encProd encNat (encProd encUnary encNat))
        (encProd (encList (encList encNat)) (encList encNat)))
      (encList (encList encNat)) := by
  realize_ppt [insertColRows]

/-- **Family-level exact fair-coin uniform strict PPT witness for `sisToIsisSolver`**: when
`P.q` is prime and binary polynomial-time, `P.m κ + 1 = 2 ^ a κ`, `γ κ = 2 ^ b κ`, and `P.m, b`
are unary polynomial-time (with `a = Nat.log 2 (P.m + 1)` and `0 < γ` derived from `hm, hγ`),
`sisToIsisSolver` preserves uniform strict PPT over the infinite input domain `P.ISISInput` using
independent fair-coin draws (`a κ` bits for `j`, one sign bit, and `b κ` magnitude bits), explicit
binary decoding, and square-and-multiply modular inversion `powMod`. -/
theorem isPPT_sisToIsisSolver {P : SISParams} {γ a b : ℕ → ℕ}
    (hprime : ∀ κ, Nat.Prime (P.q κ)) (hγq : ∀ κ, γ κ < P.q κ)
    (hm : ∀ κ, P.m κ + 1 = 2 ^ a κ) (hγ : ∀ κ, γ κ = 2 ^ b κ)
    (hq : ComputableInPolyTime P.q encUnary encNat)
    (hm_poly : ComputableInPolyTime P.m encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary)
    {B_sis : P.succCols.Solver} (hB : B_sis.IsPPT) :
    SISParams.ISISSolver.IsPPT (P := P)
      (fun κ => sisToIsisSolver (P.q κ) (P.n κ) (P.m κ) (γ κ)
        (hprime κ) (hγ κ ▸ Nat.two_pow_pos (b κ)) (hγq κ) (B_sis κ)) := by
  have ha : ComputableInPolyTime a encUnary encUnary :=
    (funext fun κ => by simp [hm κ, Nat.log_pow] : (fun κ => Nat.log 2 (P.m κ + 1)) = a) ▸
      ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' hm_poly (ComputableInPolyTime.const 1))
  have hsec : ComputableInPolyTime (fun x : P.ISISInput => x.secParam) P.encISISInput encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      (ComputableInPolyTime.of_eq (f := SISParams.ISISInput.words) fun _ => rfl)
  have hpair : ComputableInPolyTime
      (fun x : P.ISISInput =>
        (List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val,
          List.ofFn fun i => (x.target i).val))
      P.encISISInput (encProd (encList (encList encNat)) (encList encNat)) :=
    (ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.of_eq
      (f := fun x : P.ISISInput => (x.secParam,
        List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val,
        List.ofFn fun i => (x.target i).val)) fun _ => rfl)
  let S := ((P.ISISInput × List Bool) × Bool) × List Bool
  let encJS := encProd (encProd P.encISISInput encBits) encBool
  let encS := encProd encJS encBits
  have hprojX : ComputableInPolyTime (fun s : S => s.1.1.1) encS P.encISISInput := by realize_ppt
  have hpowMod : ComputableInPolyTime
      (fun s : S => let mag := Cslib.BitString.binaryValue s.2
        powMod (P.q s.1.1.1.secParam) (if s.1.2 then mag + 1 else P.q s.1.1.1.secParam - (mag + 1))
          (P.q s.1.1.1.secParam - 2)) encS encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hbuild : ComputableInPolyTime (buildInsertedInput (P := P)) encS P.succCols.encInput :=
    ((hsec.comp hprojX).prod (computableInPolyTime_insertColRows.comp
      (((hq.comp (hsec.comp hprojX)).prod ((by realize_ppt : ComputableInPolyTime
        (fun s : S => Cslib.BitString.boundedBinaryValue (P.m s.1.1.1.secParam) s.1.1.2)
        encS encUnary).prod hpowMod)).prod (hpair.comp hprojX))).encoding_comp).of_enc_eq
      encInput_buildInsertedInput
  have _ := (Decoder.list Decoder.intBin).computableInPolyTime
  have hrem := (by realize_ppt : ComputableInPolyTime
    (fun r : S × List Bool =>
      let j := Cslib.BitString.boundedBinaryValue (P.m r.1.1.1.1.secParam) r.1.1.1.2
      let l := (Decoder.list Decoder.intBin).decode r.2
      l.take j ++ l.drop (j + 1)) (encProd encS encBits) (encList encIntBin)).encoding_comp
  have hprog := (ha.comp hsec).uniformBitString.keep_input.bind
    ((isPPTOn_uniform_bool _).keep_input.bind ((by realize_ppt : ComputableInPolyTime
      (fun p : (P.ISISInput × List Bool) × Bool => b p.1.1.secParam) encJS encUnary
    ).uniformBitString.keep_input.bind (((hB.preprocess hbuild).keep_input).map hrem)))
  refine hprog.congr fun x => ?_
  have : Nonempty _ := (nonzeroInterval_nonempty (hγ x.secParam ▸ Nat.two_pow_pos _)).coe_sort
  simp only [sisToIsisSolver, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.bind_map, PMF.map_bind, PMF.map_comp, encBitString_apply, Function.comp_def]
  relabel_uniform (bitStringFinEquiv (hm x.secParam))
  rename_i wJ
  relabel_uniform ((Equiv.prodCongr (Equiv.refl Bool)
    (bitStringFinEquiv (hγ x.secParam))).trans boolFinNonzeroEquiv)
  rename_i sw
  rcases sw with ⟨sign, wM⟩
  have hj : Cslib.BitString.boundedBinaryValue (P.m x.secParam) (List.ofFn wJ) =
      (bitStringFinEquiv (hm x.secParam) wJ).val := by
    rw [Cslib.BitString.boundedBinaryValue_eq]
    exact Nat.min_eq_right (Nat.lt_succ_iff.mp (bitStringFinEquiv (hm x.secParam) wJ).isLt)
  rw [buildInsertedInput_ofFn_eq hprime hγq hm hγ x wJ sign wM]
  dsimp only [buildInsertedInput, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply]
  refine congrArg (fun f => PMF.map f _) (funext fun y => ?_)
  simp only [SIS.encodeVec, Decoder.decode_enc, hj, Cslib.List.ofFn_removeNth]

/-- Post-reindexing match predicate for `sisToIsisSolver`: checks that `(j, z)` recovers the
ISIS equation and shortness of `j.removeNth x` after substituting
`M = insertColEquiv j (-z) (A, t)`. -/
@[expose] noncomputable def sisToIsisMatch (q k m γ : ℕ) (hq : Nat.Prime q) (hγq : γ < q)
    (isShort_m : (Fin m → ℤ) → Bool) (j : Fin (m + 1)) (z : {z : ℤ // z ∈ nonzeroInterval γ})
    (M : Matrix (Fin k) (Fin (m + 1)) (ZMod q)) (x : Fin (m + 1) → ℤ) : Bool :=
  let u : (ZMod q)ˣ := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq z.property).unit
  decide (M *ᵥ (Int.cast ∘ x) = (fun r => ((x j : ZMod q) + u.val) * M r j)) &&
    isShort_m (j.removeNth x)

/-- Exact `PMF` reindexing identity for `isisGame` applied to `sisToIsisSolver`: draws `M`
uniformly, runs `B_sis M` once to obtain `x`, and then samples `(j, z)` uniformly to test
`sisToIsisMatch` ([JacksonMiller2026], Lemma 14, Eqs. (72)–(76)). -/
theorem isisGame_sisToIsisSolver_eq (q k m γ : ℕ) [NeZero q] (hq : Nat.Prime q) (hγ0 : 0 < γ)
    (hγq : γ < q) (isShort_m : (Fin m → ℤ) → Bool)
    (B_sis : Matrix (Fin k) (Fin (m + 1)) (ZMod q) → ProbComp (Fin (m + 1) → ℤ)) :
    letI : Nonempty {z : ℤ // z ∈ nonzeroInterval γ} :=
      let ⟨z, hz⟩ := nonzeroInterval_nonempty hγ0
      ⟨⟨z, hz⟩⟩
    isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis) =
      (PMF.uniformOfFintype (Matrix (Fin k) (Fin (m + 1)) (ZMod q))).bind fun M =>
        (B_sis M).eval.bind fun x =>
          (PMF.uniformOfFintype (Fin (m + 1))).bind fun j =>
            (PMF.uniformOfFintype {z : ℤ // z ∈ nonzeroInterval γ}).map fun z =>
              sisToIsisMatch q k m γ hq hγq isShort_m j z M x := by
  have : Nonempty {z : ℤ // z ∈ nonzeroInterval γ} :=
    let ⟨z, hz⟩ := nonzeroInterval_nonempty hγ0
    ⟨⟨z, hz⟩⟩
  let unifJ := PMF.uniformOfFintype (Fin (m + 1))
  let unifZ := PMF.uniformOfFintype {z : ℤ // z ∈ nonzeroInterval γ}
  let unifM := PMF.uniformOfFintype (Matrix (Fin k) (Fin (m + 1)) (ZMod q))
  calc isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis)
      = unifJ.bind fun j => unifZ.bind fun z =>
          (PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
            (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun t =>
              let u := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq z.property).unit
              ((B_sis (insertColEquiv j u (A, t))).eval.map j.removeNth).map fun x =>
                decide (A *ᵥ (Int.cast ∘ x) = t) && isShort_m x := by
          simp only [isisGame, sisToIsisSolver, ProbComp.eval_bind, ProbComp.eval_uniform,
            ProbComp.eval_map, PMF.map_bind]
          dsimp only [unifJ, unifZ]
          conv_lhs =>
            arg 2; ext A; rw [PMF.bind_comm]; arg 2; ext j; rw [PMF.bind_comm]
          rw [PMF.bind_comm]
          exact congrArg unifJ.bind (funext fun _ => PMF.bind_comm _ _ _)
    _ = unifJ.bind fun j => unifZ.bind fun z =>
          unifM.bind fun M => (B_sis M).eval.map fun x =>
            sisToIsisMatch q k m γ hq hγq isShort_m j z M x := by
          refine congrArg unifJ.bind (funext fun j => congrArg unifZ.bind (funext fun z => ?_))
          let u : (ZMod q)ˣ := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq z.property).unit
          dsimp only [unifM]
          rw [uniform_insertCol_law (q := q) (k := k) (m := m) j u, PMF.bind_map, PMF.bind_bind]
          refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
          rw [PMF.bind_map]
          refine congrArg (PMF.uniformOfFintype _).bind (funext fun t => ?_)
          simp only [PMF.map_comp, Function.comp_def]
          refine congrArg (fun f => (B_sis (insertColEquiv j u (A, t))).eval.map f)
            (funext fun x => ?_)
          simp only [sisToIsisMatch]
          congr 1
          exact decide_eq_decide.mpr (insertColEquiv_mulVec_iff j u A t x)
    _ = unifM.bind fun M => (B_sis M).eval.bind fun x =>
          unifJ.bind fun j => unifZ.map fun z =>
            sisToIsisMatch q k m γ hq hγq isShort_m j z M x := by
          trans (unifJ.bind fun j => unifM.bind fun M => (B_sis M).eval.bind fun x =>
              unifZ.map fun z => sisToIsisMatch q k m γ hq hγq isShort_m j z M x)
          · refine congrArg unifJ.bind (funext fun j => ?_)
            rw [PMF.bind_comm]
            refine congrArg unifM.bind (funext fun M => ?_)
            simp_rw [← PMF.bind_pure_comp]
            exact PMF.bind_comm _ _ _
          · rw [PMF.bind_comm]
            exact congrArg unifM.bind (funext fun M => PMF.bind_comm _ _ _)

/-- **SIS ≤ `2 γ (m + 1)` · ISIS reduction** ([JacksonMiller2026], Lemma 14, second inequality,
p. 24, Eqs. (71)–(77)): over prime modulus `q`, if every valid SIS solution has coordinates in
`[-γ, γ]` (`0 < γ < q`) and dropping one coordinate preserves shortness, then
`(1 / (2 γ (m + 1))) · Pr[sisGame B_sis] ≤ Pr[isisGame (sisToIsisSolver B_sis)]`. -/
theorem sisGame_le_two_gamma_mul_isisGame (q k m γ : ℕ) [NeZero q] (hq : Nat.Prime q) (hγ0 : 0 < γ)
    (hγq : γ < q) (isShort_m : (Fin m → ℤ) → Bool) (isShort_m1 : (Fin (m + 1) → ℤ) → Bool)
    (hbound : ∀ x, isShort_m1 x = true → ∀ i, -(γ : ℤ) ≤ x i ∧ x i ≤ (γ : ℤ))
    (hdrop : ∀ (j : Fin (m + 1)) x, isShort_m1 x = true → isShort_m (j.removeNth x) = true)
    (B_sis : Matrix (Fin k) (Fin (m + 1)) (ZMod q) → ProbComp (Fin (m + 1) → ℤ)) :
    (1 / ((2 * γ * (m + 1) : ℕ) : ℝ)) *
        (Game.succProbability (sisGame q k (m + 1) isShort_m1 B_sis) : ℝ) ≤
      (Game.succProbability
        (isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis)) : ℝ) := by
  have : Nonempty {z : ℤ // z ∈ nonzeroInterval γ} :=
    let ⟨z, hz⟩ := nonzeroInterval_nonempty hγ0
    ⟨⟨z, hz⟩⟩
  let unifJ := PMF.uniformOfFintype (Fin (m + 1))
  let unifZ := PMF.uniformOfFintype {z : ℤ // z ∈ nonzeroInterval γ}
  have hlower :
      ((2 * γ * (m + 1) : ℕ) : ℝ≥0∞)⁻¹ * sisGame q k (m + 1) isShort_m1 B_sis true ≤
        isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis) true := by
    rw [isisGame_sisToIsisSolver_eq, sisGame, PMF.bind_apply, PMF.bind_apply,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun M => ?_
    rw [← mul_assoc, mul_comm ((2 * γ * (m + 1) : ℕ) : ℝ≥0∞)⁻¹, mul_assoc,
      PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine mul_le_mul_right (tsum_le_tsum fun x => ?_) _
    by_cases hwin : (decide (InKernelLattice M x ∧ x ≠ 0) && isShort_m1 x) = true
    · simp only [hwin, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_right ?_ _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hmul, hnz⟩, hsh⟩ := hwin
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), x j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hnz (funext hall)
      have hz₀ : x j₀ ∈ nonzeroInterval γ := by
        simp only [nonzeroInterval, Finset.mem_erase, Finset.mem_Icc]
        exact ⟨hj₀, hbound x hsh j₀⟩
      let z₀ : {z : ℤ // z ∈ nonzeroInterval γ} := ⟨x j₀, hz₀⟩
      have hpred : sisToIsisMatch q k m γ hq hγq isShort_m j₀ z₀ M x = true := by
        simp only [sisToIsisMatch, z₀, hmul, hdrop j₀ x hsh, Units.val_neg, IsUnit.unit_spec,
          add_neg_cancel, zero_mul, Bool.and_true, decide_eq_true_eq]
        rfl
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum (fun j => unifJ j *
        (unifZ.map fun z => sisToIsisMatch q k m γ hq hγq isShort_m j z M x) true) j₀)
      rw [PMF.map_apply]
      refine le_trans ?_ (mul_le_mul_right (le_tsum _ z₀) _)
      simp only [hpred, ↓reduceIte, unifJ, unifZ, PMF.uniformOfFintype_apply, Fintype.card_fin,
        Fintype.card_coe, card_nonzeroInterval]
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    · rw [Bool.eq_false_iff.mpr hwin]
      simp
  ennreal_to_real at hlower
  simpa only [← one_div, Game.coe_succProbability] using hlower

/-! ### Quantitative Non-Vacuity Witnesses -/

/-- Concrete `q = 5, k = 1, m = 1` witness for `isisGame_le_sisGame` establishing
`0 < 1 / 5 = Pr[isisGame] ≤ Pr[sisGame]`, paired with a family-level `SISParams` instantiation of
`isPPT_isisToSisSolver`. -/
private example :
    let isUnit {m : ℕ} (x : Fin m → ℤ) : Bool := decide (∀ i : Fin m, -1 ≤ x i ∧ x i ≤ 1)
    let A_isis : Matrix (Fin 1) (Fin 1) (ZMod 5) → (Fin 1 → ZMod 5) → ProbComp (Fin 1 → ℤ) :=
      fun _ _ => pure (fun _ => 1)
    let P : SISParams :=
      { n := fun _ => 1, m := fun _ => 1, q := fun _ => 5, β := fun _ => 1,
        hq := fun _ => ⟨by decide⟩ }
    (0 : ℝ) < (1 / 5 : ℝ) ∧
      (1 / 5 : ℝ) = (Game.succProbability (isisGame 5 1 1 isUnit A_isis) : ℝ) ∧
      (Game.succProbability (isisGame 5 1 1 isUnit A_isis) : ℝ) ≤
        (Game.succProbability (sisGame 5 1 2 isUnit (isisToSisSolver A_isis)) : ℝ) ∧
      SISParams.Solver.IsPPT (P := P.succCols) (fun _ => isisToSisSolver A_isis) := by
  intro isUnit A_isis P
  have h1 := NNReal.coe_le_coe.mpr <|
    isisGame_le_sisGame 5 1 1 isUnit isUnit (fun x hx => by
      simp only [isUnit, decide_eq_true_eq] at hx ⊢
      exact Fin.cases (by simp) (fun j => by simpa using hx j)) A_isis
  have hisis : (Game.succProbability (isisGame 5 1 1 isUnit A_isis) : ℝ) = 1 / 5 := by
    have htrue : isisGame 5 1 1 isUnit A_isis true = (5 : ℝ≥0∞)⁻¹ := by
      simp only [isisGame, A_isis, ProbComp.eval_pure, PMF.pure_map, PMF.bind_apply,
        PMF.uniformOfFintype_apply, tsum_fintype]
      have hcardM : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 5)) = 5 := by decide
      have hcardT : Fintype.card (Fin 1 → ZMod 5) = 5 := by decide
      rw [hcardM, hcardT, Nat.cast_ofNat, ← Finset.mul_sum]
      have hinner : ∀ A : Matrix (Fin 1) (Fin 1) (ZMod 5),
          (∑ t : Fin 1 → ZMod 5, (5 : ℝ≥0∞)⁻¹ *
            PMF.pure (decide (A *ᵥ (Int.cast ∘ fun _ => (1 : ℤ)) = t) &&
              isUnit (fun _ => (1 : ℤ))) true) = (5 : ℝ≥0∞)⁻¹ := fun A => by
        rw [Finset.sum_eq_single (A *ᵥ (Int.cast ∘ fun _ => (1 : ℤ)))]
        · rw [decide_eq_true rfl, show isUnit (fun _ : Fin 1 => (1 : ℤ)) = true by decide]
          simp [PMF.pure_apply]
        · intro t _ hne
          simp [decide_eq_false (Ne.symm hne), PMF.pure_apply]
        · exact fun h => absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcardM, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [Game.coe_succProbability, htrue]
    norm_num
  have hA : SISParams.ISISSolver.IsPPT (P := P) (fun _ => A_isis) :=
    (ComputableInPolyTime.const (SIS.encodeVec (fun _ : Fin 1 => (1 : ℤ)))).isPPTOn.congr
      fun _ => by simp [A_isis, map_pure, ProbComp.eval_pure]
  exact ⟨by norm_num, hisis.symm, h1, isPPT_isisToSisSolver (ComputableInPolyTime.const 5) hA⟩

/-- Concrete `q = 5, k = 1, m = 1, γ = 1` witness for `sisGame_le_two_gamma_mul_isisGame`
establishing `0 < 1 / 20 ≤ Pr[isisGame]`, paired with a family-level `SISParams` instantiation of
`isPPT_sisToIsisSolver` (`a = 1`, `b = 0`). -/
private example :
    let isUnit {m : ℕ} (x : Fin m → ℤ) : Bool := decide (∀ i : Fin m, -1 ≤ x i ∧ x i ≤ 1)
    let B_sis : Matrix (Fin 1) (Fin 2) (ZMod 5) → ProbComp (Fin 2 → ℤ) :=
      fun _ => pure ![1, -1]
    let P : SISParams :=
      { n := fun _ => 1, m := fun _ => 1, q := fun _ => 5, β := fun _ => 1,
        hq := fun _ => ⟨by decide⟩ }
    (0 : ℝ) < (1 / 20 : ℝ) ∧
      (1 / 20 : ℝ) ≤
        (Game.succProbability
          (isisGame 5 1 1 isUnit
            (sisToIsisSolver 5 1 1 1 (by decide) (by decide) (by decide) B_sis)) : ℝ) ∧
      SISParams.ISISSolver.IsPPT (P := P)
        (fun _ => sisToIsisSolver 5 1 1 1 (by decide) (by decide) (by decide) B_sis) := by
  intro isUnit B_sis P
  have h2 := sisGame_le_two_gamma_mul_isisGame 5 1 1 1 (by decide) (by decide) (by decide)
    isUnit isUnit
    (fun x hx i => by
      simp only [isUnit, decide_eq_true_eq] at hx
      exact hx i)
    (fun j x hx => by
      simp only [isUnit, decide_eq_true_eq] at hx ⊢
      exact fun i => hx (j.succAbove i)) B_sis
  have hsis : (Game.succProbability (sisGame 5 1 2 isUnit B_sis) : ℝ) = 1 / 5 := by
    have htrue : sisGame 5 1 2 isUnit B_sis true = (5 : ℝ≥0∞)⁻¹ := by
      simp only [sisGame, B_sis, ProbComp.eval_pure, PMF.pure_map, PMF.bind_apply,
        PMF.uniformOfFintype_apply, tsum_fintype]
      have hcardM : Fintype.card (Matrix (Fin 1) (Fin 2) (ZMod 5)) = 25 := by decide
      rw [hcardM, Nat.cast_ofNat, ← Finset.mul_sum]
      have hcast : ∀ M : Matrix (Fin 1) (Fin 2) (ZMod 5),
          PMF.pure (decide (InKernelLattice M ![1, -1] ∧ (![1, -1] : Fin 2 → ℤ) ≠ 0) &&
            isUnit ![1, -1]) true =
          ((if InKernelLattice M ![1, -1] then 1 else 0 : ℕ) : ℝ≥0∞) := fun M => by
        by_cases hker : InKernelLattice M ![1, -1]
        · rw [decide_eq_true ⟨hker, by decide⟩, show isUnit ![1, -1] = true by decide,
            ite_eq_left hker]
          simp [PMF.pure_apply]
        · rw [decide_eq_false (fun h => hker h.1), ite_eq_right hker]
          simp [PMF.pure_apply]
      simp_rw [hcast, ← Nat.cast_sum]
      rw [show (∑ M : Matrix (Fin 1) (Fin 2) (ZMod 5),
          if InKernelLattice M ![1, -1] then 1 else 0) = 5 by decide,
        Nat.cast_ofNat, show (25 : ℝ≥0∞) = 5 * 5 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    rw [Game.coe_succProbability, htrue]
    norm_num
  have hB : SISParams.Solver.IsPPT (P := P.succCols) (fun _ => B_sis) :=
    (ComputableInPolyTime.const (SIS.encodeVec (![1, -1] : Fin 2 → ℤ))).isPPTOn.congr
      fun _ => by simp [B_sis, ProbComp.eval_pure]
  refine ⟨by norm_num, ?_,
    isPPT_sisToIsisSolver (P := P) (γ := fun _ => 1) (a := fun _ => 1) (b := fun _ => 0)
      (fun _ => by dsimp [P]; decide) (fun _ => by dsimp [P]; decide)
      (fun _ => rfl) (fun _ => rfl) (ComputableInPolyTime.const 5)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) hB⟩
  rw [hsis] at h2
  norm_num at h2
  exact h2

/-- Non-constant, input-reading cross-parameter witness for `SISParams.ISISSolver.IsPPT` across
growing dimensions `n κ = m κ = κ + 1`: reads both row `0` of `A` and the target vector `t`,
distinguishes inputs varying in either `A` or `t` at `κ = 1`, and lifts via
`isPPT_isisToSisSolver` to a growing-dimension `SISParams.Solver.IsPPT`. -/
private example :
    let P : SISParams :=
      { n := fun κ => κ + 1, m := fun κ => κ + 1, q := fun _ => 5, β := fun _ => 4,
        hq := fun _ => ⟨by decide⟩ }
    let A_isis : P.ISISSolver := fun κ A t =>
      pure fun i => (((A ⟨0, Nat.succ_pos κ⟩ i).val + (t i).val : ℕ) : ℤ)
    A_isis.IsPPT ∧
      SISParams.Solver.IsPPT (P := P.succCols) (fun κ => isisToSisSolver (A_isis κ)) ∧
      (A_isis 1 (Matrix.of ![![1, 0], ![0, 0]]) ![1, 2]).eval ≠
        (A_isis 1 (Matrix.of ![![2, 0], ![0, 0]]) ![1, 2]).eval ∧
      (A_isis 1 (Matrix.of ![![0, 0], ![0, 0]]) ![1, 2]).eval ≠
        (A_isis 1 (Matrix.of ![![0, 0], ![0, 0]]) ![3, 2]).eval := by
  intro P A_isis
  have hpair : ComputableInPolyTime
      (fun x : P.ISISInput =>
        (List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val,
          List.ofFn fun i => (x.target i).val))
      P.encISISInput (encProd (encList (encList encNat)) (encList encNat)) :=
    (ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.of_eq
      (f := fun x : P.ISISInput => (x.secParam,
        List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val,
        List.ofFn fun i => (x.target i).val)) fun _ => rfl)
  have hrows := (ComputableInPolyTime.fst (encList (encList encNat)) (encList encNat)).comp hpair
  have htvals := (ComputableInPolyTime.snd (encList (encList encNat)) (encList encNat)).comp hpair
  have hcomp : ComputableInPolyTime
      (fun x : P.ISISInput =>
        ((List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val).headD []).zip
          (List.ofFn fun i => (x.target i).val) |>.map fun p => ((p.1 + p.2 : ℕ) : ℤ))
      P.encISISInput (encList encIntBin) := by
    realize_ppt
  have hA : A_isis.IsPPT := hcomp.encoding_comp.isPPTOn.congr fun x => by
    rcases x with ⟨κ, A, t⟩
    simp only [A_isis, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, SIS.encodeVec]
    refine congrArg (fun l => PMF.pure (encList encIntBin l)) ?_
    rw [List.ofFn_succ (f := fun i => List.ofFn fun j => (A i j).val), List.headD_cons]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rfl
  refine ⟨hA, isPPT_isisToSisSolver (ComputableInPolyTime.const 5) hA, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun μ => μ (fun i =>
      (((Matrix.of ![![(1 : ZMod 5), 0], ![0, 0]] ⟨0, Nat.succ_pos 1⟩ i).val +
        (![(1 : ZMod 5), 2] i).val : ℕ) : ℤ))) h
    simp only [A_isis, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte] at h1
    split_ifs at h1 with heq
    · have h0 := congrFun heq 0
      revert h0
      decide
    · exact absurd h1 one_ne_zero
  · intro h
    have h1 := congrArg (fun μ => μ (fun i =>
      (((Matrix.of ![![(0 : ZMod 5), 0], ![0, 0]] ⟨0, Nat.succ_pos 1⟩ i).val +
        (![(1 : ZMod 5), 2] i).val : ℕ) : ℤ))) h
    simp only [A_isis, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte] at h1
    split_ifs at h1 with heq
    · have h0 := congrFun heq 0
      revert h0
      decide
    · exact absurd h1 one_ne_zero

end SIS

end Cslib.Crypto
