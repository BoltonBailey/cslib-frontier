/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Interleaved
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Hamming

/-!
# Core definitions for linear-code proximity gaps and foldable-code IOPPs

Defines weighted agreement, parameterized curves, affine subspaces, Mutual Correlated Agreement
predicates, explicit exception and Johnson list-size bounds, 2D tensor codes and their 2-round
proximity verifier, and abstract `k`-round `s`-foldable linear code families with adaptive IOPP
verifiers.

Canonical coding-theory primitives from `Cslib.Code`—specifically `Cslib.Code.minDist`,
`Cslib.Code.reedSolomon`, `Cslib.Code.interleavedLinear`, and `Cslib.Code.punctureLinear`—are
reused directly rather than duplicated, together with bridge lemmas relating `IsCorrAgree` to
`Cslib.Code.interleavedLinear` and `Cslib.Code.minDist` to Hamming weight bounds.

## Main definitions

* `Cslib.Code.LinearCodeIOPP.wtAgree`: integer-weighted coordinate agreement between two words.
* `Cslib.Code.LinearCodeIOPP.curveEval`, `Cslib.Code.LinearCodeIOPP.affineEval`: degree-`r`
  parameterized curve and `m`-dimensional affine subspace evaluations.
* `Cslib.Code.LinearCodeIOPP.IsCorrAgreeWt`, `Cslib.Code.LinearCodeIOPP.IsCorrAgree`,
  `Cslib.Code.LinearCodeIOPP.IsAffineCorrAgree`: weighted, unweighted, and affine correlated
  agreement predicates.
* `Cslib.Code.LinearCodeIOPP.curveMcaBound`, `Cslib.Code.LinearCodeIOPP.johnsonListBound`,
  `Cslib.Code.LinearCodeIOPP.foldMcaBound`: explicit real-valued exception and list-size bounds.
* `Cslib.Code.LinearCodeIOPP.tensorCode`, `Cslib.Code.LinearCodeIOPP.rowBatch`,
  `Cslib.Code.LinearCodeIOPP.tensorVerifierAccepts`: 2D tensor-product linear codes and the
  canonical 2-round tensor-code proximity verifier.
* `Cslib.Code.LinearCodeIOPP.FoldableCodeFamily`, `Cslib.Code.LinearCodeIOPP.fiberDecomp`,
  `Cslib.Code.LinearCodeIOPP.foldWord`, `Cslib.Code.LinearCodeIOPP.parentNode`,
  `Cslib.Code.LinearCodeIOPP.ancestorNode`, `Cslib.Code.LinearCodeIOPP.AdaptiveFoldProver`,
  `Cslib.Code.LinearCodeIOPP.foldOracleAt`, `Cslib.Code.LinearCodeIOPP.foldableVerifierAccepts`:
  abstract `k`-round `s`-foldable linear code families and `t`-query adaptive IOPP verification.

## Main results

* `Cslib.Code.LinearCodeIOPP.le_hammingDist_zero_of_le_minDist`: bridge from `Cslib.Code.minDist`
  to nonzero codeword Hamming weights.
* `Cslib.Code.LinearCodeIOPP.isCorrAgree_iff_interleavedLinear`: equivalence between `IsCorrAgree`
  and column-Hamming proximity to `Cslib.Code.interleavedLinear`.
* `Cslib.Code.LinearCodeIOPP.wtAgree_one_add_hammingDist`: unit-weight agreement plus Hamming
  distance equals block length.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017]
* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Integer-weighted agreement between two words `x, y : ι → F` under coordinate weights `w`. -/
@[expose] def wtAgree {F ι : Type*} [Fintype ι] [DecidableEq F]
    (w : ι → ℕ) (x y : ι → F) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => x i = y i), w i

/-- Evaluation of the degree-`r` parameterized curve `∑_{j=0}^r β^j · u_j` at scalar `β : F`. -/
@[expose] def curveEval {F ι : Type*} [Field F] {r : ℕ}
    (u : Fin (r + 1) → ι → F) (β : F) : ι → F :=
  fun i => ∑ j : Fin (r + 1), β ^ (j : ℕ) * u j i

/-- Evaluation of the `m`-dimensional affine subspace `u₀ + ∑_{j=0}^{m-1} x_j · u_j` at `x`. -/
@[expose] def affineEval {F ι : Type*} [Field F] {m : ℕ}
    (u₀ : ι → F) (u : Fin m → ι → F) (x : Fin m → F) : ι → F :=
  fun i => u₀ i + ∑ j : Fin m, x j * u j i

/-- Integer-weighted correlated agreement of a family `u : κ → ι → F` with codewords `v`. -/
@[expose] def IsCorrAgreeWt {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq F]
    (C : Submodule F (ι → F)) (w : ι → ℕ) (A_thr : ℕ) (u v : κ → ι → F) : Prop :=
  (∀ j, v j ∈ C) ∧ A_thr ≤ ∑ i ∈ Finset.univ.filter (fun i => ∀ j, u j i = v j i), w i

/-- Unweighted correlated agreement of a family `u : κ → ι → F` with codewords `v` within
joint Hamming disagreement at most `e`. -/
@[expose] def IsCorrAgree {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq F]
    (C : Submodule F (ι → F)) (e : ℕ) (u v : κ → ι → F) : Prop :=
  (∀ j, v j ∈ C) ∧ (Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card ≤ e

/-- Affine-subspace correlated agreement of `(u₀, u)` with `(v₀, v)` within joint Hamming
disagreement at most `e`. -/
@[expose] def IsAffineCorrAgree {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {m : ℕ}
    (C : Submodule F (ι → F)) (e : ℕ)
    (u₀ : ι → F) (u : Fin m → ι → F) (v₀ : ι → F) (v : Fin m → ι → F) : Prop :=
  v₀ ∈ C ∧ (∀ j, v j ∈ C) ∧
    (Finset.univ.filter (fun i => u₀ i ≠ v₀ i ∨ ∃ j, u j i ≠ v j i)).card ≤ e

/-- Explicit cardinality bound for weighted curve Mutual Correlated Agreement. -/
@[expose] noncomputable def curveMcaBound (n d r B A_thr : ℕ) : ℝ :=
  (r + 1 : ℝ) +
    (2 * ((d : ℝ) / n) * r * (B * n - A_thr + 1 : ℕ) + 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) /
      (((A_thr : ℝ) / (B * n)) ^ (r + 2) - (1 - (d : ℝ) / n))

/-- Explicit alphabet-independent Johnson list-size bound for interleaved linear codes. -/
@[expose] noncomputable def johnsonListBound (n d e : ℕ) : ℝ :=
  ((d : ℝ) / n) / ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n))

/-- Two-dimensional tensor product code `C₁ ⊗ C₂`: matrices whose rows lie in `C₂` and whose
columns lie in `C₁`. -/
@[expose] def tensorCode {F ι₁ ι₂ : Type*} [Field F]
    (C₁ : Submodule F (ι₁ → F)) (C₂ : Submodule F (ι₂ → F)) : Submodule F (ι₁ → ι₂ → F) where
  carrier := {W : ι₁ → ι₂ → F | (∀ i₁, W i₁ ∈ C₂) ∧ (∀ i₂, (fun i₁ => W i₁ i₂) ∈ C₁)}
  zero_mem' := ⟨fun _ => C₂.zero_mem, fun _ => C₁.zero_mem⟩
  add_mem' := fun ⟨h₁r, h₁c⟩ ⟨h₂r, h₂c⟩ =>
    ⟨fun i₁ => C₂.add_mem (h₁r i₁) (h₂r i₁), fun i₂ => C₁.add_mem (h₁c i₂) (h₂c i₂)⟩
  smul_mem' := fun a _ ⟨hr, hc⟩ =>
    ⟨fun i₁ => C₂.smul_mem a (hr i₁), fun i₂ => C₁.smul_mem a (hc i₂)⟩

/-- Row-batched vector `rᵀ W : ι₂ → F` for a matrix `W : ι₁ → ι₂ → F` and challenge `r : ι₁ → F`. -/
@[expose] def rowBatch {F ι₁ ι₂ : Type*} [Field F] [Fintype ι₁]
    (W : ι₁ → ι₂ → F) (r : ι₁ → F) : ι₂ → F :=
  fun i₂ => ∑ i₁ : ι₁, r i₁ * W i₁ i₂

/-- Canonical 2-round tensor-code proximity verifier acceptance predicate for matrix `W`,
adaptive prover response `prover : (ι₁ → F) → (ι₂ → F)` committed before column queries,
row-batching challenge `r`, and `t` column queries `q : Fin t → ι₂`. -/
@[expose] def tensorVerifierAccepts {F ι₁ ι₂ : Type*} [Field F] [Fintype ι₁] {t : ℕ}
    (C₁ : Submodule F (ι₁ → F)) (C₂ : Submodule F (ι₂ → F))
    (W : ι₁ → ι₂ → F) (prover : (ι₁ → F) → (ι₂ → F))
    (r : ι₁ → F) (q : Fin t → ι₂) : Prop :=
  prover r ∈ C₂ ∧
    (∀ ℓ : Fin t, rowBatch W r (q ℓ) = prover r (q ℓ)) ∧
    (∀ ℓ : Fin t, (fun i₁ => W i₁ (q ℓ)) ∈ C₁)

/-- Abstract `k`-round `s`-foldable linear code family over a field `F`, capturing smooth and
additive-subspace Reed–Solomon codes (FRI) as well as BaseFold foldable linear codes across all
characteristics. -/
structure FoldableCodeFamily (F : Type*) [Field F] (s k : ℕ) where
  /-- Coordinate domain at folding level `r ∈ {0, …, k}`. -/
  Dom : Fin (k + 1) → Type
  /-- Finiteness of each level's coordinate domain. -/
  fintypeDom : ∀ r : Fin (k + 1), Fintype (Dom r)
  /-- Decidable equality on each level's coordinate domain. -/
  decEqDom : ∀ r : Fin (k + 1), DecidableEq (Dom r)
  /-- `s`-to-`1` fiber bijection from level `r` to level `r + 1` paired with fiber index `Fin s`. -/
  fiberEquiv : ∀ r : Fin k, Dom r.castSucc ≃ Dom r.succ × Fin s
  /-- Per-fiber invertible `F`-linear butterfly at round `r` and parent `y : Dom (r + 1)`. -/
  butterfly : ∀ r : Fin k, Dom r.succ → (Fin s → F) ≃ₗ[F] (Fin s → F)
  /-- Linear code at level `r ∈ {0, …, k}`. -/
  code : ∀ r : Fin (k + 1), Submodule F (Dom r → F)
  /-- Unfolding any `s`-tuple of level-`(r + 1)` codewords produces a level-`r` codeword. -/
  unfold_mem : ∀ (r : Fin k) (v : Fin s → Dom r.succ → F),
    (∀ a : Fin s, v a ∈ code r.succ) →
    (fun x : Dom r.castSucc =>
      (butterfly r (fiberEquiv r x).fst).symm (fun a => v a (fiberEquiv r x).fst)
        (fiberEquiv r x).snd)
      ∈ code r.castSucc

attribute [instance] FoldableCodeFamily.fintypeDom FoldableCodeFamily.decEqDom

/-- Single-round fiber decomposition `g_0, …, g_{s-1} : Dom (r+1) → F` of a word `f : Dom r → F`
via the per-fiber linear butterfly. -/
@[expose] def fiberDecomp {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k)
    (r : Fin k) (f : fam.Dom r.castSucc → F) : Fin s → fam.Dom r.succ → F :=
  fun a y => fam.butterfly r y (fun b => f ((fam.fiberEquiv r).symm (y, b))) a

/-- Single-round `s`-to-`1` folding operator `fold_β(f) = ∑_{a < s} β^a · g_a`. -/
@[expose] def foldWord {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k)
    (r : Fin k) (f : fam.Dom r.castSucc → F) (β : F) : fam.Dom r.succ → F :=
  fun y => ∑ a : Fin s, β ^ (a : ℕ) * fiberDecomp fam r f a y

/-- Parent projection from level `r` to level `r + 1`. -/
@[expose] def parentNode {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k)
    (r : Fin k) (x : fam.Dom r.castSucc) : fam.Dom r.succ :=
  (fam.fiberEquiv r x).fst

/-- Ancestor of a leaf `x : Dom 0` at folding level `r : Fin (k + 1)`. -/
@[expose] def ancestorNode {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k) :
    ∀ r : Fin (k + 1), fam.Dom 0 → fam.Dom r
  | ⟨0, _⟩, x => x
  | ⟨r + 1, hr⟩, x =>
    parentNode fam ⟨r, Nat.lt_of_succ_lt_succ hr⟩ (ancestorNode fam ⟨r, Nat.lt_of_succ_lt hr⟩ x)

/-- Adaptive prover strategy for a `k`-round foldable-code IOPP: at round `r`, the prover outputs
an oracle on `Dom (r + 1)` as a function of the first `r + 1` verifier challenges. -/
abbrev AdaptiveFoldProver {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k) :=
  ∀ r : Fin k, (Fin (r.val + 1) → F) → (fam.Dom r.succ → F)

/-- Oracle word at level `r : Fin (k + 1)` produced by initial word `f₀` and adaptive prover
`prover` on full challenge vector `α : Fin k → F`. -/
@[expose] def foldOracleAt {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k)
    (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam) (α : Fin k → F) :
    ∀ r : Fin (k + 1), fam.Dom r → F
  | ⟨0, _⟩ => f₀
  | ⟨r + 1, hr⟩ =>
    prover ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      (fun j : Fin (r + 1) => α ⟨j.val, lt_of_lt_of_le j.isLt (Nat.lt_of_succ_lt_succ hr)⟩)

/-- Acceptance predicate of the `t`-query `k`-round foldable-code IOPP verifier on challenges
`α : Fin k → F` and leaf queries `q : Fin t → Dom 0`. -/
@[expose] def foldableVerifierAccepts {F : Type*} [Field F] {s k t : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (q : Fin t → fam.Dom 0) : Prop :=
  foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩ ∈ fam.code ⟨k, Nat.lt_succ_self k⟩ ∧
    ∀ (ℓ : Fin t) (r : Fin k),
      foldOracleAt fam f₀ prover α r.succ (ancestorNode fam r.succ (q ℓ)) =
        foldWord fam r (foldOracleAt fam f₀ prover α r.castSucc) (α r)
          (ancestorNode fam r.succ (q ℓ))

/-- Uniform per-round MCA error numerator for `s`-foldable IOPPs of top block length `N`,
levelwise minimum relative distance `δ`, and proximity parameter `e`. -/
@[expose] noncomputable def foldMcaBound (N : ℕ) (δ : ℝ) (e s : ℕ) : ℝ :=
  (s : ℝ) +
    (2 * δ * (s - 1 : ℕ) * (e + 1 : ℕ) + 2 * (s : ℝ) * (s + 1 : ℝ)) /
      ((1 - (e : ℝ) / N) ^ (s + 1) - (1 - δ))

/-! ### Bridge lemmas to `Cslib.Code` -/

/-- A lower bound `(d : ℕ∞) ≤ minDist C` on a linear code means every nonzero codeword has
Hamming weight `hammingDist c 0 ≥ d`. -/
theorem le_hammingDist_zero_of_le_minDist {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) {c : ι → F} (hc : c ∈ C) (hc0 : c ≠ 0) :
    d ≤ hammingDist c 0 := by
  rw [hammingDist_zero_right]
  exact Nat.cast_le.1 ((le_minDist_iff_hammingNorm C).1 hmin c hc hc0)

/-- Equivalence between `IsCorrAgree` and column-Hamming proximity to
`Cslib.Code.interleavedLinear`. -/
theorem isCorrAgree_iff_interleavedLinear {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq F] [DecidableEq (κ → F)] {C : Submodule F (ι → F)} {e : ℕ}
    {u v : κ → ι → F} :
    IsCorrAgree C e u v ↔
      (fun i j => v j i) ∈ interleavedLinear κ C ∧
        hammingDist (fun i j => u j i) (fun i j => v j i) ≤ e := by
  have hfilter :
      Finset.univ.filter (fun i : ι => ∃ j : κ, u j i ≠ v j i) =
        Finset.univ.filter (fun i : ι => (fun j => u j i) ≠ (fun j => v j i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff, not_forall]
  simp only [IsCorrAgree, mem_interleavedLinear, hammingDist, hfilter]

/-- Unit-weight agreement plus Hamming distance equals the block length `|ι|`. -/
theorem wtAgree_one_add_hammingDist {F ι : Type*} [Fintype ι] [DecidableEq F]
    (x y : ι → F) :
    wtAgree (fun _ => 1) x y + hammingDist x y = Fintype.card ι := by
  simp only [wtAgree, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_filter_eq_add_hammingDist x y

end Cslib.Code.LinearCodeIOPP
