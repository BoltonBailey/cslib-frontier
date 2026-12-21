/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree

import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
import CslibFrontier.Foundations.BooleanAnalysis.BernsteinMajority
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import CslibFrontier.Foundations.Data.Polynomial.Chebyshev
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.Linarith

/-!
# Reichardt's `O(√L · log(1 / ε))` approximate degree for De Morgan formulas

This module proves Reichardt's approximate-degree upper bound for arbitrary (possibly unbalanced)
De Morgan formulas via purely real symmetric linear algebra and Chebyshev polynomials, without
quantum walks or complex numbers [Reichardt2011], [Tal2014]:

1. **Polynomial closure in `BitString.lowDegree`:**
   Real functions in `BitString.lowDegree ℝ (Fin n) d` are closed under composition with univariate
   polynomials and matrix polynomials `Polynomial.aeval (M x) P` for degree-`1` matrix families.
2. **Series–parallel weighted resistor networks:**
   Every constant-free De Morgan formula `F` in negation normal form with `L = F.leafSize ≥ 1`
   compiles inductively to a finite directed graph with terminals `(s, t)` and positive edge weights
   `w_e > 0` such that:
   - whenever `F.eval interpretation x = true`, there is an active unit `s → t` flow of energy
     `≤ √L`;
   - whenever `F.eval interpretation x = false`, there is a unit `s-t` vertex potential
     (`φ s = 1, φ t = 0`), constant across active edges, of closed-edge energy `≤ √L`.
3. **Real symmetric PSD operator `M(x) = Π_{ker B} (I - D(x)) Π_{ker B}`:**
   Adjoining a root edge `e₀ = (t, s)` of weight `w₀ = 1 / (4 √L)` and projecting onto `ker B`
   via the real spectral theorem on `Bᵀ * B`, every entry of `M(x)` lies in `lowDegree ℝ (Fin n) 1`,
   all eigenvalues lie in `[0, 1]`, and for `u₀ = Π_{ker B} e₀`:
   - `F.eval interpretation x = true` yields a circulation in `ker(B) ∩ ker(M(x))` with
     `⟨u₀, ψ⟩² / ‖ψ‖² ≥ 4 / 5`;
   - `F.eval interpretation x = false` yields `‖Π_{λ < δ} u₀‖² ≤ 4 L δ`.
4. **Chebyshev separation & Bernstein majority amplification:**
   Evaluating a squared shifted Chebyshev polynomial `Q(λ)` of degree `≤ 20 * (Nat.sqrt L + 1)` at
   `M(x)` separates `true` (`≥ 4 / 5`) from `false` (`≤ 1 / 5`). Composing with the
   degree-`(2 r + 1)` Bernstein majority polynomial boosts the pointwise error to
   `(1 / 5) * (16 / 25) ^ r` in degree at most `20 * (2 * r + 1) * (Nat.sqrt L + 1)`.

## Main results

* `Cslib.Circuits.Boolean.approxDegree_le_formulaSize`: for every `f : BooleanFunction n` and
  `r : ℕ`, `adeg_{(1/5)(16/25)^r}(f) ≤ 20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1)`.
* `Cslib.Circuits.Boolean.approxDegree_one_third_le_formulaSize`: Reichardt's `O(√L)` bound
  `adeg_{1/3}(f) ≤ 20 * (Nat.sqrt (formulaSize f) + 1)`.

## References

* [B. W. Reichardt, *Reflections for quantum query algorithms*][Reichardt2011]
* [A. Tal, *Shrinkage of De Morgan formulae by spectral techniques*][Tal2014]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open scoped NNReal
open Cslib.BitString Finset Function Matrix Polynomial
open Cslib.ForMathlib.Polynomial.Chebyshev (one_add_sq_mul_le_eval_T)

/-! ### Part 1: Polynomial and matrix-polynomial closure in `BitString.lowDegree` -/

section LowDegreeClosure

variable {n : ℕ}

private theorem sum_apply_mem_lowDegree {α : Type*} (s : Finset α) {d : ℕ}
    (f : α → BitString n → ℝ) (hf : ∀ i ∈ s, f i ∈ lowDegree ℝ (Fin n) d) :
    (fun x => ∑ i ∈ s, f i x) ∈ lowDegree ℝ (Fin n) d :=
  (_root_.funext fun x => (Finset.sum_apply x s f).symm) ▸ sum_mem_lowDegree s hf

private theorem matrix_pow_mem_lowDegree {m : ℕ} (M : BitString n → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a b, (fun x => M x a b) ∈ lowDegree ℝ (Fin n) 1) (k : ℕ) :
    ∀ a b, (fun x => (M x ^ k) a b) ∈ lowDegree ℝ (Fin n) k := by
  induction k with
  | zero =>
    intro a b
    convert const_mem_lowDegree 0 (if a = b then (1 : ℝ) else 0) using 1
    funext x
    simp [Matrix.one_apply]
  | succ k ih =>
    intro a b
    convert sum_apply_mem_lowDegree univ (fun c x => (M x ^ k) a c * M x c b)
      (fun c _ => mul_mem_lowDegree (ih a c) (hM c b)) using 1
    funext x
    rw [pow_succ, Matrix.mul_apply]

private theorem matrix_aeval_mem_lowDegree {m : ℕ} (M : BitString n → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a b, (fun x => M x a b) ∈ lowDegree ℝ (Fin n) 1) (P : ℝ[X]) (a b : Fin m) :
    (fun x => (Polynomial.aeval (M x) P) a b) ∈ lowDegree ℝ (Fin n) P.natDegree := by
  convert sum_apply_mem_lowDegree (range (P.natDegree + 1)) (fun k x => P.coeff k * (M x ^ k) a b)
    fun k hk => lowDegree_mono (Nat.lt_succ_iff.1 (mem_range.1 hk))
      (Submodule.smul_mem _ _ (matrix_pow_mem_lowDegree M hM k a b)) using 1
  funext x
  simp [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]

end LowDegreeClosure

/-! ### Part 2: Weighted series–parallel resistor networks -/

section SeriesParallelGraph

/-- A finite directed weighted switch network between two distinct terminals `s, t ∈ Fin numV`,
with `numE` edges labeled by literals `(var e, pos e)` and positive weights `weight e > 0`. -/
private structure SPGraph (n : ℕ) where
  numV : ℕ
  numE : ℕ
  s : Fin numV
  t : Fin numV
  hst : s ≠ t
  src : Fin numE → Fin numV
  dst : Fin numE → Fin numV
  var : Fin numE → Fin n
  pos : Fin numE → Bool
  weight : Fin numE → ℝ
  weight_pos : ∀ e, 0 < weight e

/-- Net outflow of a flow `f` at vertex `v`. -/
private def SPGraph.netOutflow {n : ℕ} (G : SPGraph n) (f : Fin G.numE → ℝ) (v : Fin G.numV) : ℝ :=
  (∑ e : Fin G.numE, if G.src e = v then f e else 0) -
    ∑ e : Fin G.numE, if G.dst e = v then f e else 0

/-- Flow conservation at vertex `v` for a flow `f : Fin G.numE → ℝ`: active edges only, with net
outflow `+1` at `s`, `-1` at `t`, and `0` elsewhere. -/
private def SPGraph.IsUnitFlow {n : ℕ} (G : SPGraph n) (x : BitString n)
    (f : Fin G.numE → ℝ) : Prop :=
  (∀ e, (x (G.var e) == G.pos e) = false → f e = 0) ∧
  ∀ v : Fin G.numV,
    G.netOutflow f v = (if v = G.s then (1 : ℝ) else 0) - if v = G.t then (1 : ℝ) else 0

/-- Energy of a flow `f` in `G`: `∑ e, f e ^ 2 / G.weight e`. -/
private noncomputable def SPGraph.flowEnergy {n : ℕ} (G : SPGraph n) (f : Fin G.numE → ℝ) : ℝ :=
  ∑ e : Fin G.numE, f e ^ 2 / G.weight e

/-- Unit `s-t` vertex potential `φ : Fin G.numV → ℝ` that is constant across every active edge. -/
private def SPGraph.IsUnitPotential {n : ℕ} (G : SPGraph n) (x : BitString n)
    (φ : Fin G.numV → ℝ) : Prop :=
  φ G.s = 1 ∧ φ G.t = 0 ∧
  ∀ e : Fin G.numE, (x (G.var e) == G.pos e) = true → φ (G.src e) = φ (G.dst e)

/-- Energy of a vertex potential `φ` in `G`: `∑ e, G.weight e * (φ (G.src e) - φ (G.dst e)) ^ 2`.
-/
private noncomputable def SPGraph.potEnergy {n : ℕ} (G : SPGraph n) (φ : Fin G.numV → ℝ) : ℝ :=
  ∑ e : Fin G.numE, G.weight e * (φ (G.src e) - φ (G.dst e)) ^ 2

private theorem SPGraph.flowEnergy_zero {n : ℕ} (G : SPGraph n) : G.flowEnergy 0 = 0 := by
  simp [SPGraph.flowEnergy]

private theorem SPGraph.potEnergy_const {n : ℕ} (G : SPGraph n) (c : ℝ) :
    G.potEnergy (fun _ => c) = 0 := by
  simp [SPGraph.potEnergy]

private def pushOutflow {n m : ℕ} (G : SPGraph n) (ι : Fin G.numV → Fin m)
    (f : Fin G.numE → ℝ) (v : Fin m) : ℝ :=
  (∑ e : Fin G.numE, if ι (G.src e) = v then f e else 0) -
    ∑ e : Fin G.numE, if ι (G.dst e) = v then f e else 0

private theorem pushOutflow_zero {n m : ℕ} (G : SPGraph n) (ι : Fin G.numV → Fin m) (v : Fin m) :
    pushOutflow G ι 0 v = 0 := by
  simp only [pushOutflow, Pi.zero_apply, ite_self, Finset.sum_const_zero, sub_self]

private theorem pushOutflow_unitFlow {n m : ℕ} {G : SPGraph n} {ι : Fin G.numV → Fin m}
    (hι : Injective ι) {x : BitString n} {f : Fin G.numE → ℝ} (hf : G.IsUnitFlow x f)
    (v : Fin m) :
    pushOutflow G ι f v =
      (if v = ι G.s then (1 : ℝ) else 0) - if v = ι G.t then (1 : ℝ) else 0 := by
  by_cases h : ∃ u, ι u = v
  · obtain ⟨u, rfl⟩ := h
    simpa only [pushOutflow, SPGraph.netOutflow, hι.eq_iff] using hf.2 u
  · push Not at h
    simp only [pushOutflow, h, (h G.s).symm, (h G.t).symm, ↓reduceIte, Finset.sum_const_zero,
      sub_self]

/-- Single-edge literal switch network. -/
private abbrev SPGraph.lit {n : ℕ} (i : Fin n) (pos : Bool) : SPGraph n where
  numV := 2
  numE := 1
  s := 0
  t := 1
  hst := by decide
  src := fun _ => 0
  dst := fun _ => 1
  var := fun _ => i
  pos := fun _ => pos
  weight := fun _ => 1
  weight_pos := fun _ => zero_lt_one

/-- Disjoint-edge gluing of `GA` (via `Fin.castAdd`) and `GB` (via `ιB`) with weight scalings
`cA, cB > 0` and terminals `s ≠ t`. -/
private abbrev SPGraph.combine {n : ℕ} (GA GB : SPGraph n)
    (ιB : Fin GB.numV → Fin (GA.numV + GB.numV))
    (s t : Fin (GA.numV + GB.numV)) (hst : s ≠ t)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) : SPGraph n where
  numV := GA.numV + GB.numV
  numE := GA.numE + GB.numE
  s := s
  t := t
  hst := hst
  src := Fin.addCases (fun e => Fin.castAdd GB.numV (GA.src e)) (fun e => ιB (GB.src e))
  dst := Fin.addCases (fun e => Fin.castAdd GB.numV (GA.dst e)) (fun e => ιB (GB.dst e))
  var := Fin.addCases GA.var GB.var
  pos := Fin.addCases GA.pos GB.pos
  weight := Fin.addCases (fun e => cA * GA.weight e) (fun e => cB * GB.weight e)
  weight_pos := fun e => by
    cases e using Fin.addCases with
    | left e => simpa using mul_pos hcA (GA.weight_pos e)
    | right e => simpa using mul_pos hcB (GB.weight_pos e)

private theorem combine_flow {n : ℕ} (GA GB : SPGraph n)
    (ιB : Fin GB.numV → Fin (GA.numV + GB.numV))
    (s t : Fin (GA.numV + GB.numV)) (hst : s ≠ t)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n}
    {fA : Fin GA.numE → ℝ} {fB : Fin GB.numE → ℝ}
    (hactA : ∀ e, (x (GA.var e) == GA.pos e) = false → fA e = 0)
    (hactB : ∀ e, (x (GB.var e) == GB.pos e) = false → fB e = 0)
    (hcons : ∀ v, pushOutflow GA (Fin.castAdd GB.numV) fA v + pushOutflow GB ιB fB v =
      (if v = s then (1 : ℝ) else 0) - if v = t then (1 : ℝ) else 0) :
    (SPGraph.combine GA GB ιB s t hst hcA hcB).IsUnitFlow x (Fin.addCases fA fB) ∧
    (SPGraph.combine GA GB ιB s t hst hcA hcB).flowEnergy (Fin.addCases fA fB) =
      GA.flowEnergy fA / cA + GB.flowEnergy fB / cB := by
  refine ⟨⟨fun e => ?_, fun v => ?_⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e => simpa only [Fin.addCases_left] using hactA e
    | right e => simpa only [Fin.addCases_right] using hactB e
  · rw [← hcons v]
    unfold SPGraph.netOutflow pushOutflow
    dsimp only [SPGraph.combine]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ring
  · unfold SPGraph.flowEnergy
    dsimp only [SPGraph.combine]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_div, div_div, mul_comm cA,
      mul_comm cB]

private theorem combine_pot {n : ℕ} (GA GB : SPGraph n)
    (ιB : Fin GB.numV → Fin (GA.numV + GB.numV))
    (s t : Fin (GA.numV + GB.numV)) (hst : s ≠ t)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n}
    (φA : Fin GA.numV → ℝ) (φB : Fin GB.numV → ℝ)
    (hB : ∀ w, Fin.addCases (motive := fun _ => ℝ) φA φB (ιB w) = φB w)
    (hs : Fin.addCases (motive := fun _ => ℝ) φA φB s = 1)
    (ht : Fin.addCases (motive := fun _ => ℝ) φA φB t = 0)
    (hactA : ∀ e, (x (GA.var e) == GA.pos e) = true → φA (GA.src e) = φA (GA.dst e))
    (hactB : ∀ e, (x (GB.var e) == GB.pos e) = true → φB (GB.src e) = φB (GB.dst e)) :
    (SPGraph.combine GA GB ιB s t hst hcA hcB).IsUnitPotential x (Fin.addCases φA φB) ∧
    (SPGraph.combine GA GB ιB s t hst hcA hcB).potEnergy (Fin.addCases φA φB) =
      cA * GA.potEnergy φA + cB * GB.potEnergy φB := by
  refine ⟨⟨hs, ht, fun e => ?_⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e => simpa only [Fin.addCases_left] using hactA e
    | right e => simpa only [Fin.addCases_right, hB] using hactB e
  · unfold SPGraph.potEnergy
    dsimp only [SPGraph.combine]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, hB, Finset.mul_sum, mul_assoc]

private def seriesInB {n : ℕ} (GA GB : SPGraph n) (v : Fin GB.numV) : Fin (GA.numV + GB.numV) :=
  if v = GB.s then Fin.castAdd GB.numV GA.t else Fin.natAdd GA.numV v

private theorem seriesInB_injective {n : ℕ} (GA GB : SPGraph n) :
    Injective (seriesInB GA GB) := by
  intro v₁ v₂ h
  dsimp only [seriesInB] at h
  apply Fin.ext
  split_ifs at h <;> simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at * <;> omega

private theorem addCases_seriesInB {n : ℕ} {GA GB : SPGraph n}
    {φA : Fin GA.numV → ℝ} {φB : Fin GB.numV → ℝ} (hglue : φA GA.t = φB GB.s)
    (w : Fin GB.numV) : Fin.addCases (motive := fun _ => ℝ) φA φB (seriesInB GA GB w) = φB w := by
  dsimp only [seriesInB]
  split_ifs with h
  · rw [Fin.addCases_left, h, hglue]
  · rw [Fin.addCases_right]

private def parallelInB {n : ℕ} (GA GB : SPGraph n) (v : Fin GB.numV) : Fin (GA.numV + GB.numV) :=
  if v = GB.s then Fin.castAdd GB.numV GA.s
  else if v = GB.t then Fin.castAdd GB.numV GA.t
  else Fin.natAdd GA.numV v

private theorem parallelInB_injective {n : ℕ} (GA GB : SPGraph n) :
    Injective (parallelInB GA GB) := by
  intro v₁ v₂ h
  have hst : GA.s.val ≠ GA.t.val := Fin.val_ne_of_ne GA.hst
  dsimp only [parallelInB] at h
  apply Fin.ext
  split_ifs at h <;> simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at * <;> omega

private theorem isConstFree_one_le_leafSize {n : ℕ} {F : Formula Boolean.signature n}
    (hNNF : F.IsNNF) (hCF : F.IsConstantFree) : 1 ≤ F.leafSize := by
  induction hNNF with
  | input _ | not_input _ => simp
  | const _ => exact hCF.elim
  | and _ _ ihA _ => exact (ihA hCF.1).trans (by simp)
  | or _ _ ihA _ => exact (ihA hCF.1).trans (by simp)

/-- Specification satisfied by the series–parallel switch network compiled from `F`. -/
private def SPGraphSpec {n : ℕ} (F : Formula Boolean.signature n) (G : SPGraph n) : Prop :=
  (∀ x, F.eval interpretation x = true →
    ∃ f, G.IsUnitFlow x f ∧ G.flowEnergy f ≤ Real.sqrt (F.leafSize : ℝ)) ∧
  (∀ x, F.eval interpretation x = false →
    ∃ φ, G.IsUnitPotential x φ ∧ G.potEnergy φ ≤ Real.sqrt (F.leafSize : ℝ))

private theorem sqrt_energy_sum_le {a b eA eB : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heA : eA ≤ Real.sqrt a) (heB : eB ≤ Real.sqrt b) :
    eA * Real.sqrt a / Real.sqrt (a + b) + eB * Real.sqrt b / Real.sqrt (a + b) ≤
      Real.sqrt (a + b) := by
  rw [← add_div, div_le_iff₀ (Real.sqrt_pos.2 (add_pos ha hb)),
    Real.mul_self_sqrt (add_pos ha hb).le]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right heA (Real.sqrt_nonneg a)).trans_eq (Real.mul_self_sqrt ha.le))
    ((mul_le_mul_of_nonneg_right heB (Real.sqrt_nonneg b)).trans_eq (Real.mul_self_sqrt hb.le))

private theorem sqrt_energy_single_le {a L e : ℝ} (ha : 0 < a) (he : e ≤ Real.sqrt a) :
    Real.sqrt L / Real.sqrt a * e ≤ Real.sqrt L ∧
      e / (Real.sqrt a / Real.sqrt L) ≤ Real.sqrt L := by
  have h1 : Real.sqrt L / Real.sqrt a * e ≤ Real.sqrt L :=
    (mul_le_mul_of_nonneg_left he (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
      (div_mul_cancel₀ _ (Real.sqrt_pos.2 ha).ne')
  refine ⟨h1, ?_⟩
  rwa [div_div_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]

private theorem spGraph_and_step {n : ℕ} {A B : Formula Boolean.signature n}
    (ha1 : 1 ≤ A.leafSize) (hb1 : 1 ≤ B.leafSize)
    {GA GB : SPGraph n} (hGA : SPGraphSpec A GA) (hGB : SPGraphSpec B GB) :
    ∃ G : SPGraph n, SPGraphSpec (A.and B) G := by
  have ha : (0 : ℝ) < A.leafSize := Nat.cast_pos.2 ha1
  have hb : (0 : ℝ) < B.leafSize := Nat.cast_pos.2 hb1
  have hL : (0 : ℝ) < (A.leafSize : ℝ) + B.leafSize := add_pos ha hb
  set cA := Real.sqrt ((A.leafSize : ℝ) + B.leafSize) / Real.sqrt A.leafSize
  set cB := Real.sqrt ((A.leafSize : ℝ) + B.leafSize) / Real.sqrt B.leafSize
  have hcA : 0 < cA := div_pos (Real.sqrt_pos.2 hL) (Real.sqrt_pos.2 ha)
  have hcB : 0 < cB := div_pos (Real.sqrt_pos.2 hL) (Real.sqrt_pos.2 hb)
  have hst : Fin.castAdd GB.numV GA.s ≠ seriesInB GA GB GB.t := by
    simp only [seriesInB, GB.hst.symm, ↓reduceIte, ne_eq, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd]
    omega
  refine ⟨SPGraph.combine GA GB (seriesInB GA GB) _ _ hst hcA hcB, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Formula.eval_and, Bool.and_eq_true] at hx
    obtain ⟨fA, hfA, henA⟩ := hGA.1 x hx.1
    obtain ⟨fB, hfB, henB⟩ := hGB.1 x hx.2
    obtain ⟨hflow, hen⟩ := combine_flow GA GB (seriesInB GA GB) _ _ hst hcA hcB hfA.1 hfB.1
      fun v => by
      rw [pushOutflow_unitFlow (Fin.castAdd_injective _ _) hfA,
        pushOutflow_unitFlow (seriesInB_injective GA GB) hfB]
      simp only [seriesInB, ↓reduceIte]
      ring
    refine ⟨_, hflow, ?_⟩
    rw [hen, Formula.leafSize_and, Nat.cast_add]
    simpa only [cA, cB, div_div_eq_mul_div] using sqrt_energy_sum_le ha hb henA henB
  · simp only [Formula.eval_and, Bool.and_eq_false_iff] at hx
    rcases hx with hAx | hBx
    · obtain ⟨φA, hφA, henA⟩ := hGA.2 x hAx
      have hB := addCases_seriesInB (GA := GA) (GB := GB) (φB := fun _ => (0 : ℝ)) hφA.2.1
      obtain ⟨hpot, hen⟩ := combine_pot GA GB (seriesInB GA GB) _ _ hst hcA hcB φA (fun _ => 0)
        hB ((Fin.addCases_left GA.s).trans hφA.1) (hB GB.t) hφA.2.2 (fun _ _ => rfl)
      refine ⟨_, hpot, ?_⟩
      rw [hen, SPGraph.potEnergy_const, mul_zero, add_zero, Formula.leafSize_and, Nat.cast_add]
      exact (sqrt_energy_single_le ha henA).1
    · obtain ⟨φB, hφB, henB⟩ := hGB.2 x hBx
      have hB := addCases_seriesInB (GA := GA) (GB := GB) (φA := fun _ => (1 : ℝ)) hφB.1.symm
      obtain ⟨hpot, hen⟩ := combine_pot GA GB (seriesInB GA GB) _ _ hst hcA hcB (fun _ => 1) φB
        hB (Fin.addCases_left GA.s) ((hB GB.t).trans hφB.2.1) (fun _ _ => rfl) hφB.2.2
      refine ⟨_, hpot, ?_⟩
      rw [hen, SPGraph.potEnergy_const, mul_zero, zero_add, Formula.leafSize_and, Nat.cast_add]
      exact (sqrt_energy_single_le hb henB).1

private theorem spGraph_or_step {n : ℕ} {A B : Formula Boolean.signature n}
    (ha1 : 1 ≤ A.leafSize) (hb1 : 1 ≤ B.leafSize)
    {GA GB : SPGraph n} (hGA : SPGraphSpec A GA) (hGB : SPGraphSpec B GB) :
    ∃ G : SPGraph n, SPGraphSpec (A.or B) G := by
  have ha : (0 : ℝ) < A.leafSize := Nat.cast_pos.2 ha1
  have hb : (0 : ℝ) < B.leafSize := Nat.cast_pos.2 hb1
  have hL : (0 : ℝ) < (A.leafSize : ℝ) + B.leafSize := add_pos ha hb
  set cA := Real.sqrt A.leafSize / Real.sqrt ((A.leafSize : ℝ) + B.leafSize)
  set cB := Real.sqrt B.leafSize / Real.sqrt ((A.leafSize : ℝ) + B.leafSize)
  have hcA : 0 < cA := div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hL)
  have hcB : 0 < cB := div_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 hL)
  have hst : Fin.castAdd GB.numV GA.s ≠ Fin.castAdd GB.numV GA.t :=
    fun h => GA.hst (Fin.castAdd_injective _ _ h)
  refine ⟨SPGraph.combine GA GB (parallelInB GA GB) _ _ hst hcA hcB, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Formula.eval_or, Bool.or_eq_true] at hx
    rcases hx with hAx | hBx
    · obtain ⟨fA, hfA, henA⟩ := hGA.1 x hAx
      obtain ⟨hflow, hen⟩ := combine_flow GA GB (parallelInB GA GB) _ _ hst hcA hcB (fB := 0)
        hfA.1 (fun _ _ => rfl) fun v => by
          rw [pushOutflow_unitFlow (Fin.castAdd_injective _ _) hfA, pushOutflow_zero, add_zero]
      refine ⟨_, hflow, ?_⟩
      rw [hen, SPGraph.flowEnergy_zero, zero_div, add_zero, Formula.leafSize_or, Nat.cast_add]
      exact (sqrt_energy_single_le ha henA).2
    · obtain ⟨fB, hfB, henB⟩ := hGB.1 x hBx
      obtain ⟨hflow, hen⟩ := combine_flow GA GB (parallelInB GA GB) _ _ hst hcA hcB (fA := 0)
        (fun _ _ => rfl) hfB.1 fun v => by
          rw [pushOutflow_zero, zero_add, pushOutflow_unitFlow (parallelInB_injective GA GB) hfB]
          simp only [parallelInB, ↓reduceIte, GB.hst.symm]
      refine ⟨_, hflow, ?_⟩
      rw [hen, SPGraph.flowEnergy_zero, zero_div, zero_add, Formula.leafSize_or, Nat.cast_add]
      exact (sqrt_energy_single_le hb henB).2
  · simp only [Formula.eval_or, Bool.or_eq_false_iff] at hx
    obtain ⟨φA, hφA, henA⟩ := hGA.2 x hx.1
    obtain ⟨φB, hφB, henB⟩ := hGB.2 x hx.2
    have hB (w : Fin GB.numV) :
        Fin.addCases (motive := fun _ => ℝ) φA φB (parallelInB GA GB w) = φB w := by
      dsimp only [parallelInB]
      split_ifs with hs ht
      · rw [Fin.addCases_left, hs, hφA.1, hφB.1]
      · rw [Fin.addCases_left, ht, hφA.2.1, hφB.2.1]
      · rw [Fin.addCases_right]
    obtain ⟨hpot, hen⟩ := combine_pot GA GB (parallelInB GA GB) _ _ hst hcA hcB φA φB
      hB ((Fin.addCases_left GA.s).trans hφA.1) ((Fin.addCases_left GA.t).trans hφA.2.1)
      hφA.2.2 hφB.2.2
    refine ⟨_, hpot, ?_⟩
    rw [hen, Formula.leafSize_or, Nat.cast_add]
    simpa only [cA, cB, div_mul_eq_mul_div, mul_comm (Real.sqrt _)] using
      sqrt_energy_sum_le ha hb henA henB

private theorem SPGraph.lit_spec {n : ℕ} (i : Fin n) (pos : Bool) :
    (∀ x : BitString n, (x i == pos) = true →
      ∃ f, (SPGraph.lit i pos).IsUnitFlow x f ∧ (SPGraph.lit i pos).flowEnergy f ≤ 1) ∧
    (∀ x : BitString n, (x i == pos) = false →
      ∃ φ, (SPGraph.lit i pos).IsUnitPotential x φ ∧ (SPGraph.lit i pos).potEnergy φ ≤ 1) := by
  refine ⟨fun x hx => ⟨fun _ => 1, ⟨fun _ hf => by simp_all, fun v => ?_⟩,
      by simp [SPGraph.flowEnergy]⟩,
    fun x hx => ⟨fun v => if v = 0 then 1 else 0, ⟨by simp, by simp, fun _ ht => by simp_all⟩,
      by simp [SPGraph.potEnergy]⟩⟩
  fin_cases v <;> simp [SPGraph.netOutflow]

/-- Every constant-free `F : Formula Boolean.signature n` in negation normal form compiles to an
`SPGraph n` with `√F.leafSize` flow and potential energies (Reichardt's recursive series–parallel
weighting). -/
private theorem exists_spGraph_of_isNNF_isConstFree {n : ℕ} {F : Formula Boolean.signature n}
    (hNNF : F.IsNNF) (hCF : F.IsConstantFree) :
    ∃ G : SPGraph n, SPGraphSpec F G := by
  induction hNNF with
  | input i =>
    exact ⟨SPGraph.lit i true,
      fun x hx => by simpa using (SPGraph.lit_spec i true).1 x (by simpa using hx),
      fun x hx => by simpa using (SPGraph.lit_spec i true).2 x (by simpa using hx)⟩
  | not_input i =>
    exact ⟨SPGraph.lit i false,
      fun x hx => by simpa using (SPGraph.lit_spec i false).1 x (by simpa using hx),
      fun x hx => by simpa using (SPGraph.lit_spec i false).2 x (by simpa using hx)⟩
  | const _ => exact hCF.elim
  | and hA hB ihA ihB =>
    obtain ⟨GA, hGA⟩ := ihA hCF.1
    obtain ⟨GB, hGB⟩ := ihB hCF.2
    exact spGraph_and_step (isConstFree_one_le_leafSize hA hCF.1)
      (isConstFree_one_le_leafSize hB hCF.2) hGA hGB
  | or hA hB ihA ihB =>
    obtain ⟨GA, hGA⟩ := ihA hCF.1
    obtain ⟨GB, hGB⟩ := ihB hCF.2
    exact spGraph_or_step (isConstFree_one_le_leafSize hA hCF.1)
      (isConstFree_one_le_leafSize hB hCF.2) hGA hGB

end SeriesParallelGraph

/-! ### Part 3: Chebyshev separation & Bernstein majority amplification polynomials -/

section PolynomialGadgets

private theorem one_le_eval_T (D : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ (Chebyshev.T ℝ D).eval x := by
  have h := one_add_sq_mul_le_eval_T D (μ := x - 1) (sub_nonneg.2 hx)
  rw [add_sub_cancel] at h
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hx))).trans h

/-- Chebyshev polynomials are monotone on `[1, ∞)`. -/
private theorem chebyshev_T_mono_one_le (D : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (Chebyshev.T ℝ D).eval x ≤ (Chebyshev.T ℝ D).eval y ∧
    (Chebyshev.T ℝ (D + 1 : ℕ)).eval x - (Chebyshev.T ℝ D).eval x ≤
      (Chebyshev.T ℝ (D + 1 : ℕ)).eval y - (Chebyshev.T ℝ D).eval y := by
  induction D with
  | zero =>
    simp only [Nat.cast_zero, Chebyshev.T_zero, eval_one, le_refl, Nat.zero_add, Nat.cast_one,
      Chebyshev.T_one, eval_X, true_and]
    linarith
  | succ D ih =>
    have hrec (z : ℝ) : (Chebyshev.T ℝ (D + 2 : ℕ)).eval z =
        2 * z * (Chebyshev.T ℝ (D + 1 : ℕ)).eval z - (Chebyshev.T ℝ D).eval z := by
      simp [Chebyshev.T_add_two]
    have hD1_le : (Chebyshev.T ℝ (D + 1 : ℕ)).eval x ≤ (Chebyshev.T ℝ (D + 1 : ℕ)).eval y := by
      linarith [ih.1, ih.2]
    have hmul := mul_le_mul (show x - 1 ≤ y - 1 by linarith) hD1_le
      (zero_le_one.trans (one_le_eval_T (D + 1) hx)) (by linarith)
    refine ⟨hD1_le, ?_⟩
    rw [hrec x, hrec y]
    linarith [ih.2, hmul]

private theorem chebyshev_sep_denom_ge {L : ℕ} (hL : 1 ≤ L)
    (h1mδ : 0 < 1 - 1 / (40 * (L : ℝ))) :
    6 ≤ (Chebyshev.T ℝ ((10 * (Nat.sqrt L + 1) : ℕ) : ℤ)).eval
      ((1 + 1 / (40 * (L : ℝ))) / (1 - 1 / (40 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  set D : ℕ := 10 * (Nat.sqrt L + 1)
  set δ : ℝ := 1 / (40 * (L : ℝ))
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  set y : ℝ := 2 * δ / (1 - δ)
  have hy_eq : (1 + δ) / (1 - δ) = 1 + y := by
    rw [one_add_div h1mδ.ne']
    ring
  have hy_ge : 2 * δ ≤ y :=
    (le_div_iff₀ h1mδ).2 (mul_le_of_le_one_right (by linarith) (by linarith))
  have hD2 : 100 * (L : ℝ) ≤ (D : ℝ) ^ 2 := by
    have hnat : 100 * L ≤ D ^ 2 :=
      (Nat.mul_le_mul_left 100 (by simpa [sq] using (Nat.lt_succ_sqrt L).le)).trans_eq
        (by dsimp only [D]; ring)
    exact_mod_cast hnat
  have h5 : 100 * (L : ℝ) * (2 * δ) = 5 := by
    rw [show 100 * (L : ℝ) * (2 * δ) = 5 * ((L : ℝ) / L) by dsimp only [δ]; ring,
      div_self hL_pos.ne', mul_one]
  rw [hy_eq]
  linarith [one_add_sq_mul_le_eval_T D (μ := y) (div_nonneg (by linarith) h1mδ.le),
    mul_le_mul hD2 hy_ge (by linarith) (sq_nonneg _)]

/-- For `L ≥ 1`, construct the squared shifted Chebyshev polynomial `Q : ℝ[X]` of degree
`≤ 20 * (Nat.sqrt L + 1)` satisfying `Q.eval 0 = 1`, `0 ≤ Q.eval λ ≤ 1` for `λ ∈ [0, 1]`, and
`Q.eval λ ≤ 1 / 36` for `λ ∈ [1 / (40 * L), 1]`. -/
private theorem exists_chebyshev_sep_poly {L : ℕ} (hL : 1 ≤ L) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 20 * (Nat.sqrt L + 1) ∧
      Q.eval 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ Q.eval t ∧ Q.eval t ≤ 1) ∧
      (∀ t : ℝ, 1 / (40 * (L : ℝ)) ≤ t → t ≤ 1 → Q.eval t ≤ 1 / 36) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  set D : ℕ := 10 * (Nat.sqrt L + 1)
  set δ : ℝ := 1 / (40 * (L : ℝ))
  have h1mδ : 0 < 1 - δ := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith [show (1 : ℝ) ≤ L from Nat.one_le_cast.2 hL]
  let aff : ℝ[X] := C ((1 + δ) / (1 - δ)) - C (2 / (1 - δ)) * X
  set denom : ℝ := (Chebyshev.T ℝ D).eval ((1 + δ) / (1 - δ))
  have hdenom_ge : 6 ≤ denom := chebyshev_sep_denom_ge hL h1mδ
  have hdenom_pos : 0 < denom := by linarith
  let P : ℝ[X] := C denom⁻¹ * (Chebyshev.T ℝ D).comp aff
  let Q : ℝ[X] := P ^ 2
  have hQ_deg : Q.natDegree ≤ 20 * (Nat.sqrt L + 1) := by
    have haff : aff.natDegree ≤ 1 :=
      natDegree_sub_le_of_le ((natDegree_C _).le.trans zero_le_one)
        ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    have hP : P.natDegree ≤ D := (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans (by
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left D haff).trans (Nat.mul_one D).le))
    exact natDegree_pow_le.trans (by omega)
  have hP_eval (t : ℝ) : P.eval t = (Chebyshev.T ℝ D).eval ((1 + δ - 2 * t) / (1 - δ)) / denom := by
    simp only [P, aff, eval_mul, eval_C, eval_comp, eval_sub, eval_X, div_mul_eq_mul_div, ← sub_div,
      inv_mul_eq_div]
  have hunit {t : ℝ} (htδ : δ ≤ t) (ht1 : t ≤ 1) : |(1 + δ - 2 * t) / (1 - δ)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ h1mδ, div_le_iff₀ h1mδ]
    constructor <;> linarith
  refine ⟨Q, hQ_deg, ?_, ?_, ?_⟩
  · simp only [Q, eval_pow, hP_eval, mul_zero, sub_zero]
    exact (congrArg (· ^ 2) (div_self hdenom_pos.ne')).trans (one_pow 2)
  · intro t ht0 ht1
    simp only [Q, eval_pow, hP_eval]
    refine ⟨sq_nonneg _, ?_⟩
    have habs : |(Chebyshev.T ℝ D).eval ((1 + δ - 2 * t) / (1 - δ))| ≤ denom := by
      by_cases htd : t ≤ δ
      · have hge1 : 1 ≤ (1 + δ - 2 * t) / (1 - δ) := (le_div_iff₀ h1mδ).2 (by linarith)
        rw [abs_of_nonneg (zero_le_one.trans (one_le_eval_T D hge1))]
        exact (chebyshev_T_mono_one_le D hge1
          ((div_le_div_iff_of_pos_right h1mδ).2 (by linarith))).1
      · exact (Chebyshev.abs_eval_T_real_le_one D
          (hunit (le_of_not_ge htd) ht1)).trans (by linarith)
    rw [div_pow, div_le_one (sq_pos_of_pos hdenom_pos)]
    exact sq_le_sq.2 (by rwa [abs_of_pos hdenom_pos])
  · intro t htδ ht1
    simp only [Q, eval_pow, hP_eval, div_pow]
    have hnum := (sq_le_one_iff_abs_le_one _).2 (Chebyshev.abs_eval_T_real_le_one D (hunit htδ ht1))
    exact (div_le_div₀ zero_le_one hnum (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hdenom_ge 2)).trans_eq (by norm_num)

end PolynomialGadgets

/-! ### Part 4: Real symmetric spectral helpers and kernel projection -/

section RealSpectral

private theorem eigenvectorUnitary_mul_transpose {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hM.eigenvectorUnitary

private theorem eigenvectorUnitary_transpose_mul {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hM.eigenvectorUnitary

private theorem eigenvectorBasis_dotProduct_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (j k : Fin m) :
    dotProduct (⇑(hM.eigenvectorBasis j)) (⇑(hM.eigenvectorBasis k)) =
      if j = k then 1 else 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal j k

private theorem eigenvectorBasis_dotProduct_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (j : Fin m) :
    dotProduct (⇑(hM.eigenvectorBasis j)) (⇑(hM.eigenvectorBasis j)) = 1 := by
  simpa using eigenvectorBasis_dotProduct_eq hM j j

private theorem conj_diag_mul {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (d₁ d₂ : Fin m → ℝ) :
    (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ) = U * diagonal (d₁ * d₂) * Uᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal d₁),
    diagonal_mul_diagonal]
  rfl

private theorem dotProduct_conj_diag_quad {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (d u : Fin m → ℝ) :
    dotProduct u ((A * diagonal d * Aᵀ) *ᵥ u) = ∑ j, d j * ((Aᵀ *ᵥ u) j) ^ 2 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_diagonal]
  ring

private theorem real_isHermitian_spectral {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem

/-- Spectral quadratic form of `aeval M Q` for a real symmetric matrix `M`. -/
private theorem real_isHermitian_aeval_quad {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (Q : ℝ[X]) (u : Fin m → ℝ) :
    dotProduct u (Polynomial.aeval M Q *ᵥ u) =
      ∑ j : Fin m, Q.eval (hM.eigenvalues j) *
        (dotProduct (⇑(hM.eigenvectorBasis j)) u) ^ 2 := by
  let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary
  have haeval : Polynomial.aeval M Q = U * diagonal (fun j => Q.eval (hM.eigenvalues j)) * Uᵀ := by
    induction Q using Polynomial.induction_on with
    | C r =>
      have hd : diagonal (fun _ : Fin m => r) = r • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext i j
        simp [diagonal_apply, Matrix.one_apply]
      simp only [eval_C]
      rw [aeval_C, Algebra.algebraMap_eq_smul_one, hd, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, eigenvectorUnitary_mul_transpose hM]
    | add p q hp hq =>
      simp only [eval_add]
      rw [map_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ih]
      conv_lhs =>
        arg 2
        rw [real_isHermitian_spectral hM]
      rw [conj_diag_mul (eigenvectorUnitary_transpose_mul hM)]
      congr 3
      ext j
      simp
  rw [haeval, dotProduct_conj_diag_quad]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Uᵀ *ᵥ u) j = dotProduct (⇑(hM.eigenvectorBasis j)) u from
    congrArg (dotProduct · u) (hM.eigenvectorUnitary_transpose_apply j)]

private theorem real_isHermitian_parseval_dotProduct {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (u v : Fin m → ℝ) :
    dotProduct u v =
      ∑ j : Fin m, dotProduct (⇑(hM.eigenvectorBasis j)) u *
        dotProduct (⇑(hM.eigenvectorBasis j)) v := by
  let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary
  have hdot : dotProduct u v = dotProduct (Uᵀ *ᵥ u) (Uᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, eigenvectorUnitary_mul_transpose hM,
      one_mulVec]
  rw [hdot, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow := hM.eigenvectorUnitary_transpose_apply j
  exact congrArg₂ (· * ·) (congrArg (dotProduct · u) hrow) (congrArg (dotProduct · v) hrow)

private theorem real_isHermitian_parseval_sq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (u : Fin m → ℝ) :
    ∑ j : Fin m, (dotProduct (⇑(hM.eigenvectorBasis j)) u) ^ 2 = dotProduct u u := by
  simpa using (real_isHermitian_aeval_quad hM 1 u).symm

private theorem real_isHermitian_eigenvalue_eq_quad {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (j : Fin m) :
    hM.eigenvalues j =
      dotProduct (⇑(hM.eigenvectorBasis j)) (M *ᵥ ⇑(hM.eigenvectorBasis j)) := by
  rw [hM.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul,
    eigenvectorBasis_dotProduct_self hM j, mul_one]

private theorem isHermitian_proj_diag_proj {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : Pᵀ = P) (d : Fin m → ℝ) : (P * diagonal d * P).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, hP, diagonal_transpose, Matrix.mul_assoc]

private theorem dotProduct_proj_diag_proj {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : Pᵀ = P) (d : Fin m → ℝ) (v : Fin m → ℝ) :
    dotProduct v ((P * diagonal d * P) *ᵥ v) = ∑ e : Fin m, d e * ((P *ᵥ v) e) ^ 2 := by
  simpa only [hP] using dotProduct_conj_diag_quad P d v

private theorem dotProduct_proj_le {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsymm : Pᵀ = P) (hPidem : P * P = P) (v : Fin m → ℝ) :
    dotProduct (P *ᵥ v) (P *ᵥ v) ≤ dotProduct v v := by
  have hdiff : 0 ≤ dotProduct (v - P *ᵥ v) (v - P *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcross : dotProduct v (P *ᵥ v) = dotProduct (P *ᵥ v) (P *ᵥ v) := by
    conv_lhs => rw [← hPidem]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (P *ᵥ v) v, hcross] at hdiff
  linarith

private theorem isHermitian_transpose_mul_self {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    (Bᵀ * B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul]

/-- Diagonal kernel-eigenvalue selector for `Bᵀ * B`. -/
private noncomputable def kerProjDiag {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun j => if (isHermitian_transpose_mul_self B).eigenvalues j = 0 then (1 : ℝ) else 0

/-- Orthogonal projection onto `ker B` built spectrally from `Bᵀ * B`. -/
private noncomputable def kerProj {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((isHermitian_transpose_mul_self B).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
    kerProjDiag B *
    ((isHermitian_transpose_mul_self B).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ

private theorem kerProj_symm {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    (kerProj B)ᵀ = kerProj B := by
  simp only [kerProj, kerProjDiag, Matrix.transpose_mul, Matrix.transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

private theorem kerProj_idem {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    kerProj B * kerProj B = kerProj B := by
  rw [kerProj, kerProjDiag, conj_diag_mul (eigenvectorUnitary_transpose_mul _)]
  congr 3
  ext j
  simp only [Pi.mul_apply]
  split_ifs <;> norm_num

private theorem transpose_mul_self_eigenvalues_nonneg {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (j : Fin m) : 0 ≤ (isHermitian_transpose_mul_self B).eigenvalues j := by
  rw [real_isHermitian_eigenvalue_eq_quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem kerProj_fix_iff {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) (v : Fin m → ℝ) :
    kerProj B *ᵥ v = v ↔ B *ᵥ v = 0 := by
  set hA := isHermitian_transpose_mul_self B
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
  have hkerA : B *ᵥ v = 0 ↔ dotProduct v ((Bᵀ * B) *ᵥ v) = 0 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    refine ⟨fun h => by rw [h, dotProduct_zero], fun h => funext fun i => ?_⟩
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h i (mem_univ i))
  have hquad : dotProduct v ((Bᵀ * B) *ᵥ v) =
      ∑ j : Fin m, hA.eigenvalues j * ((Uᵀ *ᵥ v) j) ^ 2 := by
    conv_lhs => rw [real_isHermitian_spectral hA]
    exact dotProduct_conj_diag_quad U hA.eigenvalues v
  have hfix_iff : kerProj B *ᵥ v = v ↔ kerProjDiag B *ᵥ (Uᵀ *ᵥ v) = Uᵀ *ᵥ v :=
    ⟨fun h => by
      simpa only [kerProj, U, mulVec_mulVec, ← Matrix.mul_assoc,
        eigenvectorUnitary_transpose_mul hA, Matrix.one_mul] using congrArg (Uᵀ *ᵥ ·) h,
     fun h => by
      simpa only [kerProj, U, mulVec_mulVec, Matrix.mul_assoc,
        eigenvectorUnitary_mul_transpose hA, one_mulVec] using congrArg (U *ᵥ ·) h⟩
  rw [hkerA, hquad, hfix_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (transpose_mul_self_eigenvalues_nonneg B j) (sq_nonneg _),
    funext_iff]
  refine forall_congr' fun j => ?_
  simp only [mem_univ, forall_true_left, kerProjDiag, mulVec_diagonal, mul_eq_zero, sq_eq_zero_iff]
  split_ifs with hj
  · simp [hj]
  · simp [hj, eq_comm]

private theorem mulVec_kerProj {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) (v : Fin m → ℝ) :
    B *ᵥ (kerProj B *ᵥ v) = 0 :=
  (kerProj_fix_iff B (kerProj B *ᵥ v)).1 (by rw [mulVec_mulVec, kerProj_idem])

end RealSpectral

/-! ### Part 5: Spectral separation for `SPGraph` and Reichardt's approximate degree -/

section SpectralSeparation

/-- Edge weights, sources, and destinations of `G` extended by root edge `e₀ = Fin.last G.numE`
oriented `G.t → G.s` of weight `w₀`. -/
private def extWeight {n : ℕ} (G : SPGraph n) (w₀ : ℝ) : Fin (G.numE + 1) → ℝ :=
  Fin.snoc G.weight w₀

private def extSrc {n : ℕ} (G : SPGraph n) : Fin (G.numE + 1) → Fin G.numV :=
  Fin.snoc G.src G.t

private def extDst {n : ℕ} (G : SPGraph n) : Fin (G.numE + 1) → Fin G.numV :=
  Fin.snoc G.dst G.s

/-- Weighted incidence matrix `B` of `G` with adjoined root edge `e₀ = Fin.last G.numE` oriented
`G.t → G.s` of weight `w₀`. -/
private noncomputable def incMat {n : ℕ} (G : SPGraph n) (w₀ : ℝ) :
    Matrix (Fin G.numV) (Fin (G.numE + 1)) ℝ := fun v e =>
  Real.sqrt (extWeight G w₀ e) *
    ((if extSrc G e = v then (1 : ℝ) else 0) - if extDst G e = v then (1 : ℝ) else 0)

/-- Diagonal closed-edge indicator: `0` on root edge `e₀` and active edges, `1` on closed edges. -/
private def closedInd {n : ℕ} (G : SPGraph n) (x : BitString n) (e : Fin (G.numE + 1)) : ℝ :=
  Fin.lastCases 0 (fun e' => if (x (G.var e') == G.pos e') then 0 else 1) e

private theorem closedInd_zero_or_one {n : ℕ} (G : SPGraph n) (x : BitString n)
    (e : Fin (G.numE + 1)) : closedInd G x e = 0 ∨ closedInd G x e = 1 := by
  refine Fin.lastCases (Or.inl (by simp [closedInd])) (fun e' => ?_) e
  simp only [closedInd, Fin.lastCases_castSucc]
  split_ifs <;> simp

private theorem closedInd_mem_lowDegree {n : ℕ} (G : SPGraph n) (e : Fin (G.numE + 1)) :
    (fun x => closedInd G x e) ∈ lowDegree ℝ (Fin n) 1 := by
  refine Fin.lastCases (by simpa [closedInd] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 0)
    (fun e' => ?_) e
  cases hp : G.pos e'
  · convert bitVal_mem_lowDegree (R := ℝ) (G.var e') using 1
    funext x
    cases hx : x (G.var e') <;> simp [closedInd, hp, hx]
  · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (G.var e')) using 1
    funext x
    cases hx : x (G.var e') <;> simp [closedInd, hp, hx]

/-- The real symmetric PSD operator `M(x) = Π_{ker B} diag(closedInd G x) Π_{ker B}`. -/
private noncomputable def specMat {n : ℕ} (G : SPGraph n) (w₀ : ℝ) (x : BitString n) :
    Matrix (Fin (G.numE + 1)) (Fin (G.numE + 1)) ℝ :=
  kerProj (incMat G w₀) * diagonal (closedInd G x) * kerProj (incMat G w₀)

private theorem specMat_isHermitian {n : ℕ} (G : SPGraph n) (w₀ : ℝ) (x : BitString n) :
    (specMat G w₀ x).IsHermitian :=
  isHermitian_proj_diag_proj (kerProj_symm (incMat G w₀)) (closedInd G x)

private theorem specMat_mem_lowDegree {n : ℕ} (G : SPGraph n) (w₀ : ℝ)
    (a b : Fin (G.numE + 1)) :
    (fun x => specMat G w₀ x a b) ∈ lowDegree ℝ (Fin n) 1 := by
  let P := kerProj (incMat G w₀)
  convert sum_apply_mem_lowDegree univ (fun e x => (P a e * P e b) * closedInd G x e)
    (fun e _ => Submodule.smul_mem _ _ (closedInd_mem_lowDegree G e)) using 1
  funext x
  dsimp only [specMat, P]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_diagonal]
  ring

private theorem specMat_eig_bounds {n : ℕ} (G : SPGraph n) (w₀ : ℝ) (x : BitString n)
    (j : Fin (G.numE + 1)) :
    0 ≤ (specMat_isHermitian G w₀ x).eigenvalues j ∧
      (specMat_isHermitian G w₀ x).eigenvalues j ≤ 1 := by
  set hM := specMat_isHermitian G w₀ x
  set P := kerProj (incMat G w₀)
  set v : Fin (G.numE + 1) → ℝ := ⇑(hM.eigenvectorBasis j)
  rw [real_isHermitian_eigenvalue_eq_quad hM j]
  change 0 ≤ dotProduct v (specMat G w₀ x *ᵥ v) ∧ dotProduct v (specMat G w₀ x *ᵥ v) ≤ 1
  rw [specMat, dotProduct_proj_diag_proj (kerProj_symm (incMat G w₀)) (closedInd G x) v]
  have hProjv_le : ∑ e, ((P *ᵥ v) e) ^ 2 ≤ 1 := by
    have hsq : dotProduct (P *ᵥ v) (P *ᵥ v) = ∑ e, ((P *ᵥ v) e) ^ 2 := by
      simp_rw [dotProduct, sq]
    rw [← hsq, ← eigenvectorBasis_dotProduct_self hM j]
    exact dotProduct_proj_le (kerProj_symm (incMat G w₀)) (kerProj_idem (incMat G w₀)) v
  refine ⟨Finset.sum_nonneg fun e _ => ?_, ?_⟩
  · rcases closedInd_zero_or_one G x e with h | h <;> simp [h, sq_nonneg]
  · refine (Finset.sum_le_sum fun e _ => ?_).trans hProjv_le
    rcases closedInd_zero_or_one G x e with h | h <;> simp [P, h, sq_nonneg]

private theorem incMat_transpose_mulVec {n : ℕ} (G : SPGraph n) (w₀ : ℝ)
    (φ : Fin G.numV → ℝ) (e : Fin (G.numE + 1)) :
    ((incMat G w₀)ᵀ *ᵥ φ) e =
      Real.sqrt (extWeight G w₀ e) * (φ (extSrc G e) - φ (extDst G e)) := by
  rw [mulVec, dotProduct, Finset.sum_congr rfl fun v _ => (show (incMat G w₀)ᵀ e v * φ v =
      Real.sqrt (extWeight G w₀ e) *
        ((if extSrc G e = v then φ v else 0) - if extDst G e = v then φ v else 0) by
    simp only [Matrix.transpose_apply, incMat]
    split_ifs <;> ring), ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- Circulation vector `ψ` induced by a unit `s → t` flow `f` on `G`: lies in `ker(incMat)` and
`ker(specMat)`. -/
private theorem circulation_ker {n : ℕ} (G : SPGraph n) {w₀ : ℝ} (hw₀ : 0 < w₀)
    {x : BitString n} {f : Fin G.numE → ℝ} (hf : G.IsUnitFlow x f) :
    let ψ : Fin (G.numE + 1) → ℝ :=
      Fin.snoc (fun e' => f e' / Real.sqrt (G.weight e')) (1 / Real.sqrt w₀)
    incMat G w₀ *ᵥ ψ = 0 ∧ specMat G w₀ x *ᵥ ψ = 0 := by
  intro ψ
  have hBψ : incMat G w₀ *ᵥ ψ = 0 := by
    funext v
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [incMat, extWeight, extSrc, extDst, ψ, Fin.snoc_castSucc, Fin.snoc_last,
      Pi.zero_apply]
    rw [mul_comm (Real.sqrt w₀), mul_assoc, mul_one_div_cancel (Real.sqrt_pos.2 hw₀).ne', mul_one,
      show ∑ e' : Fin G.numE, Real.sqrt (G.weight e') *
          ((if G.src e' = v then (1 : ℝ) else 0) - if G.dst e' = v then (1 : ℝ) else 0) *
          (f e' / Real.sqrt (G.weight e')) = G.netOutflow f v from by
        rw [SPGraph.netOutflow, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [mul_comm (Real.sqrt _), mul_assoc,
          mul_div_cancel₀ _ (Real.sqrt_pos.2 (G.weight_pos e')).ne']
        simp only [sub_mul, ite_mul, one_mul, zero_mul],
      hf.2 v]
    simp only [eq_comm (a := v)]
    ring
  refine ⟨hBψ, ?_⟩
  have hDψ : diagonal (closedInd G x) *ᵥ ψ = 0 := by
    funext e
    rw [mulVec_diagonal]
    refine Fin.lastCases (by simp [closedInd]) (fun e' => ?_) e
    simp only [closedInd, Fin.lastCases_castSucc, ψ, Fin.snoc_castSucc, Pi.zero_apply]
    cases hact : (x (G.var e') == G.pos e')
    · simp [hf.1 e' hact]
    · simp
  simp only [specMat, Matrix.mul_assoc, ← mulVec_mulVec, (kerProj_fix_iff _ _).2 hBψ, hDψ,
    mulVec_zero]

private theorem circulation_norm_and_dot {n : ℕ} (G : SPGraph n) {W : ℝ} (hW : 0 < W)
    {x : BitString n} {f : Fin G.numE → ℝ} (hf : G.IsUnitFlow x f) (hf_en : G.flowEnergy f ≤ W) :
    let w₀ := 1 / (4 * W)
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    let ψ : Fin (G.numE + 1) → ℝ :=
      Fin.snoc (fun e' => f e' / Real.sqrt (G.weight e')) (1 / Real.sqrt w₀)
    dotProduct ψ ψ ≤ 5 * W ∧ (dotProduct u₀ ψ) ^ 2 = 4 * W := by
  intro w₀ u₀ ψ
  have hw₀ : 0 < w₀ := one_div_pos.2 (by linarith)
  have hsq_inv : (1 / Real.sqrt w₀) ^ 2 = 4 * W := by
    rw [div_pow, one_pow, Real.sq_sqrt hw₀.le, one_div_one_div]
  refine ⟨?_, ?_⟩
  · rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [ψ, Fin.snoc_castSucc, Fin.snoc_last, ← sq, hsq_inv]
    have hrest : ∑ e' : Fin G.numE, (f e' / Real.sqrt (G.weight e')) ^ 2 = G.flowEnergy f :=
      Finset.sum_congr rfl fun e' _ => by rw [div_pow, Real.sq_sqrt (G.weight_pos e').le]
    linarith
  · rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, kerProj_symm,
      (kerProj_fix_iff _ _).2 (circulation_ker G hw₀ hf).1]
    simpa [ψ] using hsq_inv

/-- True-input lower bound: a unit flow of energy `≤ W` implies `⟨u₀, Q(M x) u₀⟩ ≥ 4 / 5`. -/
private theorem specQuad_true_ge {n : ℕ} (G : SPGraph n) {W : ℝ} (hW : 0 < W)
    {Q : ℝ[X]} (hQ_zero : Q.eval 0 = 1) (hQ_nn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ Q.eval t)
    {x : BitString n} {f : Fin G.numE → ℝ} (hf : G.IsUnitFlow x f) (hf_en : G.flowEnergy f ≤ W) :
    let w₀ := 1 / (4 * W)
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    4 / 5 ≤ dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) := by
  intro w₀ u₀
  have hw₀ : 0 < w₀ := one_div_pos.2 (by linarith)
  set hM := specMat_isHermitian G w₀ x
  let ψ : Fin (G.numE + 1) → ℝ :=
    Fin.snoc (fun e' => f e' / Real.sqrt (G.weight e')) (1 / Real.sqrt w₀)
  obtain ⟨-, hMψ⟩ := circulation_ker G hw₀ hf
  obtain ⟨hψ_norm, hdot_sq⟩ := circulation_norm_and_dot G hW hf hf_en
  have horth (j : Fin (G.numE + 1)) (hj : hM.eigenvalues j ≠ 0) :
      dotProduct (⇑(hM.eigenvectorBasis j)) ψ = 0 := by
    have hMsymm : (specMat G w₀ x)ᵀ = specMat G w₀ x := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
    have h0 : hM.eigenvalues j * dotProduct (⇑(hM.eigenvectorBasis j)) ψ = 0 := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← hM.mulVec_eigenvectorBasis j, dotProduct_comm,
        dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm, hMψ, zero_dotProduct]
    exact (mul_eq_zero.1 h0).resolve_left hj
  set Z : Finset (Fin (G.numE + 1)) := univ.filter fun j => hM.eigenvalues j = 0
  have hparseval_u₀ψ : dotProduct u₀ ψ =
      ∑ j ∈ Z, dotProduct (⇑(hM.eigenvectorBasis j)) u₀ *
        dotProduct (⇑(hM.eigenvectorBasis j)) ψ :=
    (real_isHermitian_parseval_dotProduct hM u₀ ψ).trans
      (Finset.sum_filter_of_ne fun j _ hne => by
        by_contra h0
        exact hne (by rw [horth j h0, mul_zero])).symm
  have hparseval_ψ : ∑ j ∈ Z, (dotProduct (⇑(hM.eigenvectorBasis j)) ψ) ^ 2 ≤ dotProduct ψ ψ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans_eq
      (real_isHermitian_parseval_sq hM ψ)
  have hzero_le_p : ∑ j ∈ Z, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤
      dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) := by
    rw [real_isHermitian_aeval_quad hM Q u₀]
    refine Eq.trans_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun j => hM.eigenvalues j = 0) univ) fun j _ _ =>
        mul_nonneg (hQ_nn _ (specMat_eig_bounds G w₀ x j).1 (specMat_eig_bounds G w₀ x j).2)
          (sq_nonneg _))
    exact Finset.sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2, hQ_zero, one_mul]
  have hcs := hparseval_u₀ψ ▸ Finset.sum_mul_sq_le_sq_mul_sq Z
    (fun j => dotProduct (⇑(hM.eigenvectorBasis j)) u₀)
    (fun j => dotProduct (⇑(hM.eigenvectorBasis j)) ψ)
  have hp_nn : 0 ≤ dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hzero_le_p
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 5 * W by linarith)
  exact (show (4 / 5 : ℝ) * (5 * W) = (dotProduct u₀ ψ) ^ 2 by linarith).trans_le
    (hcs.trans ((mul_le_mul hzero_le_p hparseval_ψ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hp_nn).trans (mul_le_mul_of_nonneg_left hψ_norm hp_nn)))

/-- Properties of the small-eigenvalue spectral projection `u` of `u₀` and `u' = kerProj B *ᵥ u`. -/
private theorem smallEigVec_props {n : ℕ} (G : SPGraph n) (w₀ δ : ℝ) (x : BitString n) :
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    let hM := specMat_isHermitian G w₀ x
    let Ssmall := univ.filter fun j : Fin (G.numE + 1) => hM.eigenvalues j < δ
    let u : Fin (G.numE + 1) → ℝ := fun a =>
      ∑ j ∈ Ssmall, dotProduct (⇑(hM.eigenvectorBasis j)) u₀ * ⇑(hM.eigenvectorBasis j) a
    let u' : Fin (G.numE + 1) → ℝ := kerProj (incMat G w₀) *ᵥ u
    dotProduct u u = ∑ j ∈ Ssmall, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ∧
    dotProduct (Pi.single (Fin.last G.numE) 1) u' = dotProduct u u ∧
    ∑ e, (closedInd G x e * u' e) ^ 2 ≤ δ * dotProduct u u := by
  intro u₀ hM Ssmall u u'
  have hsum_sub (g : Fin (G.numE + 1) → ℝ) :
      ∑ j, (if j ∈ Ssmall then g j else 0) = ∑ j ∈ Ssmall, g j := by simp
  have hcoeff_u (j : Fin (G.numE + 1)) :
      dotProduct (⇑(hM.eigenvectorBasis j)) u =
        if j ∈ Ssmall then dotProduct (⇑(hM.eigenvectorBasis j)) u₀ else 0 := by
    rw [show dotProduct (⇑(hM.eigenvectorBasis j)) u =
        ∑ k ∈ Ssmall, dotProduct (⇑(hM.eigenvectorBasis k)) u₀ *
          dotProduct (⇑(hM.eigenvectorBasis j)) (⇑(hM.eigenvectorBasis k)) by
      sum_ring [dotProduct, u]]
    simp only [eigenvectorBasis_dotProduct_eq hM j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have hu_norm : dotProduct u u = ∑ j ∈ Ssmall, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 := by
    rw [← real_isHermitian_parseval_sq hM u]
    simp_rw [hcoeff_u, ite_pow, zero_pow two_ne_zero, hsum_sub]
  refine ⟨hu_norm, ?_, ?_⟩
  · rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, kerProj_symm,
      real_isHermitian_parseval_dotProduct hM u₀ u, hu_norm]
    simp_rw [hcoeff_u, mul_ite, mul_zero, ← sq, hsum_sub]
  · have h1 : ∑ e, (closedInd G x e * u' e) ^ 2 = dotProduct u (specMat G w₀ x *ᵥ u) := by
      rw [specMat, dotProduct_proj_diag_proj (kerProj_symm (incMat G w₀)) (closedInd G x) u]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases closedInd_zero_or_one G x e with h | h <;> simp [u', h]
    rw [h1, show dotProduct u (specMat G w₀ x *ᵥ u) =
        ∑ j, hM.eigenvalues j * (dotProduct (⇑(hM.eigenvectorBasis j)) u) ^ 2 by
      simpa using real_isHermitian_aeval_quad hM X u, hu_norm, Finset.mul_sum]
    simp_rw [hcoeff_u, ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero, hsum_sub]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (mem_filter.1 hj).2.le (sq_nonneg _)

/-- Potential-difference vector `η = (incMat G w₀)ᵀ *ᵥ φ` splits cleanly across `e₀` and closed
edges, with closed-edge energy at most `G.potEnergy φ`. -/
private theorem eta_potential_props {n : ℕ} (G : SPGraph n) (w₀ : ℝ) {x : BitString n}
    {φ : Fin G.numV → ℝ} (hφ : G.IsUnitPotential x φ) (u' : Fin (G.numE + 1) → ℝ) :
    let η : Fin (G.numE + 1) → ℝ := (incMat G w₀)ᵀ *ᵥ φ
    dotProduct η u' = -Real.sqrt w₀ * dotProduct (Pi.single (Fin.last G.numE) 1) u' +
      ∑ e, (closedInd G x e * η e) * (closedInd G x e * u' e) ∧
    ∑ e, (closedInd G x e * η e) ^ 2 ≤ G.potEnergy φ := by
  intro η
  have hη_eq (e' : Fin G.numE) :
      closedInd G x e'.castSucc * η e'.castSucc = η e'.castSucc := by
    simp only [closedInd, Fin.lastCases_castSucc]
    cases hact : (x (G.var e') == G.pos e')
    · simp
    · simp [η, incMat_transpose_mulVec, extSrc, extDst, hφ.2.2 e' hact]
  have hlast_η : η (Fin.last G.numE) = -Real.sqrt w₀ := by
    simp [η, incMat_transpose_mulVec, extWeight, extSrc, extDst, hφ.1, hφ.2.1]
  have hlast_c : closedInd G x (Fin.last G.numE) = 0 := by simp [closedInd]
  constructor
  · rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hlast_c, zero_mul, zero_mul,
      add_zero, single_dotProduct, one_mul, hlast_η,
      ← Finset.sum_congr rfl fun e' _ =>
        (by rw [hη_eq e', ← mul_assoc, mul_comm (η _), hη_eq e'] :
          (closedInd G x e'.castSucc * η e'.castSucc) *
            (closedInd G x e'.castSucc * u' e'.castSucc) = η e'.castSucc * u' e'.castSucc)]
    ring
  · rw [Fin.sum_univ_castSucc, hlast_c, zero_mul, zero_pow two_ne_zero, add_zero]
    refine le_of_eq (Finset.sum_congr rfl fun e' _ => ?_)
    rw [hη_eq e']
    simp only [η, incMat_transpose_mulVec, extWeight, extSrc, extDst, Fin.snoc_castSucc, mul_pow,
      Real.sq_sqrt (G.weight_pos e').le]

/-- Small-eigenvalue projection of `u₀` has squared norm `≤ 4 * W ^ 2 * δ` when a unit potential of
energy `≤ W` exists. -/
private theorem smallEig_norm_le {n : ℕ} (G : SPGraph n) {W δ : ℝ} (hW : 0 < W) (hδ : 0 ≤ δ)
    {x : BitString n} {φ : Fin G.numV → ℝ} (hφ : G.IsUnitPotential x φ)
    (hφ_en : G.potEnergy φ ≤ W) :
    let w₀ := 1 / (4 * W)
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    let hM := specMat_isHermitian G w₀ x
    ∑ j ∈ univ.filter (fun j => hM.eigenvalues j < δ),
        (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤ 4 * W ^ 2 * δ := by
  intro w₀ u₀ hM
  have hw₀ : 0 < w₀ := one_div_pos.2 (by linarith)
  set Ssmall := univ.filter fun j : Fin (G.numE + 1) => hM.eigenvalues j < δ
  let u : Fin (G.numE + 1) → ℝ := fun a =>
    ∑ j ∈ Ssmall, dotProduct (⇑(hM.eigenvectorBasis j)) u₀ * ⇑(hM.eigenvectorBasis j) a
  let u' : Fin (G.numE + 1) → ℝ := kerProj (incMat G w₀) *ᵥ u
  obtain ⟨hu_norm, hu₀u', hu'_en⟩ := smallEigVec_props G w₀ δ x
  let η : Fin (G.numE + 1) → ℝ := (incMat G w₀)ᵀ *ᵥ φ
  have hη_orth : dotProduct η u' = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, mulVec_kerProj, zero_dotProduct]
  obtain ⟨hη_split, hη_en0⟩ := eta_potential_props G w₀ hφ u'
  have heq_dot : Real.sqrt w₀ * dotProduct u u =
      ∑ e, (closedInd G x e * η e) * (closedInd G x e * u' e) := by
    rw [← hu₀u']
    linarith [hη_orth, hη_split]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun e => closedInd G x e * η e) (fun e => closedInd G x e * u' e)
  rw [← heq_dot, mul_pow, Real.sq_sqrt hw₀.le] at hcs
  have hbound : w₀ * (dotProduct u u) ^ 2 ≤ W * (δ * dotProduct u u) :=
    hcs.trans (mul_le_mul (hη_en0.trans hφ_en) hu'_en
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hW.le)
  have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hkey : w₀ * dotProduct u u ≤ W * δ := by
    rcases eq_or_lt_of_le hu_nn with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonneg hW.le hδ
    · rw [sq, ← mul_assoc, ← mul_assoc] at hbound
      exact le_of_mul_le_mul_right hbound hpos
  have h4W_pos : 0 < 4 * W := by linarith
  rw [← hu_norm]
  have hmul := mul_le_mul_of_nonneg_left hkey h4W_pos.le
  rw [← mul_assoc, mul_one_div_cancel h4W_pos.ne', one_mul] at hmul
  linarith [show 4 * W * (W * δ) = 4 * W ^ 2 * δ by ring]

private theorem kerProj_e0_norm_le {n : ℕ} (G : SPGraph n) (w₀ : ℝ) :
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    dotProduct u₀ u₀ ≤ 1 := by
  exact (dotProduct_proj_le (kerProj_symm (incMat G w₀))
    (kerProj_idem (incMat G w₀)) _).trans_eq (by simp)

/-- False-input upper bound: a unit potential of energy `≤ √L` implies `⟨u₀, Q(M x) u₀⟩ ≤ 1 / 5`. -/
private theorem specQuad_false_le {n L : ℕ} (hL : 1 ≤ L) (G : SPGraph n)
    {Q : ℝ[X]} (hQ_le1 : ∀ t, 0 ≤ t → t ≤ 1 → Q.eval t ≤ 1)
    (hQ_small : ∀ t, 1 / (40 * (L : ℝ)) ≤ t → t ≤ 1 → Q.eval t ≤ 1 / 36)
    {x : BitString n} {φ : Fin G.numV → ℝ} (hφ : G.IsUnitPotential x φ)
    (hφ_en : G.potEnergy φ ≤ Real.sqrt (L : ℝ)) :
    let w₀ := 1 / (4 * Real.sqrt (L : ℝ))
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) ≤ 1 / 5 := by
  intro w₀ u₀
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hW : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hL_pos
  set δ : ℝ := 1 / (40 * (L : ℝ))
  set hM := specMat_isHermitian G w₀ x
  have hsmall := smallEig_norm_le G hW (show 0 ≤ δ from one_div_nonneg.2 (by linarith)) hφ hφ_en
  have h4W : 4 * Real.sqrt (L : ℝ) ^ 2 * δ = 1 / 10 := by
    rw [Real.sq_sqrt hL_pos.le,
      show 4 * (L : ℝ) * δ = (1 / 10 : ℝ) * ((L : ℝ) / L) by dsimp only [δ]; ring,
      div_self hL_pos.ne', mul_one]
  rw [real_isHermitian_aeval_quad hM Q u₀,
    ← Finset.sum_filter_add_sum_filter_not univ (fun j => hM.eigenvalues j < δ)]
  have hpart1 : ∑ j ∈ univ.filter (fun j => hM.eigenvalues j < δ),
      Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤ 1 / 10 := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans (hsmall.trans_eq h4W)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (hQ_le1 _ (specMat_eig_bounds G w₀ x j).1 (specMat_eig_bounds G w₀ x j).2) (sq_nonneg _)
  have hpart2 : ∑ j ∈ univ.filter (fun j => ¬ hM.eigenvalues j < δ),
      Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤ 1 / 36 := by
    have hc : (0 : ℝ) ≤ 1 / 36 := by norm_num
    refine ((Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (hQ_small _ (not_lt.1 (mem_filter.1 hj).2) (specMat_eig_bounds G w₀ x j).2)
      (sq_nonneg _)).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (filter_subset _ univ) fun _ _ _ => mul_nonneg hc (sq_nonneg _))).trans ?_
    rw [← Finset.mul_sum, real_isHermitian_parseval_sq hM u₀]
    linarith [kerProj_e0_norm_le G w₀]
  linarith

/-- Core spectral separation lemma: every constant-free NNF De Morgan formula `F` admits a real
function `p ∈ lowDegree ℝ (Fin n) (20 * (Nat.sqrt F.leafSize + 1))` with `0 ≤ p x ≤ 1`,
`4 / 5 ≤ p x` whenever `F.eval interpretation x = true`, and `p x ≤ 1 / 5` whenever
`F.eval interpretation x = false`. -/
private theorem exists_lowDegree_sep_of_isNNF_isConstFree {n : ℕ}
    {F : Formula Boolean.signature n} (hNNF : F.IsNNF) (hCF : F.IsConstantFree) :
    ∃ p ∈ lowDegree ℝ (Fin n) (20 * (Nat.sqrt F.leafSize + 1)),
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
      (∀ x, F.eval interpretation x = true → 4 / 5 ≤ p x) ∧
      (∀ x, F.eval interpretation x = false → p x ≤ 1 / 5) := by
  have hL1 : 1 ≤ F.leafSize := isConstFree_one_le_leafSize hNNF hCF
  have hW : 0 < Real.sqrt (F.leafSize : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL1)
  obtain ⟨G, hG_flow, hG_pot⟩ := exists_spGraph_of_isNNF_isConstFree hNNF hCF
  obtain ⟨Q, hQ_deg, hQ_zero, hQ_01, hQ_small⟩ := exists_chebyshev_sep_poly hL1
  let w₀ : ℝ := 1 / (4 * Real.sqrt (F.leafSize : ℝ))
  let u₀ : Fin (G.numE + 1) → ℝ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) 1
  let p : BitString n → ℝ := fun x => dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · convert lowDegree_mono hQ_deg (sum_apply_mem_lowDegree univ
      (fun a x => ∑ b, (u₀ a * u₀ b) * (Polynomial.aeval (specMat G w₀ x) Q) a b)
      fun a _ => sum_apply_mem_lowDegree univ _ fun b _ =>
        Submodule.smul_mem _ _
          (matrix_aeval_mem_lowDegree (specMat G w₀) (specMat_mem_lowDegree G w₀) Q a b)) using 1
    funext x
    sum_ring [p, dotProduct, mulVec]
  · intro x
    set hM := specMat_isHermitian G w₀ x
    have hbounds (j) := hQ_01 _ (specMat_eig_bounds G w₀ x j).1 (specMat_eig_bounds G w₀ x j).2
    dsimp only [p]
    rw [real_isHermitian_aeval_quad hM Q u₀]
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hbounds j).1 (sq_nonneg _),
      (Finset.sum_le_sum fun j _ => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbounds j).2 (sq_nonneg _)).trans
        ((real_isHermitian_parseval_sq hM u₀).trans_le (kerProj_e0_norm_le G w₀))⟩
  · intro x hx
    obtain ⟨f, hf, hen⟩ := hG_flow x hx
    exact specQuad_true_ge G hW hQ_zero (fun t ht0 ht1 => (hQ_01 t ht0 ht1).1) hf hen
  · intro x hx
    obtain ⟨φ, hφ, hen⟩ := hG_pot x hx
    exact specQuad_false_le hL1 G (fun t ht0 ht1 => (hQ_01 t ht0 ht1).2) hQ_small hφ hen

/-- Amplified low-degree approximation for any De Morgan formula
`F : Formula Boolean.signature n`. -/
private theorem exists_mem_lowDegree_approx_formula {n : ℕ} (F : Formula Boolean.signature n)
    (r : ℕ) :
    ∃ p ∈ lowDegree ℝ (Fin n) (20 * (2 * r + 1) * (Nat.sqrt F.leafSize + 1)),
      ∀ x : BitString n,
        |p x - bitVal ℝ (F.eval interpretation x)| ≤ (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ r := by
  rcases Formula.restrict_eq_const_or_isSimplified PartialAssignment.empty F with ⟨b, hb⟩ | hH
  · refine ⟨fun _ => bitVal ℝ b, const_mem_lowDegree _ _, fun x => ?_⟩
    have hFx : F.eval interpretation x = b := by
      simpa using congrArg (·.eval interpretation x) hb
    rw [hFx, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  · set G : Formula Boolean.signature n := (F.restrict PartialAssignment.empty).nnf false
    have hG_eval (x : BitString n) : G.eval interpretation x = F.eval interpretation x := by
      simp [G]
    have hG_size : G.leafSize ≤ F.leafSize := by
      simpa only [G, Formula.leafSize_nnf, PartialAssignment.free_empty, Formula.leafSizeIn_univ]
        using Formula.leafSize_restrict_le PartialAssignment.empty F
    obtain ⟨p, hp_deg, hp_01, hp_true, hp_false⟩ :=
      exists_lowDegree_sep_of_isNNF_isConstFree
        (Formula.isNNF_nnf (F.restrict PartialAssignment.empty) false)
        (hH.isConstantFree.nnf false)
    let q : BitString n → ℝ := fun x => (majPoly r).eval (p x)
    have hq_deg : q ∈ lowDegree ℝ (Fin n) (20 * (2 * r + 1) * (Nat.sqrt F.leafSize + 1)) := by
      refine lowDegree_mono ?_ (polynomial_eval_mem_lowDegree hp_deg le_rfl)
      calc (majPoly r).natDegree * (20 * (Nat.sqrt G.leafSize + 1))
          ≤ (2 * r + 1) * (20 * (Nat.sqrt F.leafSize + 1)) :=
            Nat.mul_le_mul (natDegree_majPoly_le r)
              (Nat.mul_le_mul_left 20 (Nat.add_le_add_right (Nat.sqrt_le_sqrt hG_size) 1))
        _ = 20 * (2 * r + 1) * (Nat.sqrt F.leafSize + 1) := by ring
    have htail {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t ≤ 1 / 5) :
        (majPoly r).eval t ≤ (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ r := by
      have h4nn : 0 ≤ 4 * t * (1 - t) := mul_nonneg (by linarith) (by linarith)
      have h4t : 4 * t * (1 - t) ≤ 16 / 25 := by nlinarith only [ht5]
      exact (eval_majPoly_le_of_le_half r ht0 (by linarith)).trans
        (mul_le_mul ht5 (pow_le_pow_left₀ h4nn h4t r) (pow_nonneg h4nn _) (by norm_num))
    refine ⟨q, hq_deg, fun x => ?_⟩
    rw [← hG_eval x]
    cases hGx : G.eval interpretation x with
    | false =>
      rw [bitVal_false, sub_zero,
        abs_of_nonneg (eval_majPoly_nonneg r (hp_01 x).1 (hp_01 x).2)]
      exact htail (hp_01 x).1 (hp_false x hGx)
    | true =>
      have hsub : 1 - q x = (majPoly r).eval (1 - p x) :=
        (eq_sub_of_add_eq' (eval_majPoly_add_one_sub r (p x))).symm
      rw [bitVal_true, abs_sub_comm, hsub,
        abs_of_nonneg (eval_majPoly_nonneg r (by linarith [(hp_01 x).2])
          (by linarith [(hp_01 x).1]))]
      exact htail (by linarith [(hp_01 x).2]) (by linarith [hp_true x hGx])

/-- **Reichardt's amplified approximate-degree bound for De Morgan formulas**:
for every Boolean function `f` and every amplification parameter `r : ℕ`,
`adeg_{(1/5)(16/25)^r}(f) ≤ 20 * (2 * r + 1) * (⌊√(L(f))⌋ + 1)` [Reichardt2011], [Tal2014]. -/
theorem approxDegree_le_formulaSize {n : ℕ} (f : BooleanFunction n) (r : ℕ) :
    QueryComplexity.approxDegree ((1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ r) f ≤
      20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  obtain ⟨p, hp_deg, hp_approx⟩ := exists_mem_lowDegree_approx_formula F r
  rw [← hL]
  refine QueryComplexity.approxDegree_le_of_mem_lowDegree hp_deg fun x => ?_
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ← hF x] using hp_approx x

/-- **Reichardt's `O(√L)` approximate-degree bound for De Morgan formulas**:
every Boolean function `f` satisfies `adeg_{1/3}(f) ≤ 20 * (⌊√(L(f))⌋ + 1)` [Reichardt2011]. -/
theorem approxDegree_one_third_le_formulaSize {n : ℕ} (f : BooleanFunction n) :
    QueryComplexity.approxDegree (1 / 3) f ≤ 20 * (Nat.sqrt (formulaSize f) + 1) := by
  have hε : (1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ 0 ≤ (1 / 3 : ℝ≥0) := by
    rw [pow_zero, mul_one]
    exact_mod_cast (show (1 / 5 : ℝ) ≤ 1 / 3 by norm_num)
  exact (QueryComplexity.approxDegree_antitone hε).trans
    (by simpa using approxDegree_le_formulaSize f 0)

end SpectralSeparation

end Cslib.Circuits.Boolean
