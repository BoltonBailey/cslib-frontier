/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Crypto.Primitives.PRG.INW
public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.SpectralComposition
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Sampling
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubly-exponential spectrally-scheduled INW (`SS-INW`) fooling bounds

On a `k`-level `INW.Tower X k V` whose level-`d` (depth from root) expander satisfies the
doubly-exponential spectral schedule `λ_d ≤ (1 / 9) * N ^ (-(2 ^ (-(d + 1))))`
(`HasDoublyExpSchedule`), every permutation `ReadOnceProgram (2 ^ k) (Fin w) X` whose per-step
uniform transition matrix contracts `1^⊥` by at most `1 / 8` is fooled within spectral error
`1 / (3 √N)` on `1^⊥` (`bilinearBound_genSymMat_sub_uniSymMat_of_doublyExp`) and acceptance error
`√w / (6 √N)` (`abs_dens_eval_blocks_sub_le_of_isStepMixing`), hence `≤ 1 / 6` for every width
`w ≤ N` (`abs_dens_eval_blocks_sub_le_one_sixth_of_isStepMixing`).

Regrouping binary inputs into contiguous length-`b` blocks via `ReadOnceProgram.blocks` yields
the same `1 / 6`-fooling bound for every `b`-block `(1 / 8)`-mixing binary permutation ROBP
`ReadOnceProgram (2 ^ k * b) (Fin w) Bool`
(`abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing`) and its `Generator.Secure`
formulation (`secure_bitGenerator_of_isBlockMixing`).

## Main definitions

* `Cslib.Crypto.PRG.INW.HasDoublyExpSchedule`: doubly-exponential spectral schedule predicate on
  `INW.Tower`.
* `Cslib.Crypto.PRG.INW.uniSymMat`, `Cslib.Crypto.PRG.INW.genSymMat`,
  `Cslib.Crypto.PRG.INW.stepAvgMat`, `Cslib.Crypto.PRG.INW.uniBitMat`: uniform and generator
  transition matrices for read-once branching programs.
* `Cslib.Crypto.PRG.INW.IsBlockMixing`: `b`-block `ρ`-spectral-mixing predicate for binary ROBPs.
* `Cslib.Crypto.PRG.INW.IsBlockMixingPermRealization`, `Cslib.Crypto.PRG.INW.IsBlockMixingPermTest`:
  structured predicate and adversary class of deterministic `b`-block `ρ`-mixing permutation ROBPs.
* `Cslib.Crypto.PRG.INW.Tower.bitGenerator`: `Cslib.Crypto.PRG.Generator` concatenating the `2 ^ k`
  blocks of length `b` produced by an `INW.Tower`.

## Main results

* `Cslib.Crypto.PRG.INW.bilinearBound_genSymMat_sub_uniSymMat_of_doublyExp`: doubly-exponential
  inductive `1^⊥`-operator error bound along `INW.Tower`.
* `Cslib.Crypto.PRG.INW.abs_dens_eval_blocks_sub_le_of_isStepMixing`,
  `Cslib.Crypto.PRG.INW.abs_dens_eval_blocks_sub_le_one_sixth_of_isStepMixing`: general-alphabet
  fooling bounds for `(1 / 8)`-step-mixing permutation ROBPs.
* `Cslib.Crypto.PRG.INW.abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing`,
  `Cslib.Crypto.PRG.INW.secure_bitGenerator_of_isBlockMixing`: binary `b`-block mixing fooling
  and `Generator.Secure` bounds for arbitrary width `w ≤ N`.

## Implementation notes

* `HasDoublyExpSchedule` indexes depth `d` from the root (`d = 0` at the outermost `Tower.step`)
  so that the inductive budget `τ_d = (1 / 3) * N ^ (-(2 ^ (-(d + 1))))` satisfies
  `τ_{d+1} ^ 2 = (1 / 3) * τ_d`, leaving one-third each for the expander mixing term `λ_d`, the
  cross term `2 * (1 / 8) ^ (2 ^ k) * τ_{d+1}`, and the quadratic term `τ_{d+1} ^ 2`.
* `uniSymMat_add` and `uniSymMat_one_eq_stepAvgMat` expose the semigroup and single-step
  identities of `uniSymMat` for downstream modules such as `ShiftRegisterObstruction`.
* `IsBlockMixingPermRealization` packages the permutation, block-mixing, and deterministic-realizer
  conditions into a `Prop`-valued `structure` with named fields inside `IsBlockMixingPermTest`.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

public section

namespace Cslib.Crypto.PRG.INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.RotationMap Finset
open scoped BigOperators NNReal

/-- The doubly-exponential spectral schedule predicate at depth `d` from the root of an
`INW.Tower`: level `d` (counting `0` at the outermost step) requires expansion at most
`(1 / 9) * N ^ (-(2 ^ (-(d + 1))))`. -/
@[expose] def HasDoublyExpSchedule (X : Type) (N : ℝ) :
    ℕ → {k : ℕ} → {V : Type} → Tower X k V → Prop
  | _, _, _, .base => True
  | d, _, _, @Tower.step _ _ _ _ _ _ _ prev G =>
      HasDoublyExpSchedule X N (d + 1) prev ∧
      G.spectralExpansion ≤ (1 / 9 : ℝ) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ))))

section TransitionMatrices

variable {X : Type*} {L w : ℕ}

/-- Uniform transition matrix of `m` independent uniform letters from `X` starting at layer `t`. -/
@[expose] noncomputable def uniSymMat [Fintype X] (δ : ℕ → Fin w → X → Fin w) (t m : ℕ) :
    Fin w → Fin w → ℝ :=
  fun i j => 𝔼 u : Fin m → X, fnMat (fun s => (List.ofFn u).foldlIdx δ s t) i j

/-- Generator transition matrix of `T : Tower X k V` starting at layer `t`. -/
@[expose] noncomputable def genSymMat {X : Type} {k : ℕ} {V : Type} [Fintype V] {w : ℕ}
    (T : Tower X k V) (δ : ℕ → Fin w → X → Fin w) (t : ℕ) : Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v : V, fnMat (fun s => (List.ofFn (T.blocks v)).foldlIdx δ s t) i j

/-- Single-layer uniform transition matrix of `P : ReadOnceProgram L (Fin w) X` at layer `i`. -/
@[expose] noncomputable def stepAvgMat [Fintype X] (P : ReadOnceProgram L (Fin w) X) (i : Fin L) :
    Fin w → Fin w → ℝ :=
  fun s s' => 𝔼 x : X, fnMat (fun u => P.step i u x) s s'

private theorem bijective_foldlIdx_of_bijective {δ : ℕ → Fin w → X → Fin w}
    (hδ : ∀ t x, Function.Bijective (fun s => δ t s x)) :
    ∀ (l : List X) (t : ℕ), Function.Bijective (fun s => l.foldlIdx δ s t)
  | [], _ => Function.bijective_id
  | a :: l, t => by
    simpa only [List.foldlIdx_cons, Function.comp_def] using
      (bijective_foldlIdx_of_bijective hδ l (t + 1)).comp (hδ t a)

private theorem bijective_stepAt_of_bijective {P : ReadOnceProgram L (Fin w) X}
    (hP : ∀ (i : Fin L) (x : X), Function.Bijective (fun s => P.step i s x))
    (t : ℕ) (x : X) : Function.Bijective (fun s => P.stepAt t s x) := by
  by_cases ht : t < L
  · simpa [ReadOnceProgram.stepAt, ht] using hP ⟨t, ht⟩ x
  · simp [ReadOnceProgram.stepAt, ht]

private theorem fnMat_append (δ : ℕ → Fin w → X → Fin w) (t : ℕ)
    (l₁ l₂ : List X) (s s'' : Fin w) :
    fnMat (fun u => (l₁ ++ l₂).foldlIdx δ u t) s s'' =
      ∑ m, fnMat (fun u => l₁.foldlIdx δ u t) s m *
        fnMat (fun u => l₂.foldlIdx δ u (t + l₁.length)) m s'' := by
  simp only [fnMat, List.foldlIdx_append, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ↓reduceIte]

/-- Acceptance density of `P` under a distribution `g : S → Fin L → X` equals the bilinear pairing
of its average transition row at `P.start` with the acceptance indicator. -/
private theorem dens_eval_eq_acceptSum {S : Type*} [Fintype S]
    (P : ReadOnceProgram L (Fin w) X) (g : S → Fin L → X) :
    (dens {s : S | P.eval (g s) = true} : ℝ) =
      ∑ j, (𝔼 s : S, fnMat (fun u => (List.ofFn (g s)).foldlIdx P.stepAt u 0) P.start j) *
        (if P.accept j = true then (1 : ℝ) else 0) := by
  rw [← Fintype.expect_boole]
  simp only [expect_mul, ← expect_sum_comm, fnMat, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte, ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]

section FintypeAlphabet

variable [Fintype X]

/-- Semigroup law for uniform symbol transition matrices: `uniSymMat δ t (a + b)` equals the
matrix product of the `a`-letter block at `t` and the `b`-letter block at `t + a`. -/
theorem uniSymMat_add (δ : ℕ → Fin w → X → Fin w) (t a b : ℕ) :
    uniSymMat δ t (a + b) = matMul (uniSymMat δ t a) (uniSymMat δ (t + a) b) := by
  funext s s''
  rw [uniSymMat, ← Fintype.expect_equiv (Fin.appendEquiv a b)
    (fun p => fnMat (fun u => (List.ofFn (Fin.append p.1 p.2)).foldlIdx δ u t) s s'') _
    (fun _ => rfl), Fintype.expect_prod_type]
  simp_rw [List.ofFn_fin_append, fnMat_append, List.length_ofFn, expect_sum_comm,
    ← mul_expect, ← expect_mul]
  rfl

private theorem isDoublyStochastic_uniSymMat [Nonempty X] {δ : ℕ → Fin w → X → Fin w}
    (hδ : ∀ t x, Function.Bijective (fun s => δ t s x)) (t m : ℕ) :
    IsDoublyStochastic (uniSymMat δ t m) :=
  isDoublyStochastic_expectMat (fun u =>
    isDoublyStochastic_fnMat (bijective_foldlIdx_of_bijective hδ (List.ofFn u) t))

/-- A single-step uniform transition matrix at an in-bounds layer `t < L` coincides with
`stepAvgMat P ⟨t, ht⟩`. -/
theorem uniSymMat_one_eq_stepAvgMat (P : ReadOnceProgram L (Fin w) X) {t : ℕ} (ht : t < L) :
    uniSymMat P.stepAt t 1 = stepAvgMat P ⟨t, ht⟩ := by
  funext s s'
  refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) X) _ _ fun u => ?_
  simp [fnMat, List.ofFn_succ, ReadOnceProgram.stepAt, ht]

private theorem bilinearBound_uniSymMat_pow_two [Nonempty X] (P : ReadOnceProgram L (Fin w) X)
    (hperm : ∀ (i : Fin L) (x : X), Function.Bijective (fun s => P.step i s x))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmix : ∀ i : Fin L, BilinearBoundOnZeroSum (stepAvgMat P i) ρ) :
    ∀ (k t : ℕ), t + 2 ^ k ≤ L →
      BilinearBoundOnZeroSum (uniSymMat P.stepAt t (2 ^ k)) (ρ ^ (2 ^ k))
  | 0, t, ht => by
    have ht' : t < L := by omega
    simpa only [pow_zero, pow_one, uniSymMat_one_eq_stepAvgMat P ht'] using hmix ⟨t, ht'⟩
  | k + 1, t, ht => by
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    rw [hsplit] at ht ⊢
    rw [uniSymMat_add, pow_add]
    exact bilinearBoundOnZeroSum_matMul (pow_nonneg hρ _) (pow_nonneg hρ _)
      (preservesLeftZeroSum_of_isDoublyStochastic
        (isDoublyStochastic_uniSymMat (bijective_stepAt_of_bijective hperm) t (2 ^ k)))
      (bilinearBound_uniSymMat_pow_two P hperm hρ hmix k t
        ((Nat.add_le_add_left (Nat.le_add_right _ _) t).trans ht))
      (bilinearBound_uniSymMat_pow_two P hperm hρ hmix k (t + 2 ^ k) (by rwa [Nat.add_assoc]))

end FintypeAlphabet

end TransitionMatrices

private theorem genSymMat_base {X : Type} [Fintype X] {w : ℕ}
    (δ : ℕ → Fin w → X → Fin w) (t : ℕ) :
    genSymMat (Tower.base : Tower X 0 X) δ t = uniSymMat δ t (2 ^ 0) := by
  funext s s'
  exact Fintype.expect_equiv (Equiv.funUnique (Fin 1) X).symm _ _ fun x => by
    simp only [show (Tower.base : Tower X 0 X).blocks x = (Equiv.funUnique (Fin 1) X).symm x from
      funext (Tower.blocks_base x)]

section DoublyExpInduction

/-- Key arithmetic step of the doubly-exponential schedule: for `r ≥ 1`, `N ≥ 1`, and
`N ^ (2 ^ (-(d + r + 2))) < 2`, we have `6 * (1 / 8) ^ (2 ^ r) ≤ N ^ (-(2 ^ (-(d + 2))))`. -/
private theorem doublyExp_cross_bound {N : ℝ} (hN : 1 ≤ N) {d r : ℕ} (hr : 1 ≤ r)
    (hsmall : N ^ ((2 : ℝ) ^ (-(d + r + 2 : ℤ))) < 2) :
    6 * ((1 / 8 : ℝ) ^ (2 ^ r)) ≤ N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ)))) := by
  have hinv : (1 / 2 : ℝ) ^ (2 ^ r) < N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ)))) := by
    rw [Real.rpow_neg (by linarith), one_div, inv_pow]
    refine inv_strictAnti₀ (by positivity) ?_
    rw [show (2 : ℝ) ^ (-(d + 2 : ℤ)) = (2 : ℝ) ^ (-(d + r + 2 : ℤ)) * (2 ^ r : ℕ) by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
        show -(d + r + 2 : ℤ) + r = -(d + 2 : ℤ) by omega],
      Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_lt_pow_left₀ hsmall (by positivity) (by positivity)
  have h4 : (1 / 4 : ℝ) ^ (2 ^ r) ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by simpa using Nat.pow_le_pow_right two_pos hr)
  rw [show (1 / 8 : ℝ) = 1 / 4 * (1 / 2) by norm_num, mul_pow]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 ^ r),
    Real.rpow_nonneg (by linarith : 0 ≤ N) (-((2 : ℝ) ^ (-(d + 2 : ℤ))))]

/-- Algebraic budget step of the doubly-exponential schedule: each of the three error terms
`λ_d`, `2 * (1 / 8) ^ (2 ^ k) * τ_{d+1}`, and `τ_{d+1} ^ 2` contributes at most `τ_d / 3`. -/
private theorem doublyExp_budget_step {N lam : ℝ} (hN : 1 ≤ N) {d k : ℕ} (hk : 1 ≤ k)
    (hsmall : N ^ ((2 : ℝ) ^ (-((d : ℤ) + ((k + 1 : ℕ) : ℤ) + 1))) < 2)
    (hlam : lam ≤ (1 / 9 : ℝ) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ))))) :
    lam + 2 * (1 / 8 : ℝ) ^ (2 ^ k) * ((1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-((d + 1) + 1 : ℤ))))) +
        ((1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-((d + 1) + 1 : ℤ))))) ^ 2 ≤
      (1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := by
  rw [show (-((d + 1) + 1 : ℤ)) = -(d + 2 : ℤ) by omega]
  set p : ℝ := N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ))))
  set q : ℝ := N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ))))
  have hp_sq : p * p = q := by
    rw [← Real.rpow_add (by linarith), ← neg_add, ← two_mul, mul_comm, ← zpow_add_one₀ two_ne_zero,
      show -(d + 2 : ℤ) + 1 = -(d + 1 : ℤ) by omega]
  have hcross : 6 * (1 / 8 : ℝ) ^ (2 ^ k) ≤ p :=
    doublyExp_cross_bound hN hk
      ((show -((d : ℤ) + k + 2) = -((d : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) by omega) ▸ hsmall)
  nlinarith [show (0 : ℝ) ≤ p by positivity]

variable {X : Type} [hFX₀ : Fintype X] [Nonempty X]

/-- **Doubly-exponential `1^⊥`-spectral induction on `INW.Tower`**:
under `HasDoublyExpSchedule X N d T` with `N ^ (2 ^ (-(d + k + 1))) < 2`, every `(1 / 8)`-mixing
permutation program on `2 ^ k` symbols has `1^⊥`-operator error at most
`(1 / 3) * N ^ (-(2 ^ (-(d + 1))))` (and `0` at `k = 0`). -/
theorem bilinearBound_genSymMat_sub_uniSymMat_of_doublyExp {L w : ℕ}
    (P : ReadOnceProgram L (Fin w) X)
    (hperm : ∀ (i : Fin L) (x : X), Function.Bijective (fun s => P.step i s x))
    (hmix : ∀ i : Fin L, BilinearBoundOnZeroSum (stepAvgMat P i) (1 / 8))
    {N : ℝ} (hN : 1 ≤ N) :
    ∀ {k : ℕ} {V : Type} [Fintype V] (T : Tower X k V) (d t : ℕ),
      t + 2 ^ k ≤ L →
      N ^ ((2 : ℝ) ^ (-(d + k + 1 : ℤ))) < 2 →
      HasDoublyExpSchedule X N d T →
      BilinearBoundOnZeroSum (matSub (genSymMat T P.stepAt t) (uniSymMat P.stepAt t (2 ^ k)))
        (if k = 0 then 0 else (1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ))))) := by
  intro k V hFV T
  revert hFV
  induction T with
  | base =>
    intro hFX d t _ _ _
    obtain rfl := Subsingleton.elim hFX hFX₀
    simp only [↓reduceIte, genSymMat_base]
    rw [show matSub (uniSymMat P.stepAt t (2 ^ 0)) (uniSymMat P.stepAt t (2 ^ 0)) = fun _ _ => 0
      from funext fun _ => funext fun _ => sub_self _]
    exact bilinearBoundOnZeroSum_zero
  | @step k V D hFV hFD hND prev G ih =>
    intro hFVD d t ht hsmall ⟨hsched_prev, hG⟩
    obtain rfl := Subsingleton.elim hFVD (instFintypeProd V D)
    have : Nonempty V := prev.nonempty_seed
    have hsmall_prev : N ^ ((2 : ℝ) ^ (-(((d + 1 : ℕ) : ℤ) + k + 1))) < 2 :=
      (show -(((d + 1 : ℕ) : ℤ) + k + 1) = -((d : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) by omega) ▸ hsmall
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    rw [h2k] at ht
    have ht1 : t + 2 ^ k ≤ L := (Nat.add_le_add_left (Nat.le_add_right _ _) t).trans ht
    have ht2 : t + 2 ^ k + 2 ^ k ≤ L := by rwa [Nat.add_assoc]
    let f : V → Fin w → Fin w := fun v s => (List.ofFn (prev.blocks v)).foldlIdx P.stepAt s t
    let g : V → Fin w → Fin w := fun v s =>
      (List.ofFn (prev.blocks v)).foldlIdx P.stepAt s (t + 2 ^ k)
    have hgen_eq : genSymMat (prev.step G) P.stepAt t =
        inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v)) := by
      funext s s''
      simp only [genSymMat, inwStepMat, Fintype.expect_prod_type, Tower.ofFn_blocks_step,
        fnMat_append, List.length_ofFn, f, g]
    have hbij := bijective_stepAt_of_bijective hperm
    have hrec := bilinearBound_inwStepMat_sub_target_perm G f g
      (fun _ => bijective_foldlIdx_of_bijective hbij _ _)
      (fun _ => bijective_foldlIdx_of_bijective hbij _ _)
      (uniSymMat P.stepAt t (2 ^ k)) (uniSymMat P.stepAt (t + 2 ^ k) (2 ^ k))
      (isDoublyStochastic_uniSymMat hbij t (2 ^ k)) (by positivity) (by split_ifs <;> positivity)
      (bilinearBound_uniSymMat_pow_two P hperm (by norm_num) hmix k t ht1)
      (bilinearBound_uniSymMat_pow_two P hperm (by norm_num) hmix k (t + 2 ^ k) ht2)
      (ih (d + 1) t ht1 hsmall_prev hsched_prev)
      (ih (d + 1) (t + 2 ^ k) ht2 hsmall_prev hsched_prev)
    rw [hgen_eq, h2k, uniSymMat_add]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine bilinearBoundOnZeroSum_mono ?_ hrec
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ N) (-((2 : ℝ) ^ (-(d + 1 : ℤ))))]
    · simp only [hk0, ↓reduceIte]
      exact doublyExp_budget_step hN (Nat.one_le_iff_ne_zero.mpr hk0) hsmall hG

/-- **Doubly-exponential spectrally-scheduled INW fooling bound (general alphabet `X`)**:
for every `k`, `N ≥ 1` with `N ^ (2 ^ (-(k + 1))) < 2`, every tower `T : Tower X k V`
satisfying `HasDoublyExpSchedule X N 0 T`, and every `(1 / 8)`-step-mixing permutation program
`P : ReadOnceProgram (2 ^ k) (Fin w) X`, `T.blocks` fools `P` within `√w / (6 √N)`. -/
theorem abs_dens_eval_blocks_sub_le_of_isStepMixing {k w : ℕ} {V : Type} [Fintype V]
    (T : Tower X k V) {N : ℝ} (hN : 1 ≤ N)
    (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule X N 0 T)
    (P : ReadOnceProgram (2 ^ k) (Fin w) X)
    (hperm : ∀ (i : Fin (2 ^ k)) (x : X), Function.Bijective (fun s => P.step i s x))
    (hmix : ∀ i : Fin (2 ^ k), BilinearBoundOnZeroSum (stepAvgMat P i) (1 / 8)) :
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤
      Real.sqrt w / (6 * Real.sqrt N) := by
  have : Nonempty V := T.nonempty_seed
  have hbij := bijective_stepAt_of_bijective hperm
  have hbd_root : BilinearBoundOnZeroSum (matSub (genSymMat T P.stepAt 0)
      (uniSymMat P.stepAt 0 (2 ^ k))) (1 / (3 * Real.sqrt N)) := by
    refine bilinearBoundOnZeroSum_mono ?_
      (bilinearBound_genSymMat_sub_uniSymMat_of_doublyExp P hperm hmix hN T 0 0
        (by simp) (by simpa using hsmall) hsched)
    split_ifs
    · positivity
    · rw [show N ^ (-((2 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)))) = (Real.sqrt N)⁻¹ by
        rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
        norm_num]
      field_simp
      exact le_rfl
  have hconv := abs_acceptProb_sub_le_of_bilinearBound (by positivity)
    (isDoublyStochastic_expectMat fun _ =>
      isDoublyStochastic_fnMat (bijective_foldlIdx_of_bijective hbij _ _))
    (isDoublyStochastic_uniSymMat hbij 0 (2 ^ k)) hbd_root P.start P.accept
  rw [dens_eval_eq_acceptSum P T.blocks, dens_eval_eq_acceptSum P (fun u => u), ← sum_sub_distrib]
  simp_rw [← sub_mul]
  exact hconv.trans_eq (by ring)

/-- Width-`≤ N` `(1 / 6)`-fooling corollary of `abs_dens_eval_blocks_sub_le_of_isStepMixing`. -/
theorem abs_dens_eval_blocks_sub_le_one_sixth_of_isStepMixing {k w : ℕ} {V : Type} [Fintype V]
    (T : Tower X k V) {N : ℝ} (hN : 1 ≤ N)
    (hw : (w : ℝ) ≤ N)
    (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule X N 0 T)
    (P : ReadOnceProgram (2 ^ k) (Fin w) X)
    (hperm : ∀ (i : Fin (2 ^ k)) (x : X), Function.Bijective (fun s => P.step i s x))
    (hmix : ∀ i : Fin (2 ^ k), BilinearBoundOnZeroSum (stepAvgMat P i) (1 / 8)) :
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤ (1 : ℝ) / 6 := by
  have hNsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  exact (abs_dens_eval_blocks_sub_le_of_isStepMixing T hN hsmall hsched P hperm hmix).trans <|
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hw) (by positivity)).trans_eq (by field_simp)

end DoublyExpInduction

section BinaryBlockMixing

variable {b k w : ℕ}

/-- Uniform `m`-bit transition matrix of a binary transition function `δ` starting at layer `t`. -/
@[expose] noncomputable def uniBitMat (δ : ℕ → Fin w → Bool → Fin w) (t m : ℕ) :
    Fin w → Fin w → ℝ :=
  uniSymMat δ t m

section BlockMixingPredicate

variable {L : ℕ} (P : ReadOnceProgram L (Fin w) Bool) (b : ℕ) (ρ : ℝ)

/-- A binary read-once branching program `P : ReadOnceProgram L (Fin w) Bool` is `b`-block
`ρ`-spectrally-mixing if every contiguous `b`-bit block `[j * b, (j + 1) * b)` has uniform
transition matrix contracting `1^⊥` by at most `ρ`. -/
@[expose] def IsBlockMixing : Prop :=
  ∀ j : ℕ, (j + 1) * b ≤ L → BilinearBoundOnZeroSum (uniBitMat P.stepAt (j * b) b) ρ

/-- Predicate stating that `P` is a `b`-block `ρ`-spectrally-mixing binary permutation ROBP
realizing the deterministic adversary `adversary`. -/
structure IsBlockMixingPermRealization (adversary : Adversary (BitString L)) : Prop where
  /-- Every step of `P` acts as a bijection on states. -/
  isPermutation : P.IsPermutation
  /-- Every contiguous `b`-bit block contracts `1^⊥` by at most `ρ`. -/
  isBlockMixing : IsBlockMixing P b ρ
  /-- `adversary` is the deterministic evaluation of `P`. -/
  adversary_eq : adversary = fun x => PMF.pure (P.eval x)

end BlockMixingPredicate

/-- Adversary class of deterministic `b`-block `ρ`-spectrally-mixing width-`w` permutation
read-once branching programs on `BitString L`. -/
@[expose] def IsBlockMixingPermTest {L : ℕ} (w b : ℕ) (ρ : ℝ)
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ P : ReadOnceProgram L (Fin w) Bool, IsBlockMixingPermRealization P b ρ adversary

/-- `Cslib.Crypto.PRG.Generator` wrapper concatenating the `2 ^ k` length-`b` blocks of
`T : Tower (BitString b) k V` into a `BitString (2 ^ k * b)`. -/
def Tower.bitGenerator {V : Type} (T : Tower (BitString b) k V) :
    Generator V (BitString (2 ^ k * b)) :=
  ⟨fun v => blocksEquiv.symm (T.blocks v)⟩

@[simp] theorem Tower.bitGenerator_apply {V : Type} (T : Tower (BitString b) k V) (v : V) :
    T.bitGenerator v = blocksEquiv.symm (T.blocks v) := by
  rfl

/-- **Binary `b`-block mixing permutation ROBP fooling theorem**:
for any `b`-block `(1 / 8)`-mixing permutation ROBP `P : ReadOnceProgram (2 ^ k * b) (Fin w) Bool`
of arbitrary width `w ≤ N`, any doubly-exponential INW tower `T : Tower (BitString b) k V`
`1 / 6`-fools `P` (via `blocksEquiv.symm ∘ T.blocks`). -/
theorem abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing
    {V : Type} [Fintype V] (T : Tower (BitString b) k V) {N : ℝ} (hN : 1 ≤ N)
    (hw : (w : ℝ) ≤ N) (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule (BitString b) N 0 T)
    (P : ReadOnceProgram (2 ^ k * b) (Fin w) Bool)
    (hperm : P.IsPermutation) (hmix : IsBlockMixing P b (1 / 8)) :
    |(dens {v : V | P.eval (blocksEquiv.symm (T.blocks v)) = true} : ℝ) -
        dens {u : BitString (2 ^ k * b) | P.eval u = true}| ≤ (1 : ℝ) / 6 := by
  have hmain := abs_dens_eval_blocks_sub_le_one_sixth_of_isStepMixing T hN hw hsmall hsched
    P.blocks
    (fun i y => bijective_foldlIdx_of_bijective (bijective_stepAt_of_bijective hperm)
      (List.ofFn y) (b * i))
    (fun i => by
      have hmat : stepAvgMat P.blocks i = uniBitMat P.stepAt (i.val * b) b := by
        funext _ _
        simp only [stepAvgMat, uniBitMat, uniSymMat, ReadOnceProgram.blocks, Nat.mul_comm b i.val]
      exact hmat ▸ hmix i.val (Nat.mul_le_mul_right b i.isLt))
  have h2 : (dens {u : Fin (2 ^ k) → BitString b | P.blocks.eval u = true} : ℝ) =
      dens {u : BitString (2 ^ k * b) | P.eval u = true} := by
    rw [← Fintype.expect_boole, ← Fintype.expect_boole]
    exact Fintype.expect_equiv blocksEquiv.symm _ _ fun _ => by
      simp only [ReadOnceProgram.eval_blocks]
  rw [← h2]
  simpa only [ReadOnceProgram.eval_blocks] using hmain

/-- `Generator.Secure` formulation of `abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing`.
-/
theorem secure_bitGenerator_of_isBlockMixing
    {V : Type} [Fintype V] [Nonempty V] (T : Tower (BitString b) k V) {N : ℝ}
    (hN : 1 ≤ N) (hw : (w : ℝ) ≤ N) (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule (BitString b) N 0 T) :
    T.bitGenerator.Secure (IsBlockMixingPermTest w b (1 / 8)) ((1 : ℝ≥0) / 6) := by
  rintro _ ⟨P, hP⟩
  rw [hP.adversary_eq, Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  simpa [Tower.bitGenerator_apply] using
    abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing T hN hw hsmall hsched P
      hP.isPermutation hP.isBlockMixing

end BinaryBlockMixing

end Cslib.Crypto.PRG.INW
