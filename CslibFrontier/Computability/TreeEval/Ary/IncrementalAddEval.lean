/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.TreeEval.Ary.CookMertz
public import CslibFrontier.Computability.TreeEval.Ary.Packed
public import CslibFrontier.Computability.TreeEval.CatalyticRegisterStep
public import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incremental Lagrange `AddEval` with minimal 2-field stack and global `returning` bit

In `Cslib.TreeEval.Ary.CookMertz` and `Cslib.TreeEval.CatalyticRegisterStep`, each interpolation
round scales child registers by a unit `u`, evaluates all `d` children with `+1`, updates the
target register, and then performs an explicit undo pass (`-1` calls and `u⁻¹` rescaling), yielding
a `2 * d * m` branching factor and 5-field `SignFrame` entries (`round`, `child`, `undo`, `neg`,
`target`).

This module formalizes four improvements on `Cslib.TreeEval.Ary.Tree` ([CookMertz2024],
[Goldreich2024TreeEval], [Williams2025]):

1. **Characteristic-free `m`-point Lagrange unmasking at `1` and in-place telescoping**:
   * Along any `m` distinct nodes `z : Fin m ↪ K` avoiding `1` (`∀ s, z s ≠ 1`) with `z 0 = 0`,
     weighting the affine line `t ↦ (1 - t) • τ + t • x` by `lagrangeOneWeight z s` unmasks any
     polynomial of total degree `< m` (`sum_lagrangeOneWeight_eval`), any low-degree extension
     (`sum_lagrangeOneWeight_lowDegreeExtension`), packed gate extensions
     (`sum_lagrangeOneWeight_gateExtension`), and multilinear gate extensions
     (`sum_lagrangeOneWeight_gatePoly`).
   * `telescope_step` transitions each child register directly from `(1 - z s) τ + z s v` to
     `(1 - nextPt z s) τ + nextPt z s v` via one scaling (`stepScale`) and one recursive call
     (`stepCoeff`), wrapping back to `0` at `s = m - 1` to restore catalytic registers verbatim
     without an undo pass.
   * `incCallsPerChild_eq_iff` and `incCallsPerChild_one_ne` prove the sharp endpoint condition:
     for `m ≥ 2`, an incremental sweep makes `m` calls per child iff `0 ∈ {z 0, z (m - 1)}`,
     whereas at `m = 1` it makes `0` or `2` calls (never `1`).
2. **Minimal 2-field stack (`MinFrame m d`) and single global `returning` bit**:
   * Storing only `(step : Fin m, slot : Fin d)` per frame (`m * d` states,
     `card_minFrame_le_pow_clog`) plus one global `returning : Bool` bit eliminates `undo`,
     `neg`/`coeff`, and `target` from stack frames; `curTarget` and `curCoeff` are reconstructed
     directly from the stack.
   * `clog_lt_clog_succ_iff_isPow2` shows why removing the sentinel value `slot = d` from frames
     is essential: `d + 1` slot values overflow `⌈log₂ d⌉` bits if and only if `d = 2 ^ e`.
3. **Unconditional clocked incremental controller and exact `2 ^ H` step-count speedup**:
   * `incStep` is computable and evaluates any `T : Ary.Tree d b H` unconditionally in exact step
     count `incSteps d m H` (`runInc_root_eq`, `runInc_embed_eq`, `runInc_gateExtension_eq`),
     keeping `stack.length ≤ H` at every intermediate clock (`stack_length_runInc_le`).
   * `incSteps_closed_form` and `compressedSteps_eq_incSteps_scale` certify the exact branching
     reduction from `2 * d * m` to `d * m` (`2 ^ (H + 1)`-scaled closed form).
4. **Full-bank binary-catalytic extraction (`GaloisField 2 k`) and `CleanIncState` encoding
   bounds**:
   * `galoisFieldIncNodes` (noncomputable, via classical finiteness choices) produces `m` distinct
     nodes in `(GaloisField 2 k) \ {1}` with `z 0 = 0` for every `0 < m ≤ 2 ^ k - 1`, and
     `runBinaryCatalyticIncCoord_eq` restores raw binary catalytic tapes bit-for-bit.
   * `cleanIncSpaceBound` gives an explicit `enc_structure` bit-length upper bound on the abstract
     controller record `CleanIncState` at stack depth `≤ H` (`length_encCleanIncState_runInc_le`),
     strictly below the `cleanSignSpaceBound` upper-bound formula for every `(d, m, k, H)`
     (`cleanIncSpaceBound_lt_cleanSignSpaceBound`) and below `(d + 1) * r * k` catalytic bank bits
     at explicit parameter thresholds (`cleanIncSpaceBound_lt_catalyticBankBits`).

## Scope

These theorems establish characteristic-free algebraic Lagrange unmasking, deterministic clocked
execution of the abstract stack controller `incStep`, exact bit-for-bit restoration of
`BinaryCatalyticBuf` under `runBinaryCatalyticIncCoord`, and `Turing.MultiTapeTM` `enc_structure`
bit-length upper bounds (`encCleanIncState`, `cleanIncSpaceBound`) on the abstract controller
record `CleanIncState`.

This module proves no `Turing.MultiTapeTM` machine construction, transition-table lowering, or
Turing-machine space-complexity certificate (`CSPACE` / `CL`), and `cleanIncSpaceBound` is not a
total clean-workspace bound for executing `incStep` on a `MultiTapeTM`. In particular:

* `CleanIncState` records only `(stack, returning, cleanAcc)`. It omits the ambient root parameters
  `c₀ : K` and `t₀ : Fin (d + 1)` of `incStep` (used by `curTarget` and `curCoeff`), the readout
  coordinate `coord : Fin r`, and the 2-pass phase bit of `runBinaryCatalyticIncCoord`. Accordingly,
  `cleanIncSpaceBound_lt_cleanSignSpaceBound` compares only the two `enc_structure` upper-bound
  formulas and is asymmetric in modeled state: `CatalyticRegisterStep.CleanSignState` stores
  `mode : SignMode d` (`neg : Bool` and `target : Fin (d + 1)` for `c₀ ∈ {±1}`), whereas
  `CleanIncState` omits `(c₀, t₀)` (while `length_encCleanIncState_runInc_le` quantifies over
  arbitrary `c₀ : K`).
* Atomic `incStep` and `CleanIncState` omit all transient per-step scratch required to implement a
  step on a `MultiTapeTM`: evaluating `Ary.Packed.gateExtension` over `Fin (d * r) → H_alph` (a
  naive grid counter takes `d * r * log₂ |H_alph|` bits), `GaloisField 2 k` field arithmetic,
  `lagrangeOneWeight`, `curTarget`, `curCoeff`, `stepScale`, and oracle reads `T.nodeAt`.
* `galoisFieldIncNodes` is `noncomputable` (using `Classical.decEq`, `Fintype.ofFinite`, and
  `Fintype.equivFin`), and `runBinaryCatalyticIncCoord` is `noncomputable` (via
  `Ary.Packed.gateExtension`). Constructive finite-field representations and machine lowering remain
  separate steps.

## Main definitions

* `Cslib.TreeEval.Ary.Incremental.lagrangeOneWeight`, `nextPt`, `stepScale`, `stepCoeff`,
  `incCallsPerChild`: computable Lagrange-at-`1` weights and incremental telescoping schedule.
* `Cslib.TreeEval.Ary.Incremental.incProc`: recursive incremental `AddEval` specification.
* `Cslib.TreeEval.Ary.Incremental.MinFrame`, `MinCfg`, `incStep`, `incSteps`: minimal 2-field
  stack + 1-returning-bit clocked controller and exact step count.
* `Cslib.TreeEval.Ary.Incremental.galoisFieldIncNodes`, `runBinaryCatalyticIncCoord`,
  `CleanIncState`, `encCleanIncState`, `cleanIncSpaceBound`: noncomputable binary-catalytic
  realization and `enc_structure` bit-length encoding of the abstract controller record
  `CleanIncState`.

## Main results

* `Cslib.TreeEval.Ary.Incremental.sum_lagrangeOneWeight_eval`, `telescope_step`,
  `incCallsPerChild_eq_iff`, `incCallsPerChild_one_ne`: unmasking, telescoping, and sharp
  call-count characterization.
* `Cslib.TreeEval.Ary.Incremental.incProc_eq`, `runInc_root_eq`, `runInc_embed_eq`,
  `runInc_gateExtension_eq`: unconditional exact recovery and verbatim catalytic restoration.
* `Cslib.TreeEval.Ary.Incremental.incSteps_closed_form`, `compressedSteps_eq_incSteps_scale`,
  `stack_length_runInc_le`, `clog_lt_clog_succ_iff_isPow2`: exact step count, exponential speedup,
  stack-height invariant, and power-of-2 bit-width overflow characterization.
* `Cslib.TreeEval.Ary.Incremental.runBinaryCatalyticIncCoord_eq`,
  `length_encCleanIncState_runInc_le`, `cleanIncSpaceBound_lt_cleanSignSpaceBound`,
  `cleanIncSpaceBound_lt_catalyticBankBits`: bit-exact binary catalytic extraction and
  `encCleanIncState` bit-length upper bounds on `CleanIncState`.
-/

public section

open Cslib.ForMathlib.FiniteField (eval_eval₂_line natDegree_eval₂_line_le)

namespace Cslib.TreeEval.Ary.Incremental

open Finset MvPolynomial

/-! ### Section 1: Lagrange unmasking at `1`, telescoping, and endpoint call count -/

section Telescoping

variable {K : Type*} [Field K] {d b r m : ℕ}

/-- Computable Lagrange weight evaluating the `s`-th basis polynomial for `z` at `1`. -/
@[expose] def lagrangeOneWeight (z : Fin m ↪ K) (s : Fin m) : K :=
  ∏ j ∈ univ.erase s, (1 - z j) / (z s - z j)

/-- `lagrangeOneWeight z s` equals `(Lagrange.basis univ z s).eval 1`. -/
theorem lagrangeOneWeight_eq_eval_basis (z : Fin m ↪ K) (s : Fin m) :
    lagrangeOneWeight z s = (Lagrange.basis (univ : Finset (Fin m)) z s).eval 1 := by
  rw [lagrangeOneWeight, Lagrange.eval_basis]

/-- Every Lagrange weight at `1` is nonzero when all interpolation nodes avoid `1`. -/
theorem lagrangeOneWeight_ne_zero (z : Fin m ↪ K) (hz1 : ∀ s, z s ≠ 1) (s : Fin m) :
    lagrangeOneWeight z s ≠ 0 := by
  rw [lagrangeOneWeight_eq_eval_basis]
  exact Lagrange.eval_basis_ne_zero (fun a _ b _ h => z.injective h) (mem_univ s)
    (fun j _ _ => (hz1 j).symm)

/-- For `m > 0`, the Lagrange weights at `1` sum to `1`. -/
theorem sum_lagrangeOneWeight_eq_one (hm : 0 < m) (z : Fin m ↪ K) :
    ∑ s : Fin m, lagrangeOneWeight z s = 1 := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  simp only [lagrangeOneWeight_eq_eval_basis]
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis (fun a _ b _ h => z.injective h) hne,
    Polynomial.eval_one]

/-- **Characteristic-free `m`-point Lagrange unmasking at `1`** along `t ↦ (1 - t) τ + t x`. -/
theorem sum_lagrangeOneWeight_eval {σ : Type*} (z : Fin m ↪ K) {p : MvPolynomial σ K}
    (hp : p.totalDegree < m) (τ x : σ → K) :
    ∑ s : Fin m, lagrangeOneWeight z s *
      MvPolynomial.eval (fun i => (1 - z s) * τ i + z s * x i) p = MvPolynomial.eval x p := by
  set g := p.eval₂ Polynomial.C
    (fun i => Polynomial.C (x i - τ i) * Polynomial.X + Polynomial.C (τ i))
  have hg (t : K) : g.eval t = MvPolynomial.eval (fun i => (1 - t) * τ i + t * x i) p :=
    (eval_eval₂_line p _ τ t).trans <|
      congrArg (fun f => MvPolynomial.eval f p) (funext fun i => by ring)
  have hdeg : g.degree < (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt <|
      WithBot.coe_lt_coe.mpr ((natDegree_eval₂_line_le p _ τ).trans_lt hp)
  have h1 := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := univ) (v := z)
    (fun a _ b _ h => z.injective h) hdeg 1
  rw [hg 1, show (fun i => (1 - (1 : K)) * τ i + 1 * x i) = x from funext fun i => by ring] at h1
  exact (sum_congr rfl fun s _ => by rw [lagrangeOneWeight_eq_eval_basis, hg]).trans h1.symm

/-- `m`-point Lagrange unmasking at `1` for any low-degree extension over grid `H ^ n`. -/
theorem sum_lagrangeOneWeight_lowDegreeExtension {H : Type*} [Fintype H] [DecidableEq H]
    {n : ℕ} (z : Fin m ↪ K) (emb : H ↪ K) (f : (Fin n → H) → K)
    (hD : n * (Fintype.card H - 1) < m) (τ : Fin n → K) (a : Fin n → H) :
    ∑ s : Fin m, lagrangeOneWeight z s *
      Code.lowDegreeExtension emb f (fun i => (1 - z s) * τ i + z s * emb (a i)) = f a := by
  obtain ⟨P, hPdeg, hPeval⟩ :=
    Code.mem_reedMuller.mp (Code.lowDegreeExtension_mem_reedMuller emb f)
  have h1 (s : Fin m) :
      Code.lowDegreeExtension emb f (fun i => (1 - z s) * τ i + z s * emb (a i)) =
        MvPolynomial.eval (fun i => (1 - z s) * τ i + z s * emb (a i)) P :=
    congrFun hPeval.symm _
  have h0 : MvPolynomial.eval (fun i => emb (a i)) P =
      Code.lowDegreeExtension emb f (fun i => emb (a i)) :=
    congrFun hPeval _
  simp only [h1]
  rw [sum_lagrangeOneWeight_eval z (hPdeg.trans_lt hD), h0, Code.lowDegreeExtension_apply_embed]

/-- `m`-point Lagrange unmasking at `1` for packed Cook–Mertz gate extensions. -/
theorem sum_lagrangeOneWeight_gateExtension {H : Type*} [Fintype H] [DecidableEq H]
    (z : Fin m ↪ K) (emb : H ↪ K) (encode : (Fin b → Bool) → Fin r → H)
    (decode : (Fin r → H) → Fin b → Bool) (hdecode : Function.LeftInverse decode encode)
    (hD : d * r * (Fintype.card H - 1) < m)
    (f : Ary.Gate d b) (v : Fin d → Fin b → Bool) (τ : Fin d → Fin r → K) (i : Fin r) :
    ∑ s : Fin m, lagrangeOneWeight z s *
      Ary.Packed.gateExtension emb encode decode f
        (fun j k => (1 - z s) * τ j k + z s * emb (encode (v j) k)) i =
      emb (encode (f v) i) := by
  have hsum := sum_lagrangeOneWeight_lowDegreeExtension z emb
    (fun w : Fin (d * r) → H =>
      emb (encode (f fun j => decode (Cslib.BitString.blocksEquiv w j)) i))
    hD (Cslib.BitString.blocksEquiv.symm τ)
    (Cslib.BitString.blocksEquiv.symm fun j => encode (v j))
  change (∑ s : Fin m, lagrangeOneWeight z s *
    Code.lowDegreeExtension emb
      (fun w => emb (encode (f fun j => decode (Cslib.BitString.blocksEquiv w j)) i))
      (fun p => (1 - z s) * Cslib.BitString.blocksEquiv.symm τ p +
        z s * emb (Cslib.BitString.blocksEquiv.symm (fun j => encode (v j)) p))) = _
  rw [hsum]
  simp only [Equiv.apply_symm_apply]
  exact congrArg (fun w => emb (encode (f w) i)) (funext fun j => hdecode (v j))

/-- `m`-point Lagrange unmasking at `1` for 1-bit multilinear gate extensions (`d * b < m`). -/
theorem sum_lagrangeOneWeight_gatePoly (z : Fin m ↪ K) (hD : d * b < m)
    (f : Ary.Gate d b) (v : Fin d → Fin b → Bool) (τ : Fin d → Fin b → K) (i : Fin b) :
    ∑ s : Fin m, lagrangeOneWeight z s *
      MvPolynomial.eval (fun q => (1 - z s) * τ q.1 q.2 + z s * embed (v q.1) q.2)
        (Ary.gatePoly f i) = embed (f v) i := by
  have hdeg : (Ary.gatePoly (K := K) f i).totalDegree < m :=
    (Cslib.BitString.totalDegree_multilinearExtension_le _).trans_lt
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using hD)
  simpa only [Ary.gatePoly, Cslib.BitString.eval_multilinearExtension, embed] using
    sum_lagrangeOneWeight_eval z hdeg (fun q : Fin d × Fin b => τ q.1 q.2)
      (fun q : Fin d × Fin b => Cslib.BitString.bitVal K (v q.1 q.2))

/-- Next interpolation point after `z s`, wrapping to `0` at `s = m - 1` to restore masks. -/
@[expose] def nextPt (z : Fin m ↪ K) (s : Fin m) : K :=
  if h : s.val + 1 < m then z ⟨s.val + 1, h⟩ else 0

/-- In-place scaling factor transitioning a child register from `z s` to `nextPt z s`. -/
@[expose] def stepScale (z : Fin m ↪ K) (s : Fin m) : K :=
  (1 - nextPt z s) / (1 - z s)

/-- Recursive child call coefficient transitioning a child register from `z s` to `nextPt z s`. -/
@[expose] def stepCoeff (z : Fin m ↪ K) (s : Fin m) : K :=
  (nextPt z s - z s) / (1 - z s)

/-- **In-place incremental telescoping identity:** one scaling plus one recursive child call moves
a child register from `(1 - z s) τ + z s v` to `(1 - nextPt z s) τ + nextPt z s v`, eliminating
the undo pass. -/
theorem telescope_step (z : Fin m ↪ K) (hz1 : ∀ s, z s ≠ 1) (s : Fin m) (τ v : K) :
    stepScale z s * ((1 - z s) * τ + z s * v) + stepCoeff z s * v =
      (1 - nextPt z s) * τ + nextPt z s * v := by
  have hne : (1 : K) - z s ≠ 0 := sub_ne_zero.mpr (hz1 s).symm
  dsimp only [stepScale, stepCoeff]
  field_simp [hne]
  ring

/-- `stepCoeff z s` is nonzero iff `nextPt z s ≠ z s`. -/
theorem stepCoeff_ne_zero_iff (z : Fin m ↪ K) (hz1 : ∀ s, z s ≠ 1) (s : Fin m) :
    stepCoeff z s ≠ 0 ↔ nextPt z s ≠ z s := by
  have hne : (1 : K) - z s ≠ 0 := sub_ne_zero.mpr (hz1 s).symm
  rw [stepCoeff, div_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩

/-- Number of nonzero child-call transitions in an incremental sweep starting and ending at `0`:
the initial setup `0 → z 0` (nonzero iff `z 0 ≠ 0`) plus all nonzero `stepCoeff z s` steps. -/
@[expose] def incCallsPerChild [DecidableEq K] (hm : 0 < m) (z : Fin m ↪ K) : ℕ :=
  (if z ⟨0, hm⟩ = 0 then 0 else 1) +
    (univ.filter fun s : Fin m => stepCoeff z s ≠ 0).card

/-- Exact closed formula for `incCallsPerChild` in terms of whether the endpoints vanish. -/
theorem incCallsPerChild_eq [DecidableEq K] (hm : 0 < m) (z : Fin m ↪ K) (hz1 : ∀ s, z s ≠ 1) :
    incCallsPerChild hm z =
      (if z ⟨0, hm⟩ = 0 then 0 else 1) + (m - 1) +
        (if z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = 0 then 0 else 1) := by
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hfilt : (univ.filter fun s : Fin m => stepCoeff z s ≠ 0) =
      if z last = 0 then univ.erase last else univ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, stepCoeff_ne_zero_iff z hz1 s]
    by_cases hsl : s = last
    · subst hsl
      have hnot : ¬ (last.val + 1 < m) := by dsimp only [last]; omega
      simp only [nextPt, hnot, ↓reduceDIte, ne_eq]
      split_ifs with hz
      · simp only [hz, not_true_eq_false, mem_erase, ne_eq, mem_univ, and_true]
      · exact ⟨fun _ => mem_univ _, fun _ => Ne.symm hz⟩
    · have hlt : s.val + 1 < m := by
        have hne : s.val ≠ m - 1 := fun h => hsl (Fin.ext h)
        omega
      have hnz : z ⟨s.val + 1, hlt⟩ ≠ z s := fun h => by
        have hv := congrArg Fin.val (z.injective h)
        dsimp only at hv
        omega
      simp only [nextPt, hlt, ↓reduceDIte]
      split_ifs
      · exact ⟨fun _ => mem_erase.mpr ⟨hsl, mem_univ _⟩, fun _ => hnz⟩
      · exact ⟨fun _ => mem_univ _, fun _ => hnz⟩
  rw [incCallsPerChild, hfilt]
  split_ifs with h0 hz
  · rw [card_erase_of_mem (mem_univ last), card_univ, Fintype.card_fin]; omega
  · rw [card_univ, Fintype.card_fin]; omega
  · rw [card_erase_of_mem (mem_univ last), card_univ, Fintype.card_fin]; omega
  · rw [card_univ, Fintype.card_fin]; omega

/-- **Sharp `m`-calls/child characterization (`m ≥ 2`):** an incremental sweep makes exactly `m`
child calls iff `0` appears as the first or last node (`z 0 = 0 ∨ z (m - 1) = 0`). -/
theorem incCallsPerChild_eq_iff [DecidableEq K] (hm : 2 ≤ m) (z : Fin m ↪ K)
    (hz1 : ∀ s, z s ≠ 1) :
    incCallsPerChild (by omega) z = m ↔
      z ⟨0, by omega⟩ = 0 ∨ z ⟨m - 1, by omega⟩ = 0 := by
  rw [incCallsPerChild_eq (by omega) z hz1]
  have hne : z ⟨0, by omega⟩ ≠ z ⟨m - 1, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (z.injective h)
    dsimp only at hv
    omega
  by_cases h0 : z ⟨0, by omega⟩ = 0 <;> by_cases hl : z ⟨m - 1, by omega⟩ = 0
  · exact absurd (h0.trans hl.symm) hne
  · simp only [h0, hl, ↓reduceIte, true_or, iff_true]; omega
  · simp only [h0, hl, ↓reduceIte, or_true, iff_true]; omega
  · simp only [h0, hl, ↓reduceIte, or_self, iff_false]; omega

/-- At `m = 1`, `incCallsPerChild` is `0` when `z 0 = 0` and `2` when `z 0 ≠ 0`, never `1`. -/
theorem incCallsPerChild_one_ne [DecidableEq K] (z : Fin 1 ↪ K) (hz1 : ∀ s, z s ≠ 1) :
    incCallsPerChild (by decide) z ≠ 1 := by
  rw [incCallsPerChild_eq (by decide) z hz1]
  have h0 : (⟨1 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ : Fin 1) = ⟨0, by decide⟩ := rfl
  rw [h0]
  by_cases hz : z ⟨0, by decide⟩ = 0
  · simp only [hz, ↓reduceIte]; omega
  · simp only [hz, ↓reduceIte]; omega

end Telescoping

/-! ### Section 2: Recursive incremental `AddEval` specification (`incProc`) -/

section RecursiveSpec

variable {K : Type*} [Field K] {d b r m : ℕ}

/-- Add `w` times the gate extension `E f` at the child registers `Ary.reg t j` to register `t`. -/
@[expose] def gateAdd (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (w : K) (t : Fin (d + 1)) (S : Ary.State K d r) : Ary.State K d r :=
  Function.update S t (S t + w • E f (fun j => S (Ary.reg t j)))

/-- Sweep all `d` child registers of target `t`, scaling each by `sc` and adding `co` times the
child's value via `p j`. -/
@[expose] def childSweep
    (p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r)
    (t : Fin (d + 1)) (sc co : K) (S : Ary.State K d r) : Ary.State K d r :=
  (List.finRange d).foldl
    (fun S' j => p j co (Ary.reg t j) (Ary.scale (Ary.reg t j) sc S')) S

/-- One incremental round at node `s`: accumulate the `s`-th weighted gate evaluation into `t`,
then telescope every child register from `z s` to `nextPt z s` with zero undo pass. -/
@[expose] def incGateRound (z : Fin m ↪ K)
    (p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (c : K) (t : Fin (d + 1)) (s : Fin m)
    (S : Ary.State K d r) : Ary.State K d r :=
  let S₁ := gateAdd E f (c * lagrangeOneWeight z s) t S
  childSweep p t (stepScale z s) (stepCoeff z s) S₁

/-- **Recursive incremental Lagrange `AddEval` procedure** on `Ary.Tree d b h` (`m` calls/child,
zero undo pass). -/
@[expose] def incProc (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K) :
    {h : ℕ} → Ary.Tree d b h → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r
  | _, .leaf v, c, t, S => Function.update S t (S t + c • e v)
  | _, .node f ch, c, t, S =>
      (List.finRange m).foldl
        (fun S' s => incGateRound z (fun j => incProc z e E (ch j)) E f c t s S') S

private theorem ary_reg_ne (t : Fin (d + 1)) (j : Fin d) : Ary.reg t j ≠ t := by
  simp only [Ary.reg, ne_eq, add_eq_left, Fin.succ_ne_zero, not_false_eq_true]

private theorem ary_reg_inj (t : Fin (d + 1)) : Function.Injective (Ary.reg t) := by
  intro j₁ j₂ h
  simp only [Ary.reg, add_right_inj, Fin.succ_inj] at h
  exact h

private theorem childSweep_apply
    {p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r}
    {v : Fin d → Fin r → K}
    (hp : ∀ j c t S, p j c t S = Function.update S t (S t + c • v j))
    (t : Fin (d + 1)) (sc co : K) (l : List (Fin d)) (hl : l.Nodup) (S : Ary.State K d r)
    (rIdx : Fin (d + 1)) :
    (l.foldl (fun S' j => p j co (Ary.reg t j) (Ary.scale (Ary.reg t j) sc S')) S) rIdx =
      if hr : ∃ j ∈ l, Ary.reg t j = rIdx then
        sc • S rIdx + co • v hr.choose
      else S rIdx := by
  induction l generalizing S with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, ↓reduceDIte]
  | cons j js ih =>
    obtain ⟨hj_nin, hjs_nd⟩ := List.nodup_cons.mp hl
    rw [List.foldl_cons, ih hjs_nd]
    have hstep : p j co (Ary.reg t j) (Ary.scale (Ary.reg t j) sc S) =
        Function.update S (Ary.reg t j) (sc • S (Ary.reg t j) + co • v j) := by
      simp only [hp, Ary.scale, Function.update_self, Function.update_idem]
    rw [hstep]
    by_cases hjs : ∃ j' ∈ js, Ary.reg t j' = rIdx
    · have hex : ∃ k ∈ j :: js, Ary.reg t k = rIdx :=
        ⟨hjs.choose, List.mem_cons_of_mem j hjs.choose_spec.1, hjs.choose_spec.2⟩
      have hne : rIdx ≠ Ary.reg t j := fun h =>
        hj_nin (ary_reg_inj t (hjs.choose_spec.2.trans h) ▸ hjs.choose_spec.1)
      have hch : hex.choose = hjs.choose :=
        ary_reg_inj t (hex.choose_spec.2.trans hjs.choose_spec.2.symm)
      simp only [hjs, hex, ↓reduceDIte, Function.update_of_ne hne, hch]
    · by_cases hjeq : Ary.reg t j = rIdx
      · subst rIdx
        have hex : ∃ k ∈ j :: js, Ary.reg t k = Ary.reg t j := ⟨j, List.mem_cons_self, rfl⟩
        have hch : hex.choose = j := ary_reg_inj t hex.choose_spec.2
        simp only [hjs, hex, ↓reduceDIte, Function.update_self, hch]
      · have hn : ¬ ∃ k ∈ j :: js, Ary.reg t k = rIdx := by
          rintro ⟨k, hk, hkeq⟩
          rcases List.mem_cons.mp hk with rfl | hkm
          · exact hjeq hkeq
          · exact hjs ⟨k, hkm, hkeq⟩
        simp only [hjs, hn, ↓reduceDIte, Function.update_of_ne (Ne.symm hjeq)]

private theorem childSweep_target
    {p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r}
    {v : Fin d → Fin r → K}
    (hp : ∀ j c t S, p j c t S = Function.update S t (S t + c • v j))
    (t : Fin (d + 1)) (sc co : K) (S : Ary.State K d r) :
    childSweep p t sc co S t = S t := by
  have hnex : ¬ ∃ j ∈ List.finRange d, Ary.reg t j = t := by
    rintro ⟨j, _, hj⟩; exact ary_reg_ne t j hj
  simpa only [childSweep, hnex, ↓reduceDIte] using
    childSweep_apply hp t sc co (List.finRange d) (List.nodup_finRange d) S t

private theorem childSweep_reg
    {p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r}
    {v : Fin d → Fin r → K}
    (hp : ∀ j c t S, p j c t S = Function.update S t (S t + c • v j))
    (t : Fin (d + 1)) (sc co : K) (S : Ary.State K d r) (j : Fin d) :
    childSweep p t sc co S (Ary.reg t j) = sc • S (Ary.reg t j) + co • v j := by
  have hex : ∃ j' ∈ List.finRange d, Ary.reg t j' = Ary.reg t j :=
    ⟨j, List.mem_finRange j, rfl⟩
  have hch : hex.choose = j := ary_reg_inj t hex.choose_spec.2
  simpa only [childSweep, hex, ↓reduceDIte, hch] using
    childSweep_apply hp t sc co (List.finRange d) (List.nodup_finRange d) S (Ary.reg t j)

private theorem foldl_take_succ_eq {α β : Type*} (l : List α) (f : β → α → β) (a : β)
    {j : ℕ} (hj : j < l.length) :
    (l.take (j + 1)).foldl f a = f ((l.take j).foldl f a) l[j] := by
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_incGateRound_prefix (hm : 0 < m) (z : Fin m ↪ K)
    (hz0 : z ⟨0, hm⟩ = 0) (hz1 : ∀ s, z s ≠ 1)
    {p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r}
    {v : Fin d → Fin r → K}
    (hp : ∀ j c t S, p j c t S = Function.update S t (S t + c • v j))
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (c : K) (t : Fin (d + 1)) (S : Ary.State K d r)
    (k : ℕ) (hk : k ≤ m) :
    let F := ((List.finRange m).take k).foldl (fun S' s => incGateRound z p E f c t s S') S
    let α : K := if h : k < m then z ⟨k, h⟩ else 0
    (∀ i, F t i = S t i + c * (((List.finRange m).take k).map fun s =>
      lagrangeOneWeight z s *
        E f (fun j l => (1 - z s) * S (Ary.reg t j) l + z s * v j l) i).sum) ∧
    (∀ j i, F (Ary.reg t j) i = (1 - α) * S (Ary.reg t j) i + α * v j i) := by
  induction k with
  | zero =>
    refine ⟨fun i => by simp only [List.take_zero, List.foldl_nil, List.map_nil, List.sum_nil,
        mul_zero, add_zero],
      fun j i => by simp only [List.take_zero, List.foldl_nil, hm, ↓reduceDIte, hz0, sub_zero,
        one_mul, zero_mul, add_zero]⟩
  | succ k ih =>
    have hklt : k < m := by omega
    obtain ⟨ihT, ihC⟩ := ih (by omega)
    set prev := ((List.finRange m).take k).foldl (fun S' s => incGateRound z p E f c t s S') S
    have htake : ((List.finRange m).take (k + 1)).foldl
        (fun S' s => incGateRound z p E f c t s S') S =
        incGateRound z p E f c t ⟨k, hklt⟩ prev := by
      rw [foldl_take_succ_eq _ _ _ (by simpa only [List.length_finRange] using hklt),
        List.getElem_finRange]; rfl
    have hmap (i : Fin r) : (((List.finRange m).take (k + 1)).map fun s =>
        lagrangeOneWeight z s *
          E f (fun j l => (1 - z s) * S (Ary.reg t j) l + z s * v j l) i).sum =
        (((List.finRange m).take k).map fun s =>
          lagrangeOneWeight z s *
            E f (fun j l => (1 - z s) * S (Ary.reg t j) l + z s * v j l) i).sum +
        lagrangeOneWeight z ⟨k, hklt⟩ *
          E f (fun j l => (1 - z ⟨k, hklt⟩) * S (Ary.reg t j) l + z ⟨k, hklt⟩ * v j l) i := by
      rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using hklt),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.getElem_finRange]; rfl
    have hprevC : (fun j => prev (Ary.reg t j)) =
        (fun j l => (1 - z ⟨k, hklt⟩) * S (Ary.reg t j) l + z ⟨k, hklt⟩ * v j l) := by
      funext j l; simpa only [hklt, ↓reduceDIte] using ihC j l
    refine ⟨fun i => ?_, fun j i => ?_⟩
    · rw [htake, incGateRound, childSweep_target hp, gateAdd, Function.update_self, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ihT i, hprevC, hmap i]
      ring
    · rw [htake, incGateRound, childSweep_reg hp, gateAdd, Function.update_of_ne (ary_reg_ne t j),
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hc := ihC j i
      simp only [hklt, ↓reduceDIte] at hc
      rw [hc, telescope_step z hz1 ⟨k, hklt⟩ (S (Ary.reg t j) i) (v j i)]
      rfl

/-- **Unconditional correctness of `incProc`.** For arbitrary initial catalytic bank `S`,
`incProc` adds `c • e T.eval` to register `t` and restores all other `d` registers verbatim. -/
theorem incProc_eq (hm : 0 < m) (z : Fin m ↪ K) (hz0 : z ⟨0, hm⟩ = 0) (hz1 : ∀ s, z s ≠ 1)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (hE : ∀ (f : Ary.Gate d b) (v : Fin d → Fin b → Bool) (τ : Fin d → Fin r → K) (i : Fin r),
      ∑ s : Fin m, lagrangeOneWeight z s *
        E f (fun j l => (1 - z s) * τ j l + z s * e (v j) l) i = e (f v) i)
    {h : ℕ} (T : Ary.Tree d b h) (c : K) (t : Fin (d + 1)) (S : Ary.State K d r) :
    incProc z e E T c t S = Function.update S t (S t + c • e T.eval) := by
  induction T generalizing c t S with
  | leaf v => rfl
  | node f ch ih =>
    obtain ⟨hT, hC⟩ := foldl_incGateRound_prefix hm z hz0 hz1 (fun j => ih j) E f c t S m le_rfl
    have htake : (List.finRange m).take m = List.finRange m :=
      List.take_of_length_le (by simp only [List.length_finRange, le_refl])
    simp only [htake, lt_self_iff_false, ↓reduceDIte, sub_zero, one_mul, zero_mul, add_zero]
      at hT hC
    funext rIdx i
    rcases eq_or_ne rIdx t with rfl | hne
    · rw [incProc, hT i, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← Fin.sum_univ_def, hE, Ary.Tree.eval_node]
    · have hj : ∃ j : Fin d, Ary.reg t j = rIdx :=
        ⟨(rIdx - t).pred (sub_ne_zero.mpr hne), by
          simp only [Ary.reg, Fin.succ_pred, add_sub_cancel]⟩
      obtain ⟨j, rfl⟩ := hj
      rw [incProc, hC j i, Function.update_of_ne hne]

/-- Unconditional correctness of `incProc` for packed gate extensions
(`d * r * (|H| - 1) < m`). -/
theorem incProc_gateExtension_eq {H : Type*} [Fintype H] [DecidableEq H]
    (hm : 0 < m) (z : Fin m ↪ K) (hz0 : z ⟨0, hm⟩ = 0) (hz1 : ∀ s, z s ≠ 1)
    (emb : H ↪ K) (encode : (Fin b → Bool) → Fin r → H)
    (decode : (Fin r → H) → Fin b → Bool) (hdecode : Function.LeftInverse decode encode)
    (hD : d * r * (Fintype.card H - 1) < m)
    {h : ℕ} (T : Ary.Tree d b h) (c : K) (t : Fin (d + 1)) (S : Ary.State K d r) :
    incProc z (fun v i => emb (encode v i))
      (Ary.Packed.gateExtension emb encode decode) T c t S =
      Function.update S t (S t + c • fun i => emb (encode T.eval i)) :=
  incProc_eq hm z hz0 hz1 _ _
    (sum_lagrangeOneWeight_gateExtension z emb encode decode hdecode hD) T c t S

/-- Unconditional correctness of `incProc` for 1-bit multilinear gate extensions (`d * b < m`). -/
theorem incProc_embed_eq (z : Fin m ↪ K) (hD : d * b < m)
    (hz0 : z ⟨0, Nat.zero_lt_of_lt hD⟩ = 0) (hz1 : ∀ s, z s ≠ 1)
    {h : ℕ} (T : Ary.Tree d b h) (c : K) (t : Fin (d + 1)) (S : Ary.State K d b) :
    incProc z embed
      (fun f x i => MvPolynomial.eval (fun q => x q.1 q.2) (Ary.gatePoly f i)) T c t S =
      Function.update S t (S t + c • embed T.eval) :=
  incProc_eq (Nat.zero_lt_of_lt hD) z hz0 hz1 _ _
    (sum_lagrangeOneWeight_gatePoly z hD) T c t S

end RecursiveSpec

/-! ### Section 3: Minimal 2-field stack, global `returning` bit, clocked execution, and speedup -/

section Controller

/-- Minimal 2-field frame (`⌈log₂ m⌉ + ⌈log₂ d⌉` bits; `slot < d` fixes power-of-2 overflow). -/
structure MinFrame (m d : ℕ) where
  /-- Current incremental transition index (`0 .. m - 1`). -/
  step : Fin m
  /-- Current child slot strictly below `d`. -/
  slot : Fin d
  deriving DecidableEq

/-- Equivalence between `MinFrame m d` and `Fin m × Fin d`. -/
@[expose] def minFrameEquiv (m d : ℕ) : MinFrame m d ≃ Fin m × Fin d where
  toFun fr := (fr.step, fr.slot)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeMinFrame (m d : ℕ) : Fintype (MinFrame m d) :=
  Fintype.ofEquiv (Fin m × Fin d) (minFrameEquiv m d).symm

/-- Exact cardinality of `MinFrame m d` (`m * d` states, vs. `4 * (d + 1) * m * d` for
`SignFrame`). -/
theorem card_minFrame (m d : ℕ) : Fintype.card (MinFrame m d) = m * d := by
  rw [Fintype.card_congr (minFrameEquiv m d), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Every `MinFrame m d` fits in `Nat.clog 2 m + Nat.clog 2 d` bits. -/
theorem card_minFrame_le_pow_clog (m d : ℕ) :
    Fintype.card (MinFrame m d) ≤ 2 ^ (Nat.clog 2 m + Nat.clog 2 d) := by
  rw [card_minFrame, pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) m) (Nat.le_pow_clog (by decide) d)

/-- **Power-of-2 slot-sentinel overflow characterization (`S1`):** storing `d + 1` slot values
`{0, …, d}` strictly overflows `Nat.clog 2 d` bits if and only if `d` is a power of `2`. -/
theorem clog_lt_clog_succ_iff_isPow2 {d : ℕ} (hd : 0 < d) :
    Nat.clog 2 d < Nat.clog 2 (d + 1) ↔ ∃ e : ℕ, d = 2 ^ e := by
  constructor
  · intro hlt
    refine ⟨Nat.clog 2 d, ?_⟩
    have hle : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by decide) d
    by_contra hne
    have hsucc : d + 1 ≤ 2 ^ Nat.clog 2 d := by omega
    have hclog := Nat.clog_le_of_le_pow (b := 2) hsucc
    omega
  · rintro ⟨e, rfl⟩
    rw [Nat.clog_pow 2 e (by decide)]
    by_contra hle
    have hpow := Nat.le_pow_clog (b := 2) (by decide) (2 ^ e + 1)
    have hmono : 2 ^ Nat.clog 2 (2 ^ e + 1) ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Controller configuration: shared catalytic bank, minimal 2-field stack, and one global
`returning` bit eliminating `slot = d` sentinels from frames. -/
structure MinCfg (K : Type*) (d r m : ℕ) where
  /-- Shared catalytic register bank (`d + 1` registers of `r` field elements). -/
  regs : Ary.State K d r
  /-- Minimal stack of suspended calls, innermost first. -/
  stack : List (MinFrame m d)
  /-- Single global return flag eliminating `slot = d` sentinels from frames. -/
  returning : Bool
  deriving DecidableEq

/-- Recover the current tree path from stack child slots. -/
@[expose] def minPath {m d : ℕ} (st : List (MinFrame m d)) : List (Fin d) :=
  st.reverse.map MinFrame.slot

@[simp] theorem minPath_nil {m d : ℕ} : minPath ([] : List (MinFrame m d)) = [] := rfl

@[simp] theorem minPath_cons {m d : ℕ} (fr : MinFrame m d) (st : List (MinFrame m d)) :
    minPath (fr :: st) = minPath st ++ [fr.slot] := by
  simp only [minPath, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

@[simp] theorem length_minPath {m d : ℕ} (st : List (MinFrame m d)) :
    (minPath st).length = st.length := by
  simp only [minPath, List.length_map, List.length_reverse]

/-- Reconstruct the active target register from root target `t₀` and stack child slots. -/
@[expose] def curTarget {m d : ℕ} (t₀ : Fin (d + 1)) (st : List (MinFrame m d)) : Fin (d + 1) :=
  st.foldr (fun fr t => Ary.reg t fr.slot) t₀

@[simp] theorem curTarget_nil {m d : ℕ} (t₀ : Fin (d + 1)) :
    curTarget t₀ ([] : List (MinFrame m d)) = t₀ := rfl

@[simp] theorem curTarget_cons {m d : ℕ} (t₀ : Fin (d + 1)) (fr : MinFrame m d)
    (st : List (MinFrame m d)) :
    curTarget t₀ (fr :: st) = Ary.reg (curTarget t₀ st) fr.slot := rfl

/-- Reconstruct the active call coefficient from root coefficient `c₀` and the top frame. -/
@[expose] def curCoeff {K : Type*} [Field K] {m d : ℕ} (z : Fin m ↪ K) (c₀ : K) :
    List (MinFrame m d) → K
  | [] => c₀
  | fr :: _ => stepCoeff z fr.step

@[simp] theorem curCoeff_nil {K : Type*} [Field K] {m d : ℕ} (z : Fin m ↪ K) (c₀ : K) :
    curCoeff z c₀ ([] : List (MinFrame m d)) = c₀ := rfl

@[simp] theorem curCoeff_cons {K : Type*} [Field K] {m d : ℕ} (z : Fin m ↪ K) (c₀ : K)
    (fr : MinFrame m d) (st : List (MinFrame m d)) :
    curCoeff z c₀ (fr :: st) = stepCoeff z fr.step := rfl

/-- Begin incremental round `s` at an internal node: accumulate the `s`-th weighted gate evaluation
into `t` and scale child `0` to start the forward sweep. -/
@[expose] def beginIncRound {K : Type*} [Field K] {d b r m : ℕ}
    (hd : 0 < d) (z : Fin m ↪ K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (c : K) (t : Fin (d + 1)) (s : Fin m)
    (S : Ary.State K d r) (st : List (MinFrame m d)) : MinCfg K d r m :=
  ⟨Ary.scale (Ary.reg t ⟨0, hd⟩) (stepScale z s)
      (gateAdd E f (c * lagrangeOneWeight z s) t S),
    ⟨s, ⟨0, hd⟩⟩ :: st, false⟩

/-- One computable deterministic step of the minimal-stack + 1-returning-bit incremental `AddEval`
controller. -/
@[expose] def incStep {K : Type*} [Field K] {d b r m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b)
    (c₀ : K) (t₀ : Fin (d + 1)) (q : MinCfg K d r m) : MinCfg K d r m :=
  if q.returning then
    match q.stack with
    | [] => q
    | fr :: st =>
        let t := curTarget t₀ st
        if hj : fr.slot.val + 1 < d then
          ⟨Ary.scale (Ary.reg t ⟨fr.slot.val + 1, hj⟩) (stepScale z fr.step) q.regs,
            ⟨fr.step, ⟨fr.slot.val + 1, hj⟩⟩ :: st, false⟩
        else if hs : fr.step.val + 1 < m then
          let s' : Fin m := ⟨fr.step.val + 1, hs⟩
          let S₁ := match read (minPath st) with
            | .gate f => gateAdd E f (curCoeff z c₀ st * lagrangeOneWeight z s') t q.regs
            | _ => q.regs
          ⟨Ary.scale (Ary.reg t ⟨0, hd⟩) (stepScale z s') S₁, ⟨s', ⟨0, hd⟩⟩ :: st, false⟩
        else
          ⟨q.regs, st, true⟩
  else
    let t := curTarget t₀ q.stack
    let c := curCoeff z c₀ q.stack
    match read (minPath q.stack) with
    | .leaf v => ⟨Function.update q.regs t (q.regs t + c • e v), q.stack, true⟩
    | .gate f => beginIncRound hd z E f c t ⟨0, hm⟩ q.regs q.stack
    | .none => q

/-- Exact deterministic step count of `incStep` on a height-`h` `d`-ary tree (`d * m` branching
factor, halving `CatalyticRegisterStep.compressedSteps`'s `2 * d * m`). -/
@[expose] def incSteps (d m : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + d * m * (incSteps d m h + 1)

@[simp] theorem incSteps_zero (d m : ℕ) : incSteps d m 0 = 1 := rfl

theorem incSteps_succ (d m h : ℕ) :
    incSteps d m (h + 1) = 1 + d * m * (incSteps d m h + 1) := rfl

/-- Exact closed-form step identity:
`(d * m - 1) * incSteps d m h + (d * m + 1) = 2 * (d * m) ^ (h + 1)`. -/
theorem incSteps_closed_form {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (h : ℕ) :
    (d * m - 1) * incSteps d m h + (d * m + 1) = 2 * (d * m) ^ (h + 1) := by
  have hR : 1 ≤ d * m := Nat.mul_pos hd hm
  induction h with
  | zero => rw [incSteps_zero, pow_one]; omega
  | succ h ih =>
    rw [incSteps_succ, pow_succ']
    zify [hR] at ih ⊢
    linear_combination (d * m : ℤ) * ih

/-- Explicit geometric upper bound `incSteps d m h ≤ 4 * (d * m) ^ h` for `2 ≤ d * m`. -/
theorem incSteps_le {d m : ℕ} (hdm : 2 ≤ d * m) (h : ℕ) :
    incSteps d m h ≤ 4 * (d * m) ^ h := by
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h0 => by simp only [h0, zero_mul] at hdm; omega)
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by simp only [h0, mul_zero] at hdm; omega)
  have hcf := incSteps_closed_form hd hm h
  have hpos : 0 < d * m - 1 := by omega
  rw [pow_succ'] at hcf
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hmul := Nat.mul_le_mul_right ((d * m) ^ h) (show 2 * (d * m) ≤ 4 * (d * m - 1) by omega)
  nlinarith

/-- **Exact exponential speedup identity vs. `CatalyticRegisterStep.compressedSteps`:**
eliminating the undo pass divides the geometric base from `2 * d * m` to `d * m`, scaling the
closed form by `2 ^ (h + 1)`. -/
theorem compressedSteps_eq_incSteps_scale {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (h : ℕ) :
    (2 * d * m - 1) * compressedSteps d m h + (2 * d * m + 1) =
      2 ^ (h + 1) * ((d * m - 1) * incSteps d m h + (d * m + 1)) := by
  rw [compressedSteps_closed_form hd hm h, incSteps_closed_form hd hm h]
  have hpow : (2 * d * m) ^ (h + 1) = 2 ^ (h + 1) * (d * m) ^ (h + 1) := by
    rw [mul_assoc, mul_pow]
  rw [hpow]
  ring

/-- Strict exponential step advantage: `2 ^ (h + 1) * (d * m - 1) * incSteps < (2 * d * m - 1) *
compressedSteps` for every `d > 0`, `m > 0`, and `h : ℕ`. -/
theorem two_pow_mul_incSteps_lt_compressedSteps {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (h : ℕ) :
    2 ^ (h + 1) * (d * m - 1) * incSteps d m h < (2 * d * m - 1) * compressedSteps d m h := by
  have heq := compressedSteps_eq_incSteps_scale hd hm h
  have h2 : 2 ≤ 2 ^ (h + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le h))
  have hterm : 2 * d * m + 1 < 2 ^ (h + 1) * (d * m + 1) := by
    have hmul := Nat.mul_le_mul_right (d * m + 1) h2
    linarith
  nlinarith

private theorem incStep_run_round {K : Type*} [Field K] {d b r m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b) (c₀ : K) (t₀ : Fin (d + 1))
    (p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r)
    (f : Ary.Gate d b) (st : List (MinFrame m d)) (N : ℕ) (s : Fin m)
    (hgate : read (minPath st) = .gate f)
    (hp : ∀ (fr : MinFrame m d) (S : Ary.State K d r),
      (incStep hd hm z e E read c₀ t₀)^[N] ⟨S, fr :: st, false⟩ =
        ⟨p fr.slot (stepCoeff z fr.step) (Ary.reg (curTarget t₀ st) fr.slot) S, fr :: st, true⟩)
    (S : Ary.State K d r) :
    let t := curTarget t₀ st
    let c := curCoeff z c₀ st
    let S' := incGateRound z p E f c t s S
    (incStep hd hm z e E read c₀ t₀)^[d * (N + 1)] (beginIncRound hd z E f c t s S st) =
      if hs : s.val + 1 < m then beginIncRound hd z E f c t ⟨s.val + 1, hs⟩ S' st
      else ⟨S', st, true⟩ := by
  set stepFn := incStep hd hm z e E read c₀ t₀
  set t := curTarget t₀ st
  set c := curCoeff z c₀ st
  set S_g := gateAdd E f (c * lagrangeOneWeight z s) t S
  let F (j : ℕ) := ((List.finRange d).take j).foldl
    (fun S' j' => p j' (stepCoeff z s) (Ary.reg t j')
      (Ary.scale (Ary.reg t j') (stepScale z s) S')) S_g
  have hF (j : ℕ) (hj : j < d) :
      F (j + 1) = p ⟨j, hj⟩ (stepCoeff z s) (Ary.reg t ⟨j, hj⟩)
        (Ary.scale (Ary.reg t ⟨j, hj⟩) (stepScale z s) (F j)) := by
    dsimp only [F]
    rw [foldl_take_succ_eq _ _ _ (by simpa only [List.length_finRange] using hj),
      List.getElem_finRange]; rfl
  have hfwd (j : ℕ) (hj : j < d) :
      stepFn^[j * (N + 1) + N] (beginIncRound hd z E f c t s S st) =
        ⟨F (j + 1), ⟨s, ⟨j, hj⟩⟩ :: st, true⟩ := by
    induction j with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, beginIncRound]
      rw [hp ⟨s, ⟨0, hd⟩⟩ (Ary.scale (Ary.reg t ⟨0, hd⟩) (stepScale z s) S_g), hF 0 hj]; rfl
    | succ j ih =>
      have hj' : j < d := by omega
      have hcnt : (j + 1) * (N + 1) + N = N + (1 + (j * (N + 1) + N)) := by ring
      rw [hcnt, Function.iterate_add_apply, Function.iterate_add_apply, ih hj',
        Function.iterate_one]
      have h1 : stepFn ⟨F (j + 1), ⟨s, ⟨j, hj'⟩⟩ :: st, true⟩ =
          ⟨Ary.scale (Ary.reg t ⟨j + 1, hj⟩) (stepScale z s) (F (j + 1)),
            ⟨s, ⟨j + 1, hj⟩⟩ :: st, false⟩ := by
        simp only [stepFn, incStep, ↓reduceIte, hj, ↓reduceDIte, t]
      rw [h1, hp, hF (j + 1) hj]
  have hlast : d - 1 < d := by omega
  have hlastEq : d - 1 + 1 = d := by omega
  have hnotLt : ¬ (d - 1 + 1 < d) := by omega
  have hcnt : d * (N + 1) = 1 + ((d - 1) * (N + 1) + N) := by
    calc d * (N + 1) = ((d - 1) + 1) * (N + 1) := by rw [hlastEq]
      _ = 1 + ((d - 1) * (N + 1) + N) := by ring
  have hFd : F d = incGateRound z p E f c t s S := by
    dsimp only [F, S_g, incGateRound, childSweep]
    rw [List.take_of_length_le (by simp only [List.length_finRange, le_refl])]
  dsimp only
  rw [hcnt, Function.iterate_add_apply, hfwd (d - 1) hlast, hlastEq, hFd, Function.iterate_one]
  by_cases hs : s.val + 1 < m
  · simp only [stepFn, incStep, ↓reduceIte, hnotLt, ↓reduceDIte, hs, hgate, beginIncRound, t, c]
  · simp only [stepFn, incStep, ↓reduceIte, hnotLt, ↓reduceDIte, hs]

/-- **Unconditional exact clocked subtree specification of `incStep`.** On any subtree of height
`h` agreed upon by `read` below `minPath st`, `incStep` evaluates `incProc` and returns to `st`
in exact step count `incSteps d m h`. -/
theorem runInc_call_eq {K : Type*} [Field K] {d b r m h : ℕ}
    (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b) (c₀ : K) (t₀ : Fin (d + 1))
    (T : Ary.Tree d b h) (st : List (MinFrame m d))
    (hread : ∀ P, read (minPath st ++ P) = T.nodeAt P)
    (S : Ary.State K d r) :
    (incStep hd hm z e E read c₀ t₀)^[incSteps d m h] ⟨S, st, false⟩ =
      ⟨incProc z e E T (curCoeff z c₀ st) (curTarget t₀ st) S, st, true⟩ := by
  induction T generalizing st S with
  | leaf v =>
    have hv : read (minPath st) = .leaf v := by
      simpa only [List.append_nil, Ary.Tree.nodeAt_leaf_nil] using hread []
    simp only [incSteps_zero, Function.iterate_one, incStep, Bool.false_eq_true, ↓reduceIte, hv,
      incProc]
  | @node h' f ch ih =>
    set stepFn := incStep hd hm z e E read c₀ t₀
    set N := incSteps d m h'
    set t := curTarget t₀ st
    set c := curCoeff z c₀ st
    have hgate : read (minPath st) = .gate f := by
      simpa only [List.append_nil, Ary.Tree.nodeAt_node_nil] using hread []
    let F_round := fun S' (s : Fin m) =>
      incGateRound z (fun j => incProc z e E (ch j)) E f c t s S'
    have hchild : ∀ (fr : MinFrame m d) (S' : Ary.State K d r),
        stepFn^[N] ⟨S', fr :: st, false⟩ =
          ⟨incProc z e E (ch fr.slot) (stepCoeff z fr.step) (Ary.reg t fr.slot) S',
            fr :: st, true⟩ := by
      intro fr S'
      simpa only [curCoeff_cons, curTarget_cons, t] using ih fr.slot (fr :: st) (fun P => by
        simpa only [minPath_cons, List.append_assoc, List.singleton_append,
          Ary.Tree.nodeAt_node_cons] using hread (fr.slot :: P)) S'
    have hprefix (k : ℕ) (hk : k ≤ m) :
        stepFn^[1 + k * (d * (N + 1))] ⟨S, st, false⟩ =
          if hlt : k < m then
            beginIncRound hd z E f c t ⟨k, hlt⟩ (((List.finRange m).take k).foldl F_round S) st
          else ⟨((List.finRange m).take k).foldl F_round S, st, true⟩ := by
      induction k with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, Function.iterate_one, stepFn, incStep,
          Bool.false_eq_true, ↓reduceIte, hgate, hm, ↓reduceDIte, List.take_zero, List.foldl_nil,
          t, c]
      | succ k ihk =>
        have hklt : k < m := by omega
        have hcnt : 1 + (k + 1) * (d * (N + 1)) = d * (N + 1) + (1 + k * (d * (N + 1))) := by ring
        rw [hcnt, Function.iterate_add_apply, ihk (by omega)]
        simp only [hklt, ↓reduceDIte]
        rw [incStep_run_round hd hm z e E read c₀ t₀ (fun j => incProc z e E (ch j))
          f st N ⟨k, hklt⟩ hgate hchild]
        have htake : ((List.finRange m).take (k + 1)).foldl F_round S =
            F_round (((List.finRange m).take k).foldl F_round S) ⟨k, hklt⟩ := by
          rw [foldl_take_succ_eq _ _ _ (by simpa only [List.length_finRange] using hklt),
            List.getElem_finRange]; rfl
        rw [htake]
    have hcnt_eq : incSteps d m (h' + 1) = 1 + m * (d * (N + 1)) := by rw [incSteps_succ]; ring
    have htake_all : (List.finRange m).take m = List.finRange m :=
      List.take_of_length_le (by simp only [List.length_finRange, le_refl])
    rw [hcnt_eq]
    simpa only [lt_self_iff_false, ↓reduceDIte, htake_all, incProc, F_round] using hprefix m le_rfl

/-- **Unconditional root termination of `incStep`.** Starting from `⟨S, [], false⟩`, `incStep`
halts at `⟨incProc z e E T c₀ t₀ S, [], true⟩` in exact step count `incSteps d m H`. -/
theorem runInc_root_eq {K : Type*} [Field K] {d b r m H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) (c₀ : K) (t₀ : Fin (d + 1)) (S : Ary.State K d r) :
    (incStep hd hm z e E T.nodeAt c₀ t₀)^[incSteps d m H] ⟨S, [], false⟩ =
      ⟨incProc z e E T c₀ t₀ S, [], true⟩ :=
  runInc_call_eq hd hm z e E T.nodeAt c₀ t₀ T [] (fun _ => rfl) S

/-- **Unconditional multilinear recovery and verbatim catalytic restoration for `incStep`.** -/
theorem runInc_embed_eq {K : Type*} [Field K] {d b m H : ℕ}
    (hd : 0 < d) (hD : d * b < m) (z : Fin m ↪ K)
    (hz0 : z ⟨0, Nat.zero_lt_of_lt hD⟩ = 0) (hz1 : ∀ s, z s ≠ 1)
    (T : Ary.Tree d b H) (c₀ : K) (t₀ : Fin (d + 1)) (S : Ary.State K d b) :
    (incStep hd (Nat.zero_lt_of_lt hD) z embed
        (fun f x i => MvPolynomial.eval (fun q => x q.1 q.2) (Ary.gatePoly f i))
        T.nodeAt c₀ t₀)^[incSteps d m H] ⟨S, [], false⟩ =
      ⟨Function.update S t₀ (S t₀ + c₀ • embed T.eval), [], true⟩ := by
  rw [runInc_root_eq, incProc_embed_eq z hD hz0 hz1]

/-- **Unconditional packed recovery and verbatim catalytic restoration for `incStep`.** -/
theorem runInc_gateExtension_eq {K H_alph : Type*} [Field K] [Fintype H_alph] [DecidableEq H_alph]
    {d b r m H : ℕ} (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (hz0 : z ⟨0, hm⟩ = 0) (hz1 : ∀ s, z s ≠ 1)
    (emb : H_alph ↪ K) (encode : (Fin b → Bool) → Fin r → H_alph)
    (decode : (Fin r → H_alph) → Fin b → Bool) (hdecode : Function.LeftInverse decode encode)
    (hD : d * r * (Fintype.card H_alph - 1) < m)
    (T : Ary.Tree d b H) (c₀ : K) (t₀ : Fin (d + 1)) (S : Ary.State K d r) :
    (incStep hd hm z (fun v i => emb (encode v i))
        (Ary.Packed.gateExtension emb encode decode)
        T.nodeAt c₀ t₀)^[incSteps d m H] ⟨S, [], false⟩ =
      ⟨Function.update S t₀ (S t₀ + c₀ • fun i => emb (encode T.eval i)), [], true⟩ := by
  rw [runInc_root_eq, incProc_gateExtension_eq hm z hz0 hz1 emb encode decode hdecode hD]

/-- One step of `incStep` preserves the stack-depth bound `q.stack.length ≤ H`. -/
theorem stack_length_incStep_le {K : Type*} [Field K] {d b r m H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) (c₀ : K) (t₀ : Fin (d + 1)) {q : MinCfg K d r m}
    (hq : q.stack.length ≤ H) :
    (incStep hd hm z e E T.nodeAt c₀ t₀ q).stack.length ≤ H := by
  rcases q with ⟨S, st, ret⟩
  cases ret
  · cases hread : T.nodeAt (minPath st) with
    | leaf _ => simp only [incStep, Bool.false_eq_true, ↓reduceIte, hread]; exact hq
    | none => simp only [incStep, Bool.false_eq_true, ↓reduceIte, hread]; exact hq
    | gate f =>
      have hlt : st.length < H := length_minPath st ▸ T.length_lt_of_nodeAt_gate hread
      simp only [incStep, Bool.false_eq_true, ↓reduceIte, hread, beginIncRound, List.length_cons]
      omega
  · cases st with
    | nil => simp only [incStep, ↓reduceIte]; exact hq
    | cons fr st' =>
      simp only [List.length_cons] at hq
      by_cases hj : fr.slot.val + 1 < d
      · simp only [incStep, ↓reduceIte, hj, ↓reduceDIte, List.length_cons]; omega
      · by_cases hs : fr.step.val + 1 < m
        · simp only [incStep, ↓reduceIte, hj, hs, ↓reduceDIte, List.length_cons]; omega
        · simp only [incStep, ↓reduceIte, hj, hs, ↓reduceDIte]; omega

/-- **Stack-depth invariant along every clocked prefix:** starting from `[]`, the minimal stack
height never exceeds `H` at any clock `n : ℕ`. -/
theorem stack_length_runInc_le {K : Type*} [Field K] {d b r m H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) (c₀ : K) (t₀ : Fin (d + 1)) (S : Ary.State K d r) (n : ℕ) :
    ((incStep hd hm z e E T.nodeAt c₀ t₀)^[n] ⟨S, [], false⟩).stack.length ≤ H := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, List.length_nil, Nat.zero_le]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact stack_length_incStep_le hd hm z e E T c₀ t₀ ih

end Controller

/-! ### Section 4: Binary-catalytic bank (`GaloisField 2 k`) & `CleanIncState` encoding bounds -/

section BinaryCatalyticInc

open Turing.MultiTapeTM

/-- Noncomputable selection of `m` distinct nodes in `(GaloisField 2 k) \ {1}` with `z 0 = 0`, for
any positive `k` and `0 < m ≤ 2 ^ k - 1` (constructed via `Classical.decEq`, `Fintype.ofFinite`,
and `Fintype.equivFin`). -/
@[expose] noncomputable def galoisFieldIncNodes {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hle : m ≤ 2 ^ k - 1) : Fin m ↪ GaloisField 2 k := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : DecidableEq (GaloisField 2 k) := Classical.decEq (GaloisField 2 k)
  letI : Fintype (GaloisField 2 k) := Fintype.ofFinite (GaloisField 2 k)
  have hcard : Fintype.card (GaloisField 2 k) = 2 ^ k := by
    have hc := GaloisField.card 2 k hk.ne'
    rwa [Nat.card_eq_fintype_card] at hc
  let T : Finset (GaloisField 2 k) := (univ.erase (1 : GaloisField 2 k)).erase 0
  have h01 : (0 : GaloisField 2 k) ≠ 1 := zero_ne_one
  have hTcard : Fintype.card T = 2 ^ k - 2 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_erase.mpr ⟨h01, mem_univ 0⟩),
      card_erase_of_mem (mem_univ 1), card_univ, hcard]
    omega
  have hmT : m - 1 ≤ Fintype.card T := by omega
  let embT : Fin (m - 1) ↪ T :=
    (Fin.castLEOrderEmb hmT).toEmbedding.trans (Fintype.equivFin T).symm.toEmbedding
  exact
    { toFun := fun s => if hs : s.val = 0 then 0 else (embT ⟨s.val - 1, by omega⟩).val
      inj' := by
        intro a b hab
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · exact Fin.ext (ha.trans hb.symm)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab.symm (mem_erase.mp (embT ⟨b.val - 1, by omega⟩).property).1
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab (mem_erase.mp (embT ⟨a.val - 1, by omega⟩).property).1
        · simp only [ha, hb, ↓reduceDIte] at hab
          have heq := embT.injective (Subtype.ext hab)
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (by omega) }

/-- The first node of `galoisFieldIncNodes` is `0`. -/
theorem galoisFieldIncNodes_zero {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hle : m ≤ 2 ^ k - 1) :
    galoisFieldIncNodes hk hm hle ⟨0, hm⟩ = 0 := by
  simp only [galoisFieldIncNodes, Function.Embedding.coeFn_mk, ↓reduceDIte]

/-- Every node of `galoisFieldIncNodes` avoids `1`. -/
theorem galoisFieldIncNodes_ne_one {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hle : m ≤ 2 ^ k - 1)
    (s : Fin m) : galoisFieldIncNodes hk hm hle s ≠ 1 := by
  let : DecidableEq (GaloisField 2 k) := Classical.decEq (GaloisField 2 k)
  simp only [galoisFieldIncNodes, Function.Embedding.coeFn_mk]
  split_ifs with hs
  · exact zero_ne_one
  · exact (mem_erase.mp (mem_erase.mp (Subtype.property _)).2).1

/-- Noncomputable clocked two-pass binary-catalytic evaluator using `incStep` and
`Ary.Packed.gateExtension`: runs `incSteps d m H` steps with `c₀ = 1` and `incSteps d m H` steps
with `c₀ = -1` (passing `t` and `coord` as ambient parameters), restoring `catTape` bit-for-bit. -/
@[expose] noncomputable def runBinaryCatalyticIncCoord {K H_alph : Type*} [Field K]
    [Fintype H_alph] [DecidableEq H_alph] {d b r m k H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (bitEquiv : K ≃ (Fin k → Bool)) (z : Fin m ↪ K)
    (emb : H_alph ↪ K) (encode : (Fin b → Bool) → Fin r → H_alph)
    (decode : (Fin r → H_alph) → Fin b → Bool)
    (T : Ary.Tree d b H) (t : Fin (d + 1)) (coord : Fin r)
    (buf : BinaryCatalyticBuf d r k) : BinaryCatalyticBuf d r k :=
  let e := fun v i => emb (encode v i)
  let E := Ary.Packed.gateExtension emb encode decode
  let S₀ := (bankBitsEquiv bitEquiv).symm buf.catTape
  let acc₀ := bitEquiv.symm buf.cleanAcc
  let acc₁ := acc₀ - S₀ t coord
  let q₁ := (incStep hd hm z e E T.nodeAt 1 t)^[incSteps d m H] ⟨S₀, [], false⟩
  let acc₂ := acc₁ + q₁.regs t coord
  let q₂ := (incStep hd hm z e E T.nodeAt (-1) t)^[incSteps d m H] ⟨q₁.regs, [], false⟩
  ⟨bankBitsEquiv bitEquiv q₂.regs, bitEquiv acc₂⟩

/-- **Exact bit-for-bit binary-catalytic restoration and packed coordinate readout for `incStep`.**
Every initial `buf.catTape` is restored identically while `buf.cleanAcc` gains
`emb (encode T.eval coord)`. -/
theorem runBinaryCatalyticIncCoord_eq {K H_alph : Type*} [Field K]
    [Fintype H_alph] [DecidableEq H_alph] {d b r m k H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (bitEquiv : K ≃ (Fin k → Bool)) (z : Fin m ↪ K)
    (hz0 : z ⟨0, hm⟩ = 0) (hz1 : ∀ s, z s ≠ 1)
    (emb : H_alph ↪ K) (encode : (Fin b → Bool) → Fin r → H_alph)
    (decode : (Fin r → H_alph) → Fin b → Bool) (hdecode : Function.LeftInverse decode encode)
    (hD : d * r * (Fintype.card H_alph - 1) < m)
    (T : Ary.Tree d b H) (t : Fin (d + 1)) (coord : Fin r)
    (buf : BinaryCatalyticBuf d r k) :
    runBinaryCatalyticIncCoord hd hm bitEquiv z emb encode decode T t coord buf =
      ⟨buf.catTape, bitEquiv (bitEquiv.symm buf.cleanAcc + emb (encode T.eval coord))⟩ := by
  simp only [runBinaryCatalyticIncCoord,
    runInc_gateExtension_eq hd hm z hz0 hz1 emb encode decode hdecode hD]
  congr 1
  · have hregs : Function.update
        (Function.update ((bankBitsEquiv bitEquiv).symm buf.catTape) t
          ((bankBitsEquiv bitEquiv).symm buf.catTape t + (1 : K) • fun i => emb (encode T.eval i)))
        t ((Function.update ((bankBitsEquiv bitEquiv).symm buf.catTape) t
            ((bankBitsEquiv bitEquiv).symm buf.catTape t +
              (1 : K) • fun i => emb (encode T.eval i))) t +
          (-1 : K) • fun i => emb (encode T.eval i)) =
        (bankBitsEquiv bitEquiv).symm buf.catTape := by
      funext rIdx i
      rcases eq_or_ne rIdx t with rfl | hne
      · simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [Function.update_of_ne hne]
    rw [hregs, Equiv.apply_symm_apply]
  · simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact congrArg bitEquiv (by ring)

section CleanEncoding

variable {d m k : ℕ}

/-- Multi-tape binary encoding of a minimal 2-field `MinFrame m d` (`step`, `slot`). -/
enc_structure encMinFrame : MinFrame m d where
  step : (Ary.Iter.encIndex m),
  slot : (Ary.Iter.encIndex d)

/-- Abstract controller state record held alongside the borrowed binary catalytic bank: the
minimal 2-field stack, the single global `returning` bit, and the `k`-bit clean accumulator.
Omits the ambient root parameters `(c₀, t₀)` of `incStep`, `coord : Fin r`, the 2-pass phase bit
of `runBinaryCatalyticIncCoord`, and all transient per-step scratch inside atomic `incStep`. -/
structure CleanIncState (d m k : ℕ) where
  /-- Suspended minimal 2-field control frames (`length ≤ H`). -/
  stack : List (MinFrame m d)
  /-- Single global return flag. -/
  returning : Bool
  /-- Single `k`-bit clean scalar buffer. -/
  cleanAcc : Fin k → Bool

/-- Binary `enc_structure` encoding of the abstract controller record `CleanIncState d m k`. -/
enc_structure encCleanIncState : CleanIncState d m k where
  stack : (encList (encMinFrame (m := m) (d := d))),
  returning : encBool,
  cleanAcc : (encBitString k)

/-- Bit budget for one `MinFrame m d` under `encMinFrame` (`2 * m.size + d.size + 1`). -/
@[expose] def minFrameBits (d m : ℕ) : ℕ :=
  2 * m.size + d.size + 1

/-- Explicit `enc_structure` bit-length upper bound on the abstract controller record
`CleanIncState d m k` at stack depth `≤ H` (not a `MultiTapeTM` space certificate or total
clean-workspace bound; omits `(c₀, t₀)`, `coord`, the 2-pass phase bit, and transient per-step
scratch). -/
@[expose] def cleanIncSpaceBound (d m k H : ℕ) : ℕ :=
  2 * (H * (2 * minFrameBits d m + 1)) + k + 4

theorem length_encMinFrame_le (fr : MinFrame m d) :
    (encMinFrame fr).length ≤ minFrameBits d m := by
  have hs := Nat.size_le_size fr.step.isLt.le
  have hc := Nat.size_le_size fr.slot.isLt.le
  rw [encMinFrame_apply]
  change (encProd (Ary.Iter.encIndex m) (Ary.Iter.encIndex d) (fr.step, fr.slot)).length ≤ _
  simp only [length_encProd, Ary.Iter.length_encIndex]
  unfold minFrameBits
  omega

/-- Any `CleanIncState` with `st.stack.length ≤ H` encodes into at most
`cleanIncSpaceBound d m k H` bits. -/
theorem length_encCleanIncState_le {H : ℕ} (st : CleanIncState d m k)
    (hst : st.stack.length ≤ H) :
    (encCleanIncState st).length ≤ cleanIncSpaceBound d m k H := by
  have hstack := length_encList_le encMinFrame st.stack (fun fr _ => length_encMinFrame_le fr)
  have hmul := Nat.mul_le_mul_right (2 * minFrameBits d m + 1) hst
  rw [encCleanIncState_apply]
  change (encProd (encList encMinFrame) (encProd encBool (encBitString k))
    (st.stack, st.returning, st.cleanAcc)).length ≤ _
  simp only [length_encProd, encBool_apply, List.length_singleton, encBitString_apply,
    List.length_ofFn]
  unfold cleanIncSpaceBound
  omega

/-- **Abstract controller-record encoding bound at every clock tick of `incStep`:** bounds
`(encCleanIncState ⟨q.stack, q.returning, acc⟩).length` by `cleanIncSpaceBound d m k H`. This is an
`enc_structure` bit-length bound on `(stack, returning, acc)` only, not a `MultiTapeTM` total
clean-workspace bound: ambient `(c₀, t₀)` (with arbitrary `c₀ : K`), `coord`, the 2-pass phase bit,
and transient per-step scratch (`gateExtension` grid evaluation of `d * r * log₂ |H_alph|` bits,
field arithmetic, `lagrangeOneWeight`, `curTarget`/`curCoeff`/`stepScale`, and `T.nodeAt`) are
omitted. -/
theorem length_encCleanIncState_runInc_le {K : Type*} [Field K] {b r H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (z : Fin m ↪ K)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) (c₀ : K) (t₀ : Fin (d + 1)) (S : Ary.State K d r)
    (acc : Fin k → Bool) (n : ℕ) :
    let q := (incStep hd hm z e E T.nodeAt c₀ t₀)^[n] ⟨S, [], false⟩
    (encCleanIncState (⟨q.stack, q.returning, acc⟩ : CleanIncState d m k)).length ≤
      cleanIncSpaceBound d m k H :=
  length_encCleanIncState_le _ (stack_length_runInc_le hd hm z e E T c₀ t₀ S n)

/-- Every `MinFrame` bit budget is strictly smaller than `SignFrame`'s bit budget. -/
theorem minFrameBits_lt_signFrameBits (d m : ℕ) :
    minFrameBits d m < signFrameBits d m := by
  unfold minFrameBits signFrameBits
  omega

/-- **Upper-bound formula comparison vs. `CatalyticRegisterStep.cleanSignSpaceBound`:**
`cleanIncSpaceBound d m k H < cleanSignSpaceBound d m k H` for every `(d, m, k, H)`. This compares
only the two `enc_structure` upper-bound formulas and is asymmetric in modeled state:
`CleanSignState` stores `mode : SignMode d` (`neg : Bool` and `target : Fin (d + 1)` for
`c₀ ∈ {±1}`), whereas `CleanIncState` omits the ambient root parameters `(c₀, t₀)` of `incStep`
(which allows arbitrary `c₀ : K`), as well as `coord`, the 2-pass phase bit, and transient
per-step scratch. -/
theorem cleanIncSpaceBound_lt_cleanSignSpaceBound (d m k H : ℕ) :
    cleanIncSpaceBound d m k H < cleanSignSpaceBound d m k H := by
  have hfr := minFrameBits_lt_signFrameBits d m
  have hmul := Nat.mul_le_mul_left H (show 2 * minFrameBits d m + 1 ≤ 2 * signFrameBits d m + 1
    by omega)
  unfold cleanIncSpaceBound cleanSignSpaceBound
  omega

/-- **Coupled `encCleanIncState` bound vs. catalytic-bank-bits comparison:** setting
`m = d * r * (s - 1) + 1` and `k = Nat.clog 2 (m + 1)` simultaneously satisfies `0 < k`,
`d * r * (s - 1) < m`, `m ≤ 2 ^ k - 1`, and `cleanIncSpaceBound d m k H < (d + 1) * r * k`
whenever `(d + 1) * r` exceeds an explicit `O(H · log d)` threshold. This compares the
`enc_structure` bit-length upper bound on the abstract record `CleanIncState` against the
`(d + 1) * r * k` catalytic bank bits; it is not a `MultiTapeTM` total clean-workspace certificate
and omits ambient `(c₀, t₀)`, `coord`, the 2-pass phase bit, and transient per-step scratch. -/
theorem cleanIncSpaceBound_lt_catalyticBankBits {d s r H : ℕ}
    (hd : 0 < d) (hs : 2 ≤ s)
    (hr : H * (2 * d.size + 11) + 4 ≤ (d + 1) * r) :
    let m := d * r * (s - 1) + 1
    let k := Nat.clog 2 (m + 1)
    0 < k ∧ d * r * (s - 1) < m ∧ m ≤ 2 ^ k - 1 ∧
      cleanIncSpaceBound d m k H < (d + 1) * r * k := by
  have hdr_mul : (d + 1) * r ≤ 2 * (d * r) := by nlinarith
  exact cleanSpaceBound_lt_catalyticBankBits H 2 (H * (2 * d.size + 3) + 3)
    (bound := fun m k => cleanIncSpaceBound d m k H) hs
    (by change 2 ≤ d * r + 1; omega) (by linarith) fun m k => by
      unfold cleanIncSpaceBound minFrameBits; nlinarith

end CleanEncoding

-- Boundary witnesses comparing `cleanIncSpaceBound` with and without ambient `(t₀, c₀)`:
-- 1. At `H = 0, d = 1024, m = 2, k = 2`, `cleanIncSpaceBound` is `6` (independent of `d`),
--    strictly below encoding `t₀ = 1024` alone (`11` bits), and pairing `(st₀, (t₀, c₀))` via
--    `encProd` takes `38 > 36 = cleanSignSpaceBound 1024 2 2 0` bits.
-- 2. At the `H = 2` packed instance `(d = 2, s = 2, r = 20, m = 41, k = 6)`, `cleanIncSpaceBound`
--    is `134`, and adding the `11`-bit `encProd` encoding of `(t₀, c₀)` gives `145`, still below
--    `cleanSignSpaceBound 2 41 6 2 = 234` and catalytic bank size `(2 + 1) * 20 * 6 = 360`.
private example :
    let st₀ : CleanIncState 1024 2 2 := ⟨[], false, fun _ => false⟩
    let t₀ : Fin 1025 := ⟨1024, by omega⟩
    let c₀ : Fin 2 → Bool := fun _ => false
    let t₁ : Fin 3 := ⟨2, by omega⟩
    let c₁ : Fin 6 → Bool := fun _ => false
    cleanIncSpaceBound 1024 2 2 0 = 6 ∧
      cleanSignSpaceBound 1024 2 2 0 = 36 ∧
      (Ary.Iter.encIndex 1025 t₀).length = 11 ∧
      (encProd encCleanIncState (encProd (Ary.Iter.encIndex 1025) (encBitString 2))
        (st₀, t₀, c₀)).length = 38 ∧
      cleanIncSpaceBound 2 41 6 2 = 134 ∧
      cleanIncSpaceBound 2 41 6 2 +
        (encProd (Ary.Iter.encIndex 3) (encBitString 6) (t₁, c₁)).length = 145 ∧
      cleanSignSpaceBound 2 41 6 2 = 234 ∧
      cleanIncSpaceBound 2 41 6 2 < (2 + 1) * 20 * 6 := by
  have hpacked := cleanIncSpaceBound_lt_catalyticBankBits (d := 2) (s := 2) (r := 20) (H := 2)
    (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, by decide, hpacked.2.2.2⟩
  · simp only [encCleanIncState_apply, length_encProd, encList, encBool_apply,
      List.length_singleton, encBitString_apply, List.length_ofFn, Ary.Iter.length_encIndex]
    decide
  · simp only [cleanIncSpaceBound, minFrameBits, length_encProd, encBitString_apply,
      List.length_ofFn, Ary.Iter.length_encIndex]
    decide

end BinaryCatalyticInc

end Cslib.TreeEval.Ary.Incremental
