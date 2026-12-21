/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NEXPNotACC0
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.SimulationDepth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Williams's Constructivity–Usefulness Equivalences Across Low-Depth Circuit Classes

This module extends the `P/poly` characterization in
`CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams` [Williams2016, Theorem 1.1] to
the low-depth nonuniform circuit spine:

$$\mathcal{C} \in \bigl\{\mathsf{TC}^0,\;\; \mathsf{NC}^k\ (k \ge 0),\;\;
  \mathsf{NC}/\mathsf{poly} = \bigcup_k \mathsf{NC}^k,\;\; \mathsf{ACC}^0\bigr\}.$$

(Equivalent presentations such as `ConstDepth Threshold.interpretation`
(`TC0_eq_constDepth_threshold`), `TC 0` (`TC_zero`), and `PolyLength Bool (Equiv.Perm (Fin 5))`
(`NC_one_eq_polyLength_perm_five`) follow immediately by rewriting along existing class equalities.)

## Proof architecture

1. **Countable monotone exhaustions (`CircuitClassExhaustion Λ`) and `P/1`-constructivity:**
   A `CircuitClassExhaustion Λ` equips a nonuniform circuit class `Λ` with a monotone family of
   slice tiers `Level d n ⊆ BooleanFunction n` that eventually covers every language in `Λ` and
   absorbs finite prefixes (`complete`). Given any `L ∈ E \ Λ`, choosing a strictly increasing
   diagonalized length sequence `nSeq d` with `L.slice (nSeq d) ∉ Level d (nSeq d)` produces a
   singleton property `C n = {L.slice n}` on `n ∈ range nSeq` that is infinitely often nonempty,
   useful against `Λ`, decided in `P/1` (`exists_useful_PWithAdvice_one_of_mem_E_notMem`), and
   unconditionally non-large.
2. **Collapse dichotomy (`P ⊄ Λ` vs. `P ⊆ Λ`) without assuming `P`-reduction closure:**
   Restricted classes such as `TC⁰`, `NCᵏ`, and `ACC⁰` are not known to be closed under
   polynomial-time many-one reductions. Instead of applying `BoundedHalting` directly, we split on
   whether `P ⊆ Λ`: if `P ⊄ Λ`, some `L ∈ P \ Λ ⊆ E \ Λ` feeds directly into the `P/1` engine; if
   `P ⊆ Λ`, `circuitEvalLanguage ∈ P ⊆ Λ` triggers universal hardwiring collapse `P/poly ⊆ Λ`,
   reducing to the `P/poly` theorem
   (`not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse`).
3. **Unconditional `ACC⁰` witness and parity-thinning non-largeness remark:**
   For `ACC⁰`, Williams's unconditional `NEXP ⊄ ACC⁰` separation (`SymAnd.not_forall_NEXP_mem_ACC0`)
   yields an unconditional constructive useful property
   (`exists_useful_ACC0_PWithAdvice_log_unconditional`). As an original observation on the
   quantifier asymmetry between `∃ᶠ n` nonemptiness and `∀ᶠ n` density in `IsLarge`, parity
   thinning (`C' n = if n % 2 = b then C n else ∅`, tested in `P` via
   `Nat.log 2 T.length % 2 = b`) destroys `IsLarge` and `IsNatural PPoly` while preserving
   i.o.-nonemptiness, usefulness, and `P/O(log N)`-constructivity
   (`not_NEXP_subset_TC0_iff_exists_useful_nonLarge`).
4. **Limiting examples:**
   * `exists_useful_PPoly_PWithAdvice_linear_unconditional`: hardwiring one Shannon-hard truth
     table per `n ≥ 16` unconditionally yields a `P/poly`-useful, non-large property in
     `PWithAdvice id` (`N` bits of advice) [Shannon1949]. With `N` bits in place of `O(log N)`,
     the existence of such a property therefore carries no information about `NEXP ⊄ P/poly`.
     Advice lengths between `O(log N)` and `N` are not addressed.
   * `not_isUseful_unthinned_evenOdd_singleton`: an even-`false`/odd-`parity` language lies
     outside `AC⁰` [Hastad1986], yet its unthinned singleton property collides with `⊥ ∈ AC⁰` on
     all even lengths and fails `IsUseful AC0`. So `L ∉ Λ` alone does not make the unthinned
     singleton property useful, which is why the engine restricts to a schedule `nSeq`.

## Model and scope notes

* **Usefulness convention (`a.e.` vs. `i.o.`):** As in
  `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams`,
  [Williams2016, arXiv:1212.1891v3, p. 2] states usefulness in the `i.o.` form and discusses the
  `a.e.` convention in Footnote 10 (p. 9). Here usefulness is `NaturalProof.IsUseful Λ C`
  (`a.e.`-exclusion `∀ L ∈ Λ, ∀ᶠ n, L.slice n ∉ C n`) paired with `∃ᶠ n, (C n).Nonempty`; inside
  the existential `↔` equivalences both conventions coincide because the forward direction yields
  the stronger `a.e.` exclusion.
* Fixed-depth subclasses of `TC⁰` are intentionally excluded from the exact two-way equivalence:
  hardwiring `evalPrefix C` into depth-`d₀` `TC⁰` circuits for `circuitEvalLanguage` adds one
  constant-gate depth layer (`d₀ + 1`).

## Main definitions

* `Cslib.Circuits.Boolean.CircuitClassExhaustion`: monotone countable slice exhaustion of a
  nonuniform circuit class.

## Main results

* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_one_of_mem_E_notMem`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse`:
  abstract exhaustion-based Williams constructivity theorems.
* `Cslib.Circuits.Boolean.not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_NC_iff_exists_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_iUnion_NC_iff_exists_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log`:
  constructivity–usefulness characterizations across the low-depth circuit spine.
* `Cslib.Circuits.Boolean.exists_useful_ACC0_PWithAdvice_log_unconditional`:
  unconditional `P/O(log N)`-constructive useful property against `ACC⁰`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_TC0_iff_exists_useful_nonLarge`:
  original parity-thinning remark (`∃ᶠ n` vs. `∀ᶠ n` in `IsLarge`) instantiated at `TC⁰`.
* `Cslib.Circuits.Boolean.exists_useful_PPoly_PWithAdvice_linear_unconditional`,
  `Cslib.Circuits.Boolean.not_isUseful_unthinned_evenOdd_singleton`:
  an unconditional useful property with `N` bits of advice, and a language outside `AC⁰` whose
  unthinned singleton property is not useful.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [C. E. Shannon, *The synthesis of two-terminal switching circuits*][Shannon1949]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
* [R. R. Williams, *Nonuniform ACC circuit lower bounds*][Williams2014]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset MCSP NaturalProof Complexity
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Countable Exhaustions & General Williams Reduction -/

/-- A monotone countable slice-complexity exhaustion of a nonuniform circuit class `Λ`:
every language in `Λ` eventually fits in some fixed supply tier `Level d₀`, and any language
eventually fitting in some fixed tier `Level d` belongs to `Λ` (absorbing finite prefixes). -/
structure CircuitClassExhaustion (Λ : Set (Language Bool)) where
  /-- Slice-complexity tier `Level d n ⊆ BooleanFunction n`. -/
  Level : ℕ → ∀ n, Set (BooleanFunction n)
  /-- Monotonicity in the tier index `d`. -/
  mono : ∀ {d₁ d₂ n}, d₁ ≤ d₂ → Level d₁ n ⊆ Level d₂ n
  /-- Every language in `Λ` is eventually contained in some fixed tier `Level d₀`. -/
  covers : ∀ M ∈ Λ, ∃ d₀ N₀ : ℕ, ∀ n, N₀ ≤ n → M.slice n ∈ Level d₀ n
  /-- Any language whose slices eventually lie in some fixed tier belongs to `Λ`. -/
  complete : ∀ L : Language Bool,
    (∃ d N₀ : ℕ, ∀ n, N₀ ≤ n → L.slice n ∈ Level d n) → L ∈ Λ

private theorem exists_ge_notMem_level {Λ : Set (Language Bool)} (E : CircuitClassExhaustion Λ)
    {L : Language Bool} (hL : L ∉ Λ) (d M : ℕ) :
    ∃ n, M ≤ n ∧ L.slice n ∉ E.Level d n := by
  by_contra! hall; exact hL (E.complete L ⟨d, M, hall⟩)

/-- **Dynamic-demand `P/1`-constructivity from any `E`-language outside an exhaustible class `Λ`**:
selecting a strictly increasing sequence `nSeq d` where `L.slice (nSeq d) ∉ E.Level d (nSeq d)`
yields an infinitely-often nonempty singleton property that is useful against `Λ`, decided in `P/1`,
and unconditionally non-large. -/
theorem exists_useful_PWithAdvice_one_of_mem_E_notMem
    {Λ : Set (Language Bool)} (E : CircuitClassExhaustion Λ)
    {L : Language Bool} (hL_E : (L : Set (List Bool)) ∈ Complexity.E encBits) (hL_not : L ∉ Λ) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
      IsUseful Λ C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) ∧
      ¬ IsLarge C := by
  classical
  have hex (d M : ℕ) := exists_ge_notMem_level E hL_not d M
  let nSeq : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
    fun d prev => Classical.choose (hex (d + 1) (prev + 1))
  have hnSeq_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun d =>
    Nat.lt_of_succ_le (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).1
  have hnSeq_hard (d : ℕ) : L.slice (nSeq d) ∉ E.Level d (nSeq d) := by
    cases d with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ d => exact (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).2
  let C : ∀ n, Set (BooleanFunction n) := fun n => {f | (∃ d, n = nSeq d) ∧ f = L.slice n}
  refine ⟨C, frequently_atTop.2 fun N => ⟨nSeq N, hnSeq_mono.id_le N, L.slice (nSeq N), ⟨N, rfl⟩,
      rfl⟩, fun M hM => ?_,
    truthTableLanguage_singletonSchedule_mem_PWithAdvice_one hL_E nSeq,
    not_isLarge_singletonSchedule L nSeq⟩
  obtain ⟨d₀, N₀, hMcov⟩ := E.covers M hM
  refine (eventually_ge_atTop (max (nSeq d₀) N₀)).mono fun n hn ⟨⟨d, hnd⟩, heq⟩ => ?_
  subst hnd
  have hd_ge : d₀ ≤ d := by
    by_contra! hlt
    exact (hnSeq_mono hlt).not_ge ((le_max_left _ _).trans hn)
  exact hnSeq_hard d (E.mono hd_ge (heq ▸ hMcov (nSeq d) ((le_max_right _ _).trans hn)))

/-- **General Williams (2016) constructive-useful equivalence** for any `PPoly`-collapsing
exhaustible class `Λ`: `NEXP ⊄ Λ` iff there exists an i.o.-nonempty `P/O(log N)`-constructive
property with `NaturalProof.IsUseful Λ C` (`a.e.`-exclusion, equivalent inside this existential
characterization to the `i.o.`-usefulness of [Williams2016, p. 2 & Footnote 10]). -/
theorem not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    {Λ : Set (Language Bool)} (E : CircuitClassExhaustion Λ)
    (hsub : Λ ⊆ PPoly)
    (hcol : (∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ Λ) →
      PPoly ⊆ Λ) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ Λ) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful Λ C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  constructor
  · rintro ⟨L, hL_NEXP, hL_not⟩
    by_cases hNP : Complexity.NEXP encBits ⊆ PPolyOn encBits
    · have hnotP : ¬ (∀ M : Language Bool, (M : Set (List Bool)) ∈ Complexity.P encBits → M ∈ Λ) :=
        fun hP => hL_not (hcol hP (mem_PPolyOn_encBits_iff.1 (hNP hL_NEXP)))
      push Not at hnotP
      obtain ⟨M, hM_P, hM_not⟩ := hnotP
      obtain ⟨C, hne, huseful, hcons, -⟩ :=
        exists_useful_PWithAdvice_one_of_mem_E_notMem E (P_subset_E hM_P) hM_not
      exact ⟨C, hne, huseful, 1, PWithAdvice.mono (by polytime) (fun _ => by omega) hcons⟩
    · obtain ⟨C, hne, huseful, c, hcons⟩ :=
        exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn hNP
      exact ⟨C, hne, huseful.anti hsub (fun _ => le_rfl), c, hcons⟩
  · rintro ⟨C, hne, huseful, c, hcons⟩
    by_contra hAll
    push Not at hAll
    have hPPoly_sub : PPoly ⊆ Λ := hcol fun L hL =>
      hAll L (EXP_subset_NEXP (E_subset_EXP (P_subset_E hL)))
    exact not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log hne
      (huseful.anti hPPoly_sub (fun _ => le_rfl)) hcons
      fun L hL => mem_PPolyOn_encBits_iff.2 (hsub (hAll L hL))

/-! ### Part 2: Private Concrete Exhaustions & `P ⊆ Λ → P/poly ⊆ Λ` Collapses -/

private theorem poly_mul_le_pow_add {C_s e_s n : ℕ} (hn : 1 ≤ n) :
    C_s * (n + 1) ^ e_s ≤ (n + 1) ^ (C_s + e_s) := by
  have hC : C_s ≤ (n + 1) ^ C_s :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) C_s)
  rw [pow_add]
  exact Nat.mul_le_mul_right ((n + 1) ^ e_s) hC

private theorem exists_deMorganCircuit_of_booleanFunction {n : ℕ} (f : BooleanFunction n) :
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single f) ∧
      C.depth ≤ 2 ^ n * (2 * n + 3) + 1 ∧
      C.size ≤ 2 ^ n * (2 * n + 3) + 1 := by
  obtain ⟨C, hCc, hCs⟩ := complexity_le_iff.1 (complexity_le_two_pow_mul_add_one f)
  exact ⟨C, hCc, C.depth_le_size.trans hCs, hCs⟩

private theorem exists_extCircuit_of_booleanFunction (g : ∀ k, BooleanFunction k)
    {n : ℕ} (f : BooleanFunction n) :
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation g) (single f) ∧
      C.depth ≤ 2 ^ n * (2 * n + 3) + 1 ∧
      C.size ≤ 2 ^ n * (2 * n + 3) + 1 := by
  obtain ⟨C, hCc, hCd, hCs⟩ := exists_deMorganCircuit_of_booleanFunction f
  exact ⟨(C.mapOp Unbounded.deMorganToUnbounded).mapOp Unbounded.toExt,
    (hCc.mapOp (J := Unbounded.interpretation)).mapOp,
    by simpa only [Circuit.depth_mapOp] using hCd,
    by simpa only [Circuit.size_mapOp] using hCs⟩

private theorem simulate_modGate_of_dvd {q q' n : ℕ} (hq' : 0 < q') (hdvd : q ∣ q')
    (C : Circuit Unbounded.extSignature n 1) :
    ∃ C' : Circuit Unbounded.extSignature n 1,
      C'.eval (Unbounded.extInterpretation (modGate q')) =
        C.eval (Unbounded.extInterpretation (modGate q)) ∧
      C'.depth ≤ C.depth ∧ C'.size ≤ C.size := by
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨C', heval, hsz, hdp⟩ := C.exists_simulation_depth_le (fun _ => 1) (fun _ => 1)
    (I := Unbounded.extInterpretation (modGate q))
    (J := Unbounded.extInterpretation (modGate (q * k))) fun op =>
      ⟨modMulCircuit k op, computes_modMulCircuit q (Nat.pos_of_mul_pos_left hq') op,
        by cases op <;> simp [modMulCircuit], by cases op <;> simp [modMulCircuit]⟩
  exact ⟨C', heval,
    hdp.trans (by simpa only [one_mul] using C.depthWith_le_mul_depth (b := 1) fun _ => le_rfl),
    hsz.trans (by simpa only [one_mul] using (C.program.cost_const 1).le)⟩

private def exhaustionTC0 : CircuitClassExhaustion TC0 where
  Level d n := {f : BooleanFunction n |
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation majority) (single f) ∧
      C.depth ≤ d ∧ C.size ≤ (n + 1) ^ d}
  mono {d₁ d₂ n} hd _ := fun ⟨C, hCc, hCd, hCs⟩ =>
    ⟨C, hCc, hCd.trans hd, hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd)⟩
  covers M hM := by
    obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hM
    obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
    refine ⟨max d (C_s + e_s), 1, fun n hn => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    exact ⟨C, hCc, hCd.trans (le_max_left _ _),
      hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))))⟩
  complete L := by
    rintro ⟨d, N₀, hL⟩
    let B : ℕ := (Finset.range N₀).sup fun m => 2 ^ m * (2 * m + 3) + 1
    refine ConstDepth.mem_iff.2 ⟨max d B, fun n => B + (n + 1) ^ d, by fun_prop, fun n => ?_⟩
    by_cases hn : N₀ ≤ n
    · obtain ⟨C, hCc, hCd, hCs⟩ := hL n hn
      exact ⟨C, hCc, hCd.trans (le_max_left _ _), hCs.trans (Nat.le_add_left _ _)⟩
    · obtain ⟨C, hCc, hCd, hCs⟩ := exists_extCircuit_of_booleanFunction majority (L.slice n)
      have hB : 2 ^ n * (2 * n + 3) + 1 ≤ B :=
        Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1)
          (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
      exact ⟨C, hCc, (hCd.trans hB).trans (le_max_right _ _),
        (hCs.trans hB).trans (Nat.le_add_right _ _)⟩

private def exhaustionNC (k : ℕ) : CircuitClassExhaustion (NC k) where
  Level d n := {f : BooleanFunction n |
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single f) ∧
      C.depth ≤ d * (Nat.log 2 n + 1) ^ k ∧ C.size ≤ (n + 1) ^ d}
  mono {d₁ d₂ n} hd _ := fun ⟨C, hCc, hCd, hCs⟩ =>
    ⟨C, hCc, hCd.trans (Nat.mul_le_mul_right _ hd),
      hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd)⟩
  covers M hM := by
    obtain ⟨c, s, hs, hC⟩ := PolylogDepth.mem_iff.1 hM
    obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
    refine ⟨max c (C_s + e_s), 1, fun n hn => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    exact ⟨C, hCc, hCd.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
      hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))))⟩
  complete L := by
    rintro ⟨d, N₀, hL⟩
    let B : ℕ := (Finset.range N₀).sup fun m => 2 ^ m * (2 * m + 3) + 1
    refine PolylogDepth.mem_iff.2 ⟨max d B, fun n => B + (n + 1) ^ d, by fun_prop, fun n => ?_⟩
    by_cases hn : N₀ ≤ n
    · obtain ⟨C, hCc, hCd, hCs⟩ := hL n hn
      exact ⟨C, hCc, hCd.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
        hCs.trans (Nat.le_add_left _ _)⟩
    · obtain ⟨C, hCc, hCd, hCs⟩ := exists_deMorganCircuit_of_booleanFunction (L.slice n)
      have hB : 2 ^ n * (2 * n + 3) + 1 ≤ B :=
        Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1)
          (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
      exact ⟨C, hCc, (hCd.trans hB).trans ((le_max_right d B).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow k _ (Nat.succ_pos _)))),
        (hCs.trans hB).trans (Nat.le_add_right _ _)⟩

private def exhaustionIUnionNC : CircuitClassExhaustion (⋃ k, NC k) where
  Level d n := {f : BooleanFunction n |
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single f) ∧
      C.depth ≤ d * (Nat.log 2 n + 1) ^ d ∧ C.size ≤ (n + 1) ^ d}
  mono {d₁ d₂ n} hd _ := fun ⟨C, hCc, hCd, hCs⟩ =>
    ⟨C, hCc, hCd.trans (Nat.mul_le_mul hd (Nat.pow_le_pow_right (Nat.succ_pos _) hd)),
      hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd)⟩
  covers M hM := by
    obtain ⟨k, hMk⟩ := Set.mem_iUnion.1 hM
    obtain ⟨c, s, hs, hC⟩ := PolylogDepth.mem_iff.1 hMk
    obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
    refine ⟨max k (max c (C_s + e_s)), 1, fun n hn => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    exact ⟨C, hCc, hCd.trans (Nat.mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))),
      hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_right _ _).trans (le_max_right _ _)))))⟩
  complete L := by
    rintro ⟨d, N₀, hL⟩
    exact Set.mem_iUnion.2 ⟨d, (exhaustionNC d).complete L ⟨d, N₀, hL⟩⟩

private def acc0Level (d n : ℕ) : Set (BooleanFunction n) :=
  {f : BooleanFunction n |
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate (d + 2).factorial)) (single f) ∧
      C.depth ≤ d ∧ C.size ≤ (n + 1) ^ d}

private theorem acc0Level_covers {M : Language Bool} (hM : M ∈ ACC0) :
    ∃ d N₀, ∀ n ≥ N₀, M.slice n ∈ acc0Level d n := by
  obtain ⟨q, hq2, hMq⟩ := mem_ACC0_iff.1 hM
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hMq
  obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
  set d₀ := max q (max d (C_s + e_s))
  refine ⟨d₀, 1, fun n hn => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  obtain ⟨C', heval, hdp, hsz⟩ := simulate_modGate_of_dvd (Nat.factorial_pos (d₀ + 2))
    (Nat.dvd_factorial (by omega) ((le_max_left q _).trans (by omega : d₀ ≤ d₀ + 2))) C
  exact ⟨C', fun x => (congrFun heval x).trans (hCc x),
    hdp.trans (hCd.trans ((le_max_left d _).trans (le_max_right q _))),
    hsz.trans (hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_right d _).trans (le_max_right q _))))))⟩

private theorem acc0Level_complete (L : Language Bool)
    (hL : ∃ d N₀, ∀ n ≥ N₀, L.slice n ∈ acc0Level d n) : L ∈ ACC0 := by
  obtain ⟨d, N₀, hL⟩ := hL
  refine mem_ACC0_iff.2 ⟨(d + 2).factorial,
    (show 2 ≤ d + 2 by omega).trans (Nat.self_le_factorial (d + 2)), ?_⟩
  let B : ℕ := (Finset.range N₀).sup fun m => 2 ^ m * (2 * m + 3) + 1
  refine ConstDepth.mem_iff.2 ⟨max d B, fun n => B + (n + 1) ^ d, by fun_prop, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · obtain ⟨C, hCc, hCd, hCs⟩ := hL n hn
    exact ⟨C, hCc, hCd.trans (le_max_left _ _), hCs.trans (Nat.le_add_left _ _)⟩
  · obtain ⟨C, hCc, hCd, hCs⟩ :=
      exists_extCircuit_of_booleanFunction (modGate (d + 2).factorial) (L.slice n)
    have hB : 2 ^ n * (2 * n + 3) + 1 ≤ B :=
      Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1)
        (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
    exact ⟨C, hCc, (hCd.trans hB).trans (le_max_right _ _),
      (hCs.trans hB).trans (Nat.le_add_right _ _)⟩

private def exhaustionACC0 : CircuitClassExhaustion ACC0 where
  Level := acc0Level
  mono {d₁ d₂ n} hd _ := fun ⟨C, hCc, hCd, hCs⟩ => by
    obtain ⟨C', heval, hdp, hsz⟩ := simulate_modGate_of_dvd (Nat.factorial_pos (d₂ + 2))
      (Nat.factorial_dvd_factorial (by omega : d₁ + 2 ≤ d₂ + 2)) C
    exact ⟨C', fun x => (congrFun heval x).trans (hCc x), hdp.trans (hCd.trans hd),
      hsz.trans (hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd))⟩
  covers _ hM := acc0Level_covers hM
  complete := acc0Level_complete

private theorem length_evalPrefix_add_le {n B : ℕ} (C : Circuit signature n 1) (hCs : C.size ≤ B) :
    (evalPrefix C).length + n ≤ n + 124 * (B + 1) * (n + B + 2) := by
  have hpre := length_evalPrefix_le C
  have hlog : Nat.log 2 (n + C.size + 1) + 1 ≤ n + B + 2 :=
    Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 124 (Nat.add_le_add_right hCs 1)) hlog
  omega

private def hardwireDeMorgan {n : ℕ} (p : List Bool) (U : Circuit signature (p.length + n) 1) :
    Circuit signature n 1 :=
  U.comp ((wordConstCircuit n fun i : Fin p.length => p[i]).append (Circuit.wiring signature id))

private theorem eval_hardwireDeMorgan {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) (x : BitString n) :
    (hardwireDeMorgan p U).eval interpretation x =
      U.eval interpretation (BitString.ofList (p.length + n) (p ++ List.ofFn x)) := by
  rw [hardwireDeMorgan, Circuit.eval_comp, Circuit.eval_append, eval_wordConstCircuit,
    Circuit.eval_wiring]
  congr 1; funext k
  simp only [BitString.ofList, Fin.append, Fin.addCases, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k.val < (p ++ List.ofFn x).length by simp), Option.getD_some]
  split_ifs with hk
  · simp [List.getElem_append_left hk]
  · simp [List.getElem_append_right (Nat.not_lt.1 hk), Fin.subNat]

private theorem depth_hardwireDeMorgan_le {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) :
    (hardwireDeMorgan p U).depth ≤ U.depth + 1 := by
  have h1 := depth_wordConstCircuit_le n (fun i : Fin p.length => p[i])
  circuit_bound [hardwireDeMorgan]

private theorem hardwireDeMorgan_computes_eval {n : ℕ} (C : Circuit signature n 1)
    (U : Circuit signature ((evalPrefix C).length + n) 1)
    (hUc : U.Computes interpretation
      (single (circuitEvalLanguage.slice ((evalPrefix C).length + n)))) :
    (hardwireDeMorgan (evalPrefix C) U).Computes interpretation (C.eval interpretation) :=
  fun x => funext fun o => by
    rw [Subsingleton.elim o 0, eval_hardwireDeMorgan,
      congrFun (hUc (BitString.ofList _ (evalPrefix C ++ List.ofFn x))) 0]
    simp [single, Language.slice, BitString.ofFn_ofList, mem_circuitEvalLanguage_evalPrefix]

private theorem PPoly_eq_NC_of_circuitEvalLanguage_mem_NC {k₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ NC k₀) : PPoly = NC k₀ := by
  obtain ⟨cU, sU, hsU, hU⟩ := PolylogDepth.mem_iff.1 hEval
  obtain ⟨cE, dE, hsE⟩ := polynomiallyBounded_iff_le.1 hsU
  refine Set.Subset.antisymm (fun L hL => ?_) (NC_subset_PPoly k₀)
  obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
  let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
  obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun n => Nbound n + 1)
    (by dsimp only [Nbound]; fun_prop)
  refine PolylogDepth.mem_iff.2 ⟨cU * (e + 1) ^ k₀ + 1, fun n => cE * (Nbound n + 1) ^ dE + 2,
    by dsimp only [Nbound]; fun_prop, fun n => ?_⟩
  obtain ⟨hCs, hCc⟩ := hCfam n
  set N := (evalPrefix (Cfam n)).length + n
  obtain ⟨U, hUc, hUd, hUs⟩ := hU N
  have hNle : N ≤ Nbound n := length_evalPrefix_add_le (Cfam n) hCs
  refine ⟨hardwireDeMorgan (evalPrefix (Cfam n)) U,
    fun x => (hardwireDeMorgan_computes_eval (Cfam n) U hUc x).trans (hCc x), ?_, ?_⟩
  · have hlogN : Nat.log 2 N + 1 ≤ (e + 1) * (Nat.log 2 n + 1) := by
      have h1 := ((Nat.log_mono_right hNle).trans
        ((Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (Nat.le_succ _)))).trans (he n)
      have h3 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
      nlinarith
    have hpow : (Nat.log 2 N + 1) ^ k₀ ≤ (e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀ := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogN k₀
    have hbase : 1 ≤ (Nat.log 2 n + 1) ^ k₀ := Nat.one_le_pow k₀ _ (Nat.succ_pos _)
    calc (hardwireDeMorgan (evalPrefix (Cfam n)) U).depth ≤ U.depth + 1 :=
          depth_hardwireDeMorgan_le _ _
      _ ≤ cU * (Nat.log 2 N + 1) ^ k₀ + 1 := Nat.add_le_add_right hUd 1
      _ ≤ cU * ((e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀) + (Nat.log 2 n + 1) ^ k₀ :=
          Nat.add_le_add (Nat.mul_le_mul_left cU hpow) hbase
      _ = (cU * (e + 1) ^ k₀ + 1) * (Nat.log 2 n + 1) ^ k₀ := by ring
  · simp only [hardwireDeMorgan, Circuit.size_comp, Circuit.size_append, size_wordConstCircuit,
      Circuit.size_wiring, add_zero]
    rw [Nat.add_comm 2 U.size]
    exact Nat.add_le_add_right ((hUs.trans (hsE N)).trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) dE))) 2

private theorem PPoly_subset_TC0_of_P_subset_TC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ TC0) :
    PPoly ⊆ TC0 := by
  obtain ⟨d₀, sE, hsE, hU⟩ :=
    ConstDepth.mem_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  intro L hL
  obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
  refine ConstDepth.mem_iff.2
    ⟨d₀ + 1, fun n => cE * (n + 124 * (p n + 1) * (n + p n + 2) + 1) ^ kE + 2, by fun_prop,
      fun n => ?_⟩
  obtain ⟨hCs, hCc⟩ := hCfam n
  set N := (evalPrefix (Cfam n)).length + n
  obtain ⟨U, hUc, hUd, hUs⟩ := hU N
  refine ⟨hardwirePrefix Unbounded.toExt (evalPrefix (Cfam n)) U, fun x => funext fun o => ?_,
    (depth_hardwirePrefix_le _ _ U).trans (Nat.add_le_add_right hUd 1), ?_⟩
  · rw [Subsingleton.elim o 0, eval_hardwirePrefix,
      congrFun (hUc (BitString.ofList _ (evalPrefix (Cfam n) ++ List.ofFn x))) 0]
    have hlen : (evalPrefix (Cfam n) ++ List.ofFn x).length = N := by simp [N]
    rw [Bool.eq_iff_iff, single_apply, Language.slice_eq_true_iff, BitString.ofFn_ofList hlen,
      mem_circuitEvalLanguage_evalPrefix, congrFun (hCc x) 0, single_apply]
  · rw [size_hardwirePrefix]
    exact Nat.add_le_add_right ((hUs.trans (hsE_le N)).trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left
        (Nat.add_le_add_right (length_evalPrefix_add_le (Cfam n) hCs) 1) kE))) 2

private theorem PPoly_subset_ACC0_of_P_subset_ACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ ACC0) :
    PPoly ⊆ ACC0 := by
  obtain ⟨d, m, hm, hPP⟩ := exists_uniform_depth_ACC0_of_P_subset_ACC0 hP
  exact fun L hL => let ⟨s, hs, hC⟩ := hPP L hL
    mem_ACC0_iff.2 ⟨m, hm, ConstDepth.mem_iff.2 ⟨d, s, hs, hC⟩⟩

/-! ### Part 3: Low-Depth Spine Equivalences -/

/-- **Williams (2016) constructive-useful equivalence for `TC⁰`**: `NEXP ⊄ TC⁰` iff there exists an
i.o.-nonempty `P/O(log N)`-constructive property with `NaturalProof.IsUseful TC0 C`
(`a.e.`-exclusion, equivalent inside this existential characterization to `i.o.`-usefulness in
[Williams2016, Theorem 1.1 & Footnote 10]). -/
theorem not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ TC0) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful TC0 C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    exhaustionTC0 (TC0_subset_NC_one.trans (NC_subset_PPoly 1)) PPoly_subset_TC0_of_P_subset_TC0

/-- **Williams (2016) constructive-useful equivalence for `NCᵏ`** (all `k : ℕ`, using
`NaturalProof.IsUseful (NC k)` per [Williams2016, Theorem 1.1 & Footnote 10]). -/
theorem not_NEXP_subset_NC_iff_exists_useful_PWithAdvice_log (k : ℕ) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ NC k) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful (NC k) C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    (exhaustionNC k) (NC_subset_PPoly k) fun hP =>
      (PPoly_eq_NC_of_circuitEvalLanguage_mem_NC
        (hP circuitEvalLanguage circuitEvalLanguage_mem_P)).le

/-- **Williams (2016) constructive-useful equivalence for `NC/poly = ⋃ k, NC k`** (using
`NaturalProof.IsUseful (⋃ k, NC k)` per [Williams2016, Theorem 1.1 & Footnote 10]). -/
theorem not_NEXP_subset_iUnion_NC_iff_exists_useful_PWithAdvice_log :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ ⋃ k, NC k) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful (⋃ k, NC k) C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    exhaustionIUnionNC (Set.iUnion_subset NC_subset_PPoly) fun hP => by
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
      exact (PPoly_eq_NC_of_circuitEvalLanguage_mem_NC hk₀).le.trans (Set.subset_iUnion NC k₀)

/-- **Williams (2016) constructive-useful equivalence for `ACC⁰`** (using
`NaturalProof.IsUseful ACC0` per [Williams2016, Theorem 1.1 & Footnote 10]). -/
theorem not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ ACC0) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful ACC0 C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    exhaustionACC0 ACC0_subset_PPoly PPoly_subset_ACC0_of_P_subset_ACC0

/-! ### Part 4: Unconditional `ACC⁰` Witness & Unconditional `TC⁰` Non-Largeness Equivalence -/

/-- **Unconditional non-vacuity on `ACC⁰`** (zero complexity assumptions): combining
`SymAnd.not_forall_NEXP_mem_ACC0` [Williams2014] with
`not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log` yields an unconditional i.o.-nonempty
`P/O(log N)`-constructive property useful against `ACC⁰`. -/
theorem exists_useful_ACC0_PWithAdvice_log_unconditional :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
      IsUseful ACC0 C ∧
      ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log.1
    (by have h := SymAnd.not_forall_NEXP_mem_ACC0; push Not at h; exact h)

/-- **Parity-thinning non-largeness remark** (original observation on `∃ᶠ n` nonemptiness vs.
`∀ᶠ n` density in `IsLarge`, instantiated at `TC⁰`): `NEXP ⊄ TC⁰` holds if and only if there exists
an i.o.-nonempty `P/O(log N)`-constructive property useful against `TC⁰` that fails `IsLarge` and
`IsNatural PPoly`. This uses no cryptographic assumptions or `TC⁰`-specific facts: zeroing out one
parity of `n` (tested in `P` via `Nat.log 2 T.length % 2 = b`) destroys `IsLarge` while preserving
i.o.-nonemptiness, usefulness, and `P/O(log N)`-constructivity. -/
theorem not_NEXP_subset_TC0_iff_exists_useful_nonLarge :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ TC0) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful TC0 C ∧
        (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
        ¬ IsLarge C ∧
        ¬ IsNatural PPoly C := by
  refine ⟨fun hNEXP => ?_, fun ⟨C, hne, huseful, hc, _, _⟩ =>
    not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log.2 ⟨C, hne, huseful, hc⟩⟩
  obtain ⟨C, hne, huseful, c, adv, hadv_len, A, ⟨v, hv, hvA⟩, hmem⟩ :=
    not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log.1 hNEXP
  obtain ⟨b, hb2, hb_freq⟩ : ∃ b < 2, ∃ᶠ n in atTop, n % 2 = b ∧ (C n).Nonempty := by
    by_contra! hnone
    exact hne <| ((hnone 0 (by omega)).and (hnone 1 (by omega))).mono fun n ⟨h0, h1⟩ hne_n => by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact hne_n.ne_empty (h0 h)
      · exact hne_n.ne_empty (h1 h)
  let C' : ∀ n, Set (BooleanFunction n) := fun n => if n % 2 = b then C n else ∅
  have hnotLarge' : ¬ IsLarge C' := by
    rintro ⟨k, hk⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hk
    have hle := hN (2 * N + (1 - b)) (by omega)
    rw [show C' (2 * N + (1 - b)) = ∅ from ite_eq_right (by omega), Set.ncard_empty,
      Nat.mul_zero] at hle
    exact (Nat.two_pow_pos _).not_ge hle
  let v' : List Bool × List Bool → Bool := fun p => v p && decide (Nat.log 2 p.2.length % 2 = b)
  refine ⟨C', hb_freq.mono fun n ⟨hmod, hne_n⟩ => by simpa only [C', hmod, ↓reduceIte] using hne_n,
    huseful.anti le_rfl fun n => by
      dsimp only [C']
      split_ifs
      · exact subset_rfl
      · exact Set.empty_subset _,
    ⟨c, adv, hadv_len, {p | v' p = true}, ⟨v', by polytime [v'], fun _ => Iff.rfl⟩, fun T => ?_⟩,
    hnotLarge', fun ⟨D, hDC, hlarge, _⟩ => hnotLarge' (hlarge.mono hDC)⟩
  change T ∈ truthTableLanguage C' ↔ v' (adv T.length, T) = true
  have hmemT : T ∈ truthTableLanguage C ↔ (adv T.length, T) ∈ A := hmem T
  simp only [v', Bool.and_eq_true, decide_eq_true_eq, ← hvA, ← hmemT]
  refine ⟨fun ⟨n, hlen, hf⟩ => ?_, fun ⟨⟨n, hlen, hf⟩, hlog_mod⟩ => ?_⟩
  · dsimp only [C'] at hf
    split_ifs at hf with hmod
    · exact ⟨⟨n, hlen, hf⟩, by rw [hlen, Nat.log_pow one_lt_two]; exact hmod⟩
    · exact False.elim hf
  · refine ⟨n, hlen, ?_⟩
    rw [hlen, Nat.log_pow one_lt_two] at hlog_mod
    dsimp only [C']
    rwa [ite_eq_left hlog_mod]

/-! ### Part 5: Limiting examples for the advice length and the thinning -/

/-- **An unconditional useful property with `N` bits of advice** [Shannon1949]: hardwiring one
Shannon-hard truth table per `n ≥ 16` yields an eventually-nonempty, non-large, `P/poly`-useful
(hence `TC⁰`/`NC¹`/`ACC⁰`-useful) property in `PWithAdvice id` (`N` bits of advice). So if `N` bits
replace `O(log N)` in Williams's equivalence for `P/poly`, the side asserting a useful property
holds unconditionally and says nothing about `NEXP ⊄ P/poly`. This does not show that `O(log N)`
is optimal: advice lengths between `O(log N)` and `N` are not addressed. -/
theorem exists_useful_PPoly_PWithAdvice_linear_unconditional :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∀ᶠ n in Filter.atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice id ∧
      ¬ IsLarge C := by
  classical
  have hex_hard (n : ℕ) (hn : 16 ≤ n) :
      ∃ f : BooleanFunction n, 2 ^ n / (5 * n) < complexity interpretation (single f) := by
    refine Set.nonempty_of_ncard_ne_zero (s := {f : BooleanFunction n |
      2 ^ n / (5 * n) < complexity interpretation (single f)}) fun h0 => ?_
    have hcard := two_pow_two_pow_le_two_mul_ncard_setOf_lt_complexity hn
    have hpos := Nat.two_pow_pos (2 ^ n)
    rw [h0] at hcard
    omega
  let fHard (n : ℕ) : BooleanFunction n :=
    if hn : 16 ≤ n then Classical.choose (hex_hard n hn) else fun _ => false
  let C : ∀ n, Set (BooleanFunction n) := fun n => if 16 ≤ n then {fHard n} else ∅
  let adv : ℕ → List Bool := Function.extend (fun n => 2 ^ n)
    (fun n => List.ofFn (MCSP.truthTable n (fHard n))) (fun N => List.replicate N false)
  have hpow_inj : Function.Injective (fun n => 2 ^ n) := Nat.pow_right_injective le_rfl
  let decider : List Bool × List Bool → Bool := fun p =>
    let m := Nat.log 2 p.2.length
    decide (16 ≤ m) && decide (p.2.length = 2 ^ m) && decide (p.1 = p.2)
  have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := by
    have hlog : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
        (encProd encBits encBits) encUnary := by polytime
    have hlen_eq : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.2.length = 2 ^ Nat.log 2 p.2.length))
        (encProd encBits encBits) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
        (ComputableInPolyTime.binary_two_pow.comp hlog)
    polytime [decider]
  refine ⟨C, (eventually_ge_atTop 16).mono fun n hn => by
      simp only [C, hn, ↓reduceIte, Set.singleton_nonempty],
    isUseful_PPoly_setOf_lt_complexity.anti le_rfl fun n f hf => by
      dsimp only [C] at hf
      split_ifs at hf with hn
      · rw [Set.mem_singleton_iff.1 hf]
        dsimp only [fHard]
        rw [dite_eq_left hn]
        exact Classical.choose_spec (hex_hard n hn)
      · exact False.elim hf,
    ⟨adv, fun N => ?_, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
      fun T => ?_⟩,
    not_isLarge_of_ncard_le_one fun n => by
      dsimp only [C]
      split_ifs
      · rw [Set.ncard_singleton]
      · rw [Set.ncard_empty]
        exact Nat.zero_le 1⟩
  · by_cases h : ∃ n, 2 ^ n = N
    · obtain ⟨n, rfl⟩ := h
      dsimp only [adv]
      rw [hpow_inj.extend_apply, List.length_ofFn]
      rfl
    · dsimp only [adv]
      rw [Function.extend_apply' _ _ _ h, List.length_replicate]
      rfl
  · change T ∈ truthTableLanguage C ↔ decider (adv T.length, T) = true
    simp only [decider, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨n, hlen, hf⟩ => ?_, fun ⟨⟨hm16, hlen⟩, hadv_eq⟩ => ?_⟩
    · dsimp only [C] at hf
      split_ifs at hf with hn
      · have hlog : Nat.log 2 T.length = n := by rw [hlen, Nat.log_pow one_lt_two]
        refine ⟨⟨hlog ▸ hn, by rw [hlog, hlen]⟩, ?_⟩
        dsimp only [adv]
        rw [hlen, hpow_inj.extend_apply, ← Set.mem_singleton_iff.1 hf]
        exact List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i _ _ => by
          simp only [List.getElem_ofFn, Equiv.apply_symm_apply]
      · exact False.elim hf
    · set m := Nat.log 2 T.length
      have hT_eq : T = List.ofFn (MCSP.truthTable m (fHard m)) := by
        dsimp only [adv] at hadv_eq
        rw [← hadv_eq, hlen, hpow_inj.extend_apply]
      rw [hT_eq, ofFn_mem_truthTableLanguage, Equiv.symm_apply_apply]
      simp only [C, hm16, ↓reduceIte, Set.mem_singleton_iff]

/-- **Unthinned singleton properties can fail to be useful**: for an even-`false`/odd-`parity`
language `L_eo`, the property `{L_eo.slice n}` is nonempty for all `n` and `L_eo ∉ AC⁰`
[Hastad1986], yet `{L_eo.slice n}` collides with `⊥ ∈ AC⁰` on all even lengths and therefore fails
`IsUseful AC0`. So `L ∉ AC⁰` alone does not make the unthinned singleton property useful. -/
theorem not_isUseful_unthinned_evenOdd_singleton :
    ∃ L : Language Bool,
      L ∉ AC0 ∧
      (∀ n, ({L.slice n} : Set (BooleanFunction n)).Nonempty) ∧
      ¬ IsUseful AC0 (fun n => {L.slice n}) := by
  let L_eo : Language Bool :=
    Language.ofSlices fun n => if n % 2 = 0 then fun _ => false else parity n
  have hnot_AC0 : L_eo ∉ AC0 := fun hmem => parity_notMem_AC0 <|
    ConstDepth.of_substitute (Signature.Hom.id _) (N := fun n => 2 * n + 1) (by fun_prop)
      (fun n j => if hj : j.val < n then .inl ⟨j.val, hj⟩ else .inr false) (fun n x => by
        have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
        simp only [L_eo, Language.slice_ofSlices, hodd, ↓reduceIte, parity, parityOn_eq_sum]
        let f : Fin n → Fin (2 * n + 1) := Fin.castLE (by omega)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun j _ hj => by
            have hjge : ¬ j.val < n := fun hlt =>
              hj (Finset.mem_image.2 ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp only [substitute, hjge, ↓reduceDIte, Sum.elim_inr, id_eq]; rfl,
          Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective (by omega) h]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [f, substitute, Fin.val_castLE, i.isLt, ↓reduceDIte, Sum.elim_inl, Fin.eta]) hmem
  refine ⟨L_eo, hnot_AC0, fun _ => Set.singleton_nonempty _, fun huseful => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (huseful ⊥ (ConstDepth.bot_mem (Signature.Hom.id _)))
  have hslice : (⊥ : Language Bool).slice (2 * N) = L_eo.slice (2 * N) := funext fun x => by
    simp only [L_eo, Language.slice_ofSlices, show (2 * N) % 2 = 0 by omega, ↓reduceIte]
    exact Bool.eq_false_iff.2 fun h => Language.slice_eq_true_iff.1 h
  exact hN (2 * N) (by omega) (Set.mem_singleton_iff.2 hslice)

end Cslib.Circuits.Boolean
