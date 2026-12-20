/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.StaticLocalPRG
public import CslibFrontier.Foundations.BooleanAnalysis.CorrelationImmunity
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local PRGs, `NC⁰_t-Avoid`, and Restricted Static Cell-Probe Lower Bounds

This module formalizes semantic `t`-local maps (`SemanticLocalMap`), Fourier-resilience degree
bounds (Siegenthaler), the Mossel–Shpilka–Trevisan linear distinguisher barrier for `t`-local PRGs
at stretch `O_t(n ^ ⌊t / 2⌋)`, low-weight `NC⁰_t-Avoid` existence bounds, and a restricted
even-`t = 2k` static cell-probe lower bound for `(k - 1)`-Fourier-resilient `w = 1` non-adaptive
decoders. It reuses `Cslib.CellProbe` from `CslibFrontier.Computability.CellProbe.StaticLocalPRG`
and the shared Boolean analysis / bit-string APIs in
`CslibFrontier.Foundations.Data.BitString.{Sign,Parity,Support}` and
`CslibFrontier.Foundations.BooleanAnalysis.{CorrelationImmunity,Fourier,Mobius,LowDegree}` and
`CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity`:

1. **Semantic `t`-local maps (`SemanticLocalMap`):**
   * Packages a semantic Boolean map `toFun : BitString n → BitString m` together with an explicit
     dependency-set witness `deps : Fin m → Finset (Fin n)` of size `≤ t` per output coordinate.
   * **Distinction from nearby notions:**
     - Unlike `Cslib.Complexity.LocalMap`
       (`CslibFrontier/Computability/Complexity/FineGrained/LocalMapCounting.lean`), which stores an
       explicit finite syntactic representation (`numVars : ℕ`, `outputs : List LocalOutput` with
       ordered variable scopes and tabulated truth tables) suitable for Turing-machine encodings
       and preimage counting, `SemanticLocalMap n m t` models arbitrary extensional functions
       `BitString n → BitString m` with bounded coordinate dependencies for Fourier/ANF lower
       bounds.
     - Unlike `Cslib.CellProbe.IsWordLocal`
       (`CslibFrontier/Computability/CellProbe/StaticLocalPRG.lean`), which is a `Prop`-valued
       semantic locality predicate on general `w`-bit word-memory maps `Mem S w → (Q → A)`,
       `SemanticLocalMap n m t` fixes Boolean (`w = 1`) bitstrings and bundles explicit dependency
       sets `deps j` directly as data.
2. **Fourier resilience (`IsFourierResilient`), local granularity, and Siegenthaler's Theorem:**
   * `IsFourierResilient f r` requires `BitString.fourierCoeff (signVal ∘ f) A = 0` for all
     `A.card ≤ r` (named distinctly from `Cslib.BitString.IsResilient` in
     `CslibFrontier.Probability.Resilience`), and `isFourierResilient_iff` identifies it with
     `BitString.IsCorrelationImmune r f ∧ 𝔼 x, signVal (f x) = 0`.
   * `abs_fourierCoeff_ge_of_dependsOn` derives `|f̂(A)| ≥ 1 / 2 ^ t` for nonzero Fourier
     coefficients of `t`-local Boolean functions via
     `BitString.exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree`.
   * **Siegenthaler's Theorem for `t`-local functions** (`siegenthaler_anf_degree_le`, after
     [Siegenthaler1984]): any `r`-Fourier-resilient (`r < t`) `t`-local Boolean function lies in
     `BitString.lowDegree (ZMod 2) (Fin n) (max 1 (t - r - 1))`, derived by restricting `f` to its
     dependency set `S` and applying `BitString.IsCorrelationImmune.totalDegree_le_card_sub` and
     `BitString.IsCorrelationImmune.totalDegree_le_card_sub_sub_one`.
3. **Unconditional Local PRG linear-distinguisher barrier at stretch `O_t(n ^ ⌊t / 2⌋)`:**
   * `localPRG_linear_distinguisher_barrier` ([MosselShpilkaTrevisan2006],
     [KortenPitassiImpagliazzo2025]): for every `t ≥ 2` and every `G : SemanticLocalMap n m t` with
     `m > monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2)`,
     there exists a non-empty XOR test `J : Finset (Fin m)` with
     `linearTestBias G.toFun J ≥ 1 / 2 ^ (2 * t + 1)`.
4. **Low-weight combinatorial `NC⁰_t-Avoid`:**
   * **Weight-1 avoidance for `(k - 1)`-Fourier-resilient `2 * k`-local maps
     (`exists_evenLocal_resilient_avoid`)** at `m > monomialCount n k` and for arbitrary `t`-local
     maps (`exists_kLocal_degree_avoid`) at `m > monomialCount n t`.
   * **Low-weight multi-branch avoidance (`exists_avoid_of_branch_nullspaces`,
     `hittingSet_linear_avoid`, `oddLocal_oneVar_restriction_avoid`):** guarantees an avoided
     string of Hamming weight at most `B` (yielding weight `≤ 2 ^ H.card` and weight `≤ 2`, which
     cannot be obtained by range-size pigeonhole when `2 ^ n` exceeds the weight-`≤ B` Hamming
     ball).
5. **Restricted even-`t = 2k` static cell-probe lower bound for `(k - 1)`-Fourier-resilient `w = 1`
   non-adaptive decoders:**
   * `static_cellProbe_resilient_quadratic_break_lb`: for even `t = 2 * k` (`k ≥ 1`), any
     **`(k - 1)`-Fourier-resilient**, `w = 1`, **non-adaptive** `2 * k`-probe `StaticScheme`
     solving a problem with full `𝔽₂`-affine span (such as `pointQueryProblem N`, which has only
     `N + 1` databases) must satisfy `N ≤ monomialCount S k ≤ (S + 1) ^ k` (via Siegenthaler 1984
     and degree-`k` `𝔽₂`-linearization).
   * **Scope note:** this bound requires the `(k - 1)`-Fourier-resilience assumption on the `w = 1`
     non-adaptive decoders (unrestricted `2 * k`-conjunctions solve `pointQueryProblem N` in
     `S = O(N ^ (1 / (2 * k)))`). Unrestricted `t ≥ 4` and general word-size `w ≥ 2` static
     cell-probe lower bounds from [KortenPitassiImpagliazzo2025] remain open/unformalized here.

## References

* [O. Korten, *The Hardest Explicit Construction*][Korten2021]
* [O. Korten, T. Pitassi, R. Impagliazzo, *Stronger Cell Probe Lower Bounds via Local
  PRGs*][KortenPitassiImpagliazzo2025]
* [E. Mossel, A. Shpilka, L. Trevisan, *On ε-Biased Generators in
  NC⁰*][MosselShpilkaTrevisan2006]
* [T. Siegenthaler, *Correlation-immunity of nonlinear combining functions for cryptographic
  applications*][Siegenthaler1984]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.CellProbe Finset
open scoped BigOperators

/-! ### Part 1: Semantic `t`-local maps (`SemanticLocalMap`) -/

/-- Semantic `t`-local Boolean map `BitString n → BitString m`: each output bit `j : Fin m`
depends on an explicit dependency set `deps j : Finset (Fin n)` of cardinality at most `t`.

Distinct from `Cslib.Complexity.LocalMap`
(`CslibFrontier.Computability.Complexity.FineGrained.LocalMapCounting`, an explicit syntactic
truth-table representation for Turing-machine encodings and preimage counting) and from
`Cslib.CellProbe.IsWordLocal` (`CslibFrontier.Computability.CellProbe.StaticLocalPRG`, a
`Prop`-valued locality predicate on `w`-bit word-memory maps `Mem S w → (Q → A)`). -/
structure SemanticLocalMap (n m t : ℕ) where
  /-- Underlying Boolean map `BitString n → BitString m`. -/
  toFun : BitString n → BitString m
  /-- Explicit dependency set of each output bit. -/
  deps : Fin m → Finset (Fin n)
  /-- Cardinality bound `|deps j| ≤ t` on every output bit. -/
  card_deps_le : ∀ j : Fin m, (deps j).card ≤ t
  /-- Semantic locality: output `j` depends only on input coordinates in `deps j`. -/
  dependsOn : ∀ j : Fin m, DependsOn (fun x => toFun x j) (deps j : Set (Fin n))

namespace SemanticLocalMap

/-- Convert any 1-bit `NonAdaptiveStaticScheme D (Fin m) Bool n 1 t` into a
`SemanticLocalMap n m t`. -/
private def ofNonAdaptiveStaticScheme {D : Type} {n m t : ℕ}
    (P : NonAdaptiveStaticScheme D (Fin m) Bool n 1 t) : SemanticLocalMap n m t where
  toFun x := P.tableMap (boolToMem x)
  deps j := Finset.univ.image (P.cells j)
  card_deps_le j := Finset.card_image_le.trans (by simp)
  dependsOn j x₁ x₂ hagree := by
    dsimp only [NonAdaptiveStaticScheme.tableMap]
    congr 1
    funext i
    simp only [boolToMem, hagree (P.cells j i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end SemanticLocalMap

/-! ### Part 2: Fourier resilience, local granularity, and Siegenthaler's Theorem -/

/-- A Boolean function `f : BitString n → Bool` is `r`-Fourier-resilient
(`IsFourierResilient f r`) if its Walsh–Fourier coefficients `BitString.fourierCoeff` vanish on
all subsets of cardinality at most `r` (in particular, `f` is balanced and uncorrelated with all
parities of weight `1, …, r`). Named distinctly from `Cslib.BitString.IsResilient`. -/
@[expose] def IsFourierResilient {n : ℕ} (f : BitString n → Bool) (r : ℕ) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ r → BitString.fourierCoeff (fun x => signVal (f x)) A = 0

/-- Subset-Möbius monomial expansion restricted to a dependency set `S`. -/
private theorem eq_sum_subsetMobius_smul_monomial_of_dependsOn {R : Type*} [CommRing R] {n : ℕ}
    {g : BitString n → R} {S : Finset (Fin n)} (hdep : DependsOn g (S : Set (Fin n))) :
    g = ∑ U ∈ S.powerset,
      subsetMobius (fun T => g fun v => decide (v ∈ T)) U • monomial R U := by
  funext x
  rw [eq_sum_subsetMobius_of_local (I := S) (fun _ _ h => hdep h) x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial_apply]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

/-- Every function on `BitString n` depending only on `S` (`S.card ≤ t`) lies in
`BitString.lowDegree R (Fin n) t`. -/
private theorem mem_lowDegree_of_dependsOn {R : Type*} [CommRing R] {n t : ℕ} {g : BitString n → R}
    {S : Finset (Fin n)} (hdep : DependsOn g (S : Set (Fin n))) (hSt : S.card ≤ t) :
    g ∈ lowDegree R (Fin n) t := by
  rw [eq_sum_subsetMobius_smul_monomial_of_dependsOn hdep]
  exact Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _
    (monomial_mem_lowDegree ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hSt))

/-- Locality vanishing of the subset Möbius transform: if `DependsOn g S`, then
`subsetMobius (fun T => g fun i => decide (i ∈ T)) M = 0` whenever `¬ M ⊆ S`. -/
private theorem subsetMobius_eq_zero_of_not_subset {R : Type*} [CommRing R] {n : ℕ}
    {g : BitString n → R} {S M : Finset (Fin n)} (hdep : DependsOn g (S : Set (Fin n)))
    (hnot : ¬ M ⊆ S) :
    subsetMobius (fun T => g fun i => decide (i ∈ T)) M = 0 := by
  have hfun : (fun T : Finset (Fin n) => g fun i => decide (i ∈ T)) =
      fun T => ∑ U ∈ S.powerset,
        subsetMobius (fun T' => g fun v => decide (v ∈ T')) U *
          monomial R U (fun i => decide (i ∈ T)) :=
    funext fun T => by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (eq_sum_subsetMobius_smul_monomial_of_dependsOn hdep) fun i => decide (i ∈ T)
  rw [hfun, subsetMobius_sum]
  exact Finset.sum_eq_zero fun U hU => by
    simp [subsetMobius_const_mul, subsetMobius_monomial,
      show U ≠ M from fun h => hnot (h ▸ Finset.mem_powerset.mp hU)]

/-- Granularity bound: any non-zero Fourier coefficient of a `t`-local Boolean function has
magnitude at least `1 / 2 ^ t` (derived directly from
`BitString.exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree`). -/
theorem abs_fourierCoeff_ge_of_dependsOn {n t : ℕ} {f : BitString n → Bool} {S A : Finset (Fin n)}
    (hdep : DependsOn f (S : Set (Fin n))) (hSt : S.card ≤ t)
    (hne : BitString.fourierCoeff (fun x => signVal (f x)) A ≠ 0) :
    (1 : ℝ) / (2 ^ t : ℝ) ≤ |BitString.fourierCoeff (fun x => signVal (f x)) A| := by
  obtain ⟨z, hz⟩ := exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree f
    (mem_lowDegree_of_dependsOn (fun _ _ h => congrArg signVal (hdep h)) hSt) A
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs fun h0 => hne (by simp [hz, h0])
  rw [hz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (t - 1))]
  exact (one_div_le_one_div_of_le (pow_pos two_pos _)
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le t 1))).trans
    (div_le_div_of_nonneg_right hz_abs (pow_nonneg zero_le_two _))

/-- `IsFourierResilient f r` is equivalent to `r`th-order correlation immunity
(`BitString.IsCorrelationImmune r f`) together with unbiasedness (`𝔼 x, signVal (f x) = 0`). -/
theorem isFourierResilient_iff {n : ℕ} {f : BitString n → Bool} {r : ℕ} :
    IsFourierResilient f r ↔ IsCorrelationImmune r f ∧ 𝔼 x, signVal (f x) = 0 :=
  ⟨fun h => ⟨fun A _ => h A, by simpa [fourierCoeff_empty] using h ∅ (Nat.zero_le r)⟩,
    fun ⟨hCI, hbal⟩ A hAr => A.eq_empty_or_nonempty.elim
      (fun h => by simpa [h, fourierCoeff_empty] using hbal) (fun h => hCI A h hAr)⟩

/-- Restricting a function depending only on `S` to `S → Bool` preserves Fourier coefficients
on subsets of `S`. -/
private theorem fourierCoeff_restrict_eq {n : ℕ} {f : BitString n → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn f (S : Set (Fin n))) (A : Finset S) :
    BitString.fourierCoeff
        (fun y : S → Bool => signVal (f fun i => if hi : i ∈ S then y ⟨i, hi⟩ else false)) A =
      BitString.fourierCoeff (fun x => signVal (f x))
        (A.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Bool)
  rw [BitString.fourierCoeff, BitString.fourierCoeff,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.sum_equiv e _ (fun p =>
      signVal (f fun i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else false) * chi ℝ A p.1)
      fun x => by
        have hf : f x = f (fun i => if hi : i ∈ S then (e x).1 ⟨i, hi⟩ else false) :=
          hdep fun i hi => by simp [e, Finset.mem_coe.mp hi]
        rw [hf]
        simp [chi, e],
    Fintype.sum_prod_type]
  have hcard : Fintype.card (BitString n) =
      Fintype.card (S → Bool) * Fintype.card ({j : Fin n // j ∉ S} → Bool) :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul,
    mul_comm (Fintype.card ({j : Fin n // j ∉ S} → Bool) : ℝ), ← Finset.sum_mul]
  exact (mul_div_mul_right _ _
    (by positivity : (Fintype.card ({j : Fin n // j ∉ S} → Bool) : ℝ) ≠ 0)).symm

/-- Lifting a degree-`≤ d` function on `S → Bool` back to `BitString n` by coordinate projection
preserves `lowDegree`. -/
private theorem mem_lowDegree_comp_restrict {R : Type*} [CommRing R] {n d : ℕ} {S : Finset (Fin n)}
    {g : (S → Bool) → R} (hg : g ∈ lowDegree R S d) :
    (fun x : BitString n => g fun i => x i.val) ∈ lowDegree R (Fin n) d := by
  let L : ((S → Bool) → R) →ₗ[R] (BitString n → R) :=
    LinearMap.funLeft R R fun (x : BitString n) (i : S) => x i.val
  refine (Submodule.span_le.2 ?_ : lowDegree R S d ≤ (lowDegree R (Fin n) d).comap L) hg
  rintro _ ⟨U, hU, rfl⟩
  have hmon : L (monomial R U) = monomial R (U.map ⟨Subtype.val, Subtype.val_injective⟩) :=
    funext fun x => by simp [L, monomial]
  rw [SetLike.mem_coe, Submodule.mem_comap, hmon]
  exact monomial_mem_lowDegree (by simpa using hU)

/-- **Siegenthaler's Degree-Resilience Theorem for `t`-local functions** (after
[Siegenthaler1984], via `BitString.IsCorrelationImmune.totalDegree_le_card_sub` and
`BitString.IsCorrelationImmune.totalDegree_le_card_sub_sub_one`): if `f : BitString n → Bool`
depends on at most `t` variables (`DependsOn f S`, `S.card ≤ t`) and is `r`-Fourier-resilient
(`r < t`), then `x ↦ bitVal (ZMod 2) (f x)` has `𝔽₂`-degree at most `max 1 (t - r - 1)`.
In particular:
* for even `t = 2 * k` (`k ≥ 1`) and `r = k - 1`, `deg_{𝔽₂}(f) ≤ k`;
* for odd `t = 2 * k + 1` (`k ≥ 1`) and `r = k`, `deg_{𝔽₂}(f) ≤ k`. -/
theorem siegenthaler_anf_degree_le {n t r : ℕ} {f : BitString n → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn f (S : Set (Fin n))) (hSt : S.card ≤ t) (hres : IsFourierResilient f r)
    (hrt : r < t) :
    (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) (Fin n) (max 1 (t - r - 1)) := by
  classical
  let fS (y : S → Bool) : Bool := f fun i => if hi : i ∈ S then y ⟨i, hi⟩ else false
  obtain ⟨hCI, hbal⟩ := isFourierResilient_iff.mp hres
  have hCI_S : IsCorrelationImmune r fS := fun A hAne hAr => by
    rw [fourierCoeff_restrict_eq hdep A]
    exact hCI _ hAne.map (by simpa using hAr)
  have hbal_S : 𝔼 y : S → Bool, signVal (fS y) = 0 := by
    rw [← fourierCoeff_empty, fourierCoeff_restrict_eq hdep ∅, Finset.map_empty,
      fourierCoeff_empty, hbal]
  have hdeg_S : totalDegree (fun y : S → Bool => bitVal (ZMod 2) (fS y)) ≤ max 1 (t - r - 1) := by
    have hcard : Fintype.card S ≤ t := by simpa using hSt
    by_cases hrS : r + 1 < Fintype.card S
    · exact (hCI_S.totalDegree_le_card_sub_sub_one (R := ZMod 2) hbal_S hrS).trans (by omega)
    · exact (hCI_S.totalDegree_le_card_sub (R := ZMod 2)).trans (by omega)
  have heq : (fun x : BitString n => bitVal (ZMod 2) (f x)) =
      fun x => bitVal (ZMod 2) (fS fun i => x i.val) :=
    funext fun x => congrArg (bitVal (ZMod 2)) (hdep fun i hi => by simp [Finset.mem_coe.mp hi])
  exact heq ▸ mem_lowDegree_comp_restrict (totalDegree_le_iff_mem_lowDegree.mp hdeg_S)

/-! ### Part 3: Local PRG linear-distinguisher barrier at stretch `O_t(n ^ ⌊t / 2⌋)` -/

/-- Number of Boolean monomials of degree `≤ k` on `n` variables:
`monomialCount n k = ∑ d ∈ range (k + 1), C(n, d)`. -/
@[expose] def monomialCount (n k : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (k + 1), Nat.choose n d

/-- Number of non-empty subsets of `Fin n` of size `≤ r`:
`nonemptySubsetCount n r = ∑ d ∈ Icc 1 r, C(n, d)`. -/
@[expose] def nonemptySubsetCount (n r : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 r, Nat.choose n d

/-- Exact count of subsets `M ⊆ U` whose cardinality lies in `I`. -/
private theorem card_filter_subset_card_mem {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (I : Finset ℕ) :
    (Finset.univ.filter fun M : Finset α => M ⊆ U ∧ M.card ∈ I).card =
      ∑ d ∈ I, U.card.choose d := by
  classical
  have hpart : (Finset.univ.filter fun M : Finset α => M ⊆ U ∧ M.card ∈ I) =
      I.biUnion (U.powersetCard ·) := by
    ext M
    simp [and_comm]
  rw [hpart, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro d₁ _ d₂ _ hne
    exact Finset.disjoint_left.mpr fun M h1 h2 =>
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- Exact count of subsets of `Fin n` of cardinality `≤ k`. -/
private theorem card_filter_card_le_eq_monomialCount (n k : ℕ) :
    #{M : Finset (Fin n) | #M ≤ k} = monomialCount n k := by
  simpa [monomialCount, Nat.lt_succ_iff] using
    card_filter_subset_card_mem (Finset.univ : Finset (Fin n)) (Finset.range (k + 1))

/-- Subset of `Finset (Fin n)` of cardinality in `[1, r]`. -/
private def nonemptyBoundedSets (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T => 1 ≤ T.card ∧ T.card ≤ r

private theorem card_nonemptyBoundedSets (n r : ℕ) :
    (nonemptyBoundedSets n r).card = nonemptySubsetCount n r := by
  simpa [nonemptyBoundedSets, nonemptySubsetCount] using
    card_filter_subset_card_mem (Finset.univ : Finset (Fin n)) (Finset.Icc 1 r)

/-- Exact bias of the linear (XOR) distinguisher `J : Finset (Fin m)` on generator
`G : BitString n → BitString m`: `|E_x[χ_J(G(x))]|`.
Since a uniform `y : BitString m` has bias `0` for every non-empty `J`, the distinguishing
advantage of `parityOn J` against `G(U_n)` vs `U_m` is `linearTestBias G J / 2`. -/
@[expose] noncomputable def linearTestBias {n m : ℕ} (G : BitString n → BitString m)
    (J : Finset (Fin m)) : ℝ :=
  |𝔼 x : BitString n, chi ℝ J (G x)|

/-- Second moment expansion for a `±1`-signed sum of output signs. -/
private theorem expect_sq_signedSum_eq {n m : ℕ} (G : BitString n → BitString m)
    (L : Finset (Fin m)) (σ : Fin m → ℝ) (hσ_sq : ∀ j, σ j * σ j = 1) :
    𝔼 x : BitString n, (∑ j ∈ L, σ j * signVal (G x j)) ^ 2 =
      (L.card : ℝ) +
        ∑ p ∈ L.offDiag, σ p.1 * σ p.2 * 𝔼 x : BitString n, chi ℝ {p.1, p.2} (G x) := by
  classical
  have hpt (x : BitString n) : (∑ j ∈ L, σ j * signVal (G x j)) ^ 2 =
      (L.card : ℝ) + ∑ p ∈ L.offDiag, σ p.1 * σ p.2 * chi ℝ {p.1, p.2} (G x) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag L,
      Finset.sum_union (Finset.disjoint_diag_offDiag L), Finset.sum_diag]
    congr 1
    · simp [mul_mul_mul_comm, hσ_sq, signVal_mul_self]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [chi_eq_prod_signVal, Finset.prod_pair (Finset.mem_offDiag.mp hp).2.2]
      ring
  simp only [hpt, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sum_comm, ← Finset.mul_expect]

/-- **Cauchy–Schwarz / Parseval 2-Output Collision Lemma:**
if a cluster `L : Finset (Fin m)` of at least `2 ^ (2 * t + 1)` outputs all correlate with the
same input parity `T` at magnitude `|fourierCoeff (signVal ∘ G · j) T| ≥ 1 / 2 ^ t`, then there
exist two distinct outputs `j₁ ≠ j₂` in `L` whose XOR has bias at least `1 / 2 ^ (2 * t + 1)`. -/
theorem exists_pair_bias_of_correlated_cluster {n m t : ℕ} (G : BitString n → BitString m)
    (T : Finset (Fin n)) (L : Finset (Fin m))
    (hLcard : 2 ^ (2 * t + 1) ≤ L.card)
    (hcorr : ∀ j ∈ L,
      (1 : ℝ) / (2 ^ t : ℝ) ≤ |BitString.fourierCoeff (fun x => signVal (G x j)) T|) :
    ∃ j₁ ∈ L, ∃ j₂ ∈ L, j₁ ≠ j₂ ∧
      (1 : ℝ) / (2 ^ (2 * t + 1) : ℝ) ≤ linearTestBias G {j₁, j₂} := by
  classical
  let σ (j : Fin m) : ℝ :=
    if 0 ≤ BitString.fourierCoeff (fun x => signVal (G x j)) T then 1 else -1
  have hσ_mul (j : Fin m) : σ j * BitString.fourierCoeff (fun x => signVal (G x j)) T =
      |BitString.fourierCoeff (fun x => signVal (G x j)) T| := by
    dsimp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hσ_abs (j : Fin m) : |σ j| = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  let Z (x : BitString n) : ℝ := ∑ j ∈ L, σ j * signVal (G x j)
  have hsq_lb : ((L.card : ℝ) / (2 ^ t : ℝ)) ^ 2 ≤
      (L.card : ℝ) + ∑ p ∈ L.offDiag, linearTestBias G {p.1, p.2} := by
    have hsum_lb : (L.card : ℝ) / (2 ^ t : ℝ) ≤ BitString.fourierCoeff Z T := by
      have hZ : BitString.fourierCoeff Z T =
          ∑ j ∈ L, |BitString.fourierCoeff (fun x => signVal (G x j)) T| := by
        simp only [BitString.fourierCoeff, Z, Finset.sum_mul, Finset.expect_sum_comm, mul_assoc,
          ← Finset.mul_expect]
        exact Finset.sum_congr rfl fun j _ => hσ_mul j
      rw [hZ]
      simpa [div_eq_mul_inv] using Finset.sum_le_sum fun j hj => hcorr j hj
    have hparseval : (BitString.fourierCoeff Z T) ^ 2 ≤ 𝔼 x : BitString n, (Z x) ^ 2 := by
      rw [expect_sq_eq_sum_fourierCoeff_sq]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ T)
    refine ((pow_le_pow_left₀ (by positivity) hsum_lb 2).trans hparseval).trans ?_
    rw [expect_sq_signedSum_eq G L σ fun j => by rw [← sq, ← sq_abs, hσ_abs, one_pow]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun p _ => ?_)
    simpa [hσ_abs, linearTestBias] using
      le_abs_self (σ p.1 * σ p.2 * 𝔼 x : BitString n, chi ℝ {p.1, p.2} (G x))
  by_contra hall
  push Not at hall
  have hupper : ∑ p ∈ L.offDiag, linearTestBias G {p.1, p.2} ≤
      ((L.card : ℝ) ^ 2 - (L.card : ℝ)) / (2 ^ (2 * t + 1) : ℝ) := by
    have hle := Finset.sum_le_sum fun p hp =>
      (hall p.1 (Finset.mem_offDiag.mp hp).1 p.2 (Finset.mem_offDiag.mp hp).2.1
        (Finset.mem_offDiag.mp hp).2.2).le
    simpa [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self L.card), sq, div_eq_mul_inv] using hle
  have hpow : (2 ^ (2 * t + 1) : ℝ) = 2 * ((2 : ℝ) ^ t) ^ 2 := by ring
  have hL_real : 2 * ((2 : ℝ) ^ t) ^ 2 ≤ (L.card : ℝ) := hpow ▸ by exact_mod_cast hLcard
  have hcomb : ((L.card : ℝ) / (2 ^ t : ℝ)) ^ 2 ≤
      (L.card : ℝ) + ((L.card : ℝ) ^ 2 - (L.card : ℝ)) / (2 * ((2 : ℝ) ^ t) ^ 2) := by
    linarith [hpow ▸ hupper]
  have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ t) ^ 2)
  field_simp at hmul
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  match a with
  | 0 => absurd rfl h
  | 1 => rfl

/-- Helper: relate `bitVal (ZMod 2) (parityOn A x)` to the `ZMod 2` sum of `bitVal (ZMod 2) (x i)`.
-/
private theorem bitVal_parityOn_zmod2 {n : ℕ} (A : Finset (Fin n)) (x : BitString n) :
    bitVal (ZMod 2) (parityOn A x) = ∑ i ∈ A, bitVal (ZMod 2) (x i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [parityOn_insert ha, Finset.sum_insert ha, ← ih]
    cases x a <;> cases parityOn s x <;> decide

/-- **`𝔽₂`-Linear Dependency Lemma for Low-Degree Maps:**
if `H : Finset (Fin m)` has cardinality `> monomialCount n k` and every output `j ∈ H` lies in
`BitString.lowDegree (ZMod 2) (Fin n) k`, then there exists a non-empty subset `J ⊆ H` such that
`parityOn J (G x) = false` identically for all `x : BitString n`. -/
private theorem exists_parity_zero_of_lowDegree {n m k : ℕ} (G : BitString n → BitString m)
    (H : Finset (Fin m)) (hH : monomialCount n k < H.card)
    (hdeg : ∀ j ∈ H, (fun x => bitVal (ZMod 2) (G x j)) ∈ lowDegree (ZMod 2) (Fin n) k) :
    ∃ J : Finset (Fin m), J ⊆ H ∧ J.Nonempty ∧
      ∀ x : BitString n, parityOn J (G x) = false := by
  classical
  let T : (H → ZMod 2) →ₗ[ZMod 2] lowDegree (ZMod 2) (Fin n) k :=
    Fintype.linearCombination (ZMod 2) fun j : H =>
      (⟨fun x => bitVal (ZMod 2) (G x j.val), hdeg j.val j.property⟩ :
        lowDegree (ZMod 2) (Fin n) k)
  obtain ⟨lam, hlam_ker, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    T.ker_ne_bot_of_finrank_lt <| by
      simpa [finrank_lowDegree, card_filter_card_le_eq_monomialCount] using hH
  let J : Finset (Fin m) :=
    (H.attach.filter (lam · = 1)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hJne : J.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hlam_ne
    exact ⟨j.val, Finset.mem_map.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, zmod2_eq_one_of_ne_zero hj⟩, rfl⟩⟩
  refine ⟨J, fun j hj => ?_, hJne, fun x => ?_⟩
  · obtain ⟨⟨_, h⟩, _, rfl⟩ := Finset.mem_map.mp hj
    exact h
  · have hz : bitVal (ZMod 2) (parityOn J (G x)) = 0 := by
      rw [bitVal_parityOn_zmod2, Finset.sum_map, Finset.sum_filter, ← Finset.univ_eq_attach]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_congr rfl fun j _ =>
        show (if lam j = 1 then bitVal (ZMod 2) (G x j.val) else 0) =
            lam j * bitVal (ZMod 2) (G x j.val) from
          match lam j with | 0 => by simp | 1 => by simp]
      have hval := congrArg (fun v : lowDegree (ZMod 2) (Fin n) k => v.val x)
        (LinearMap.mem_ker.mp hlam_ker)
      simpa [T, Fintype.linearCombination_apply, Submodule.coe_sum, Finset.sum_apply,
        smul_eq_mul] using hval
    exact Bool.eq_false_iff.mpr fun hp => by simp [hp] at hz

/-- Weight-1 avoided string from a constant-zero parity relation `∀ x, parityOn J (G x) = false`.
-/
private theorem exists_weightOne_avoid_of_parity_zero {n m : ℕ} {G : BitString n → BitString m}
    {J : Finset (Fin m)} (hJne : J.Nonempty)
    (hzero : ∀ x : BitString n, parityOn J (G x) = false) :
    ∃ y : BitString m, y ∉ Set.range G ∧ BitString.weight y = 1 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hJne
  refine ⟨Function.update (fun _ => false) j₀ true, ?_, by
    simpa [BitString.weight] using weight_update_true (x := fun _ : Fin m => false) (i := j₀) rfl⟩
  rintro ⟨x, hx⟩
  have h1 := hx ▸ hzero x
  rw [parityOn_eq_xor_erase hj₀, Function.update_self,
    parityOn_update_of_notMem (Finset.notMem_erase j₀ J), parityOn_eq_sum] at h1
  simp [← Bool.zero_eq_false] at h1

/-- **Unconditional Local PRG Linear Distinguisher Barrier** ([MosselShpilkaTrevisan2006],
[KortenPitassiImpagliazzo2025]):
for every locality `t ≥ 2` and every `t`-local map `G : SemanticLocalMap n m t`, whenever
`m > monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2)`
(`= O_t(n ^ ⌊t / 2⌋)`), there exists a non-empty linear (XOR) distinguisher `J : Finset (Fin m)`
with `linearTestBias G.toFun J ≥ 1 / 2 ^ (2 * t + 1)`. -/
theorem localPRG_linear_distinguisher_barrier {n m t : ℕ} (ht : 2 ≤ t)
    (G : SemanticLocalMap n m t)
    (hm : monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2) < m) :
    ∃ J : Finset (Fin m), J.Nonempty ∧
      (1 : ℝ) / (2 ^ (2 * t + 1) : ℝ) ≤ linearTestBias G.toFun J := by
  classical
  set r := (t - 1) / 2
  set k := t / 2
  by_cases hunbal : ∃ j : Fin m, BitString.fourierCoeff (fun x => signVal (G.toFun x j)) ∅ ≠ 0
  · obtain ⟨j, hj⟩ := hunbal
    refine ⟨{j}, Finset.singleton_nonempty j, (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega) : (2 ^ t : ℝ) ≤ 2 ^ (2 * t + 1))).trans ?_⟩
    simpa [linearTestBias, fourierCoeff_empty, chi_singleton] using
      abs_fourierCoeff_ge_of_dependsOn (G.dependsOn j) (G.card_deps_le j) hj
  · push Not at hunbal
    let H := (Finset.univ : Finset (Fin m)).filter fun j =>
      IsFourierResilient (fun x => G.toFun x j) r
    have hHL : H.card + Hᶜ.card = m := by simp [Finset.card_add_card_compl]
    by_cases hH : monomialCount n k < H.card
    · obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree G.toFun H hH fun j hj => by
        simpa only [show max 1 (t - r - 1) = k by omega] using
          siegenthaler_anf_degree_le (G.dependsOn j) (G.card_deps_le j) (Finset.mem_filter.mp hj).2
            (by omega)
      refine ⟨J, hJne, ?_⟩
      simpa [linearTestBias, chi_eq_signVal_parityOn, hzero] using
        (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ (2 * t + 1))
    · have hsub : Hᶜ ⊆ (nonemptyBoundedSets n r).biUnion fun T =>
          Hᶜ.filter fun j => BitString.fourierCoeff (fun x => signVal (G.toFun x j)) T ≠ 0 := by
        intro j hj
        have hnr : ¬ IsFourierResilient (fun x => G.toFun x j) r := by simpa [H] using hj
        obtain ⟨T, hTr, hTne⟩ : ∃ T, T.card ≤ r ∧
            BitString.fourierCoeff (fun x => signVal (G.toFun x j)) T ≠ 0 := by
          unfold IsFourierResilient at hnr
          push Not at hnr
          exact hnr
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.one_le_iff_ne_zero.mpr fun h0 => hTne (Finset.card_eq_zero.mp h0 ▸ hunbal j), hTr⟩,
          Finset.mem_filter.mpr ⟨hj, hTne⟩⟩
      have hex : ∃ T ∈ nonemptyBoundedSets n r, 2 ^ (2 * t + 1) ≤
          (Hᶜ.filter fun j =>
            BitString.fourierCoeff (fun x => signVal (G.toFun x j)) T ≠ 0).card := by
        by_contra h
        push Not at h
        have hle : Hᶜ.card ≤ 2 ^ (2 * t + 1) * nonemptySubsetCount n r :=
          ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
            ((Finset.sum_le_sum fun T hT => (h T hT).le).trans_eq
              (by simp [card_nonemptyBoundedSets, Nat.mul_comm]))
        omega
      obtain ⟨T, -, hTcard⟩ := hex
      obtain ⟨j₁, _, j₂, _, _, hbias⟩ := exists_pair_bias_of_correlated_cluster G.toFun T _ hTcard
        fun j hj => abs_fourierCoeff_ge_of_dependsOn (G.dependsOn j) (G.card_deps_le j)
          (Finset.mem_filter.mp hj).2
      exact ⟨{j₁, j₂}, Finset.insert_nonempty _ _, hbias⟩

/-! ### Part 4: `NC⁰_t-Avoid` — Low-Weight Combinatorial Avoidance -/

private theorem lowDegree_of_evenLocal_resilient {n m k : ℕ} (hk : 1 ≤ k)
    (G : SemanticLocalMap n m (2 * k))
    (hres : ∀ j : Fin m, IsFourierResilient (fun x => G.toFun x j) (k - 1)) :
    ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (fun x => bitVal (ZMod 2) (G.toFun x j)) ∈ lowDegree (ZMod 2) (Fin n) k := by
  intro j _
  have hmax : max 1 (2 * k - (k - 1) - 1) = k := by omega
  have h := siegenthaler_anf_degree_le (G.dependsOn j) (G.card_deps_le j) (hres j) (by omega)
  rwa [hmax] at h

private theorem lowDegree_of_localMap {n m t : ℕ} (G : SemanticLocalMap n m t) :
    ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (fun x => bitVal (ZMod 2) (G.toFun x j)) ∈ lowDegree (ZMod 2) (Fin n) t :=
  fun j _ => mem_lowDegree_of_dependsOn
    (fun _ _ h => congrArg (bitVal (ZMod 2)) (G.dependsOn j h)) (G.card_deps_le j)

/-- **Quadratic-Stretch Weight-1 Avoidance for `(k - 1)`-Fourier-Resilient `2 * k`-Local Maps:**
every `(k - 1)`-Fourier-resilient `(2 * k)`-local map (`k ≥ 1`) with stretch `m > monomialCount n k`
(`= O_k(n ^ (t / 2))`) admits an avoided vector `y ∉ Set.range G.toFun` of Hamming weight `1`. -/
theorem exists_evenLocal_resilient_avoid {n m k : ℕ} (hk : 1 ≤ k)
    (G : SemanticLocalMap n m (2 * k))
    (hres : ∀ j : Fin m, IsFourierResilient (fun x => G.toFun x j) (k - 1))
    (hm : monomialCount n k < m) :
    ∃ y : BitString m, y ∉ Set.range G.toFun ∧ BitString.weight y = 1 := by
  obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree G.toFun Finset.univ
    (by simpa using hm) (lowDegree_of_evenLocal_resilient hk G hres)
  exact exists_weightOne_avoid_of_parity_zero hJne hzero

/-- **General `t`-Local Weight-1 Avoidance at Degree-`t` Stretch:**
every `t`-local map `G : SemanticLocalMap n m t` with `m > monomialCount n t` admits an avoided
vector `y ∉ Set.range G.toFun` of Hamming weight `1`. -/
theorem exists_kLocal_degree_avoid {n m t : ℕ} (G : SemanticLocalMap n m t)
    (hm : monomialCount n t < m) :
    ∃ y : BitString m, y ∉ Set.range G.toFun ∧ BitString.weight y = 1 := by
  obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree G.toFun Finset.univ
    (by simpa using hm) (lowDegree_of_localMap G)
  exact exists_weightOne_avoid_of_parity_zero hJne hzero

private theorem linearIndependent_snoc_of_notMem_span {m k : ℕ}
    {L : Fin k → (Fin m → ZMod 2)} (hLind : LinearIndependent (ZMod 2) L)
    {v : Fin m → ZMod 2} (hvW : v ∉ Submodule.span (ZMod 2) (Set.range L)) :
    LinearIndependent (ZMod 2) (Fin.snoc L v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hlast : g (Fin.last k) = 0 := by
    by_contra hne
    rw [zmod2_eq_one_of_ne_zero hne, one_smul] at hsum
    exact hvW ((eq_neg_of_add_eq_zero_right hsum) ▸ Submodule.neg_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  exact Fin.lastCases hlast
    (Fintype.linearIndependent_iff.mp hLind _ (by simpa [hlast] using hsum))

private theorem surjective_rowMap_of_linearIndependent {m B : ℕ}
    {L : Fin B → (Fin m → ZMod 2)} (hLind : LinearIndependent (ZMod 2) L) :
    Function.Surjective (fun (y : Fin m → ZMod 2) (b : Fin B) => ∑ j : Fin m, L b j * y j) := by
  let A : Matrix (Fin B) (Fin m) (ZMod 2) := Matrix.of L
  change Function.Surjective A.mulVecLin
  by_contra hnot
  have hlt : A.rank < Fintype.card (Fin B) := by
    rw [← Matrix.finrank_range_mulVecLin, ← Module.finrank_fintype_fun_eq_card (ZMod 2)]
    exact Submodule.finrank_lt fun htop => hnot fun z =>
      LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
  obtain ⟨g, hg0, hgA⟩ := Matrix.exists_vecMul_eq_zero_of_rank_lt A hlt
  exact hg0 <| funext fun b => (Fintype.linearIndependent_iff.mp hLind) g
    (funext fun j => by simpa [A, Matrix.vecMul, dotProduct, mul_comm] using congrFun hgA j) b

private theorem exists_minSupport_sol_le {m B : ℕ} (L : Fin B → (Fin m → ZMod 2))
    (target : Fin B → ZMod 2)
    (hex : ∃ yZ : Fin m → ZMod 2, ∀ b : Fin B, ∑ j : Fin m, L b j * yZ j = target b) :
    ∃ yZ : Fin m → ZMod 2,
      (∀ b : Fin B, ∑ j : Fin m, L b j * yZ j = target b) ∧
      (Finset.univ.filter fun j => yZ j ≠ 0).card ≤ B := by
  classical
  let col (j : Fin m) (b : Fin B) : ZMod 2 := L b j
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod 2) (Set.range col)
  have ht_mem : target ∈ Submodule.span (ZMod 2) s := by
    rw [hs_span]
    obtain ⟨yZ₀, hyZ₀⟩ := hex
    rw [show target = ∑ j : Fin m, yZ₀ j • col j from
      funext fun b => by simpa [col, mul_comm] using (hyZ₀ b).symm]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨f, hf_supp, hf_sum⟩ := Submodule.mem_span_set.mp ht_mem
  let idx (v : s) : Fin m := (hs_sub v.property).choose
  let yZ (j : Fin m) : ZMod 2 := ∑ v : s, if idx v = j then f v.val else 0
  refine ⟨yZ, fun b => ?_, ?_⟩
  · have hsupp : ∑ v : s, f v.val * v.val b = ∑ v ∈ f.support, f v * v b := by
      rw [← Finset.sum_subtype s.toFinset (fun _ => Set.mem_toFinset) (fun v => f v * v b)]
      exact (Finset.sum_subset (fun v hv => Set.mem_toFinset.mpr (hf_supp hv))
        fun v _ hv => by simp [Finsupp.notMem_support_iff.mp hv]).symm
    have hsum : ∑ j : Fin m, L b j * yZ j = ∑ v : s, f v.val * v.val b := by
      simp only [yZ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        show L b (idx v) = v.val b from congrFun (hs_sub v.property).choose_spec b, mul_comm]
    simpa [Finsupp.sum, smul_eq_mul, hsum, hsupp] using congrFun hf_sum b
  · refine (Finset.card_le_card (t := Finset.univ.image idx) fun j hj => ?_).trans
      (Finset.card_image_le.trans (by simpa using hs_li.fintype_card_le_finrank))
    obtain ⟨v, -, hvn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by
      by_contra h
      exact hvn (by simp [h])⟩

/-- **Multi-Branch Simultaneous Low-Weight Linear-Subspace Avoidance (`𝔽₂`):**
if the input domain `BitString n` is covered by `B` branches `branch : Fin B → Set (BitString n)`
and on each branch `b` the `𝔽₂` linear-dependence subspace
`V b = {λ : Fin m → ZMod 2 | ∀ x ∈ branch b, ∑ j, λ j * (G x j) = 0}` has dimension at least `B`
(in particular, whenever each branch's coordinate functions span a subspace of dimension `≤ D`
with `D + B ≤ m`), then there exists a single vector `y : BitString m` of **Hamming weight at most
`B`** (`BitString.weight y ≤ B`) simultaneously avoiding every branch, hence `y ∉ Set.range G`. -/
theorem exists_avoid_of_branch_nullspaces {n m B : ℕ} (G : BitString n → BitString m)
    (branch : Fin B → Set (BitString n))
    (hcover : ∀ x : BitString n, ∃ b : Fin B, x ∈ branch b)
    (V : Fin B → Submodule (ZMod 2) (Fin m → ZMod 2))
    (hV_sound : ∀ (b : Fin B) (lam : Fin m → ZMod 2), lam ∈ V b →
      ∀ x ∈ branch b, ∑ j : Fin m, lam j * bitVal (ZMod 2) (G x j) = 0)
    (hV_rank : ∀ b : Fin B, B ≤ Module.finrank (ZMod 2) (V b)) :
    ∃ y : BitString m, y ∉ Set.range G ∧ BitString.weight y ≤ B := by
  classical
  have hpick : ∀ k (hk : k ≤ B), ∃ L : Fin k → (Fin m → ZMod 2),
      (∀ i : Fin k, L i ∈ V ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ∧
      LinearIndependent (ZMod 2) L := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨L, hLV, hLind⟩ := ih (by omega)
      have hW_lt : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)) <
          Module.finrank (ZMod 2) (V ⟨k, hk⟩) := by
        have h1 := (finrank_span_le_card (R := ZMod 2) (Set.range L)).trans
          (by simpa [Set.toFinset_range] using Finset.card_image_le (f := L) (s := Finset.univ))
        have h2 := hV_rank ⟨k, hk⟩
        omega
      have hnotle : ¬ V ⟨k, hk⟩ ≤ Submodule.span (ZMod 2) (Set.range L) :=
        fun hle => hW_lt.not_ge (Submodule.finrank_mono hle)
      obtain ⟨v, hvVb, hvW⟩ := not_le_iff_exists_mem_notMem.mp hnotle
      exact ⟨Fin.snoc L v, Fin.lastCases (by simpa using hvVb) (fun j => by simpa using hLV j),
        linearIndependent_snoc_of_notMem_span hLind hvW⟩
  obtain ⟨L, hLV, hLind⟩ := hpick B le_rfl
  obtain ⟨yZ₀, hyZ₀⟩ := surjective_rowMap_of_linearIndependent hLind (fun _ => 1)
  obtain ⟨yZ, hyZ, hyZ_card⟩ :=
    exists_minSupport_sol_le L (fun _ => 1) ⟨yZ₀, congrFun hyZ₀⟩
  refine ⟨fun j => decide (yZ j = 1), ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨b, hxb⟩ := hcover x
    have h0 := hV_sound b (L b) (hLV b) x hxb
    have hcast (j : Fin m) : bitVal (ZMod 2) (decide (yZ j = 1)) = yZ j :=
      match yZ j with
      | 0 => rfl
      | 1 => rfl
    simp only [hx, hcast, hyZ b] at h0
    exact one_ne_zero h0
  · unfold BitString.weight
    convert hyZ_card using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    match yZ j with
    | 0 => decide
    | 1 => decide

private theorem card_filter_subset_compl_card_le {n d : ℕ} (H : Finset (Fin n)) :
    (Finset.univ.filter fun M : Finset (Fin n) => M ⊆ Hᶜ ∧ M.card ≤ d).card =
      monomialCount (n - H.card) d := by
  simpa [monomialCount, Nat.lt_succ_iff, Finset.card_compl, Fintype.card_fin] using
    card_filter_subset_card_mem Hᶜ (Finset.range (d + 1))

/-- The `𝔽₂` linear-dependence subspace of `G` on an input branch `br`. -/
private def branchNullspace {n m : ℕ} (G : BitString n → BitString m)
    (br : Set (BitString n)) : Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := {lam | ∀ x ∈ br, ∑ j : Fin m, lam j * bitVal (ZMod 2) (G x j) = 0}
  add_mem' hu hv x hx := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu x hx, hv x hx, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hu x hx := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu x hx, mul_zero]

/-- Helper: build the `𝔽₂` linear-dependence submodule on a branch where every output coordinate
restricts to an `𝔽₂`-polynomial of degree `≤ d` on the `n - |H|` unfixed variables. -/
private theorem finrank_branch_nullspace_ge {n m d : ℕ} (G : BitString n → BitString m)
    (H : Finset (Fin n)) (a : Fin n → Bool)
    (hdeg : ∀ j : Fin m,
      (fun x : BitString n => bitVal (ZMod 2) (G (fun i => if i ∈ H then a i else x i) j)) ∈
        lowDegree (ZMod 2) (Fin n) d) :
    m - monomialCount (n - H.card) d ≤
      Module.finrank (ZMod 2) (branchNullspace G {x | ∀ i ∈ H, x i = a i}) := by
  classical
  let activeSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun M => M ⊆ Hᶜ ∧ M.card ≤ d
  let gRest (j : Fin m) (x : BitString n) : ZMod 2 :=
    bitVal (ZMod 2) (G (fun i => if i ∈ H then a i else x i) j)
  have hgDep (j : Fin m) : DependsOn (gRest j) ((Hᶜ : Finset (Fin n)) : Set (Fin n)) :=
    fun _ _ hagree => congrArg (fun y => bitVal (ZMod 2) (G y j)) <| funext fun i => by
      split_ifs with hi
      · rfl
      · exact hagree i (Finset.mem_compl.mpr hi)
  let T : (Fin m → ZMod 2) →ₗ[ZMod 2] (activeSets → ZMod 2) :=
    (Matrix.of fun (M : activeSets) (j : Fin m) =>
      subsetMobius (fun U => gRest j fun i => decide (i ∈ U)) M.val).mulVecLin
  have hker_le : LinearMap.ker T ≤ branchNullspace G {x | ∀ i ∈ H, x i = a i} := by
    intro lam hlam x hx
    have hx' : (fun i => if i ∈ H then a i else x i) = x := funext fun i => by
      split_ifs with hi
      · exact (hx i hi).symm
      · rfl
    have hanf (j : Fin m) : bitVal (ZMod 2) (G x j) =
        ∑ M ∈ activeSets,
          subsetMobius (fun U => gRest j fun i => decide (i ∈ U)) M * monomial (ZMod 2) M x := by
      rw [show bitVal (ZMod 2) (G x j) = gRest j x from by simp only [gRest, hx'],
        show gRest j x = ∑ M, _ from by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun (eq_sum_subsetMobius_smul_monomial (gRest j)) x]
      refine (Finset.sum_subset (Finset.subset_univ _) fun M _ hM => ?_).symm
      simp only [activeSets, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hM
      by_cases hsub : M ⊆ Hᶜ
      · rw [subsetMobius_eq_zero_of_mem_lowDegree (hdeg j) (hM hsub), zero_mul]
      · rw [subsetMobius_eq_zero_of_not_subset (hgDep j) hsub, zero_mul]
    simp only [hanf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun M hM => ?_
    have hM0 := congrFun (LinearMap.mem_ker.mp hlam) ⟨M, hM⟩
    simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at hM0
    simp_rw [← mul_assoc, mul_comm (lam _), ← Finset.sum_mul]
    rw [hM0, zero_mul]
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hcod : Module.finrank (ZMod 2) (LinearMap.range T) ≤ monomialCount (n - H.card) d :=
    (Submodule.finrank_le _).trans_eq <| by
      rw [Module.finrank_pi, Fintype.card_coe]
      exact card_filter_subset_compl_card_le H
  have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by simp
  have hmono := Submodule.finrank_mono hker_le
  omega

/-- **Hitting-Set Low-Weight Branch Avoidance Theorem:**
if `H : Finset (Fin n)` of size `h = H.card` satisfies that for every assignment `a : Fin n → Bool`,
each output bit of `G` restricted by `x|_H = a` lies in `BitString.lowDegree (ZMod 2) (Fin n) d`,
and `monomialCount (n - h) d + 2 ^ h ≤ m`, then there exists an avoided vector
`y : BitString m` (`y ∉ Set.range G`) of **Hamming weight at most `2 ^ h`** (genuinely beating
range-size pigeonhole whenever `2 ^ n` exceeds the weight-`≤ 2 ^ h` Hamming ball). -/
theorem hittingSet_linear_avoid {n m d : ℕ} (G : BitString n → BitString m)
    (H : Finset (Fin n))
    (hdeg : ∀ (a : Fin n → Bool) (j : Fin m),
      (fun x : BitString n => bitVal (ZMod 2) (G (fun i => if i ∈ H then a i else x i) j)) ∈
        lowDegree (ZMod 2) (Fin n) d)
    (hm : monomialCount (n - H.card) d + 2 ^ H.card ≤ m) :
    ∃ y : BitString m, y ∉ Set.range G ∧ BitString.weight y ≤ 2 ^ H.card := by
  classical
  let eB : (H → Bool) ≃ Fin (2 ^ H.card) :=
    (Fintype.equivFin (H → Bool)).trans (finCongr (by simp))
  let assignOf (b : Fin (2 ^ H.card)) (i : Fin n) : Bool :=
    if hi : i ∈ H then (eB.symm b) ⟨i, hi⟩ else false
  let branch (b : Fin (2 ^ H.card)) : Set (BitString n) := {x | ∀ i ∈ H, x i = assignOf b i}
  refine exists_avoid_of_branch_nullspaces G branch
    (fun x => ⟨eB fun i => x i.val, fun i hi => by simp [assignOf, hi]⟩)
    (fun b => branchNullspace G (branch b)) (fun _ _ h => h) fun b => ?_
  have := finrank_branch_nullspace_ge G H (assignOf b) (hdeg (assignOf b))
  dsimp only [branch]
  omega

/-- **Odd-Locality Single-Variable Restriction Weight-`≤ 2` Avoidance (`t = 2k + 1 → 2k`):**
if a `(2 * k + 1)`-local map `G` has a variable `i₀` touching all outputs such that both
`x i₀ = false` and `x i₀ = true` restrictions are `(k - 1)`-Fourier-resilient `2 * k`-local
functions (`k ≥ 1`), then `monomialCount (n - 1) k + 2 ≤ m` guarantees an avoided vector
`y ∉ Set.range G.toFun` of **Hamming weight at most `2`** (beating range-size pigeonhole
whenever `2 ^ n > 1 + m + C(m, 2)`). -/
theorem oddLocal_oneVar_restriction_avoid {n m k : ℕ} (hk : 1 ≤ k)
    (G : SemanticLocalMap n m (2 * k + 1)) (i₀ : Fin n)
    (hhit : ∀ j : Fin m, i₀ ∈ G.deps j)
    (hres : ∀ (b : Bool) (j : Fin m),
      IsFourierResilient (fun x : BitString n => G.toFun (Function.update x i₀ b) j) (k - 1))
    (hm : monomialCount (n - 1) k + 2 ≤ m) :
    ∃ y : BitString m, y ∉ Set.range G.toFun ∧ BitString.weight y ≤ 2 := by
  classical
  have h := hittingSet_linear_avoid G.toFun {i₀} (d := k) (fun a j => ?_)
    (by simpa only [Finset.card_singleton, pow_one] using hm)
  · simpa only [Finset.card_singleton, pow_one] using h
  have hupd (x : BitString n) :
      (fun i => if i ∈ ({i₀} : Finset (Fin n)) then a i else x i) = Function.update x i₀ (a i₀) :=
    funext fun i => by
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [hi]
  simp_rw [hupd]
  have hdep : DependsOn (fun x => G.toFun (Function.update x i₀ (a i₀)) j)
      (((G.deps j).erase i₀ : Finset (Fin n)) : Set (Fin n)) := fun x₁ x₂ hagree =>
    G.dependsOn j fun i hi => by
      by_cases h0 : i = i₀
      · subst h0
        simp
      · simpa only [Function.update_of_ne h0] using hagree i (Finset.mem_erase.mpr ⟨h0, hi⟩)
  have hcard : ((G.deps j).erase i₀).card ≤ 2 * k := by
    have := Finset.card_erase_add_one (hhit j)
    have := G.card_deps_le j
    omega
  simpa only [show max 1 (2 * k - (k - 1) - 1) = k by omega] using
    siegenthaler_anf_degree_le hdep hcard (hres (a i₀) j) (by omega)

/-! ### Part 5: Restricted Static Cell-Probe Lower Bounds (`w = 1`, Non-Adaptive) -/

/-- The explicit point-query static problem on `N` queries with only `N + 1` databases:
database `0` answers `false` to every query, while database `j + 1` answers `true` only on query
`j` (the `j`-th standard basis vector `e_j`). -/
@[expose] def pointQueryProblem (N : ℕ) : Fin (N + 1) → BitString N :=
  fun d q => decide (d.val = q.val + 1)

/-- Full `𝔽₂`-affine span: no non-empty parity `J : Finset (Fin N)` is constant across all
answer tables of `f : D → BitString N`. -/
@[expose] def HasFullAffineSpan {D : Type} {N : ℕ} (f : D → BitString N) : Prop :=
  ∀ J : Finset (Fin N), J.Nonempty → ∃ d₁ d₂ : D, parityOn J (f d₁) ≠ parityOn J (f d₂)

/-- `pointQueryProblem N` has full `𝔽₂`-affine span (with only `N + 1` databases). -/
theorem pointQueryProblem_hasFullAffineSpan (N : ℕ) :
    HasFullAffineSpan (pointQueryProblem N) := by
  intro J ⟨q₀, hq₀⟩
  refine ⟨⟨0, Nat.succ_pos N⟩, ⟨q₀.val + 1, Nat.succ_lt_succ q₀.isLt⟩, ?_⟩
  have h0 : parityOn J (pointQueryProblem N ⟨0, Nat.succ_pos N⟩) = false := by
    simp [parityOn_eq_sum, pointQueryProblem, ← Bool.zero_eq_false]
  have h1 : parityOn J (pointQueryProblem N ⟨q₀.val + 1, Nat.succ_lt_succ q₀.isLt⟩) = true := by
    rw [parityOn_eq_sum, Finset.sum_eq_single q₀]
    · simp [pointQueryProblem]
    · intro q _ hq
      simp [pointQueryProblem, Fin.ext_iff.not.mp hq.symm, Bool.zero_eq_false]
    · exact fun h => absurd hq₀ h
  rw [h0, h1]
  decide

private theorem le_monomialCount_of_lowDegree_solves {D : Type} {N S t d : ℕ}
    {f : D → BitString N} (hf : HasFullAffineSpan f)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 t) (hsol : P.Solves f)
    (hdeg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      (fun x => bitVal (ZMod 2) ((SemanticLocalMap.ofNonAdaptiveStaticScheme P).toFun x j)) ∈
        lowDegree (ZMod 2) (Fin S) d) :
    N ≤ monomialCount S d := by
  by_contra hgt
  obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree
    (SemanticLocalMap.ofNonAdaptiveStaticScheme P).toFun Finset.univ
    (by simpa using Nat.lt_of_not_ge hgt) hdeg
  obtain ⟨d₁, d₂, hne⟩ := hf J hJne
  have hpar (d₀ : D) : parityOn J (f d₀) = false := by
    have heq : f d₀ =
        (SemanticLocalMap.ofNonAdaptiveStaticScheme P).toFun (memToBool (P.encode d₀)) := by
      funext q
      dsimp only [SemanticLocalMap.ofNonAdaptiveStaticScheme, NonAdaptiveStaticScheme.tableMap]
      rw [boolToMem_memToBool]
      exact (hsol d₀ q).symm
    rw [heq]
    exact hzero _
  exact hne ((hpar d₁).trans (hpar d₂).symm)

/-- **Naive degree-`t` linearization baseline for `w = 1` non-adaptive static cell-probe schemes
(`S = Ω_t(N ^ (1 / t))`):**
any non-adaptive `t`-probe `1`-bit `StaticScheme` solving a problem with full `𝔽₂`-affine span
satisfies `N ≤ monomialCount S t`. -/
theorem static_cellProbe_degree_linearization_lb {D : Type} {N S t : ℕ}
    {f : D → BitString N} (hf : HasFullAffineSpan f)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 t) (hsol : P.Solves f) :
    N ≤ monomialCount S t :=
  le_monomialCount_of_lowDegree_solves hf P hsol
    (lowDegree_of_localMap (SemanticLocalMap.ofNonAdaptiveStaticScheme P))

/-- **Restricted Even-`t = 2k` Static Cell-Probe Lower Bound for `(k - 1)`-Fourier-Resilient
`w = 1` Non-Adaptive Decoders (via Siegenthaler 1984 + Degree-`k` Linearization):**
for any `k ≥ 1`, any static problem `f : D → BitString N` with full `𝔽₂`-affine span (such as
`pointQueryProblem N`, which has only `N + 1` databases), and any **non-adaptive `(2 * k)`-probe
`1`-bit** scheme `P` solving `f` whose query functions are **`(k - 1)`-Fourier-resilient**,
**`N ≤ monomialCount S k ≤ (S + 1) ^ k`** (i.e. `S + 1 ≥ N ^ (2 / t)`), quadratically beating
both the pigeonhole baseline (`N + 1 ≤ 2 ^ S`) and naive degree-`2k` linearization
(`N ≤ monomialCount S (2 * k)`).

**Scope note:** the `(k - 1)`-Fourier-resilience restriction on the `w = 1` non-adaptive decoders
is essential for `pointQueryProblem N` (unrestricted `2 * k`-conjunctions solve
`pointQueryProblem N` in `S = O(N ^ (1 / (2 * k)))`). Unrestricted `t ≥ 4` and general-`w`
static cell-probe bounds from [KortenPitassiImpagliazzo2025] are not formalized here. -/
theorem static_cellProbe_resilient_quadratic_break_lb {D : Type} {N S k : ℕ} (hk : 1 ≤ k)
    {f : D → BitString N} (hf : HasFullAffineSpan f)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 (2 * k)) (hsol : P.Solves f)
    (hres : ∀ q : Fin N,
      IsFourierResilient (fun x : BitString S => P.tableMap (boolToMem x) q) (k - 1)) :
    N ≤ monomialCount S k ∧ N ≤ (S + 1) ^ k :=
  have hle : N ≤ monomialCount S k :=
    le_monomialCount_of_lowDegree_solves hf P hsol
      (lowDegree_of_evenLocal_resilient hk (SemanticLocalMap.ofNonAdaptiveStaticScheme P) hres)
  ⟨hle, hle.trans (Cslib.sum_range_choose_le_add_one_pow S k)⟩

end Cslib.Complexity
