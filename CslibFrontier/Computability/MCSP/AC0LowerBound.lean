/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.Braverman.Fooling
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Circuit.Boolean.BinaryField
import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
import CslibFrontier.Computability.MCSP.Shannon
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional `AC⁰` lower bounds for `GapMCSP` and `MCSP`

This module proves that the Minimum Circuit Size Problem (`Cslib.MCSP`) and its promise gap version
`Cslib.GapMCSP` cannot be decided—or even separated from the Shannon random-function threshold
`2 ^ n / (5 * n)`—by constant-depth polynomial-size (`AC⁰`) or constant-depth quasipolynomial-size
circuits, for any superpolynomial yes-threshold `s₁(n) = n ^ ω(1)`.

The lower bound `MCSP ∉ AC⁰` was first established by Allender, Buhrman, Koucký, van Melkebeek,
and Ronneburger [AllenderBuhrmanKouckyVanMelkebeekRonneburger2006] (in the context of
resource-bounded Kolmogorov complexity and circuit minimization). Here we formalize the direct
pseudorandomness proof via Braverman's theorem [Braverman2010]:

1. **Fan-in deduplication for Braverman's theorem**
   (`Cslib.Circuits.Boolean.Braverman.fools_unbounded_of_isKWiseIndependent`): applying
   `Cslib.Circuits.Boolean.Unbounded.dedup` bounds every gate's fan-in by `N + C.size` without
   changing the function computed or increasing size or depth, removing the explicit `FanInAtMost`
   premise from `Cslib.Circuits.Boolean.Braverman.fools_of_isKWiseIndependent`.
2. **`k`-wise independent low-complexity truth tables**
   (`Cslib.MCSP.exists_isKWiseIndependent_lowComplexity`): evaluating degree-`< k` polynomials
   over `Cslib.BinaryField n` (`Cslib.Probability.polynomialHash`) and projecting bit `0` yields a
   `k`-wise independent distribution on `BitString (2 ^ n)` every truth table in whose support has
   De Morgan circuit complexity at most `n + k * (13 * n ^ 2 + 8 * n)`
   (`Cslib.Circuits.Boolean.exists_binaryFieldPolynomial_circuit`).
3. **Finite threshold bound and asymptotic `AC⁰` / quasipolynomial-size impossibility**
   (`Cslib.MCSP.yesThreshold_lt_of_separates_gapMCSP`,
   `Cslib.MCSP.not_exists_quasipoly_constDepth_separates_gapMCSP`,
   `Cslib.MCSP.gapMCSP_yesSet_notMem_AC0`,
   `Cslib.MCSP.mcsp_shannonThreshold_notMem_AC0`): any depth-`d`, size-`≤ 2 ^ q` circuit separating
   `GapMCSP.yesSet s₁` from `GapMCSP.noSet (fun m => 2 ^ m / (5 * m))` accepts with probability `1`
   on the `k`-wise independent distribution whenever `n + k * (13 * n ^ 2 + 8 * n) ≤ s₁ n`, yet
   accepts at most a `2 ^ (2 ^ n / 4) / 2 ^ (2 ^ n) ≤ 1 / 4` fraction of uniform truth tables
   (`Cslib.MCSP.ncard_setOf_mem_le`), contradicting Braverman's `2 ^ (-(q + n + 2)) ≤ 1 / 4`
   fooling error.

## Main results

* `Cslib.Circuits.Boolean.Braverman.fools_unbounded_of_isKWiseIndependent`: Braverman's theorem for
  arbitrary `Unbounded.signature` circuits without an explicit `FanInAtMost` hypothesis.
* `Cslib.MCSP.exists_isKWiseIndependent_lowComplexity`: `k`-wise independent truth-table
  distribution supported on functions of De Morgan circuit size `≤ n + k * (13 * n ^ 2 + 8 * n)`.
* `Cslib.MCSP.yesThreshold_lt_of_separates_gapMCSP`: quantitative finite lower bound on any
  constant-depth circuit separating `GapMCSP[s₁, 2 ^ n / (5 * n)]`.
* `Cslib.MCSP.not_exists_quasipoly_constDepth_separates_gapMCSP`: no constant-depth eventually
  quasipolynomial-size circuit family eventually separates `GapMCSP[s₁, 2 ^ n / (5 * n)]` for
  superpolynomial `s₁` eventually bounded by `2 ^ n / (5 * n)`.
* `Cslib.MCSP.gapMCSP_yesSet_notMem_AC0`: `GapMCSP.yesSet s ∉ AC⁰` for any superpolynomial `s`
  eventually bounded by `2 ^ n / (5 * n)`.
* `Cslib.MCSP.mcsp_shannonThreshold_notMem_AC0`: `GapMCSP.yesSet (fun n => 2 ^ n / (5 * n)) ∉ AC⁰`.

## References

* [E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from Random
  Strings*][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]
* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
-/

public section

namespace Cslib.Circuits.Boolean.Braverman

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-- **Braverman's theorem without an explicit fan-in bound**
[Braverman, Main Theorem][Braverman2010]: deduplicating repeated input wires (`Unbounded.dedup`)
bounds every gate's fan-in by `N + C.size < 2 ^ q` while preserving semantics, size, and depth. -/
theorem fools_unbounded_of_isKWiseIndependent {N d q k : ℕ} {X : PMF (BitString N)}
    (hq : 1 ≤ q) (C : Circuit Unbounded.signature N 1)
    (hN : N + C.size < 2 ^ q) (hd : C.depth ≤ d)
    (hk : (64 * q) ^ ((2 * d + 3) * (d + 7) + 1) ≤ k)
    (hX : BitString.IsKWiseIndependent k X) :
    BitString.Fools X (1 / 2 ^ q) fun x => bitVal ℝ (C.eval Unbounded.interpretation x 0) := by
  simpa only [Unbounded.eval_dedup] using
    fools_of_isKWiseIndependent hq (Unbounded.dedup C)
      (Program.fanInAtMost_iff.2 fun i => (Unbounded.arity_lines_dedup_le C i).trans (by omega))
      ((Unbounded.size_dedup C).symm ▸ by omega) ((Unbounded.depth_dedup_le C).trans hd) hk hX

end Cslib.Circuits.Boolean.Braverman

namespace Cslib.MCSP

open Finset Filter
open Cslib Cslib.BitString Cslib.Probability Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### `k`-wise independent low-complexity truth-table distributions -/

/-- Additive projection reading coordinate `0` of `BinaryField.equivBits hn`. -/
private noncomputable def bitZeroHom {n : ℕ} (hn : n ≠ 0) : BinaryField n →+ Bool :=
  (Pi.evalAddMonoidHom (fun _ : Fin n => Bool) ⟨0, Nat.pos_of_ne_zero hn⟩).comp
    (BinaryField.equivBits hn).toAddMonoidHom

/-- Truth-table hash family mapping a degree-`< k` polynomial over `BinaryField n` to bit `0` of
its evaluations indexed by `Fin (2 ^ n)`. -/
private noncomputable def polyHashBit {n : ℕ} (hn : n ≠ 0) (k : ℕ)
    (coeff : Fin k → BinaryField n) (i : Fin (2 ^ n)) : Bool :=
  bitZeroHom hn (Probability.polynomialHash coeff ((BinaryField.equivFin hn).symm i))

/-- **`k`-wise independent distribution supported on low-complexity truth tables**: evaluating
uniformly random degree-`< k` polynomials over `BinaryField n` and taking bit `0` yields a
`k`-wise independent distribution on `BitString (2 ^ n)` whose every outcome is the truth table of
a Boolean function of De Morgan circuit size at most `n + k * (13 * n ^ 2 + 8 * n)`. -/
theorem exists_isKWiseIndependent_lowComplexity {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∃ X : PMF (BitString (2 ^ n)),
      BitString.IsKWiseIndependent k X ∧
      ∀ T ∈ X.support,
        complexity Boolean.interpretation (single ((truthTable n).symm T)) ≤
          n + k * (13 * n ^ 2 + 8 * n) := by
  have hhash : IsKWiseIndependentHash k (polyHashBit hn k) :=
    ((isKWiseIndependentHash_polynomialHash (F := BinaryField n) k).comp
      (BinaryField.equivFin hn).symm.injective).comp_surjective_addMonoidHom (bitZeroHom hn)
      fun b => ⟨(BinaryField.equivBits hn).symm fun _ => b, by simp [bitZeroHom]⟩
  refine ⟨(PMF.uniformOfFintype (Fin k → BinaryField n)).map (polyHashBit hn k),
    hhash.isKWiseIndependent_map, fun T hT => ?_⟩
  obtain ⟨coeff, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
  obtain ⟨q, hq_comp, hq_size⟩ := exists_binaryFieldPolynomial_circuit hn coeff
  refine (complexity_le_of_computes
    (q.comapOutputs fun _ => ⟨0, Nat.pos_of_ne_zero hn⟩) ?_).trans hq_size
  rw [Circuit.computes_single_iff]
  intro x
  rw [Circuit.eval_comapOutputs, Function.comp_apply, hq_comp x]
  simp [polyHashBit, bitZeroHom, BinaryField.equivFin]

/-! ### Finite Braverman separation lower bound for `GapMCSP` -/

/-- **Finite `AC⁰` separation bound for `GapMCSP`**: any depth-`d`, size-`≤ 2 ^ q` unbounded fan-in
circuit on `2 ^ n` inputs (`n ≥ 16`) that accepts all truth tables of circuit size `≤ s₁ n` and
rejects all truth tables of circuit size `> 2 ^ n / (5 * n)` forces `s₁ n` strictly below
`n + (64 * (q + n + 2)) ^ ((2 * d + 3) * (d + 7) + 1) * (13 * n ^ 2 + 8 * n)`. -/
theorem yesThreshold_lt_of_separates_gapMCSP {n d q : ℕ} {s₁ : ℕ → ℕ}
    (hn : 16 ≤ n) {C : Circuit Unbounded.signature (2 ^ n) 1}
    (hsize : C.size ≤ 2 ^ q) (hd : C.depth ≤ d)
    (hyes : ∀ T : BitString (2 ^ n),
      List.ofFn T ∈ GapMCSP.yesSet s₁ → C.eval Unbounded.interpretation T 0 = true)
    (hno : ∀ T : BitString (2 ^ n),
      List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) →
        C.eval Unbounded.interpretation T 0 = false) :
    s₁ n < n + (64 * (q + n + 2)) ^ ((2 * d + 3) * (d + 7) + 1) * (13 * n ^ 2 + 8 * n) := by
  by_contra! hge
  set q' : ℕ := q + n + 2
  have hN : 2 ^ n + C.size < 2 ^ q' := by
    have : 2 ^ n + C.size ≤ 2 ^ (q + n) + 2 ^ (q + n) :=
      Nat.add_le_add (by nat_log) (hsize.trans (by nat_log))
    nat_log
  obtain ⟨X, hX_ind, hX_supp⟩ := exists_isKWiseIndependent_lowComplexity (by omega : n ≠ 0)
    ((64 * q') ^ ((2 * d + 3) * (d + 7) + 1))
  -- Every truth table in the support of `X` lies in `yesSet s₁`, so `C` accepts with prob. `1`.
  have hsumX : ∑ T : BitString (2 ^ n),
      (X T).toReal * bitVal ℝ (C.eval Unbounded.interpretation T 0) = 1 := by
    rw [← Probability.PMF.sum_toReal X]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T ∈ X.support
    · rw [hyes T (GapMCSP.ofFn_mem_yesSet_iff.2 ((hX_supp T hT).trans hge)), bitVal_true, mul_one]
    · simp [(PMF.apply_eq_zero_iff X T).2 hT]
  -- By Shannon counting (`MCSP.ncard_setOf_mem_le`), `C` accepts at most `1 / 4` of uniform inputs.
  have hexpU : 𝔼 T : BitString (2 ^ n), bitVal ℝ (C.eval Unbounded.interpretation T 0) ≤ 1 / 4 := by
    set S : Finset (BitString (2 ^ n)) :=
      univ.filter fun T => C.eval Unbounded.interpretation T 0 = true
    have hcard : S.card ≤ 2 ^ (2 ^ n / 4) := by
      rw [← Set.ncard_coe_finset S]
      refine (Set.ncard_le_ncard (fun T hT => by_contra fun hnot =>
        Bool.false_ne_true ((hno T (GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP.2 hnot)).symm.trans
          (Finset.mem_filter.1 hT).2)) (Set.toFinite _)).trans (ncard_setOf_mem_le hn)
    have h4card : 4 * S.card ≤ 2 ^ (2 ^ n) := by
      have : 4 ≤ 2 ^ n := by nat_log
      nat_log
    have hsum_eq : ∑ T : BitString (2 ^ n), bitVal ℝ (C.eval Unbounded.interpretation T 0) =
        S.card := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun T _ => by
        cases C.eval Unbounded.interpretation T 0 <;> simp [bitVal]
    rw [Fintype.expect_eq_sum_div_card, hsum_eq, BitString.card, div_le_iff₀ (by positivity)]
    cast_linarith only [h4card]
  -- Braverman's theorem bounds the gap between `1` and `≤ 1 / 4` by `1 / 2 ^ q' ≤ 1 / 4`.
  have hfools :=
    Braverman.fools_unbounded_of_isKWiseIndependent (by omega) C hN hd le_rfl hX_ind
  rw [BitString.Fools, hsumX] at hfools
  have h14 : (1 : ℝ) / (2 : ℝ) ^ q' ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by nat_log : 4 ≤ 2 ^ q'))
  linarith [(abs_le.1 hfools).2]

/-! ### Asymptotic `AC⁰` and quasipolynomial-size lower bounds -/

/-- Shared asymptotic contradiction: no eventually-valid family of depth-`d`, size-`≤ 2 ^ ((n+1)^c)`
circuits separates `GapMCSP[s₁, 2 ^ n / (5 * n)]` when `s₁` is superpolynomial. -/
private theorem not_forall_ge_separates_gapMCSP {s₁ : ℕ → ℕ}
    (hsuper : ∀ a : ℕ, ∃ n₀, ∀ n ≥ n₀, n ^ a ≤ s₁ n)
    {d c n₁ : ℕ}
    (hsep : ∀ n ≥ n₁, ∃ C : Circuit Unbounded.signature (2 ^ n) 1,
      C.depth ≤ d ∧ C.size ≤ 2 ^ ((n + 1) ^ c) ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ GapMCSP.yesSet s₁ → C.eval Unbounded.interpretation T 0 = true) ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) →
          C.eval Unbounded.interpretation T 0 = false)) :
    False := by
  let E : ℕ := (2 * d + 3) * (d + 7) + 1
  let c' : ℕ := max c 1
  let K : ℕ := 64 * (2 ^ c + 2)
  let M : ℕ := 1 + K ^ E * 21
  obtain ⟨n₀, hn₀⟩ := hsuper (c' * E + 3)
  let n : ℕ := max (max n₀ n₁) (max 16 M)
  obtain ⟨C, hCd, hCs, hyes, hno⟩ := hsep n (by omega)
  have hn16 : 16 ≤ n := by omega
  have hlt := yesThreshold_lt_of_separates_gapMCSP hn16 hCs hCd hyes hno
  have hq'_le : 64 * ((n + 1) ^ c + n + 2) ≤ K * n ^ c' := by
    have hpow1 : (n + 1) ^ c ≤ 2 ^ c * n ^ c' := calc
      (n + 1) ^ c ≤ (2 * n) ^ c := Nat.pow_le_pow_left (by omega) c
      _ = 2 ^ c * n ^ c := mul_pow 2 n c
      _ ≤ 2 ^ c * n ^ c' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow2 : n ≤ n ^ c' := Nat.le_self_pow (by omega) n
    dsimp only [K]
    nlinarith
  have hrhs_le : n + (64 * ((n + 1) ^ c + n + 2)) ^ E * (13 * n ^ 2 + 8 * n) ≤
      n ^ (c' * E + 3) := calc
    _ ≤ n ^ (c' * E + 2) + (K * n ^ c') ^ E * (21 * n ^ 2) :=
      Nat.add_le_add (Nat.le_self_pow (by omega) n)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hq'_le E) (by nlinarith))
    _ = M * n ^ (c' * E + 2) := by
      rw [mul_pow, ← pow_mul, pow_add]
      dsimp only [M]
      ring
    _ ≤ n * n ^ (c' * E + 2) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ (c' * E + 3) := (pow_succ' n _).symm
  exact not_lt_of_ge (hrhs_le.trans (hn₀ n (by omega))) hlt

/-- **Unconditional constant-depth quasipolynomial-size lower bound for `GapMCSP`**
(after [AllenderBuhrmanKouckyVanMelkebeekRonneburger2006], via [Braverman2010]):
for every superpolynomial threshold `s₁` eventually at most `2 ^ n / (5 * n)`, no constant-depth
circuit family of eventually quasipolynomial size `2 ^ ((Nat.log2 (N + 1) + 1) ^ c)` eventually
separates `GapMCSP.yesSet s₁` from `GapMCSP.noSet (fun m => 2 ^ m / (5 * m))`. -/
theorem not_exists_quasipoly_constDepth_separates_gapMCSP {s₁ : ℕ → ℕ}
    (hsuper : ∀ a : ℕ, ∃ n₀, ∀ n ≥ n₀, n ^ a ≤ s₁ n)
    (hle : ∀ᶠ n in Filter.atTop, s₁ n ≤ 2 ^ n / (5 * n)) :
    ¬ ∃ (d c : ℕ) (C : ∀ N, Circuit Unbounded.signature N 1),
        (∀ᶠ N in Filter.atTop,
          (C N).depth ≤ d ∧ (C N).size ≤ 2 ^ ((Nat.log2 (N + 1) + 1) ^ c)) ∧
        (∀ᶠ n in Filter.atTop,
          (∀ T : BitString (2 ^ n),
            List.ofFn T ∈ GapMCSP.yesSet s₁ →
              (C (2 ^ n)).eval Unbounded.interpretation T 0 = true) ∧
          (∀ T : BitString (2 ^ n),
            List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) →
              (C (2 ^ n)).eval Unbounded.interpretation T 0 = false)) := by
  rintro ⟨d, c, C, hbound, hsep⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hbound
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hsep
  obtain ⟨n₂, _⟩ := eventually_atTop.1 hle
  refine not_forall_ge_separates_gapMCSP hsuper (d := d) (c := c)
    (n₁ := max (max n₁ n₂) (max N₀ 1)) fun n hn => ?_
  have hC := hN₀ (2 ^ n) ((by omega : N₀ ≤ n).trans Nat.lt_two_pow_self.le)
  have hlog : Nat.log2 (2 ^ n + 1) ≤ n := by
    have : 1 ≤ n := by omega
    nat_log
  have hsize : (C (2 ^ n)).size ≤ 2 ^ ((n + 1) ^ c) :=
    hC.2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by omega) c))
  exact ⟨C (2 ^ n), hC.1, hsize, (hn₁ n (by omega)).1, (hn₁ n (by omega)).2⟩

/-- **Unconditional `GapMCSP ∉ AC⁰`**
(after [AllenderBuhrmanKouckyVanMelkebeekRonneburger2006], via [Braverman2010]):
for every superpolynomial threshold `s` eventually at most `2 ^ n / (5 * n)`, the truth-table
language `GapMCSP.yesSet s` is not in `AC⁰`. -/
theorem gapMCSP_yesSet_notMem_AC0 {s : ℕ → ℕ}
    (hsuper : ∀ a : ℕ, ∃ n₀, ∀ n ≥ n₀, n ^ a ≤ s n)
    (hle : ∀ᶠ n in Filter.atTop, s n ≤ 2 ^ n / (5 * n)) :
    GapMCSP.yesSet s ∉ Circuits.Boolean.AC0 := by
  intro hAC0
  obtain ⟨d, size, hsize, hC⟩ := ConstDepth.mem_iff.1 hAC0
  obtain ⟨C₀, d₀, hsz⟩ := polynomiallyBounded_iff_le.1 hsize
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hle
  refine not_forall_ge_separates_gapMCSP hsuper (d := d) (c := C₀ + d₀ + 1) (n₁ := max n₁ 1)
    fun n hn => ?_
  obtain ⟨C, hCcomp, hCd, hCs⟩ := hC (2 ^ n)
  have hC_size : C.size ≤ 2 ^ ((n + 1) ^ (C₀ + d₀ + 1)) := by
    have : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by nat_log
    have := hsz (2 ^ n)
    have hexp : C₀ + d₀ * (n + 1) ≤ (n + 1) ^ (C₀ + d₀ + 1) := calc
      C₀ + d₀ * (n + 1) ≤ (C₀ + d₀) * (n + 1) := by nlinarith
      _ ≤ (n + 1) ^ (C₀ + d₀) * (n + 1) := Nat.mul_le_mul_right _
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
      _ = (n + 1) ^ (C₀ + d₀ + 1) := (pow_succ _ _).symm
    nat_log
  have hCe := Circuit.computes_single_iff.1 hCcomp
  refine ⟨C, hCd, hC_size,
    fun T hT => (hCe T).trans (Language.slice_eq_true_iff.2 hT),
    fun T hT => ?_⟩
  rw [hCe T, Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff, GapMCSP.ofFn_mem_yesSet_iff]
  have := GapMCSP.ofFn_mem_noSet_iff.1 hT
  have := hn₁ n (by omega)
  omega

/-- **Unconditional `MCSP[2 ^ n / (5 * n)] ∉ AC⁰`**
[AllenderBuhrmanKouckyVanMelkebeekRonneburger2006] (proved via [Braverman2010]):
the truth-table language of Boolean functions computable by De Morgan circuits of size at most
`2 ^ n / (5 * n)` does not belong to `AC⁰`. -/
theorem mcsp_shannonThreshold_notMem_AC0 :
    GapMCSP.yesSet (fun n => 2 ^ n / (5 * n)) ∉ Circuits.Boolean.AC0 := by
  refine gapMCSP_yesSet_notMem_AC0 (fun a => ?_) (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((by fun_prop : PolynomiallyBounded fun n => 5 * n ^ (a + 1)).eventually_lt_two_pow).and
      (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn => (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (hn₀ n hn).2)).2 ?_⟩
  have := (hn₀ n hn).1
  rw [pow_succ] at this
  nlinarith

end Cslib.MCSP
