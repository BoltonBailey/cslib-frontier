/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.UnboundedError
public import CslibFrontier.Computability.Communication.ViewProtocol.TwoParty
public import CslibFrontier.Computability.Communication.ViewProtocol.WeaklyUnbounded
import CslibFrontier.Computability.Communication.Newman
import CslibFrontier.Computability.Communication.RandomizedEquality
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weakly-unbounded-error communication complexity (`PP^{cc}`)

This module specializes the canonical view-indexed continuous weakly-unbounded-error (`PP`)
communication complexity `ViewProtocol.PublicCoin.ppComplexityFun` to two-party Boolean functions
under `twoPartyView` (`Cslib.Communication.PublicCoin.ppComplexityFun : ℝ≥0∞`)
[BabaiFranklSimon1986], [BuhrmanVereshchaginDeWolf2007]:

`PP^{cc}(f) = ⨅ { c + log₂ (1 / (2 γ)) }`

over all `c : ℕ`, `γ ∈ (0, 1 / 2]`, and public-coin protocols of depth at most `c` computing `f`
with worst-case error at most `1 / 2 - γ`. A zero-error (`γ = 1 / 2`) deterministic protocol of
depth `c` pays `c + log₂ 1 = c` (`PublicCoin.ppComplexityFun_le_depth`,
`PublicCoin.ppComplexityFun_le_protocol`), and every constant function has cost `0`
(`PublicCoin.ppComplexityFun_const`). The corresponding polylogarithmic communication complexity
class is `Cslib.Communication.PPCC`.

By Newman's theorem (`PrivateCoin.ecomplexity_le_add_clog`, [Newman1991]), every `PP^{cc}` family
also lies in `UPP^{cc}` (`Cslib.Communication.PPCC_subset_UPPCC`). Two-party `equality` has
`PublicCoin.ppComplexityFun equality ≤ 4` (`PublicCoin.ppComplexityFun_equality_le_four`),
providing a checked input-reading non-vacuity witness `equality_mem_PPCC`.

## Main definitions

* `Cslib.Communication.PublicCoin.ppComplexityFun`: weakly-unbounded-error (`PP`) two-party
  public-coin communication complexity in `ℝ≥0∞`, specializing
  `ViewProtocol.PublicCoin.ppComplexityFun` at `twoPartyView`.
* `Cslib.Communication.PPCC`: the polylogarithmic `PP^{cc}` communication complexity class.

## Main results

* `Cslib.Communication.PublicCoin.ppComplexityFun_eq_iInf`,
  `Cslib.Communication.PublicCoin.ppComplexityFun_eq_iInf_ecomplexityFun`,
  `Cslib.Communication.PublicCoin.le_ppComplexityFun_iff`,
  `Cslib.Communication.PublicCoin.ppComplexityFun_lt_iff`,
  `Cslib.Communication.PublicCoin.ppComplexityFun_comap_le`: native two-party characterizations and
  comap monotonicity for `PublicCoin.ppComplexityFun`.
* `Cslib.Communication.PublicCoin.ppComplexityFun_le_depth`,
  `Cslib.Communication.PublicCoin.ppComplexityFun_le_protocol`,
  `Cslib.Communication.PublicCoin.ppComplexityFun_const`: exact zero-error deterministic upper
  bounds.
* `Cslib.Communication.PublicCoin.ppComplexityFun_equality_le_four`,
  `Cslib.Communication.equality_mem_PPCC`: constant upper bound for `equality` and checked
  non-vacuity witness for `PPCC`.
* `Cslib.Communication.PPCC_subset_UPPCC`: `PP^{cc} ⊆ UPP^{cc}` via Newman's theorem.

## References

* [L. Babai, P. Frankl, J. Simon, *Complexity classes in communication complexity
  theory*][BabaiFranklSimon1986]
* [H. Buhrman, N. Vereshchagin, R. de Wolf, *On computation and communication with small
  bias*][BuhrmanVereshchaginDeWolf2007]
* [I. Newman, *Private vs. common random bits in communication complexity*][Newman1991]
-/

public section

namespace Cslib.Communication

open BitString
open scoped ENNReal

/-- **Weakly-unbounded-error (`PP`) two-party communication complexity** [BabaiFranklSimon1986],
[BuhrmanVereshchaginDeWolf2007]: specialization of `ViewProtocol.PublicCoin.ppComplexityFun` to
`twoPartyView`, giving the infimum of `c + log₂ (1 / (2 γ))` in `ℝ≥0∞` over public-coin protocols
of depth at most `c` computing `f` with worst-case error at most `1 / 2 - γ` (`0 < γ ≤ 1 / 2`). -/
noncomputable abbrev PublicCoin.ppComplexityFun {X Y : Type*} (f : X → Y → Bool) : ℝ≥0∞ :=
  ViewProtocol.PublicCoin.ppComplexityFun twoPartyView fun q => f q.1 q.2

/-- Native two-party protocol characterization of `PublicCoin.ppComplexityFun`. -/
theorem PublicCoin.ppComplexityFun_eq_iInf {X Y : Type*} (f : X → Y → Bool) :
    PublicCoin.ppComplexityFun f =
      ⨅ (c : ℕ) (γ : ℝ) (μ : PublicCoin X Y Bool)
        (_ : 0 < γ) (_ : γ ≤ 1 / 2) (_ : μ.depth ≤ c)
        (_ : μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ),
        ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun c => le_iInf fun γ => le_iInf fun μ => le_iInf fun hγ =>
      le_iInf fun hγ1 => le_iInf fun hc => le_iInf fun hμ => ?_
    refine ViewProtocol.PublicCoin.ppComplexity_le (μ := μ.toViewProtocol) hγ hγ1
      (by rwa [PublicCoin.depth_toViewProtocol]) ?_
    simpa only [Set.univ_prod_univ] using PublicCoin.solves_toViewProtocol_iff.mpr hμ
  · refine ViewProtocol.PublicCoin.le_ppComplexity_iff.mpr fun c γ μ hγ hγ1 hc hμ => ?_
    refine iInf_le_of_le c <| iInf_le_of_le γ <| iInf_le_of_le (PublicCoin.ofViewProtocol μ) <|
      iInf_le_of_le hγ <| iInf_le_of_le hγ1 <|
      iInf_le_of_le (by rwa [PublicCoin.depth_ofViewProtocol]) <| iInf_le _ ?_
    exact PublicCoin.solves_ofViewProtocol_iff.mpr (by simpa only [Set.univ_prod_univ] using hμ)

/-- Characterization of two-party `PublicCoin.ppComplexityFun` via `PublicCoin.ecomplexityFun`. -/
theorem PublicCoin.ppComplexityFun_eq_iInf_ecomplexityFun {X Y : Type*} (f : X → Y → Bool) :
    PublicCoin.ppComplexityFun f =
      ⨅ (c : ℕ) (γ : ℝ) (_ : 0 < γ) (_ : γ ≤ 1 / 2)
        (_ : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c),
        ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  simp only [PublicCoin.ppComplexityFun, ViewProtocol.PublicCoin.ppComplexityFun,
    ViewProtocol.PublicCoin.ppComplexity_eq_iInf_ecomplexity,
    PublicCoin.ecomplexityFun_eq_viewProtocol, ViewProtocol.PublicCoin.ecomplexityFun]

/-- Upper bound on two-party `PublicCoin.ppComplexityFun` from any valid public-coin protocol. -/
theorem PublicCoin.ppComplexityFun_le {X Y : Type*} {f : X → Y → Bool}
    {c : ℕ} {γ : ℝ} {μ : PublicCoin X Y Bool} (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hc : μ.depth ≤ c) (hμ : μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ) :
    PublicCoin.ppComplexityFun f ≤ ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  rw [PublicCoin.ppComplexityFun_eq_iInf]
  exact iInf_le_of_le c <| iInf_le_of_le γ <| iInf_le_of_le μ <|
    iInf_le_of_le hγ <| iInf_le_of_le hγ1 <| iInf_le_of_le hc <| iInf_le _ hμ

/-- Upper bound on two-party `PublicCoin.ppComplexityFun` from a bounded-error complexity bound. -/
theorem PublicCoin.ppComplexityFun_le_of_ecomplexityFun_le {X Y : Type*} {f : X → Y → Bool}
    {c : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hc : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    PublicCoin.ppComplexityFun f ≤ ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  rw [PublicCoin.ppComplexityFun_eq_iInf_ecomplexityFun]
  exact iInf_le_of_le c <| iInf_le_of_le γ <| iInf_le_of_le hγ <| iInf_le_of_le hγ1 <|
    iInf_le _ hc

theorem PublicCoin.le_ppComplexityFun_iff {X Y : Type*} {f : X → Y → Bool} {k : ℝ≥0∞} :
    k ≤ PublicCoin.ppComplexityFun f ↔
      ∀ (c : ℕ) (γ : ℝ) (μ : PublicCoin X Y Bool),
        0 < γ → γ ≤ 1 / 2 → μ.depth ≤ c →
          μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ →
            k ≤ ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) := by
  simp only [PublicCoin.ppComplexityFun_eq_iInf, le_iInf_iff]

theorem PublicCoin.ppComplexityFun_lt_iff {X Y : Type*} {f : X → Y → Bool} {k : ℝ≥0∞} :
    PublicCoin.ppComplexityFun f < k ↔
      ∃ (c : ℕ) (γ : ℝ) (μ : PublicCoin X Y Bool),
        0 < γ ∧ γ ≤ 1 / 2 ∧ μ.depth ≤ c ∧
          μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ ∧
            ENNReal.ofReal ((c : ℝ) + Real.logb 2 (1 / (2 * γ))) < k := by
  simp only [PublicCoin.ppComplexityFun_eq_iInf, iInf_lt_iff, exists_prop]

theorem PublicCoin.ppComplexityFun_comap_le {X Y X' Y' : Type*} (f : X → Y → Bool)
    (a : X' → X) (b : Y' → Y) :
    PublicCoin.ppComplexityFun (fun x y => f (a x) (b y)) ≤ PublicCoin.ppComplexityFun f := by
  rw [PublicCoin.ppComplexityFun_eq_iInf_ecomplexityFun,
    PublicCoin.ppComplexityFun_eq_iInf_ecomplexityFun]
  refine le_iInf fun c => le_iInf fun γ => le_iInf fun hγ => le_iInf fun hγ1 => le_iInf fun hc => ?_
  have hle := (PublicCoin.ecomplexityFun_comap_le (ε := 1 / 2 - γ) f a b).trans hc
  exact iInf_le_of_le c <| iInf_le_of_le γ <| iInf_le_of_le hγ <| iInf_le_of_le hγ1 <| iInf_le _ hle

/-- A zero-error two-party deterministic protocol of depth `d` witnesses `ppComplexityFun f ≤ d`
(paying `d`, not `d + 1`). -/
theorem PublicCoin.ppComplexityFun_le_depth {X Y : Type*} {f : X → Y → Bool}
    {p : Protocol X Y Bool} (hp : p.run = f) :
    PublicCoin.ppComplexityFun f ≤ p.depth := by
  refine (ViewProtocol.PublicCoin.ppComplexityFun_le_depth (p := p.toViewProtocol) ?_).trans_eq
    (by rw [Protocol.depth_toViewProtocol])
  funext ⟨x, y⟩
  rw [Protocol.run_toViewProtocol, hp]

/-- Two-party weakly-unbounded-error communication complexity is at most deterministic
communication complexity. -/
theorem PublicCoin.ppComplexityFun_le_protocol {X Y : Type*} (f : X → Y → Bool) :
    PublicCoin.ppComplexityFun f ≤ (Protocol.ecomplexityFun f).toENNReal := by
  rw [Protocol.ecomplexityFun_eq_viewProtocol]
  exact ViewProtocol.PublicCoin.ppComplexity_le_protocol

/-- Every constant two-party Boolean function has zero weakly-unbounded-error complexity. -/
theorem PublicCoin.ppComplexityFun_const {X Y : Type*} (b : Bool) :
    PublicCoin.ppComplexityFun (fun (_ : X) (_ : Y) => b) = 0 :=
  ViewProtocol.PublicCoin.ppComplexityFun_const twoPartyView b

/-- Upper bound `PublicCoin.ppComplexityFun equality ≤ 4`: the 2-hash public-coin equality
protocol has depth at most `3` and error at most `1 / 4 = 1 / 2 - 1 / 4`, contributing
`3 + log₂ (1 / (2 * (1 / 4))) = 3 + 1 = 4`. -/
theorem PublicCoin.ppComplexityFun_equality_le_four {X : Type*} [Finite X] [DecidableEq X] :
    PublicCoin.ppComplexityFun (equality : X → X → Bool) ≤ 4 := by
  have heq : PublicCoin.ecomplexityFun (1 / 2 - (1 / 4 : ℝ)) (equality : X → X → Bool) ≤
      (3 : ℕ) := by
    simpa only [show (1 / 2 - 1 / 4 : ℝ) = 1 / (2 : ℝ) ^ 2 by norm_num,
      show ((3 : ℕ) : ℕ∞) = (2 : ℕ) + 1 by rfl] using
      PublicCoin.ecomplexityFun_equality_two_pow_le (X := X) 2
  refine (PublicCoin.ppComplexityFun_le_of_ecomplexityFun_le (c := 3) (γ := 1 / 4)
    (by norm_num) (by norm_num) heq).trans_eq ?_
  have hlog : Real.logb 2 (1 / (2 * (1 / 4 : ℝ))) = 1 := by
    rw [show (1 / (2 * (1 / 4 : ℝ)) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
  rw [hlog, show ((3 : ℕ) : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
  rfl

/-- The communication complexity class `PP^{cc}` of families of two-party Boolean functions with
polylogarithmic weakly-unbounded-error communication complexity [BabaiFranklSimon1986]. -/
@[expose] def PPCC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ n, PublicCoin.ppComplexityFun (F n) ≤ (p (Nat.clog 2 n + 1) : ℝ≥0∞)}

/-- Checked non-vacuity witness for `PPCC`: two-party equality on `n`-bit strings has
weakly-unbounded-error communication complexity at most `4` for every `n`. -/
theorem equality_mem_PPCC : (fun n (x y : BitString n) => equality x y) ∈ PPCC :=
  ⟨fun _ => 4, by fun_prop, fun _ => PublicCoin.ppComplexityFun_equality_le_four⟩

/-- **`PP^{cc} ⊆ UPP^{cc}`**: by Newman's theorem (`PrivateCoin.ecomplexity_le_add_clog`), any
public-coin protocol of depth `c` with error `1 / 2 - γ` on `n`-bit inputs converts to a
private-coin protocol of depth `c + O(log n + log₂(1 / (2 γ)))` with error `1 / 2 - γ / 2 < 1 / 2`.
-/
theorem PPCC_subset_UPPCC : PPCC ⊆ UPPCC := by
  rintro F ⟨p, hp, hF⟩
  refine ⟨fun l => 3 * p l + l + 6, by fun_prop, fun n => ?_⟩
  set k := p (Nat.clog 2 n + 1)
  have hlt : PublicCoin.ppComplexityFun (F n) < ((k + 1 : ℕ) : ℝ≥0∞) :=
    (hF n).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  obtain ⟨c, γ, μ, hγ, hγ1, hc, hsol, hcost⟩ := PublicCoin.ppComplexityFun_lt_iff.mp hlt
  have hlog_nn : 0 ≤ Real.logb 2 (1 / (2 * γ)) :=
    ViewProtocol.PublicCoin.logb_inv_two_mul_nonneg hγ hγ1
  have hcost_real : (c : ℝ) + Real.logb 2 (1 / (2 * γ)) < ((k + 1 : ℕ) : ℝ) := by
    rw [← ENNReal.ofReal_natCast] at hcost
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos k))).mp hcost
  have hc_le : c ≤ k := by
    have hck : c < k + 1 := by exact_mod_cast (by linarith : (c : ℝ) < ((k + 1 : ℕ) : ℝ))
    omega
  have hinv_lt : 1 / (2 * γ) < (2 : ℝ) ^ (k + 1) := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by linarith [Nat.cast_nonneg (α := ℝ) c] : Real.logb 2 (1 / (2 * γ)) < ((k + 1 : ℕ) : ℝ))
    rwa [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at hpow
  have hcard : Nat.card (BitString n) ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, BitString.card]
  have hnewman := PrivateCoin.ecomplexity_le_add_clog
    (R := fun x y z => F n x y = z) (A := Set.univ) (B := Set.univ)
    (n := n) hcard hcard (ε := 1 / 2 - γ) (δ := γ / 2) (by positivity)
  have hupp := PrivateCoin.uppComplexity_le_ecomplexity
    (R := fun x y z => F n x y = z) (A := Set.univ) (B := Set.univ)
    (by linarith : 1 / 2 - γ + γ / 2 < 1 / 2)
  have hceil_le : ⌈(n : ℝ) / (γ / 2) ^ 2⌉₊ ≤ n * 2 ^ (2 * k + 6) := by
    refine Nat.ceil_le.mpr ?_
    have hsq : 1 / (γ / 2) ^ 2 ≤ (2 : ℝ) ^ (2 * k + 6) := by
      have h4 : 1 / (γ / 2) ^ 2 = (2 : ℝ) ^ 4 * (1 / (2 * γ)) ^ 2 := by
        field_simp
      rw [h4, show (2 : ℝ) ^ (2 * k + 6) = (2 : ℝ) ^ 4 * ((2 : ℝ) ^ (k + 1)) ^ 2 by
        rw [← pow_mul, ← pow_add]
        exact congrArg ((2 : ℝ) ^ ·) (by omega)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hinv_lt.le 2) (by positivity)
    rw [div_eq_mul_one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
  have hclog_le : Nat.clog 2 ⌈(n : ℝ) / (γ / 2) ^ 2⌉₊ ≤ Nat.clog 2 n + 2 * k + 6 := by
    refine (Nat.clog_mono_right 2 hceil_le).trans (Nat.clog_le_of_le_pow ?_)
    calc n * 2 ^ (2 * k + 6) ≤ 2 ^ Nat.clog 2 n * 2 ^ (2 * k + 6) :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two n)
      _ = 2 ^ (Nat.clog 2 n + 2 * k + 6) := by rw [← pow_add, add_assoc]
  have hecomp : PublicCoin.ecomplexity (1 / 2 - γ) (fun x y z => F n x y = z)
      Set.univ Set.univ ≤ c :=
    (PublicCoin.ecomplexity_le_depth hsol).trans hc
  refine (hupp.trans (hnewman.trans (add_le_add_left hecomp _))).trans ?_
  exact_mod_cast (by omega : c + Nat.clog 2 ⌈(n : ℝ) / (γ / 2) ^ 2⌉₊ ≤
    3 * k + (Nat.clog 2 n + 1) + 6)

end Cslib.Communication
