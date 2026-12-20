/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.Factoring.NonUnitFraction
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.ZMod.CRTUnits
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Tactic.RealizePPT

/-!
# Quadratic residuosity, Jacobi symbols, and Blum integers

Quadratic residues in `(ZMod (p * q))ˣ` (building on Mathlib's `IsSquare` and `Subgroup.square`),
the composite Jacobi symbol `J_N(x) = (x / p)(x / q)` for distinct odd primes `p ≠ q`, the sign
sets `J_N^{+1}`, `J_N^{-1}`, and `QNR_N^{+1}`, Blum integers (`p ≡ q ≡ 3 (mod 4)`), and the
computational quadratic residuosity assumption.

## Main definitions

* `Cslib.Crypto.jacobiSymbol`: the composite Jacobi symbol on `(ZMod (p * q))ˣ`.
* `Cslib.Crypto.jacobiPosSet`, `Cslib.Crypto.jacobiNegSet`, `Cslib.Crypto.quadResidueSet`,
  `Cslib.Crypto.positiveNonresidues`: the Jacobi sign sets, quadratic residues, and
  quadratic nonresidues with Jacobi symbol `+1`.
* `Cslib.Crypto.IsBlumPrime`, `Cslib.Crypto.IsBlumModulus`, `Cslib.Crypto.blumSqrt`: Blum primes,
  Blum moduli, and principal square-root extraction.
* `Cslib.Crypto.ModulusDesc`, `Cslib.Crypto.ModulusDesc.modulus`, `Cslib.Crypto.encModulusDesc`,
  `Cslib.Crypto.encQRInput`, `Cslib.Crypto.qrRealGame`, `Cslib.Crypto.qrIdealGame`,
  `Cslib.Crypto.qrRealEnsemble`, `Cslib.Crypto.qrIdealEnsemble`,
  `Cslib.Crypto.QuadraticResiduosityHard`: modulus descriptions, their composite modulus
  `N = p * q`, their binary encoding as `(p, q)`, the distinguisher input `(1ⁿ, (N, y))`, the
  encoded `(N, y)` challenge ensembles, and the computational quadratic residuosity experiment and
  assumption.
* `Cslib.Crypto.isQuadResidueNat`, `Cslib.Crypto.qrEulerTest`, `Cslib.Crypto.factorToQR`:
  Euler-criterion quadratic-residuosity test modulo `(p, q)` and explicit PPT reduction from
  quadratic residuosity distinguishing to integer factoring.

## Main results

* `Cslib.Crypto.jacobiSymbol_eq_jacobiSym`: `jacobiSymbol p q x` agrees with Mathlib's
  `jacobiSym (x.val.val : ℤ) (p * q)`.
* `Cslib.Crypto.jacobiPosSet_eq_disjoint_union`: `J_N^{+1} = QR_N ⊔ QNR_N^{+1}`.
* `Cslib.Crypto.card_quadResidueSet_eq_card_positiveNonresidues`: `|QR_N| = |QNR_N^{+1}|` for
  distinct odd primes `p ≠ q`.
* `Cslib.Crypto.isSquare_mul_of_mem_positiveNonresidues`: `QNR_N^{+1}` is one coset of `QR_N`,
  so the product of two of its elements is a quadratic residue.
* `Cslib.Crypto.quadResidueSet_nonempty`, `Cslib.Crypto.uniform_units_map_sq`: squaring maps a
  uniform unit modulo `p * q` to the uniform distribution on `QR_N`.
* `Cslib.Crypto.neg_one_mem_positiveNonresidues`,
  `Cslib.Crypto.neg_mem_positiveNonresidues_of_mem_quadResidueSet`,
  `Cslib.Crypto.neg_mem_quadResidueSet_of_mem_positiveNonresidues`: `-1 ∈ QNR_N^{+1}` and negation
  swaps `QR_N` and `QNR_N^{+1}` for any Blum modulus.
* `Cslib.Crypto.blumSqrt_sq`, `Cslib.Crypto.sq_bijOn_quadResidueSet`: squaring is a bijection
  on `QR_N` for any Blum modulus, with inverse `blumSqrt p q`.
* `Cslib.Crypto.computableInPolyTime_modulusDesc_p`,
  `Cslib.Crypto.computableInPolyTime_modulusDesc_q`, `Cslib.Crypto.isQuadResidueNat_unit_eq`,
  `Cslib.Crypto.computableInPolyTime_isQuadResidueNat`: polynomial-time `ModulusDesc` projections
  and Euler-criterion quadratic-residuosity test.
* `Cslib.Crypto.advantage_qrGame_factorToQR`,
  `Cslib.Crypto.QuadraticResiduosityHard.modulusFactoringHard`,
  `Cslib.Crypto.QuadraticResiduosityHard.negligible_expectedNonUnitFraction`: quadratic
  residuosity hardness implies integer factoring hardness and negligibility of the expected
  non-unit fraction.

## Implementation notes

Quadratic residues and their subgroup in a commutative group use Mathlib's `IsSquare` and
`Subgroup.square` (`Subgroup.mem_square`). The computational games `qrRealGame` and `qrIdealGame`
and assumption `QuadraticResiduosityHard` are parameterized by an arbitrary generator family
`setup : ℕ → PMF ModulusDesc` over pairs of distinct odd primes `(p, q)` (efficient sampling of
`(p, q)` and bit-length bounds in `n` are not bundled in `ModulusDesc`), and quantify over
uniform native strict-PPT distinguishers (`IsPPTOn`) taking `(1^n, (N, y))` with binary `encNat`
encodings (`encQRInput`).

## References

* [D. Boneh, C. Gentry, M. Hamburg, *Space-Efficient Identity Based Encryption Without
  Pairings*][BonehGentryHamburg2007], Section 2.1, Definition 2.2, pp. 3–4 (author full version;
  two-world PPT quadratic residuosity assumption).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020],
  Section 15.4 (Sections 15.4.1–15.4.3, Proposition 15.23 and Definition 15.27: quadratic
  residues modulo a prime and a composite, and the quadratic residuosity assumption; locator not
  verified).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.ForMathlib.ZMod Probability Turing.MultiTapeTM

/-! ### Composite Jacobi symbol and sign sets -/

/-- The composite Jacobi symbol `J_{p*q}(x) = (x / p) * (x / q)` for units modulo `p * q`. -/
def jacobiSymbol (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x : (ZMod (p * q))ˣ) : ℤ :=
  legendreSym p (x.val.val : ℤ) * legendreSym q (x.val.val : ℤ)

private instance neZero_mul_of_prime (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] :
    NeZero (p * q) :=
  ⟨Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero⟩

/-- `jacobiSymbol p q x` agrees with Mathlib's Jacobi symbol `jacobiSym (x.val.val : ℤ) (p * q)`. -/
theorem jacobiSymbol_eq_jacobiSym (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : (ZMod (p * q))ˣ) :
    jacobiSymbol p q x = jacobiSym (x.val.val : ℤ) (p * q) := by
  rw [jacobiSymbol, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.mul_right' _ (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero]

/-- For primes `p, q`, `jacobiSymbol p q x` takes values in `{1, -1}`. -/
theorem jacobiSymbol_cases (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : (ZMod (p * q))ˣ) :
    jacobiSymbol p q x = 1 ∨ jacobiSymbol p q x = -1 := by
  rw [jacobiSymbol_eq_jacobiSym]
  exact jacobiSym.eq_one_or_neg_one
    ((Int.gcd_natCast_natCast _ _).trans (ZMod.val_coe_unit_coprime x))

/-- Every quadratic residue modulo `p * q` has Jacobi symbol `1`. -/
theorem jacobiSymbol_eq_one_of_isSquare (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    {x : (ZMod (p * q))ˣ} (hx : IsSquare x) :
    jacobiSymbol p q x = 1 := by
  rcases hx with ⟨r, rfl⟩
  rw [jacobiSymbol_eq_jacobiSym, Units.val_mul, ZMod.val_mul]
  push_cast
  rw [← Nat.cast_mul p q, ← jacobiSym.mod_left, ← sq]
  exact jacobiSym.sq_one'
    ((Int.gcd_natCast_natCast _ _).trans (ZMod.val_coe_unit_coprime r))

/-- Units modulo `p * q` with Jacobi symbol `+1`. -/
def jacobiPosSet (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Finset (ZMod (p * q))ˣ :=
  Finset.univ.filter fun x => jacobiSymbol p q x = 1

/-- Units modulo `p * q` with Jacobi symbol `-1`. -/
def jacobiNegSet (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Finset (ZMod (p * q))ˣ :=
  Finset.univ.filter fun x => jacobiSymbol p q x = -1

open Classical in
/-- Quadratic residues in `(ZMod (p * q))ˣ`. -/
def quadResidueSet (p q : ℕ) [NeZero (p * q)] : Finset (ZMod (p * q))ˣ :=
  Finset.univ.filter fun x => IsSquare x

/-- Membership in `quadResidueSet p q` is equivalent to membership in `Subgroup.square`. -/
theorem mem_quadResidueSet_iff (p q : ℕ) [NeZero (p * q)] (x : (ZMod (p * q))ˣ) :
    x ∈ quadResidueSet p q ↔ x ∈ Subgroup.square (ZMod (p * q))ˣ := by
  simp [quadResidueSet, Subgroup.mem_square]

/-- `1` is always a quadratic residue modulo `p * q`. -/
theorem quadResidueSet_nonempty (p q : ℕ) [NeZero (p * q)] :
    (quadResidueSet p q).Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ⟨1, (one_mul 1).symm⟩⟩⟩

/-- Squaring maps a uniform unit in `(ZMod (p * q))ˣ` to the uniform distribution on
`quadResidueSet p q`. -/
theorem uniform_units_map_sq (p q : ℕ) [NeZero (p * q)] :
    (PMF.uniformOfFintype (ZMod (p * q))ˣ).map (fun u => u ^ 2) =
      PMF.uniformOfFinset (quadResidueSet p q) (quadResidueSet_nonempty p q) := by
  refine Probability.PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv
    (fun u : (ZMod (p * q))ˣ => u ^ 2)
    (quadResidueSet p q) (quadResidueSet_nonempty p q)
    (fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, pow_two u⟩⟩)
    fun y₁ hy₁ y₂ hy₂ => ?_
  obtain ⟨r₁, hr₁⟩ := (Finset.mem_filter.mp hy₁).2
  obtain ⟨r₂, hr₂⟩ := (Finset.mem_filter.mp hy₂).2
  refine ⟨Equiv.mulLeft (r₂ * r₁⁻¹), fun r => ?_⟩
  simp only [Equiv.coe_mulLeft, mul_pow, inv_pow, ← pow_two] at hr₁ hr₂ ⊢
  rw [hr₁, hr₂, mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]

open Classical in
/-- Quadratic nonresidues in `(ZMod (p * q))ˣ` with Jacobi symbol `+1` (`QNR_N^{+1}`). -/
def positiveNonresidues (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Finset (ZMod (p * q))ˣ :=
  Finset.univ.filter fun x => ¬ IsSquare x ∧ jacobiSymbol p q x = 1

/-- Every quadratic residue has Jacobi symbol `+1`. -/
theorem quadResidueSet_subset_jacobiPosSet (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    quadResidueSet p q ⊆ jacobiPosSet p q := by
  intro x hx
  simp only [quadResidueSet, jacobiPosSet, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, jacobiSymbol_eq_one_of_isSquare p q hx.2⟩

/-- `J_N^{+1}` partitions into `QR_N` and `QNR_N^{+1}`. -/
theorem jacobiPosSet_eq_disjoint_union (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    jacobiPosSet p q = quadResidueSet p q ∪ positiveNonresidues p q ∧
      Disjoint (quadResidueSet p q) (positiveNonresidues p q) := by
  classical
  refine ⟨Finset.ext fun x => ?_, Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).2⟩
  simp only [jacobiPosSet, quadResidueSet, positiveNonresidues, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => if hsq : IsSquare x then .inl hsq else .inr ⟨hsq, h⟩,
    fun | .inl hsq => jacobiSymbol_eq_one_of_isSquare p q hsq | .inr ⟨_, h⟩ => h⟩

/-- The Legendre symbol at `p` of a residue modulo `m` is that of its image under any ring map
`ZMod m →+* ZMod p`. -/
private theorem legendreSym_val_map {m p : ℕ} [NeZero m] [Fact p.Prime] (f : ZMod m →+* ZMod p)
    (x : ZMod m) : legendreSym p (x.val : ℤ) = legendreSym p ((f x).val : ℤ) := by
  have hmod : (x.val : ℤ) ≡ ((f x).val : ℤ) [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val (f x), ← map_natCast f, ZMod.natCast_zmod_val]
  rw [legendreSym.mod p _, hmod, ← legendreSym.mod]

private theorem legendreSym_crt_fst (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : Nat.Coprime p q) (x : (ZMod (p * q))ˣ) :
    legendreSym p (x.val.val : ℤ) =
      legendreSym p (((unitsChineseRemainder hpq x).1 : ZMod p).val : ℤ) :=
  legendreSym_val_map (p := p) ((RingHom.fst (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder hpq : ZMod (p * q) →+* ZMod p × ZMod q)) x

private theorem legendreSym_crt_snd (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : Nat.Coprime p q) (x : (ZMod (p * q))ˣ) :
    legendreSym q (x.val.val : ℤ) =
      legendreSym q (((unitsChineseRemainder hpq x).2 : ZMod q).val : ℤ) :=
  legendreSym_val_map (p := q) ((RingHom.snd (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder hpq : ZMod (p * q) →+* ZMod p × ZMod q)) x

private theorem isSquare_unit_iff_legendreSym (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2)
    (u : (ZMod p)ˣ) :
    IsSquare u ↔ legendreSym p ((u : ZMod p).val : ℤ) = 1 := by
  rw [legendreSym.eq_one_iff p (by simp [u.ne_zero])]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, by simp [hr]⟩,
    fun ⟨r, hr⟩ => ⟨Units.mk0 r fun h0 => by simp [h0] at hr, Units.ext hr⟩⟩

/-- For coprime odd primes `p` and `q`, a unit modulo `p * q` lies in `QNR_N^{+1}` iff neither of
its Chinese remainder components is a square. -/
theorem mem_positiveNonresidues_iff_unitsChineseRemainder (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p.Coprime q) (hp : 2 < p) (hq : 2 < q) (x : (ZMod (p * q))ˣ) :
    x ∈ positiveNonresidues p q ↔
      ¬ IsSquare (unitsChineseRemainder hpq x).1 ∧
        ¬ IsSquare (unitsChineseRemainder hpq x).2 := by
  -- Both sides speak about the Legendre symbols of the CRT components: a component is a
  -- square iff its symbol is `1`, and the Jacobi symbol is their product.
  simp only [positiveNonresidues, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [isSquare_iff_unitsChineseRemainder hpq x, jacobiSymbol,
    legendreSym_crt_fst p q hpq x, legendreSym_crt_snd p q hpq x]
  simp only [isSquare_unit_iff_legendreSym p (by omega), isSquare_unit_iff_legendreSym q (by omega)]
  -- Each symbol is `±1`.
  rcases legendreSym.eq_one_or_neg_one p
      (a := ((unitsChineseRemainder hpq x).1 : ZMod p).val) (by simp) with h | h <;>
    rcases legendreSym.eq_one_or_neg_one q
      (a := ((unitsChineseRemainder hpq x).2 : ZMod q).val) (by simp) with h' | h' <;>
    simp only [h, h'] <;> norm_num

/-- For distinct odd primes `p ≠ q`, `|QR_N| = |QNR_N^{+1}|`. -/
theorem card_quadResidueSet_eq_card_positiveNonresidues (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : 2 < p) (hq : 2 < q) :
    (quadResidueSet p q).card = (positiveNonresidues p q).card := by
  classical
  have hcop : Nat.Coprime p q := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  -- Through the CRT, `QR_N` is `S_p × S_q` and `QNR_N^{+1}` is `N_p × N_q`, where `S` are the
  -- squares and `N` the nonsquares among the units modulo each prime.
  have hQR : (quadResidueSet p q).card = ((Finset.univ.filter fun u : (ZMod p)ˣ => IsSquare u) ×ˢ
      (Finset.univ.filter fun v : (ZMod q)ˣ => IsSquare v)).card :=
    Finset.card_bijective _ (unitsChineseRemainder hcop).bijective fun x => by
      simp [quadResidueSet, isSquare_iff_unitsChineseRemainder hcop x]
  have hQNR : (positiveNonresidues p q).card =
      ((Finset.univ.filter fun u : (ZMod p)ˣ => ¬ IsSquare u) ×ˢ
        (Finset.univ.filter fun v : (ZMod q)ˣ => ¬ IsSquare v)).card :=
    Finset.card_bijective _ (unitsChineseRemainder hcop).bijective fun x => by
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_positiveNonresidues_iff_unitsChineseRemainder p q hcop hp hq x
  rw [hQR, hQNR, Finset.card_product, Finset.card_product, card_nonsquares_units p hp,
    card_nonsquares_units q hq]

/-- For distinct odd primes `p ≠ q`, the product of two elements of `QNR_N^{+1}` is a quadratic
residue: `QNR_N^{+1}` is a single coset of `QR_N`. -/
theorem isSquare_mul_of_mem_positiveNonresidues (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : 2 < p) (hq : 2 < q) {x y : (ZMod (p * q))ˣ}
    (hx : x ∈ positiveNonresidues p q) (hy : y ∈ positiveNonresidues p q) :
    IsSquare (x * y) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  rw [mem_positiveNonresidues_iff_unitsChineseRemainder p q hcop hp hq] at hx hy
  rw [isSquare_iff_unitsChineseRemainder hcop, map_mul]
  exact ⟨isSquare_mul_of_not_isSquare_units hx.1 hy.1,
    isSquare_mul_of_not_isSquare_units hx.2 hy.2⟩

/-! ### Blum integers and principal square roots -/

/-- A prime `p` is a Blum prime if `p ≡ 3 (mod 4)`. -/
def IsBlumPrime (p : ℕ) : Prop := p.Prime ∧ p % 4 = 3

/-- A Blum modulus `(p, q)` consists of two distinct Blum primes. -/
def IsBlumModulus (p q : ℕ) : Prop := IsBlumPrime p ∧ IsBlumPrime q ∧ p ≠ q

/-- `-1` has Legendre symbol `-1` at every prime `r ≡ 3 (mod 4)` dividing `N`. -/
private theorem legendreSym_neg_one_unit {N r : ℕ} [NeZero N] [Fact r.Prime] (hr : r % 4 = 3)
    (hrN : (N : ZMod r) = 0) : legendreSym r ((-1 : (ZMod N)ˣ).val.val : ℤ) = -1 := by
  have hmod : (((-1 : (ZMod N)ˣ).val.val : ℤ)) ≡ (-1 : ℤ) [ZMOD r] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [ZMod.natCast_val, ZMod.cast_neg_one, hrN]
  rw [legendreSym.mod r _, hmod, ← legendreSym.mod r _, legendreSym.at_neg_one (by omega)]
  simp [ZMod.χ₄_nat_three_mod_four hr]

/-- For any Blum modulus, `-1` is a quadratic nonresidue with Jacobi symbol `+1`. -/
theorem neg_one_mem_positiveNonresidues (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (h : IsBlumModulus p q) :
    (-1 : (ZMod (p * q))ˣ) ∈ positiveNonresidues p q := by
  have hp2 : p ≠ 2 := by have := h.1.2; omega
  have hp_neg := legendreSym_neg_one_unit (N := p * q) h.1.2 (by simp)
  have hq_neg := legendreSym_neg_one_unit (N := p * q) h.2.1.2 (by simp)
  simp only [positiveNonresidues, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, by unfold jacobiSymbol; rw [hp_neg, hq_neg]; norm_num⟩
  intro hsq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes h.1.1 h.2.1.1).mpr h.2.2
  have h1 := ((isSquare_iff_unitsChineseRemainder hcop (-1)).mp hsq).1
  have hp_eq :=
    (isSquare_unit_iff_legendreSym p hp2 (unitsChineseRemainder hcop (-1)).1).mp h1
  rw [← legendreSym_crt_fst p q hcop (-1)] at hp_eq
  omega

/-- For any Blum modulus, negating a quadratic residue produces an element of
`positiveNonresidues`. -/
theorem neg_mem_positiveNonresidues_of_mem_quadResidueSet (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (h : IsBlumModulus p q) {y : (ZMod (p * q))ˣ} (hy : y ∈ quadResidueSet p q) :
    -y ∈ positiveNonresidues p q := by
  have hcop : p.Coprime q := (Nat.coprime_primes h.1.1 h.2.1.1).mpr h.2.2
  have hp2 : 2 < p := by have := h.1.2; omega
  have hq2 : 2 < q := by have := h.2.1.2; omega
  have hneg := (mem_positiveNonresidues_iff_unitsChineseRemainder p q hcop hp2 hq2 (-1)).mp
    (neg_one_mem_positiveNonresidues p q h)
  have hycrt := (isSquare_iff_unitsChineseRemainder hcop y).mp (Finset.mem_filter.mp hy).2
  have not_sq_mul {G : Type} [CommGroup G] {a b : G} (ha : ¬ IsSquare a) (hb : IsSquare b) :
      ¬ IsSquare (a * b) :=
    fun hmul => ha (by simpa only [mul_div_cancel_right] using hmul.div hb)
  rw [mem_positiveNonresidues_iff_unitsChineseRemainder p q hcop hp2 hq2 (-y),
    neg_eq_neg_one_mul y, map_mul, Prod.fst_mul, Prod.snd_mul]
  exact ⟨not_sq_mul hneg.1 hycrt.1, not_sq_mul hneg.2 hycrt.2⟩

/-- For any Blum modulus, negating an element of `positiveNonresidues` produces an element of
`quadResidueSet`. -/
theorem neg_mem_quadResidueSet_of_mem_positiveNonresidues (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (h : IsBlumModulus p q) {y : (ZMod (p * q))ˣ} (hy : y ∈ positiveNonresidues p q) :
    -y ∈ quadResidueSet p q := by
  have hp2 : 2 < p := by have := h.1.2; omega
  have hq2 : 2 < q := by have := h.2.1.2; omega
  rw [quadResidueSet, Finset.mem_filter, neg_eq_neg_one_mul y]
  exact ⟨Finset.mem_univ _, isSquare_mul_of_mem_positiveNonresidues p q h.2.2 hp2 hq2
    (neg_one_mem_positiveNonresidues p q h) hy⟩

/-- Principal square root in `(ZMod (p * q))ˣ` for a Blum modulus:
`y ^ (((p - 1)(q - 1) + 4) / 8)`. -/
def blumSqrt (p q : ℕ) (y : (ZMod (p * q))ˣ) : (ZMod (p * q))ˣ :=
  y ^ (((p - 1) * (q - 1) + 4) / 8)

private theorem blum_exponent_eq (p q : ℕ) (hp : p % 4 = 3) (hq : q % 4 = 3) :
    2 * (((p - 1) * (q - 1) + 4) / 8) = ((p - 1) * (q - 1)) / 4 + 1 := by
  have hp1 : p - 1 = 4 * (p / 4) + 2 := by omega
  have hq1 : q - 1 = 4 * (q / 4) + 2 := by omega
  rw [hp1, hq1]
  ring_nf
  omega

/-- For a Blum modulus `p * q`, every square in `(ZMod (p * q))ˣ` has order dividing
`(p - 1) * (q - 1) / 4`. -/
theorem blum_sq_pow_eq_one (p q : ℕ) (h : IsBlumModulus p q) (u : (ZMod (p * q))ˣ) :
    (u ^ 2) ^ (((p - 1) * (q - 1)) / 4) = 1 := by
  obtain ⟨⟨hp, hp3⟩, ⟨hq, hq3⟩, hpq⟩ := h
  have hp1 : p - 1 = 4 * (p / 4) + 2 := by omega
  have hq1 : q - 1 = 4 * (q / 4) + 2 := by omega
  -- Twice the exponent is a multiple of `p - 1` and of `q - 1`, the orders of the CRT components.
  have hk : ∀ r s : ℕ, r - 1 = 4 * (r / 4) + 2 → s - 1 = 4 * (s / 4) + 2 →
      2 * (((r - 1) * (s - 1)) / 4) = (r - 1) * (2 * (s / 4) + 1) := by
    intro r s hr hs
    rw [hr, hs, show (4 * (r / 4) + 2) * (4 * (s / 4) + 2) =
      4 * ((2 * (r / 4) + 1) * (2 * (s / 4) + 1)) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  rw [← pow_mul]
  exact units_pow_eq_one_of_sub_one_dvd hp hq hpq ⟨_, hk p q hp1 hq1⟩
    ⟨_, by rw [Nat.mul_comm (p - 1)]; exact hk q p hq1 hp1⟩ u

/-- For a Blum modulus, `blumSqrt p q y` is a square root of `y` whenever `y ∈ QR_N`, and lies
in `QR_N`. -/
theorem blumSqrt_sq (p q : ℕ) [NeZero (p * q)] (h : IsBlumModulus p q) {y : (ZMod (p * q))ˣ}
    (hy : y ∈ quadResidueSet p q) :
    (blumSqrt p q y) ^ 2 = y ∧ blumSqrt p q y ∈ quadResidueSet p q := by
  obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hy).2
  refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x ^ _, mul_pow x x _⟩⟩
  rw [blumSqrt, ← pow_two, ← pow_mul, mul_comm _ 2, blum_exponent_eq p q h.1.2 h.2.1.2,
    pow_add, pow_one, blum_sq_pow_eq_one p q h x, one_mul]

/-- For a Blum modulus, `blumSqrt p q (x ^ 2) = x` whenever `x ∈ QR_N`. -/
theorem blumSqrt_sq_self (p q : ℕ) [NeZero (p * q)] (h : IsBlumModulus p q) {x : (ZMod (p * q))ˣ}
    (hx : x ∈ quadResidueSet p q) :
    blumSqrt p q (x ^ 2) = x := by
  obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hx).2
  rw [blumSqrt, ← pow_mul, blum_exponent_eq p q h.1.2 h.2.1.2, pow_add, pow_one,
    ← pow_two u, blum_sq_pow_eq_one p q h u, one_mul]

/-- For a Blum modulus, squaring `x ↦ x ^ 2` is a bijection from `QR_N` onto `QR_N`. -/
theorem sq_bijOn_quadResidueSet (p q : ℕ) [NeZero (p * q)] (h : IsBlumModulus p q) :
    Set.BijOn (fun x : (ZMod (p * q))ˣ => x ^ 2)
      (quadResidueSet p q : Set (ZMod (p * q))ˣ)
      (quadResidueSet p q : Set (ZMod (p * q))ˣ) :=
  ⟨fun x _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, pow_two x⟩),
   fun x hx y hy (hxy : x ^ 2 = y ^ 2) => by
     calc x = blumSqrt p q (x ^ 2) := (blumSqrt_sq_self p q h hx).symm
       _ = blumSqrt p q (y ^ 2) := by rw [hxy]
       _ = y := blumSqrt_sq_self p q h hy,
   fun y hy => ⟨blumSqrt p q y, (blumSqrt_sq p q h hy).2, (blumSqrt_sq p q h hy).1⟩⟩

/-! ### Computational quadratic residuosity assumption -/

/-- Valid RSA/QR modulus parameters `(p, q)` with distinct odd primes. -/
structure ModulusDesc where
  /-- First odd prime factor. -/
  p : ℕ
  /-- Second odd prime factor. -/
  q : ℕ
  /-- `p` is prime. -/
  prime_p : p.Prime
  /-- `q` is prime. -/
  prime_q : q.Prime
  /-- `p` and `q` are distinct. -/
  ne_pq : p ≠ q
  /-- `p` is odd. -/
  two_lt_p : 2 < p
  /-- `q` is odd. -/
  two_lt_q : 2 < q

instance (d : ModulusDesc) : Fact d.p.Prime := ⟨d.prime_p⟩
instance (d : ModulusDesc) : Fact d.q.Prime := ⟨d.prime_q⟩

/-- The composite modulus `N = p * q` of a `ModulusDesc`. -/
abbrev ModulusDesc.modulus (d : ModulusDesc) : ℕ := d.p * d.q

/-- Every valid modulus `N = p * q` exceeds `1`. -/
theorem ModulusDesc.one_lt_mul (d : ModulusDesc) : 1 < d.p * d.q := by
  have := d.two_lt_p; have := d.two_lt_q; nlinarith

/-- The unit `-1` modulo `N = p * q` has canonical residue `N - 1`. -/
theorem ModulusDesc.val_neg_one (d : ModulusDesc) :
    (-1 : (ZMod (d.p * d.q))ˣ).val.val = d.p * d.q - 1 := by
  have : Fact (1 < d.p * d.q) := ⟨d.one_lt_mul⟩
  rw [Units.val_neg, Units.val_one, ZMod.val_neg_of_ne_zero, ZMod.val_one]

/-- The prime factors `(p, q)` of a modulus description; the proof fields are determined by them. -/
def ModulusDesc.toPair : ModulusDesc ↪ ℕ × ℕ :=
  ⟨fun d => (d.p, d.q), by rintro ⟨p, q⟩ ⟨p', q'⟩ h; cases h; rfl⟩

/-- Encoding of a `ModulusDesc` as the binary pair `(p, q)`; `p` is framed. -/
def encModulusDesc : ModulusDesc ↪ List Bool :=
  ModulusDesc.toPair.trans (encProd encNat encNat)

/-- Extracting the first prime factor `ModulusDesc.p` is computable in polynomial time. -/
theorem computableInPolyTime_modulusDesc_p :
    ComputableInPolyTime ModulusDesc.p encModulusDesc encNat :=
  (ComputableInPolyTime.of_eq (f := ModulusDesc.toPair) (encIn := encModulusDesc)
    (encOut := encProd encNat encNat) fun _ => rfl).fst'

/-- Extracting the second prime factor `ModulusDesc.q` is computable in polynomial time. -/
theorem computableInPolyTime_modulusDesc_q :
    ComputableInPolyTime ModulusDesc.q encModulusDesc encNat :=
  (ComputableInPolyTime.of_eq (f := ModulusDesc.toPair) (encIn := encModulusDesc)
    (encOut := encProd encNat encNat) fun _ => rfl).snd'

noncomputable instance (d : ModulusDesc) : Nonempty (quadResidueSet d.p d.q) :=
  ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ⟨1, (one_mul 1).symm⟩⟩⟩⟩

noncomputable instance (d : ModulusDesc) : Nonempty (positiveNonresidues d.p d.q) := by
  have hcard : 0 < (positiveNonresidues d.p d.q).card := by
    rw [← card_quadResidueSet_eq_card_positiveNonresidues d.p d.q d.ne_pq d.two_lt_p d.two_lt_q]
    exact Finset.card_pos.mpr
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ⟨1, (one_mul 1).symm⟩⟩⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact ⟨⟨x, hx⟩⟩

/-- Every valid `ModulusDesc` has `1 ∈ jacobiPosSet d.p d.q`. -/
noncomputable instance (d : ModulusDesc) : Nonempty (jacobiPosSet d.p d.q) :=
  ⟨⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, jacobiSymbol_eq_one_of_isSquare d.p d.q (by simp)⟩⟩⟩

/-- Every valid `ModulusDesc` has an element in `jacobiNegSet d.p d.q`. -/
noncomputable instance (d : ModulusDesc) : Nonempty (jacobiNegSet d.p d.q) := by
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hp2 : d.p ≠ 2 := by have := d.two_lt_p; omega
  obtain ⟨g, hg⟩ :=
    quadraticChar_exists_neg_one (F := ZMod d.p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  let u : (ZMod d.p)ˣ := Units.mk0 g hg0
  let x : (ZMod (d.p * d.q))ˣ := (unitsChineseRemainder hcop).symm (u, 1)
  have hx := (unitsChineseRemainder hcop).apply_symm_apply (u, 1)
  have hp_leg : legendreSym d.p ((x : ZMod (d.p * d.q)).val : ℤ) = -1 := by
    rw [legendreSym_crt_fst d.p d.q hcop x, congrArg Prod.fst hx]
    simpa [u, legendreSym, ZMod.natCast_zmod_val] using hg
  have hq_leg : legendreSym d.q ((x : ZMod (d.p * d.q)).val : ℤ) = 1 := by
    rw [legendreSym_crt_snd d.p d.q hcop x, congrArg Prod.snd hx]
    have h1q : Fact (1 < d.q) := ⟨by have := d.two_lt_q; omega⟩
    rw [Units.val_one, ZMod.val_one, Nat.cast_one, legendreSym.at_one]
  refine ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
  unfold jacobiSymbol
  rw [hp_leg, hq_leg]
  norm_num

/-- Input `(1ⁿ, (N, y))` of a quadratic residuosity distinguisher: the security parameter `n` in
unary, then the modulus `N` and the challenge residue `y` in binary. The parameter and `N` are
framed. -/
abbrev encQRInput : ℕ × ℕ × ℕ ↪ List Bool :=
  encModulusChallengeInput

/-- Real quadratic residuosity experiment: sample `N = p * q` and a uniform quadratic residue
`y ∈ QR_N`, and give `(N, y)` to the distinguisher. -/
noncomputable def qrRealGame (setup : ℕ → PMF ModulusDesc)
    (adversary : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let y ← PMF.uniformOfFintype (quadResidueSet d.p d.q)
  ProbComp.eval (adversary n (d.p * d.q, y.val.val.val))

/-- Ideal quadratic residuosity experiment: sample `N = p * q` and a uniform quadratic
nonresidue `y ∈ QNR_N^{+1}` with Jacobi symbol `+1`, and give `(N, y)` to the distinguisher. -/
noncomputable def qrIdealGame (setup : ℕ → PMF ModulusDesc)
    (adversary : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let y ← PMF.uniformOfFintype (positiveNonresidues d.p d.q)
  ProbComp.eval (adversary n (d.p * d.q, y.val.val.val))

/-- Encoded real quadratic residuosity ensemble: sample `d ← setup n` and a uniform quadratic
residue `y ∈ QR_N`, and emit `encProd encNat encNat (d.p * d.q, y.val.val.val)`. -/
noncomputable def qrRealEnsemble (setup : ℕ → PMF ModulusDesc) (n : ℕ) : PMF (List Bool) :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (quadResidueSet d.p d.q)).map fun y =>
      encProd encNat encNat (d.p * d.q, y.val.val.val)

/-- Encoded ideal quadratic residuosity ensemble: sample `d ← setup n` and a uniform quadratic
nonresidue `y ∈ QNR_N^{+1}`, and emit `encProd encNat encNat (d.p * d.q, y.val.val.val)`. -/
noncomputable def qrIdealEnsemble (setup : ℕ → PMF ModulusDesc) (n : ℕ) : PMF (List Bool) :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (positiveNonresidues d.p d.q)).map fun y =>
      encProd encNat encNat (d.p * d.q, y.val.val.val)

/-- Running a word distinguisher `W` on `qrRealEnsemble setup n` equals `qrRealGame setup` on the
encoded-input distinguisher `fun k Ny => W k (encProd encNat encNat Ny)`. -/
theorem distinguishingGame_qrRealEnsemble (setup : ℕ → PMF ModulusDesc)
    (W : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    distinguishingGame (qrRealEnsemble setup n) (W n) =
      qrRealGame setup (fun k Ny => W k (encProd encNat encNat Ny)) n := by
  simp only [distinguishingGame_eq_bind, qrRealEnsemble, qrRealGame, pmf_norm]

/-- Running a word distinguisher `W` on `qrIdealEnsemble setup n` equals `qrIdealGame setup` on the
encoded-input distinguisher `fun k Ny => W k (encProd encNat encNat Ny)`. -/
theorem distinguishingGame_qrIdealEnsemble (setup : ℕ → PMF ModulusDesc)
    (W : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    distinguishingGame (qrIdealEnsemble setup n) (W n) =
      qrIdealGame setup (fun k Ny => W k (encProd encNat encNat Ny)) n := by
  simp only [distinguishingGame_eq_bind, qrIdealEnsemble, qrIdealGame, pmf_norm]

/-- The computational quadratic residuosity assumption ([BonehGentryHamburg2007], Section 2.1,
Definition 2.2, pp. 3–4 of the author full version): no uniform strict PPT distinguisher can
distinguish a random quadratic residue in `QR_N` from a random quadratic nonresidue in
`QNR_N^{+1}` given `N = p * q`, relative to the arbitrary modulus law `setup` (in place of a
PPT equal-size prime generator `RSAgen`). -/
def QuadraticResiduosityHard (setup : ℕ → PMF ModulusDesc) : Prop :=
  Game.Indistinguishable
    (fun adversary n => qrRealGame setup adversary n)
    (fun adversary n => qrIdealGame setup adversary n)
    (fun adversary =>
      IsPPTOn encModulusChallengeInput encBool (fun input => adversary input.1 input.2))

/-! ### Quadratic residuosity hardness implies integer factoring hardness -/

/-- Euler-criterion test for quadratic residuosity modulo the factor `a` of `N = a * b`:
returns `true` when `1 < a`, `1 < b`, `a * b = N`, and `y ^ (a / 2) % a = 1`. -/
def qrEulerTest (N y a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧
    y ^ (a / 2) % (if a = 0 then 1 else a) = 1)

/-- Explicit PPT reduction from quadratic residuosity distinguishing to integer factoring
([KatzLindell2020], Section 15.4; locator not verified): given `(N, y)`, run the factoring
algorithm `F n N` to obtain `(a, b)` and test Euler's criterion modulo `a`. -/
def factorToQR (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) (Ny : ℕ × ℕ) : ProbComp Bool := do
  let ab ← F n Ny.1
  return qrEulerTest Ny.1 Ny.2 ab.1 ab.2

/-- `qrEulerTest` is computable in polynomial time. -/
theorem computableInPolyTime_qrEulerTest {α : Type} {enc : α ↪ List Bool}
    {N y a b : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (hy : ComputableInPolyTime y enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => qrEulerTest (N x) (y x) (a x) (b x)) enc encBool := by
  have _ : ComputableInPolyTime
      (fun x => y x ^ (a x / 2) % (if a x = 0 then 1 else a x)) enc encNat :=
    ComputableInPolyTime.binary_powMod hy (by realize_ppt) (by realize_ppt)
      fun x => by split_ifs <;> omega
  unfold qrEulerTest
  realize_ppt

attribute [local fun_prop] computableInPolyTime_qrEulerTest

/-- `factorToQR F` is uniform PPT whenever `F` is uniform PPT. -/
theorem isPPTOn_factorToQR {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2)) :
    IsPPTOn encModulusChallengeInput encBool (fun input => factorToQR F input.1 input.2) := by
  realize_ppt [factorToQR]

private theorem pow_div_two_mod_eq_one_iff_isSquare {a y : ℕ} (ha : a.Prime) {u : (ZMod a)ˣ}
    (hy : (y : ZMod a) = (u : ZMod a)) :
    y ^ (a / 2) % a = 1 ↔ IsSquare u := by
  have : Fact a.Prime := ⟨ha⟩
  have : Fact (1 < a) := ⟨ha.one_lt⟩
  rw [nat_pow_mod_eq_one_iff_zmod, hy, ← Units.val_pow_eq_pow_val, ← Units.val_one,
    ← Units.ext_iff, ← ZMod.euler_criterion_units a u, isSquare_iff_exists_sq]
  simp_rw [eq_comm]

/-- Quadratic-residuosity test modulo `p * q` via Euler's criterion modulo `p` and `q`. -/
def isQuadResidueNat (p q c : ℕ) : Bool :=
  (powMod p c ((p - 1) / 2) == 1) && (powMod q c ((q - 1) / 2) == 1)

/-- Euler's criterion on `(ZMod (d.p * d.q))ˣ`: `isQuadResidueNat d.p d.q` decides `IsSquare u`. -/
theorem isQuadResidueNat_unit_eq (d : ModulusDesc) (u : (ZMod (d.p * d.q))ˣ) :
    isQuadResidueNat d.p d.q u.val.val = decide (IsSquare u) := by
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hp_half : (d.p - 1) / 2 = d.p / 2 := by
    have := Nat.odd_iff.mp (d.prime_p.odd_of_ne_two (by have := d.two_lt_p; omega)); omega
  have hq_half : (d.q - 1) / 2 = d.q / 2 := by
    have := Nat.odd_iff.mp (d.prime_q.odd_of_ne_two (by have := d.two_lt_q; omega)); omega
  have hp := pow_div_two_mod_eq_one_iff_isSquare d.prime_p
    (natCast_val_eq_unitsChineseRemainder_fst hcop u)
  have hq := pow_div_two_mod_eq_one_iff_isSquare d.prime_q
    (natCast_val_eq_unitsChineseRemainder_snd hcop u)
  unfold isQuadResidueNat
  rw [powMod_of_ne_zero d.prime_p.ne_zero, powMod_of_ne_zero d.prime_q.ne_zero, hp_half, hq_half]
  exact Bool.eq_iff_iff.mpr (by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hp, hq,
      isSquare_iff_unitsChineseRemainder hcop u])

/-- `isQuadResidueNat` is computable in polynomial time. -/
theorem computableInPolyTime_isQuadResidueNat {α : Type} {input : α ↪ List Bool}
    {p q c : α → ℕ} (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat) (hc : ComputableInPolyTime c input encNat) :
    ComputableInPolyTime (fun a => isQuadResidueNat (p a) (q a) (c a)) input encBool := by
  have _ : ComputableInPolyTime (fun a => powMod (p a) (c a) ((p a - 1) / 2)) input encNat :=
    computableInPolyTime_powMod hp hc (by realize_ppt)
  have _ : ComputableInPolyTime (fun a => powMod (q a) (c a) ((q a - 1) / 2)) input encNat :=
    computableInPolyTime_powMod hq hc (by realize_ppt)
  realize_ppt [isQuadResidueNat]

private theorem qrEulerTest_of_mem_quadResidueSet (d : ModulusDesc) {x : (ZMod (d.p * d.q))ˣ}
    (hx : x ∈ quadResidueSet d.p d.q) (a b : ℕ) :
    qrEulerTest (d.p * d.q) x.val.val a b = decide (1 < a ∧ 1 < b ∧ a * b = d.p * d.q) := by
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hsq : IsSquare x := (Finset.mem_filter.mp hx).2
  obtain ⟨hsq_p, hsq_q⟩ := (isSquare_iff_unitsChineseRemainder hcop x).mp hsq
  unfold qrEulerTest
  by_cases hfac : 1 < a ∧ 1 < b ∧ a * b = d.p * d.q
  · rcases hfac with ⟨ha, hb, hab⟩
    have ha0 : a ≠ 0 := by omega
    have heuler : x.val.val ^ (a / 2) % a = 1 := by
      rcases mul_eq_mul_primes_cases d.prime_p d.prime_q ha hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (pow_div_two_mod_eq_one_iff_isSquare d.prime_p
          (natCast_val_eq_unitsChineseRemainder_fst hcop x)).mpr hsq_p
      · exact (pow_div_two_mod_eq_one_iff_isSquare d.prime_q
          (natCast_val_eq_unitsChineseRemainder_snd hcop x)).mpr hsq_q
    simp [ha, hb, hab, ha0, heuler]
  · have hf1 : decide (1 < a ∧ 1 < b ∧ a * b = d.p * d.q ∧
        x.val.val ^ (a / 2) % (if a = 0 then 1 else a) = 1) = false :=
      decide_eq_false fun h => hfac ⟨h.1, h.2.1, h.2.2.1⟩
    have hf2 : decide (1 < a ∧ 1 < b ∧ a * b = d.p * d.q) = false :=
      decide_eq_false hfac
    rw [hf1, hf2]

private theorem qrEulerTest_of_mem_positiveNonresidues (d : ModulusDesc) {x : (ZMod (d.p * d.q))ˣ}
    (hx : x ∈ positiveNonresidues d.p d.q) (a b : ℕ) :
    qrEulerTest (d.p * d.q) x.val.val a b = false := by
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  obtain ⟨hnsq_p, hnsq_q⟩ :=
    (mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop d.two_lt_p d.two_lt_q x).mp hx
  unfold qrEulerTest
  rw [decide_eq_false_iff_not]
  rintro ⟨ha, hb, hab, heuler⟩
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte] at heuler
  rcases mul_eq_mul_primes_cases d.prime_p d.prime_q ha hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnsq_p ((pow_div_two_mod_eq_one_iff_isSquare d.prime_p
      (natCast_val_eq_unitsChineseRemainder_fst hcop x)).mp heuler)
  · exact hnsq_q ((pow_div_two_mod_eq_one_iff_isSquare d.prime_q
      (natCast_val_eq_unitsChineseRemainder_snd hcop x)).mp heuler)

/-- In `qrRealGame`, `factorToQR F` succeeds with the exact distribution of `modulusFactoringGame`
on the pushed-forward modulus distribution. -/
theorem qrRealGame_factorToQR (setup : ℕ → PMF ModulusDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    qrRealGame setup (factorToQR F) n =
      modulusFactoringGame (fun k => (setup k).map ModulusDesc.modulus) F n := by
  unfold qrRealGame modulusFactoringGame factorToQR
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map,
    fun (d : ModulusDesc) (y : quadResidueSet d.p d.q) a b =>
      qrEulerTest_of_mem_quadResidueSet d y.property a b,
    PMF.bind_const]
  rfl

/-- In `qrIdealGame`, `factorToQR F` always outputs `false`. -/
theorem qrIdealGame_factorToQR (setup : ℕ → PMF ModulusDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    qrIdealGame setup (factorToQR F) n = PMF.pure false := by
  unfold qrIdealGame factorToQR
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    fun (d : ModulusDesc) (y : positiveNonresidues d.p d.q) a b =>
      qrEulerTest_of_mem_positiveNonresidues d y.property a b,
    PMF.bind_const]

/-- The QR distinguishing advantage of `factorToQR F` equals the factoring success probability of
`F`. -/
theorem advantage_qrGame_factorToQR (setup : ℕ → PMF ModulusDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.advantage (qrRealGame setup (factorToQR F) n) (qrIdealGame setup (factorToQR F) n) =
      Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map ModulusDesc.modulus) F n) := by
  rw [qrRealGame_factorToQR, qrIdealGame_factorToQR]
  simp [Game.advantage, Game.succProbability]

/-- **Quadratic residuosity hardness implies integer factoring hardness**: if `setup` satisfies
`QuadraticResiduosityHard`, then factoring `N = d.p * d.q` is hard for `(setup n).map
ModulusDesc.modulus`. -/
theorem QuadraticResiduosityHard.modulusFactoringHard {setup : ℕ → PMF ModulusDesc}
    (h : QuadraticResiduosityHard setup) :
    ModulusFactoringHard (fun n => (setup n).map ModulusDesc.modulus) := by
  intro F hF
  refine (h (factorToQR F) (isPPTOn_factorToQR hF)).congr fun n => ?_
  exact advantage_qrGame_factorToQR setup F n

/-- **Expected non-unit fraction is negligible under `QuadraticResiduosityHard`**: if `setup`
satisfies `QuadraticResiduosityHard`, then the expected non-unit fraction
`expectedNonUnitFraction ((setup n).map ModulusDesc.modulus)` is negligible, with no separate
lower-bound hypothesis on the prime bit-lengths. -/
theorem QuadraticResiduosityHard.negligible_expectedNonUnitFraction
    {setup : ℕ → PMF ModulusDesc} (h : QuadraticResiduosityHard setup) :
    Negligible fun n => expectedNonUnitFraction ((setup n).map ModulusDesc.modulus) := by
  refine h.modulusFactoringHard.negligible_expectedNonUnitFraction fun n N hN => ?_
  rw [PMF.mem_support_map_iff] at hN
  obtain ⟨d, _, rfl⟩ := hN
  exact ⟨d.one_lt_mul, Nat.not_prime_mul d.prime_p.one_lt.ne' d.prime_q.one_lt.ne'⟩

end Cslib.Crypto
