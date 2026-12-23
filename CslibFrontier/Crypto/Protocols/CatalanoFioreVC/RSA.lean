/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.PolyTime.Int.ZPowMod
public import CslibFrontier.Crypto.Computational.RSACommonRoot
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.StrongRSA
public import CslibFrontier.Crypto.Protocols.CatalanoFioreVC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Foundations.Data.Nat.ResidueSum
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Catalano–Fiore vector commitments: RSA-group instantiation, position binding, and efficiency

This module instantiates the fixed-group algebraic core of
`CslibFrontier/Crypto/Protocols/CatalanoFioreVC.lean` in `(ZMod N)ˣ` over an RSA modulus family,
certifies uniform strict polynomial-time efficiency for every scheme operation and both binding
reductions, and proves computational position binding under both standard RSA (`RSAOneWay` /
`RSAUnitOneWay`) and Strong RSA (`StrongRSA`).

## Scheme and `(ZMod N)ˣ` instantiation

Public parameters (`PublicParams`) bundle the modulus `N`, unit base `a`, prime exponents
`e₀, …, e_{q-1}`, and precomputed position generators `S_i = a ^ ∏_{j ≠ i} e_j mod N`
(`derivePublicParams`). Group elements are represented as natural numbers modulo `N` with signed
modular exponentiation `zpowMod` (computing inverses via `BinaryGcd.modInv` for negative
exponents):

* `commitMod`, `openAtMod`, `verifyMod`, `updateCommitMod`, `updateOpenMod`: executable
  natural-number implementations of commitment, opening, verification, and incremental updates.
  Every operation matches its counterpart in `Cslib.Crypto.Protocols.CatalanoFioreVC` over
  `(ZMod N)ˣ` (`natCast_commitMod`, `natCast_openAtMod`, `verifyMod_eq_true_iff_verify`), lifting
  completeness (`verifyMod_openAtMod`) and incremental update preservation
  (`updateCommitMod_commitMod`, `updateOpenMod_openAtMod`, `verifyMod_update`).
* `extractRootMod`: polynomial-time root extraction via Shamir's trick (`Cslib.Crypto.commonRoot`),
  recovering an `e_i`-th root of `a` modulo `N` from any valid equivocation at a prime position `i`
  (`extractRootMod_pow_modEq_of_prime`) and coinciding unconditionally in `(ZMod N)ˣ` with
  `CatalanoFioreVC.extractRoot` (including in the `StrongRSA` setting where `e_i` is not assumed
  coprime to `φ(N)`) (`extractRootMod_eq_extractRoot_zmod`).

## Efficiency certificates

Every deterministic scheme algorithm is certified `ComputableInPolyTime` on binary encodings
(`encNat`, `encIntBin`, `encList`, `encPublicParams`): `computableInPolyTime_derivePublicParams`,
`computableInPolyTime_commitMod`, `computableInPolyTime_openAtMod`,
`computableInPolyTime_verifyMod`, `computableInPolyTime_updateCommitMod`,
`computableInPolyTime_updateOpenMod`, and `computableInPolyTime_extractRootMod`. Both binding
reductions carry uniform strict PPT certificates (`isPPT_positionBindingToRSA` and
`isPPT_positionBindingToStrongRSA`).

## Position binding

In `positionBindingGame`, an adversary receives `(1ⁿ, pp)` drawn from `setup n` and outputs an
`Equivocation` `(C, i, m₁, m₂, Λ₁, Λ₂)`; it wins (`Equivocation.isValid`) when `m₁ ≠ m₂` and both
openings pass `verifyMod` (which itself enforces `0 < N`, `i < q`, `0 ≤ m₁, m₂ < e_i`, and unit
membership of `C` and `Λ₁, Λ₂` modulo `N`, preventing trivial range-shift and zero-factor
collisions).

* **Standard RSA (`RSAOneWay` / `RSAUnitOneWay`)**: for a key generator `gen : RSAGen` and a
  polynomial-time schedule `primes : ℕ → List ℕ` of distinct primes coprime to `φ(N)`,
  `rsaGenWithExponents gen primes` pairs a modulus from `gen n` with a uniform exponent from
  `primes n`. Because the reduction `positionBindingToRSA` receives `(N, e*, y)` with `y = x^{e*}`
  uniform in `(ZMod N)ˣ` independently of `e*` and runs `A` on `derivePublicParams N y (primes n)`
  without inspecting `e*`, any valid equivocation at position `i` matches `e* = (primes n)[i]` with
  probability `1 / (primes n).length`
  (`succProbability_positionBindingGame_le_rsaUnitInversionGame`,
  `succProbability_positionBindingGame_le_rsaInversionGame`). Since `(primes n).length` is
  polynomially bounded by the polynomial-time computability of `primes`, both `RSAUnitOneWay` and
  `RSAOneWay` for `rsaGenWithExponents gen primes` imply `PositionBinding (rsaVCSetup gen primes)`
  (`positionBinding_of_rsaUnitOneWay`, `positionBinding_of_rsaOneWay`).
* **Strong RSA (`StrongRSA`)**: for any `setup : ℕ → PMF GUOParams` (in particular
  `rsaGUOSetup gen`), `positionBindingToStrongRSA` gives a tight loss-`1` reduction
  (`succProbability_positionBindingGame_le_strongRSAGame`), so `StrongRSA setup` implies
  `PositionBinding (guoVCSetup setup primes)` (`positionBinding_of_strongRSA`).
* **Non-vacuity / known-order attack**: `knownOrderEquivocator` breaks `positionBindingGame` with
  probability `1` whenever a positive multiple `u` of the order of `a` modulo `N` coprime to `e₀`
  is computable in polynomial time (`not_positionBinding_of_knownOrder`).

## Scope

* Plain-prose reference only: no section, page, or theorem locators of Catalano and Fiore (PKC 2013)
  were verified against the primary paper.
* `PublicParams` includes the base `a` alongside the precomputed generators `S_i`, matching the
  `(a, e)` opening and update API of `CslibFrontier/Crypto/Protocols/CatalanoFioreVC.lean` and
  giving the binding adversary strictly more information than `(N, e, S, {S_{i,j}})`.
* RSA modulus generation is parameterized by an abstract `gen : RSAGen` (`ℕ → PMF RSADesc`), as in
  `RSATrapdoor.lean` and `StrongRSA.lean`; only the deterministic generator derivation
  `derivePublicParams` and the exponent schedule `primes` are certified polynomial-time.

## Main definitions

* `Cslib.Crypto.Protocols.CatalanoFioreVC.PublicParams`, `encPublicParams`, `derivePublicParams`:
  RSA-group public parameters, their binary encoding, and deterministic generator derivation.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.commitMod`, `openAtMod`, `verifyMod`,
  `updateCommitMod`, `updateOpenMod`, `extractRootMod`: executable modular scheme operations.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.Equivocation`, `encEquivocation`,
  `Equivocation.isValid`, `PositionBindingAdversary`, `positionBindingGame`, `PositionBinding`:
  computational position-binding experiment and definition.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.guoVCSetup`, `rsaVCSetup`, `withExponent`,
  `rsaGenWithExponents`: unknown-order and RSA-group setup laws.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.positionBindingToRSA`,
  `Cslib.Crypto.Protocols.CatalanoFioreVC.positionBindingToStrongRSA`: explicit PPT reductions.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.knownOrderEquivocator`: explicit PPT attack given a
  multiple of the base's order.

## Main results

* `Cslib.Crypto.Protocols.CatalanoFioreVC.verifyMod_openAtMod`,
  `updateCommitMod_commitMod`, `updateOpenMod_openAtMod`, `verifyMod_update`: completeness and
  incremental update correctness in `(ZMod N)ˣ`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.extractRootMod_pow_modEq_of_prime`,
  `extractRootMod_eq_extractRoot_zmod`: root extraction correctness and bridge to
  `CatalanoFioreVC.extractRoot`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.computableInPolyTime_derivePublicParams`,
  `computableInPolyTime_commitMod`, `computableInPolyTime_openAtMod`,
  `computableInPolyTime_verifyMod`, `computableInPolyTime_updateCommitMod`,
  `computableInPolyTime_updateOpenMod`, `computableInPolyTime_extractRootMod`: uniform
  polynomial-time certificates for all scheme operations.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.isPPT_positionBindingToRSA`,
  `succProbability_positionBindingGame_le_rsaUnitInversionGame`,
  `succProbability_positionBindingGame_le_rsaInversionGame`,
  `positionBinding_of_rsaUnitOneWay`, `positionBinding_of_rsaOneWay`: position binding from
  standard RSA.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.isPPT_positionBindingToStrongRSA`,
  `succProbability_positionBindingGame_le_strongRSAGame`, `positionBinding_of_strongRSA`: tight
  position binding from Strong RSA.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.not_positionBinding_of_knownOrder`: known-order attack
  and non-vacuity of `PositionBinding`.

## References

* D. Catalano and D. Fiore, *Vector Commitments and Their Applications*, PKC 2013.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.3, §10.6.2, and §10.9 (for the RSA, unit-preimage RSA, Shamir's trick, and Strong RSA
  foundations reused here).
-/

public section

namespace Cslib.Crypto.Protocols.CatalanoFioreVC

open Cslib.Crypto Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### List exponent products -/

/-- The product of all entries in `es` except index `i`. -/
@[expose] def prodExceptList (es : List ℕ) (i : ℕ) : ℕ :=
  ((es.zipIdx.filter fun p => p.2 != i).map Prod.fst).prod

/-- The product of all entries in `es` except indices `i` and `j`. -/
@[expose] def prodExceptTwoList (es : List ℕ) (i j : ℕ) : ℕ :=
  ((es.zipIdx.filter fun p => p.2 != i && p.2 != j).map Prod.fst).prod

private theorem prod_map_fst_filter_zipIdx (es : List ℕ) (p : ℕ → Bool) :
    ((es.zipIdx.filter fun x => p x.2).map Prod.fst).prod =
      ∏ k ∈ Finset.univ.filter (fun k : Fin es.length => p k.val), es[k.val] := by
  rw [show es.zipIdx = (List.finRange es.length).map fun k => (es[k.val], k.val) from
    List.ext_getElem (by simp) fun i hi _ => by simp, List.filter_map, List.map_map,
    ← List.prod_toFinset _ ((List.nodup_finRange es.length).filter _)]
  exact Finset.prod_congr (Finset.ext fun k => by simp) fun _ _ => rfl

/-- `prodExceptList es i` agrees with `prodExcept` on `Fin es.length`. -/
theorem prodExceptList_eq (es : List ℕ) (i : Fin es.length) :
    prodExceptList es i.val = prodExcept (fun k : Fin es.length => es[k.val]) i := by
  rw [prodExceptList, prod_map_fst_filter_zipIdx es (fun k => k != i.val), prodExcept]
  exact Finset.prod_congr (Finset.ext fun k => by simp [Fin.ext_iff]) fun _ _ => rfl

/-- `prodExceptTwoList es i j` agrees with `prodExceptTwo` on `Fin es.length`. -/
theorem prodExceptTwoList_eq (es : List ℕ) (i j : Fin es.length) :
    prodExceptTwoList es i.val j.val = prodExceptTwo (fun k : Fin es.length => es[k.val]) i j := by
  rw [prodExceptTwoList, prod_map_fst_filter_zipIdx es (fun k => k != i.val && k != j.val),
    prodExceptTwo]
  exact Finset.prod_congr (Finset.ext fun k => by simp [Fin.ext_iff, and_comm]) fun _ _ => rfl

/-! ### Public parameters and modular scheme operations -/

/-- Public parameters of the RSA-group Catalano–Fiore vector commitment: modulus `N`, base unit
`a`, exponent list `e₀, …, e_{q-1}`, and precomputed generators `S_i = a ^ ∏_{j ≠ i} e_j mod N`. -/
structure PublicParams where
  /-- The RSA modulus `N`. -/
  modulus : ℕ
  /-- The base `a`, a unit modulo `N`. -/
  base : ℕ
  /-- The vector of position exponents `e₀, …, e_{q-1}`. -/
  exponents : List ℕ
  /-- The precomputed position generators `S_i = a ^ ∏_{j ≠ i} e_j mod N`. -/
  generators : List ℕ

/-- Encoding of `PublicParams`: `modulus`, `base`, `exponents`, and `generators` in binary. -/
enc_structure encPublicParams : PublicParams where
  modulus : encNat, base : encNat, exponents : (encList encNat), generators : (encList encNat)

/-- The `i`-th generator `S_i = a ^ ∏_{j ≠ i} e_j mod N`. -/
@[expose] def genMod (N a : ℕ) (es : List ℕ) (i : ℕ) : ℕ :=
  powMod N a (prodExceptList es i)

/-- Deterministic key-generation derivation of `PublicParams` from modulus `N`, base `a`, and
exponents `es`, precomputing `S_i = genMod N a es i` for each `i < es.length`. -/
@[expose] def derivePublicParams (N a : ℕ) (es : List ℕ) : PublicParams :=
  ⟨N, a, es, (List.range es.length).map (genMod N a es)⟩

/-- `genMod` casts to `CatalanoFioreVC.gen` in `(ZMod N)ˣ`. -/
theorem natCast_genMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ) (i : Fin es.length) :
    ((genMod N a es i.val : ℕ) : ZMod N) =
      ((gen (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val]) i :
        (ZMod N)ˣ) : ZMod N) := by
  simpa only [genMod, zpowMod, not_lt.mpr (Int.natCast_nonneg _), ↓reduceIte, Int.natAbs_natCast,
    prodExceptList_eq, gen, zpow_natCast] using natCast_zpowMod ha (prodExceptList es i.val : ℤ)

/-- Modular commitment `∏_j S_j ^ m_j mod N` from precomputed generators `pp.generators`. -/
@[expose] def commitMod (pp : PublicParams) (ms : List ℤ) : ℕ :=
  if pp.modulus = 0 then 1
  else (pp.generators.zip ms).foldl
    (fun acc p => acc * zpowMod pp.modulus p.1 p.2 % pp.modulus) (1 % pp.modulus)

/-- Modular opening `∏_{j ≠ i} (a ^ ∏_{k ≠ i, j} e_k) ^ m_j mod N` at position `i`. -/
@[expose] def openAtMod (pp : PublicParams) (ms : List ℤ) (i : ℕ) : ℕ :=
  if pp.modulus = 0 then 1
  else (pp.exponents.zip ms).zipIdx.foldl (fun acc ((_, m), j) =>
    acc * (if j = i then 1
      else zpowMod pp.modulus
        (powMod pp.modulus pp.base (prodExceptTwoList pp.exponents i j)) m) %
      pp.modulus) (1 % pp.modulus)

/-- Executable verifier for RSA-group Catalano-Fiore commitments: checks `0 < N`, `i` in bounds
for both `exponents` and `generators`, message range `0 ≤ mi < e_i`, unit membership of `C` and
`Λ` modulo `N`, and `Λ ^ e_i * S_i ^ mi ≡ C [MOD N]`. -/
@[expose] def verifyMod (pp : PublicParams) (C Λ i : ℕ) (mi : ℤ) : Bool :=
  decide (0 < pp.modulus) && decide (i < pp.exponents.length) &&
    decide (i < pp.generators.length) &&
    decide (0 ≤ mi) && decide (mi < (pp.exponents.getD i 0 : ℤ)) &&
    decide (Nat.Coprime C pp.modulus) && decide (Nat.Coprime Λ pp.modulus) &&
    (powMod pp.modulus Λ (pp.exponents.getD i 0) *
      zpowMod pp.modulus (pp.generators.getD i 0) mi % pp.modulus == C % pp.modulus)

/-- Incremental commitment update `C * S_j ^ δ mod N` when position `j` changes by `δ`. -/
@[expose] def updateCommitMod (pp : PublicParams) (C j : ℕ) (δ : ℤ) : ℕ :=
  if pp.modulus = 0 then 1
  else C * zpowMod pp.modulus (pp.generators.getD j 1) δ % pp.modulus

/-- Incremental opening update at position `i` when position `j` changes by `δ`. -/
@[expose] def updateOpenMod (pp : PublicParams) (Λ i j : ℕ) (δ : ℤ) : ℕ :=
  if pp.modulus = 0 then 1
  else if i = j then Λ % pp.modulus
  else Λ * zpowMod pp.modulus
    (powMod pp.modulus pp.base (prodExceptTwoList pp.exponents i j)) δ % pp.modulus

/-- Polynomial-time `e_i`-th root extraction from two openings `Λ₁`, `Λ₂` at position `i` to
messages `m₁`, `m₂`, via Shamir's trick (`Cslib.Crypto.commonRoot`). -/
@[expose] def extractRootMod (N a : ℕ) (es : List ℕ) (i : ℕ) (m₁ m₂ : ℤ) (Λ₁ Λ₂ : ℕ) : ℕ :=
  if m₁ < m₂ then
    commonRoot N (es.getD i 0) (prodExceptList es i * (m₂ - m₁).natAbs)
      (Λ₁ * BinaryGcd.modInv Λ₂ N % N) a
  else
    commonRoot N (es.getD i 0) (prodExceptList es i * (m₁ - m₂).natAbs)
      (Λ₂ * BinaryGcd.modInv Λ₁ N % N) a

/-! ### `(ZMod N)ˣ` bridge, completeness, updates, and root extraction -/

private theorem unitOfCoprime_genMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    (i : Fin es.length) (hcop : Nat.Coprime (genMod N a es i.val) N := coprime_powMod ha _) :
    ZMod.unitOfCoprime (genMod N a es i.val) hcop =
      gen (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val]) i :=
  Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using natCast_genMod ha es i)

private theorem unitOfCoprime_powMod_prodExceptTwoList {N a : ℕ}
    (ha : Nat.Coprime a N) (es : List ℕ) (i j : Fin es.length) :
    ZMod.unitOfCoprime (powMod N a (prodExceptTwoList es i.val j.val)) (coprime_powMod ha _) =
      ZMod.unitOfCoprime a ha ^ prodExceptTwo (fun k : Fin es.length => es[k.val]) i j :=
  Units.ext <| by
    simpa only [ZMod.coe_unitOfCoprime, zpowMod, not_lt.mpr (Int.natCast_nonneg _), ↓reduceIte,
      Int.natAbs_natCast, prodExceptTwoList_eq, zpow_natCast] using
      natCast_zpowMod ha (prodExceptTwoList es i.val j.val : ℤ)

private theorem pos_modulus_of_verifyMod {pp : PublicParams} {C Λ i : ℕ} {mi : ℤ}
    (h : verifyMod pp C Λ i mi = true) : 0 < pp.modulus := by
  simp only [verifyMod, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

/-- For `0 < N`, `commitMod pp ms < N`. -/
theorem commitMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (ms : List ℤ) :
    commitMod pp ms < pp.modulus := by
  rw [commitMod, ite_eq_right hN.ne', Nat.foldl_mul_mod]
  exact Nat.mod_lt _ hN

/-- For `0 < N`, `openAtMod pp ms i < N`. -/
theorem openAtMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (ms : List ℤ) (i : ℕ) :
    openAtMod pp ms i < pp.modulus := by
  rw [openAtMod, ite_eq_right hN.ne', Nat.foldl_mul_mod]
  exact Nat.mod_lt _ hN

/-- For `0 < N`, `updateCommitMod pp C j δ < N`. -/
theorem updateCommitMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (C j : ℕ) (δ : ℤ) :
    updateCommitMod pp C j δ < pp.modulus := by
  rw [updateCommitMod, ite_eq_right hN.ne']
  exact Nat.mod_lt _ hN

/-- For `0 < N`, `updateOpenMod pp Λ i j δ < N`. -/
theorem updateOpenMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (Λ i j : ℕ) (δ : ℤ) :
    updateOpenMod pp Λ i j δ < pp.modulus := by
  rw [updateOpenMod, ite_eq_right hN.ne']
  split_ifs <;> exact Nat.mod_lt _ hN

/-- For `0 < N`, `extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ < N`. -/
theorem extractRootMod_lt {N : ℕ} (hN : 0 < N) (a : ℕ) (es : List ℕ) (i : ℕ) (m₁ m₂ : ℤ)
    (Λ₁ Λ₂ : ℕ) : extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ < N := by
  unfold extractRootMod
  split_ifs <;> exact commonRoot_lt hN _ _ _ _

/-- `commitMod` produces a unit modulo `N` on derived parameters with a unit base. -/
theorem coprime_commitMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ) (ms : List ℤ) :
    Nat.Coprime (commitMod (derivePublicParams N a es) ms) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [commitMod, derivePublicParams]
  · rw [commitMod, derivePublicParams, ite_eq_right hN.ne', Nat.foldl_mul_mod, one_mul,
      ZMod.coprime_mod_iff_coprime, Nat.coprime_list_prod_left_iff]
    rintro _ hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, -, hk⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    exact hk ▸ coprime_zpowMod (coprime_powMod ha _) _

/-- `openAtMod` produces a unit modulo `N` on derived parameters with a unit base. -/
theorem coprime_openAtMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ) (ms : List ℤ) (i : ℕ) :
    Nat.Coprime (openAtMod (derivePublicParams N a es) ms i) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [openAtMod, derivePublicParams]
  · rw [openAtMod, derivePublicParams, ite_eq_right hN.ne', Nat.foldl_mul_mod, one_mul,
      ZMod.coprime_mod_iff_coprime, Nat.coprime_list_prod_left_iff]
    rintro _ hy
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    split_ifs
    · exact Nat.coprime_one_left N
    · exact coprime_zpowMod (coprime_powMod ha _) _

/-- `commitMod` casts to `CatalanoFioreVC.commit` in `(ZMod N)ˣ`. -/
theorem natCast_commitMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) :
    ((commitMod (derivePublicParams N a es) ms : ℕ) : ZMod N) =
      ((commit (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) : (ZMod N)ˣ) : ZMod N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : a = 1 := (Nat.coprime_zero_right a).mp ha
    simp [commitMod, derivePublicParams, commit, gen,
      show ZMod.unitOfCoprime 1 ha = 1 from Units.ext (by simp)]
  · rw [commitMod, derivePublicParams, ite_eq_right hN.ne', Nat.foldl_mul_mod, one_mul,
      ZMod.natCast_mod, Nat.cast_list_prod, List.map_map,
      show ((List.range es.length).map (genMod N a es)).zip ms =
        (List.finRange es.length).map fun k : Fin es.length =>
          (genMod N a es k.val, ms[k.val]'(hms.symm ▸ k.isLt)) from
        List.ext_getElem (by simp [hms]) fun i hi _ => by simp,
      List.map_map, ← List.prod_toFinset _ (List.nodup_finRange es.length)]
    simp only [List.toFinset_finRange, Function.comp_def, commit, ← Units.coeHom_apply, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Units.coeHom_apply, natCast_zpowMod (x := genMod N a es k.val) (coprime_powMod ha _),
      unitOfCoprime_genMod ha es k]

/-- `openAtMod` casts to `CatalanoFioreVC.openAt` in `(ZMod N)ˣ`. -/
theorem natCast_openAtMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) (i : Fin es.length) :
    ((openAtMod (derivePublicParams N a es) ms i.val : ℕ) : ZMod N) =
      ((openAt (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) i : (ZMod N)ˣ) : ZMod N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : a = 1 := (Nat.coprime_zero_right a).mp ha
    simp [openAtMod, derivePublicParams, openAt,
      show ZMod.unitOfCoprime 1 ha = 1 from Units.ext (by simp)]
  · rw [openAtMod, derivePublicParams, ite_eq_right hN.ne', Nat.foldl_mul_mod, one_mul,
      ZMod.natCast_mod, Nat.cast_list_prod, List.map_map,
      show (es.zip ms).zipIdx =
        (List.finRange es.length).map fun k : Fin es.length =>
          ((es[k.val], ms[k.val]'(hms.symm ▸ k.isLt)), k.val) from
        List.ext_getElem (by simp [hms]) fun j hj _ => by simp,
      List.map_map, ← List.prod_toFinset _ (List.nodup_finRange es.length)]
    simp only [List.toFinset_finRange, Function.comp_def, openAt, ← Units.coeHom_apply, map_prod]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, Nat.cast_one, mul_one, Units.coeHom_apply]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (fun h => Finset.ne_of_mem_erase hj (Fin.ext h)),
      natCast_zpowMod (coprime_powMod ha _), unitOfCoprime_powMod_prodExceptTwoList ha es i j]

/-- On derived public parameters with `0 < N` and unit base `a`, `verifyMod` holds if and only if
`i < es.length`, `C` and `Λ` are units modulo `N`, and `CatalanoFioreVC.Verify` (including
`0 ≤ mi < es[i]`) holds in `(ZMod N)ˣ`. -/
theorem verifyMod_eq_true_iff_verify {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N) (es : List ℕ)
    (C Λ i : ℕ) (mi : ℤ) :
    verifyMod (derivePublicParams N a es) C Λ i mi = true ↔
      ∃ (hi : i < es.length) (hC : Nat.Coprime C N) (hΛ : Nat.Coprime Λ N),
        Verify (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
          (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ hΛ) ⟨i, hi⟩ mi := by
  simp only [verifyMod, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  simp only [derivePublicParams, List.length_map, List.length_range, hN, true_and, and_self]
  have hcast (hi : i < es.length) (hC : Nat.Coprime C N) (hΛ : Nat.Coprime Λ N) :
      (powMod N Λ (es.getD i 0) *
          zpowMod N (((List.range es.length).map (genMod N a es)).getD i 0) mi % N = C % N) ↔
        VerifyEq (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
          (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ hΛ) ⟨i, hi⟩ mi := by
    rw [List.getD_eq_getElem es 0 hi, List.getD_eq_getElem _ 0 (by simp [hi]), List.getElem_map,
      List.getElem_range, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      natCast_powMod hN.ne', natCast_zpowMod (x := genMod N a es i) (coprime_powMod ha _),
      unitOfCoprime_genMod ha es ⟨i, hi⟩, VerifyEq, Units.ext_iff]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  constructor
  · rintro ⟨⟨⟨⟨⟨hi, hm₀⟩, hm₁⟩, hC⟩, hΛ⟩, heq⟩
    rw [List.getD_eq_getElem es 0 hi] at hm₁
    exact ⟨hi, hC, hΛ, hm₀, hm₁, (hcast hi hC hΛ).mp heq⟩
  · rintro ⟨hi, hC, hΛ, hm₀, hm₁, heq⟩
    refine ⟨⟨⟨⟨⟨hi, hm₀⟩, ?_⟩, hC⟩, hΛ⟩, (hcast hi hC hΛ).mpr heq⟩
    rwa [List.getD_eq_getElem es 0 hi]

/-- **Completeness in `(ZMod N)ˣ`**: honest modular openings verify against honest modular
commitments whenever `ms[i] ∈ [0, es[i])`. -/
theorem verifyMod_openAtMod {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) {i : ℕ} (hi : i < es.length)
    (hm₀ : 0 ≤ ms[i]'(hms.symm ▸ hi)) (hm₁ : ms[i]'(hms.symm ▸ hi) < (es[i]'hi : ℤ)) :
    verifyMod (derivePublicParams N a es) (commitMod (derivePublicParams N a es) ms)
      (openAtMod (derivePublicParams N a es) ms i) i (ms[i]'(hms.symm ▸ hi)) = true := by
  rw [verifyMod_eq_true_iff_verify hN ha]
  refine ⟨hi, coprime_commitMod ha es ms, coprime_openAtMod ha es ms i, ?_⟩
  have hv := verify_openAt (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
    (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) ⟨i, hi⟩ hm₀ hm₁
  convert hv using 1
  · exact Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using natCast_commitMod ha es hms)
  · exact Units.ext
      (by simpa only [ZMod.coe_unitOfCoprime] using natCast_openAtMod ha es hms ⟨i, hi⟩)

private theorem natCast_updateCommitMod {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N)
    (es : List ℕ) (C : ℕ) {j : ℕ} (hj : j < es.length) (δ : ℤ) :
    ((updateCommitMod (derivePublicParams N a es) C j δ : ℕ) : ZMod N) =
      (C : ZMod N) * ((gen (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        ⟨j, hj⟩ ^ δ : (ZMod N)ˣ) : ZMod N) := by
  dsimp only [updateCommitMod, derivePublicParams]
  rw [ite_eq_right hN.ne', List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
    List.getElem_range, ZMod.natCast_mod, Nat.cast_mul,
    natCast_zpowMod (x := genMod N a es j) (coprime_powMod ha _),
    unitOfCoprime_genMod ha es ⟨j, hj⟩]

private theorem natCast_updateOpenMod {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N)
    (es : List ℕ) (Λ : ℕ) {i j : ℕ} (hi : i < es.length) (hj : j < es.length) (δ : ℤ) :
    ((updateOpenMod (derivePublicParams N a es) Λ i j δ : ℕ) : ZMod N) =
      if i = j then (Λ : ZMod N)
      else (Λ : ZMod N) * (((ZMod.unitOfCoprime a ha ^
        prodExceptTwo (fun k : Fin es.length => es[k.val]) ⟨i, hi⟩ ⟨j, hj⟩) ^ δ :
          (ZMod N)ˣ) : ZMod N) := by
  rw [updateOpenMod, derivePublicParams, ite_eq_right hN.ne']
  split_ifs with hij
  · simp
  · rw [ZMod.natCast_mod, Nat.cast_mul, natCast_zpowMod (coprime_powMod ha _),
      unitOfCoprime_powMod_prodExceptTwoList ha es ⟨i, hi⟩ ⟨j, hj⟩]

/-- **Modular commitment update**: updating position `j` from `ms[j]` to `m'` agrees with
committing to `ms.set j m'`. -/
theorem updateCommitMod_commitMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) {j : ℕ} (hj : j < es.length) (m' : ℤ) :
    updateCommitMod (derivePublicParams N a es) (commitMod (derivePublicParams N a es) ms)
      j (m' - ms[j]'(hms.symm ▸ hj)) = commitMod (derivePublicParams N a es) (ms.set j m') := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [updateCommitMod, commitMod, derivePublicParams]
  · have : NeZero N := ⟨hN.ne'⟩
    rw [← ZMod.val_natCast_of_lt (n := N)
      (updateCommitMod_lt (pp := derivePublicParams N a es) hN _ _ _)]
    conv_rhs => rw [← ZMod.val_natCast_of_lt (n := N)
      (commitMod_lt (pp := derivePublicParams N a es) hN _)]
    refine congrArg ZMod.val ?_
    rw [natCast_updateCommitMod hN ha es _ hj, natCast_commitMod ha es hms,
      natCast_commitMod ha es (by simp [hms]),
      show (fun k : Fin es.length => (ms.set j m')[k.val]'(by simp [hms])) =
        Function.update (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) ⟨j, hj⟩ m' from
        funext fun k => by by_cases hkj : j = k.val <;>
          simp [hkj, Function.update, Fin.ext_iff, eq_comm]]
    simpa only [updateCommit, Units.val_mul] using congrArg Units.val
      (updateCommit_commit (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) ⟨j, hj⟩ m')

/-- **Modular opening update**: updating position `j` from `ms[j]` to `m'` turns the opening at `i`
into the opening of `ms.set j m'` at `i`. -/
theorem updateOpenMod_openAtMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) (i : ℕ) {j : ℕ}
    (hj : j < es.length) (m' : ℤ) :
    updateOpenMod (derivePublicParams N a es) (openAtMod (derivePublicParams N a es) ms i)
      i j (m' - ms[j]'(hms.symm ▸ hj)) = openAtMod (derivePublicParams N a es) (ms.set j m') i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [updateOpenMod, openAtMod, derivePublicParams]
  · by_cases hi : i < es.length
    · have : NeZero N := ⟨hN.ne'⟩
      rw [← ZMod.val_natCast_of_lt (n := N)
        (updateOpenMod_lt (pp := derivePublicParams N a es) hN _ _ _ _)]
      conv_rhs => rw [← ZMod.val_natCast_of_lt (n := N)
        (openAtMod_lt (pp := derivePublicParams N a es) hN _ _)]
      refine congrArg ZMod.val ?_
      rw [natCast_updateOpenMod hN ha es _ hi hj, natCast_openAtMod ha es hms ⟨i, hi⟩,
        natCast_openAtMod ha es (by simp [hms]) ⟨i, hi⟩,
        show (fun k : Fin es.length => (ms.set j m')[k.val]'(by simp [hms])) =
          Function.update (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) ⟨j, hj⟩ m' from
          funext fun k => by by_cases hkj : j = k.val <;>
            simp [hkj, Function.update, Fin.ext_iff, eq_comm],
        ← updateOpen_openAt]
      by_cases hij : i = j <;> simp [hij, updateOpen, Fin.ext_iff]
    · have hpe (k : ℕ) : prodExceptTwoList es i k = prodExceptList es k :=
        congrArg (List.prod ∘ List.map Prod.fst) (List.filter_congr fun p hp => by
          simp [Nat.ne_of_lt (lt_of_lt_of_le (by simpa using (List.mem_zipIdx hp).2.1)
            (Nat.le_of_not_lt hi))])
      have hopen (ms' : List ℤ) (hms' : ms'.length = es.length) :
          openAtMod (derivePublicParams N a es) ms' i =
            commitMod (derivePublicParams N a es) ms' := by
        rw [openAtMod, commitMod, derivePublicParams, ite_eq_right hN.ne', ite_eq_right hN.ne',
          Nat.foldl_mul_mod, Nat.foldl_mul_mod, one_mul, one_mul]
        congr 2
        refine List.ext_getElem (by simp [hms']) fun k hk _ => ?_
        simp [Nat.ne_of_lt (lt_of_lt_of_le (by simpa [hms'] using hk) (Nat.le_of_not_lt hi)),
          hpe, genMod]
      rw [hopen ms hms, hopen (ms.set j m') (by simp [hms]),
        ← updateCommitMod_commitMod ha es hms hj m', updateOpenMod, updateCommitMod,
        derivePublicParams, ite_eq_right hN.ne', ite_eq_right hN.ne',
        ite_eq_right (by omega : i ≠ j), List.getD_eq_getElem _ _ (by simp [hj])]
      simp [hpe, genMod]

/-- **Modular updates preserve verification** without knowledge of the rest of the vector, whenever
an update at position `i = j` keeps the message in `[0, es[j])`. -/
theorem verifyMod_update {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {C Λ i j : ℕ} {mi : ℤ} (h : verifyMod (derivePublicParams N a es) C Λ i mi = true)
    (hj : j < es.length) (δ : ℤ)
    (h₀ : i = j → 0 ≤ mi + δ) (h₁ : i = j → mi + δ < (es[j]'hj : ℤ)) :
    verifyMod (derivePublicParams N a es) (updateCommitMod (derivePublicParams N a es) C j δ)
      (updateOpenMod (derivePublicParams N a es) Λ i j δ) i (if i = j then mi + δ else mi) =
      true := by
  have hN : 0 < N := pos_modulus_of_verifyMod h
  obtain ⟨hi, hC, hΛ, hv⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ i mi).mp h
  rw [verifyMod_eq_true_iff_verify hN ha]
  refine ⟨hi, (ZMod.isUnit_iff_coprime _ _).mp (by
      rw [natCast_updateCommitMod hN ha es C hj δ, ← ZMod.coe_unitOfCoprime C hC, ← Units.val_mul]
      exact Units.isUnit _),
    (ZMod.isUnit_iff_coprime _ _).mp (by
      rw [natCast_updateOpenMod hN ha es Λ hi hj δ, ← ZMod.coe_unitOfCoprime Λ hΛ]
      split_ifs
      · exact Units.isUnit _
      · rw [← Units.val_mul]
        exact Units.isUnit _), ?_⟩
  convert Verify.update _ _ hv ⟨j, hj⟩ δ (fun hij => h₀ (congrArg Fin.val hij))
    (fun hij => by
      cases congrArg Fin.val hij
      exact h₁ rfl) using 1
  · exact Units.ext (by simpa only [ZMod.coe_unitOfCoprime, updateCommit, Units.val_mul] using
      natCast_updateCommitMod hN ha es C hj δ)
  · exact Units.ext (by
      rw [ZMod.coe_unitOfCoprime, natCast_updateOpenMod hN ha es Λ hi hj δ]
      by_cases hij : i = j <;> simp [hij, updateOpen, Fin.ext_iff])
  · by_cases hij : i = j <;> simp [hij, Fin.ext_iff]

/-- One ordered branch of `extractRootMod`: from `VerifyEq` equations in `(ZMod N)ˣ` with
`m₁ < m₂`, Shamir's trick (`commonRoot`) yields a unit whose `e_i`-th power is `a` and whose
`(∏_{j ≠ i} e_j) * (m₂ - m₁)`-th power is `Λ₁ / Λ₂`. -/
private theorem commonRoot_zmod_powers_of_verify {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N)
    {es : List ℕ} {i : Fin es.length} (hP : (es[i.val]).Coprime (prodExceptList es i.val))
    {C Λ₁ Λ₂ : ℕ} {hC : Nat.Coprime C N} {hΛ₁ : Nat.Coprime Λ₁ N} {hΛ₂ : Nat.Coprime Λ₂ N}
    {m₁ m₂ : ℤ}
    (h₁ : VerifyEq (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
      (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ₁ hΛ₁) i m₁)
    (h₂ : VerifyEq (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
      (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ₂ hΛ₂) i m₂)
    (hlt : m₁ < m₂) (hm : (es[i.val]).Coprime (m₂ - m₁).natAbs) :
    ∃ hr : Nat.Coprime (commonRoot N (es[i.val]) (prodExceptList es i.val * (m₂ - m₁).natAbs)
        (Λ₁ * BinaryGcd.modInv Λ₂ N % N) a) N,
      ZMod.unitOfCoprime _ hr ^ (es[i.val] : ℤ) = ZMod.unitOfCoprime a ha ∧
      ZMod.unitOfCoprime _ hr ^ ((prodExceptList es i.val : ℤ) * (m₂ - m₁)) =
        ZMod.unitOfCoprime Λ₁ hΛ₁ / ZMod.unitOfCoprime Λ₂ hΛ₂ := by
  set d := (m₂ - m₁).natAbs
  set w := Λ₁ * BinaryGcd.modInv Λ₂ N % N
  have hd : (d : ℤ) = m₂ - m₁ := by omega
  have hw_cast : (w : ZMod N) = ((ZMod.unitOfCoprime Λ₁ hΛ₁ / ZMod.unitOfCoprime Λ₂ hΛ₂ :
      (ZMod N)ˣ) : ZMod N) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, div_eq_mul_inv, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Units.inv_eq_of_mul_eq_one_right (u := ZMod.unitOfCoprime Λ₂ hΛ₂)
        (a := (BinaryGcd.modInv Λ₂ N : ZMod N)) (by
          rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
          exact BinaryGcd.mul_modInv_modEq_one hN hΛ₂)]
  have hw_cop : Nat.Coprime w N := (ZMod.isUnit_iff_coprime w N).mp (hw_cast ▸ Units.isUnit _)
  have hwe : w ^ (es[i.val]) ≡ a ^ (prodExceptList es i.val * d) [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, hw_cast,
      ← Units.val_pow_eq_pow_val, ← ZMod.coe_unitOfCoprime a ha, ← Units.val_pow_eq_pow_val]
    refine congrArg Units.val ?_
    rw [VerifyEq, gen] at h₁ h₂
    rw [div_pow, div_eq_iff_eq_mul, prodExceptList_eq, pow_mul, ← zpow_natCast (_ ^ _), hd]
    apply mul_right_cancel
      (b := (ZMod.unitOfCoprime a ha ^ prodExcept (fun k : Fin es.length => es[k.val]) i) ^ m₁)
    rw [h₁, mul_right_comm, ← zpow_add, sub_add_cancel, mul_comm, h₂]
  have hcop : (es[i.val]).Coprime (prodExceptList es i.val * d) := hP.mul_right hm
  refine ⟨commonRoot_coprime hN hcop hw_cop ha hwe, Units.ext ?_, Units.ext ?_⟩
  · simpa only [zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow]
      using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (commonRoot_pow_modEq_right hN hcop hw_cop hwe)
  · simpa only [← hd, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, ← hw_cast, ← Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (commonRoot_pow_modEq_left hN hcop hw_cop hwe)

/-- `extractRootMod` coincides unconditionally in `(ZMod N)ˣ` with the group-level
`CatalanoFioreVC.extractRoot` (including in the `StrongRSA` setting where `e_i` is not assumed
coprime to `N.totient`), proved via both congruences of Shamir's trick (`commonRoot`) and
`eq_zpow_mul_zpow_of_zpow_eq`. -/
theorem extractRootMod_eq_extractRoot_zmod {N a : ℕ} (ha : Nat.Coprime a N)
    {es : List ℕ} (hnd : es.Nodup) (hprimes : ∀ e ∈ es, e.Prime)
    {C Λ₁ Λ₂ i : ℕ} (hi : i < es.length) {m₁ m₂ : ℤ}
    (h₁ : verifyMod (derivePublicParams N a es) C Λ₁ i m₁ = true)
    (h₂ : verifyMod (derivePublicParams N a es) C Λ₂ i m₂ = true)
    (hne : m₁ ≠ m₂) :
    ∃ (hΛ₁ : Nat.Coprime Λ₁ N) (hΛ₂ : Nat.Coprime Λ₂ N),
      ((extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ : ℕ) : ZMod N) =
        ((extractRoot (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val]) ⟨i, hi⟩ m₁ m₂
          (ZMod.unitOfCoprime Λ₁ hΛ₁) (ZMod.unitOfCoprime Λ₂ hΛ₂) : (ZMod N)ˣ) : ZMod N) := by
  have hN : 0 < N := pos_modulus_of_verifyMod h₁
  obtain ⟨_, _, hΛ₁, hm₁, hm₁', hv₁⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₁ i m₁).mp h₁
  obtain ⟨_, _, hΛ₂, hm₂, hm₂', hv₂⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₂ i m₂).mp h₂
  dsimp only at hm₁' hm₂'
  refine ⟨hΛ₁, hΛ₂, ?_⟩
  have hp : (es[i]'hi).Prime := hprimes _ (List.getElem_mem hi)
  have hP : (es[i]'hi).Coprime (prodExceptList es i) := by
    rw [prodExceptList_eq es ⟨i, hi⟩, prodExcept]
    exact Nat.coprime_prod_right_iff.mpr fun j hj =>
      (Nat.coprime_primes hp (hprimes _ (List.getElem_mem j.isLt))).mpr fun heq =>
        (Finset.ne_of_mem_erase hj).symm (Fin.ext (hnd.getElem_inj_iff.mp heq))
  have hm : (es[i]'hi).Coprime (m₂ - m₁).natAbs :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨hr, hre, hrd⟩ : ∃ hr : Nat.Coprime (extractRootMod N a es i m₁ m₂ Λ₁ Λ₂) N,
      ZMod.unitOfCoprime _ hr ^ (es[i]'hi : ℤ) = ZMod.unitOfCoprime a ha ∧
      ZMod.unitOfCoprime _ hr ^ ((prodExceptList es i : ℤ) * (m₂ - m₁)) =
        ZMod.unitOfCoprime Λ₁ hΛ₁ / ZMod.unitOfCoprime Λ₂ hΛ₂ := by
    unfold extractRootMod
    rw [List.getD_eq_getElem es 0 hi]
    split_ifs with hlt
    · exact commonRoot_zmod_powers_of_verify hN ha (i := ⟨i, hi⟩) hP hv₁ hv₂ hlt hm
    · obtain ⟨hr, hre, hrd⟩ := commonRoot_zmod_powers_of_verify hN ha (i := ⟨i, hi⟩) hP hv₂ hv₁
        (by omega) ((by omega : (m₁ - m₂).natAbs = (m₂ - m₁).natAbs) ▸ hm)
      refine ⟨hr, hre, ?_⟩
      rw [show (prodExceptList es i : ℤ) * (m₂ - m₁) =
          -((prodExceptList es i : ℤ) * (m₁ - m₂)) by ring, zpow_neg, hrd, inv_div]
  have hbez := Int.gcd_eq_gcd_ab (es[i]'hi : ℤ)
    ((prodExcept (fun k : Fin es.length => es[k.val]) ⟨i, hi⟩ : ℤ) * (m₂ - m₁))
  rw [Int.isCoprime_iff_gcd_eq_one.mp (prodExceptList_eq es ⟨i, hi⟩ ▸
    (Nat.isCoprime_iff_coprime.mpr hP).mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hm)),
    Nat.cast_one] at hbez
  rw [prodExceptList_eq es ⟨i, hi⟩] at hrd
  simpa only [ZMod.coe_unitOfCoprime, extractRoot] using
    congrArg Units.val (eq_zpow_mul_zpow_of_zpow_eq hbez.symm hre hrd)

/-- **Modular root extraction for prime exponents**: from two valid modular openings of the same
commitment at a prime position `i` to distinct messages under distinct prime exponents (with
`0 ≤ m₁, m₂ < e_i` enforced by `verifyMod`), `extractRootMod` yields an `e_i`-th root of `a`
modulo `N`. -/
theorem extractRootMod_pow_modEq_of_prime {N a : ℕ}
    {es : List ℕ} (hnd : es.Nodup) (hprimes : ∀ e ∈ es, e.Prime)
    {C Λ₁ Λ₂ i : ℕ} (hi : i < es.length) {m₁ m₂ : ℤ}
    (h₁ : verifyMod (derivePublicParams N a es) C Λ₁ i m₁ = true)
    (h₂ : verifyMod (derivePublicParams N a es) C Λ₂ i m₂ = true)
    (hne : m₁ ≠ m₂) :
    extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ ^ (es[i]'hi) ≡ a [MOD N] := by
  have hN : 0 < N := pos_modulus_of_verifyMod h₁
  have hm_nonneg {Λ : ℕ} {m : ℤ} (hv : verifyMod (derivePublicParams N a es) C Λ i m = true) :
      0 ≤ m := by
    simp only [verifyMod, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1.1.2
  have hm₁ : 0 ≤ m₁ := hm_nonneg h₁
  have hm₂ : 0 ≤ m₂ := hm_nonneg h₂
  have ha_of_pos {Λ : ℕ} {m : ℤ} (hm : 0 < m)
      (hv : verifyMod (derivePublicParams N a es) C Λ i m = true) : Nat.Coprime a N := by
    simp only [verifyMod, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    simp only [derivePublicParams,
      List.getD_eq_getElem _ _ (by simp [hi] : i < ((List.range es.length).map _).length),
      List.getElem_map, List.getElem_range, zpowMod, ite_eq_right (by omega : ¬ m < 0),
      genMod, powMod_powMod] at hv
    have h := (Nat.coprime_mul_iff_left.mp ((ZMod.coprime_mod_iff_coprime _ _).mp
      (hv.2.symm ▸ (ZMod.coprime_mod_iff_coprime _ _).mpr hv.1.1.2))).2
    rw [powMod_of_ne_zero hN.ne', ZMod.coprime_mod_iff_coprime] at h
    exact (Nat.coprime_pow_left_iff (Nat.mul_pos (prodExceptList_eq es ⟨i, hi⟩ ▸
      Finset.prod_pos fun (j : Fin es.length) _ => (hprimes _ (List.getElem_mem j.isLt)).pos)
      (by omega)) a N).mp h
  have ha : Nat.Coprime a N :=
    (lt_or_gt_of_ne hne).elim (fun _ => ha_of_pos (by omega) h₂) (fun _ => ha_of_pos (by omega) h₁)
  obtain ⟨_, _, _, hv₁⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₁ i m₁).mp h₁
  obtain ⟨_, _, _, hv₂⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₂ i m₂).mp h₂
  obtain ⟨_, _, heq⟩ := extractRootMod_eq_extractRoot_zmod ha hnd hprimes hi h₁ h₂ hne
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, heq, ← Units.val_pow_eq_pow_val,
    extractRoot_pow_of_prime (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
      (fun j k hjk => (Nat.coprime_primes (hprimes _ (List.getElem_mem j.isLt))
        (hprimes _ (List.getElem_mem k.isLt))).mpr fun h =>
          hjk (Fin.ext (hnd.getElem_inj_iff.mp h)))
      (i := ⟨i, hi⟩) (hprimes _ (List.getElem_mem hi)) hv₁ hv₂ hne,
    ZMod.coe_unitOfCoprime]

/-! ### Uniform polynomial-time certificates for scheme operations -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

attribute [local fun_prop]
  computableInPolyTime_powMod computableInPolyTime_commonRoot ComputableInPolyTime.binary_modInv'

/-- `prodExceptList` is computable in polynomial time for a binary index `i`. -/
@[local fun_prop]
private theorem computableInPolyTime_prodExceptList {es : α → List ℕ} {i : α → ℕ}
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => prodExceptList (es a) (i a)) enc encNat :=
  ComputableInPolyTime.binary_prod.comp
    ((ComputableInPolyTime.map (.fst encNat encUnary)).comp
      (((ComputableInPolyTime.zipIdx encNat).comp hes).filterWithInput (by
        have _ := ComputableInPolyTime.unary_to_binary.comp'
          (by fun_prop : ComputableInPolyTime (fun q : α × ℕ × ℕ => q.2.2)
            (encProd enc (encProd encNat encUnary)) encUnary)
        realize_ppt)))

/-- `prodExceptTwoList` is computable in polynomial time for binary indices `i`, `j`. -/
@[local fun_prop]
private theorem computableInPolyTime_prodExceptTwoList {es : α → List ℕ} {i j : α → ℕ}
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => prodExceptTwoList (es a) (i a) (j a)) enc encNat :=
  ComputableInPolyTime.binary_prod.comp
    ((ComputableInPolyTime.map (.fst encNat encUnary)).comp
      (((ComputableInPolyTime.zipIdx encNat).comp hes).filterWithInput (by
        have _ := ComputableInPolyTime.unary_to_binary.comp'
          (by fun_prop : ComputableInPolyTime (fun q : α × ℕ × ℕ => q.2.2)
            (encProd enc (encProd encNat encUnary)) encUnary)
        realize_ppt)))

/-- `genMod` is computable in polynomial time for a binary index `i`. -/
@[local fun_prop]
private theorem computableInPolyTime_genMod {N a : α → ℕ} {es : α → List ℕ} {i : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => genMod (N x) (a x) (es x) (i x)) enc encNat := by
  realize_ppt [genMod]

/-- **Key-generation efficiency**: deriving `PublicParams` (including all position generators
`S_i = a ^ ∏_{j ≠ i} e_j mod N`) from `(N, a, es)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_derivePublicParams {N a : α → ℕ} {es : α → List ℕ}
    (hN : ComputableInPolyTime N enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hes : ComputableInPolyTime es enc (encList encNat)) :
    ComputableInPolyTime (fun x => derivePublicParams (N x) (a x) (es x)) enc encPublicParams := by
  realize_ppt [derivePublicParams]

/-- **Commitment efficiency**: `commitMod` is computable in polynomial time. -/
theorem computableInPolyTime_commitMod {pp : α → PublicParams} {ms : α → List ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hms : ComputableInPolyTime ms enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => commitMod (pp x) (ms x)) enc encNat := by
  refine (ComputableInPolyTime.ite_decide
    (by realize_ppt : ComputableInPolyTime (fun x => decide ((pp x).modulus = 0)) enc encBool)
    (.const 1)
    (ComputableInPolyTime.foldlWith_nat_le (encP := encNat) (encA := encProd encNat encIntBin)
      (encL := encList (encProd encNat encIntBin))
      (par := fun x => (pp x).modulus - 1 + 1) (list := fun x => (pp x).generators.zip (ms x))
      (init := fun x => 1 % ((pp x).modulus - 1 + 1)) (bound := fun x => (pp x).modulus - 1 + 1)
      (step := fun M acc p => acc * zpowMod M p.1 p.2 % M)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun x => (Nat.mod_lt _ (Nat.add_pos_right _ zero_lt_one)).le)
      (fun x _ _ _ _ => (Nat.mod_lt _ (Nat.add_pos_right _ zero_lt_one)).le))).of_enc_eq
    fun x => congrArg encNat ?_
  unfold commitMod
  split_ifs with h0
  · rfl
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

/-- **Opening efficiency**: `openAtMod` is computable in polynomial time. -/
theorem computableInPolyTime_openAtMod {pp : α → PublicParams} {ms : α → List ℤ} {i : α → ℕ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hms : ComputableInPolyTime ms enc (encList encIntBin))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => openAtMod (pp x) (ms x) (i x)) enc encNat := by
  let ppPos (x : α) : PublicParams := { pp x with modulus := (pp x).modulus - 1 + 1 }
  let step : (PublicParams × ℕ) → ℕ → ((ℕ × ℤ) × ℕ) → ℕ := fun (p, idx) acc ((_, m), j) =>
    acc * (if j = idx then 1
      else zpowMod p.modulus (powMod p.modulus p.base (prodExceptTwoList p.exponents idx j)) m) %
      p.modulus
  refine (ComputableInPolyTime.ite_decide
    (by realize_ppt : ComputableInPolyTime (fun x => decide ((pp x).modulus = 0)) enc encBool)
    (.const 1)
    (ComputableInPolyTime.foldlWith_nat_le (encP := encProd encPublicParams encNat)
      (encA := encProd (encProd encNat encIntBin) encUnary)
      (encL := encList (encProd (encProd encNat encIntBin) encUnary))
      (par := fun x => (ppPos x, i x)) (list := fun x => ((pp x).exponents.zip (ms x)).zipIdx)
      (init := fun x => 1 % ((pp x).modulus - 1 + 1)) (bound := fun x => (pp x).modulus - 1 + 1)
      (step := step) (by realize_ppt [ppPos])
      ((ComputableInPolyTime.zipIdx (encProd encNat encIntBin)).comp (by realize_ppt))
      (by realize_ppt) (by realize_ppt) (by
        have _ := ComputableInPolyTime.unary_to_binary.comp'
          (by fun_prop : ComputableInPolyTime
            (fun q : ((PublicParams × ℕ) × ℕ) × ((ℕ × ℤ) × ℕ) => q.2.2)
            (encProd (encProd (encProd encPublicParams encNat) encNat)
              (encProd (encProd encNat encIntBin) encUnary)) encUnary)
        realize_ppt [step])
      (fun x => (Nat.mod_lt _ (Nat.add_pos_right _ zero_lt_one)).le)
      (fun x _ _ _ _ => (Nat.mod_lt _ (Nat.add_pos_right _ zero_lt_one)).le))).of_enc_eq
    fun x => congrArg encNat ?_
  unfold openAtMod
  split_ifs with h0
  · rfl
  · simp only [step, ppPos, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

/-- **Verification efficiency**: `verifyMod` is computable in polynomial time. -/
theorem computableInPolyTime_verifyMod {pp : α → PublicParams} {C Λ i : α → ℕ} {mi : α → ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hC : ComputableInPolyTime C enc encNat) (hΛ : ComputableInPolyTime Λ enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (hmi : ComputableInPolyTime mi enc encIntBin) :
    ComputableInPolyTime (fun x => verifyMod (pp x) (C x) (Λ x) (i x) (mi x)) enc encBool := by
  have _ := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (encPublicParams_exponents_polyTime hpp) hi
  have _ := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (encPublicParams_generators_polyTime hpp) hi
  realize_ppt [verifyMod, Nat.Coprime]

/-- **Incremental commitment-update efficiency**: `updateCommitMod` is computable in polynomial
time. -/
theorem computableInPolyTime_updateCommitMod {pp : α → PublicParams} {C j : α → ℕ} {δ : α → ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hC : ComputableInPolyTime C enc encNat) (hj : ComputableInPolyTime j enc encNat)
    (hδ : ComputableInPolyTime δ enc encIntBin) :
    ComputableInPolyTime (fun x => updateCommitMod (pp x) (C x) (j x) (δ x)) enc encNat := by
  have _ := ComputableInPolyTime.listGetD_binary (encA := encNat) 1
    (encPublicParams_generators_polyTime hpp) hj
  realize_ppt [updateCommitMod]

/-- **Incremental opening-update efficiency**: `updateOpenMod` is computable in polynomial time. -/
theorem computableInPolyTime_updateOpenMod {pp : α → PublicParams} {Λ i j : α → ℕ} {δ : α → ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hΛ : ComputableInPolyTime Λ enc encNat) (hi : ComputableInPolyTime i enc encNat)
    (hj : ComputableInPolyTime j enc encNat) (hδ : ComputableInPolyTime δ enc encIntBin) :
    ComputableInPolyTime (fun x => updateOpenMod (pp x) (Λ x) (i x) (j x) (δ x)) enc encNat := by
  realize_ppt [updateOpenMod]

/-- **Root-extraction efficiency**: `extractRootMod` is computable in polynomial time. -/
theorem computableInPolyTime_extractRootMod {N a : α → ℕ} {es : α → List ℕ} {i : α → ℕ}
    {m₁ m₂ : α → ℤ} {Λ₁ Λ₂ : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat)
    (hm₁ : ComputableInPolyTime m₁ enc encIntBin) (hm₂ : ComputableInPolyTime m₂ enc encIntBin)
    (hΛ₁ : ComputableInPolyTime Λ₁ enc encNat) (hΛ₂ : ComputableInPolyTime Λ₂ enc encNat) :
    ComputableInPolyTime
      (fun x => extractRootMod (N x) (a x) (es x) (i x) (m₁ x) (m₂ x) (Λ₁ x) (Λ₂ x))
      enc encNat := by
  have _ := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hes hi
  realize_ppt [extractRootMod]

end PolyTime

attribute [local fun_prop]
  computableInPolyTime_powMod ComputableInPolyTime.binary_modInv'
  computableInPolyTime_prodExceptList

/-! ### Position-binding game and setup distributions -/

/-- An adversary's output in the Catalano–Fiore position-binding game: a commitment `C`, a position
`i`, two messages `m₁` and `m₂`, and two openings `Λ₁` and `Λ₂`. -/
structure Equivocation where
  /-- The commitment `C`. -/
  commitment : ℕ
  /-- The target position `i`. -/
  pos : ℕ
  /-- The first message `m₁`. -/
  msg₁ : ℤ
  /-- The second message `m₂`. -/
  msg₂ : ℤ
  /-- The opening `Λ₁` to `m₁`. -/
  open₁ : ℕ
  /-- The opening `Λ₂` to `m₂`. -/
  open₂ : ℕ

/-- Encoding of an equivocation: `C`, `i`, `m₁`, `m₂`, `Λ₁`, and `Λ₂` in binary. -/
enc_structure encEquivocation : Equivocation where
  commitment : encNat, pos : encNat, msg₁ : encIntBin, msg₂ : encIntBin,
  open₁ : encNat, open₂ : encNat

/-- An equivocation is valid for `pp` when `msg₁ ≠ msg₂` and both openings pass `verifyMod`
against `commitment` (which enforces `pos < pp.exponents.length`, `0 ≤ msg₁, msg₂ < e_pos`, and
unit membership modulo `pp.modulus`). -/
@[expose] def Equivocation.isValid (pp : PublicParams) (eqv : Equivocation) : Bool :=
  decide (eqv.msg₁ ≠ eqv.msg₂) &&
    verifyMod pp eqv.commitment eqv.open₁ eqv.pos eqv.msg₁ &&
    verifyMod pp eqv.commitment eqv.open₂ eqv.pos eqv.msg₂

/-- An adversary of the Catalano–Fiore position-binding game: given the security parameter and
`PublicParams`, outputs a candidate `Equivocation`. -/
abbrev PositionBindingAdversary : Type := ℕ → PublicParams → ProbComp Equivocation

/-- A position-binding adversary is uniform strict PPT when one machine reads `(1ⁿ, pp)` on
`encProd encUnary encPublicParams` and writes its equivocation on `encEquivocation`. -/
@[expose] def PositionBindingAdversary.IsPPT (A : PositionBindingAdversary) : Prop :=
  IsPPTOn (encProd encUnary encPublicParams) encEquivocation fun p => A p.1 p.2

/-- The computational position-binding game: sample `pp ← setup n`, run `A n pp`, and accept when
`A` outputs a valid equivocation for `pp`. -/
@[expose] noncomputable def positionBindingGame (setup : ℕ → PMF PublicParams)
    (A : PositionBindingAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun pp => do
    let eqv ← A n pp
    return eqv.isValid pp

/-- Computational position binding for a parameter setup law `setup`: every uniform strict PPT
adversary wins `positionBindingGame` with negligible probability. -/
@[expose] def PositionBinding (setup : ℕ → PMF PublicParams) : Prop :=
  ∀ A : PositionBindingAdversary, A.IsPPT →
    Negligible fun n => Game.succProbability (positionBindingGame setup A n)

/-- Unknown-order group VC setup: sample `(N, a) ← setup n` and attach `primes n` and their
precomputed generators. -/
@[expose] noncomputable def guoVCSetup (setup : ℕ → PMF GUOParams) (primes : ℕ → List ℕ)
    (n : ℕ) : PMF PublicParams :=
  (setup n).map fun p => derivePublicParams p.modulus p.base (primes n)

/-- RSA-group VC setup: sample an RSA modulus `N` from `gen n` and a uniform unit base
`a ∈ (ZMod N)ˣ` via `rsaGUOSetup gen`, then attach `primes n` and their precomputed generators. -/
@[expose] noncomputable def rsaVCSetup (gen : RSAGen) (primes : ℕ → List ℕ)
    (n : ℕ) : PMF PublicParams :=
  guoVCSetup (rsaGUOSetup gen) primes n

/-- Replace the public/private exponents of an `RSADesc` with `e'` and its modular inverse modulo
`desc.totient` whenever `Nat.Coprime e' desc.totient`, keeping `desc` unchanged otherwise. -/
@[expose] def withExponent (desc : RSADesc) (e' : ℕ) : RSADesc where
  p := desc.p
  q := desc.q
  e := if Nat.Coprime e' desc.totient then e' else desc.e
  d := if Nat.Coprime e' desc.totient then BinaryGcd.modInv e' desc.totient else desc.d
  hp := desc.hp
  hq := desc.hq
  hpq := desc.hpq
  he := by
    split_ifs with h
    · exact h
    · exact desc.he
  hed := by
    split_ifs with h
    · exact BinaryGcd.mul_modInv_modEq_one (Nat.zero_lt_of_lt desc.totient_gt_one) h
    · exact desc.hed

/-- RSA key generator pairing a modulus from `gen n` with a uniformly chosen exponent from
`primes n` (falling back to `gen n` when `primes n` is empty). -/
@[expose] noncomputable def rsaGenWithExponents (gen : RSAGen) (primes : ℕ → List ℕ)
    (n : ℕ) : PMF RSADesc :=
  if h : 0 < (primes n).length then
    haveI : Nonempty (Fin (primes n).length) := ⟨⟨0, h⟩⟩
    do
      let desc ← gen n
      let i ← PMF.uniformOfFintype (Fin (primes n).length)
      return withExponent desc ((primes n)[i.val]'i.isLt)
  else gen n

/-! ### Reduction from position binding to standard RSA (`RSAOneWay` / `RSAUnitOneWay`) -/

/-- Explicit PPT reduction from Catalano–Fiore position binding to RSA inversion: given `(n, (N, e),
y)`, derive `pp = derivePublicParams N y (primes n)`, run `A n pp`, and return `extractRootMod` on
the adversary's output. The reduction does not inspect `e`, so `pp` is independent of the target
exponent index. -/
@[expose] def positionBindingToRSA (primes : ℕ → List ℕ) (A : PositionBindingAdversary) :
    RSAInverter :=
  fun n pk y =>
    (fun eqv => ⟨extractRootMod pk.N y (primes n) eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂,
      extractRootMod_lt y.pos _ _ _ _ _ _ _⟩) <$> A n (derivePublicParams pk.N y (primes n))

/-- `positionBindingToRSA primes A` is a uniform strict PPT `RSAInverter` whenever `primes` is
computable in polynomial time from the unary security parameter and `A` is PPT. -/
theorem isPPT_positionBindingToRSA {primes : ℕ → List ℕ}
    (hprimes : ComputableInPolyTime primes encUnary (encList encNat))
    {A : PositionBindingAdversary} (hA : A.IsPPT) :
    (positionBindingToRSA primes A).IsPPT :=
  ((hA.preprocess
      (prepare := fun x : RSAInput =>
        (x.secParam, derivePublicParams x.publicKey.N x.challenge (primes x.secParam)))
      ((by fun_prop : ComputableInPolyTime (fun x : RSAInput => x.secParam) _ _).prod
        (computableInPolyTime_derivePublicParams (by fun_prop) (by fun_prop)
          (hprimes.comp' (by fun_prop))))).map_with
    (f := fun x eqv =>
      extractRootMod x.publicKey.N x.challenge (primes x.secParam)
        eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂)
    (computableInPolyTime_extractRootMod (by fun_prop) (by fun_prop)
      (hprimes.comp' (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop))).congr fun x => by
    simp only [positionBindingToRSA, Functor.map_map]

/-- Helper: extracting the validity facts from `Equivocation.isValid`. -/
private theorem extractRootMod_pow_modEq_of_isValid {N a : ℕ}
    {es : List ℕ} (hnd : es.Nodup) (hprimes : ∀ e ∈ es, e.Prime) {eqv : Equivocation}
    (hvalid : eqv.isValid (derivePublicParams N a es) = true) :
    ∃ (hi : eqv.pos < es.length), 0 < N ∧
      extractRootMod N a es eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂ ^ (es[eqv.pos]'hi) ≡
        a [MOD N] := by
  simp only [Equivocation.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨hne, h₁⟩, h₂⟩ := hvalid
  have hi : eqv.pos < es.length := by
    have h₁' := h₁
    simp only [verifyMod, derivePublicParams, Bool.and_eq_true] at h₁'
    exact decide_eq_true_eq.mp h₁'.1.1.1.1.1.1.2
  exact ⟨hi, pos_modulus_of_verifyMod h₁,
    extractRootMod_pow_modEq_of_prime hnd hprimes hi h₁ h₂ hne⟩

/-- **Per-parameter reduction bound to unit-preimage RSA**: at every security parameter `n` where
`primes n` consists of distinct primes coprime to `φ(N)` on the support of `gen n`, the
position-binding success probability of `A` is at most `(primes n).length` times the success
probability of `positionBindingToRSA primes A` in `rsaUnitInversionGame`. -/
theorem succProbability_positionBindingGame_le_rsaUnitInversionGame (gen : RSAGen)
    (primes : ℕ → List ℕ) (A : PositionBindingAdversary) (n : ℕ)
    (hnd : (primes n).Nodup) (hprimes : ∀ e ∈ primes n, e.Prime)
    (hcop : ∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) :
    Game.succProbability (positionBindingGame (rsaVCSetup gen primes) A n) ≤
      ((primes n).length : ℝ≥0) *
        Game.succProbability (rsaUnitInversionGame (rsaGenWithExponents gen primes)
          (positionBindingToRSA primes A) n) := by
  by_cases hlen : 0 < (primes n).length
  · have : Nonempty (Fin (primes n).length) := ⟨⟨0, hlen⟩⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_natCast,
      Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
      ← ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr hlen.ne') (ENNReal.natCast_ne_top _),
      rsaUnitInversionGame_eq_uniform_challenge, rsaGenWithExponents, dite_eq_left hlen]
    dsimp only [positionBindingGame, rsaVCSetup, guoVCSetup, rsaGUOSetup, Game.withSetup,
      positionBindingToRSA, RSADesc.unitResidue]
    simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind]
    have hscale {α : Type} (μ : PMF α) (f g : α → PMF Bool)
        (h : ∀ a ∈ μ.support, ((primes n).length : ℝ≥0∞)⁻¹ * f a true ≤ g a true) :
        ((primes n).length : ℝ≥0∞)⁻¹ * (μ.bind f) true ≤ (μ.bind g) true := by
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => ?_
      by_cases ha : μ a = 0
      · simp [ha]
      · simpa only [mul_left_comm (μ a)] using
          mul_le_mul_of_nonneg_left (h a ((PMF.mem_support_iff μ a).mpr ha)) (zero_le (a := μ a))
    have hcomm {α β γ : Type} (μ : PMF α) (ν : PMF β) (κ : β → PMF γ) (g : α → β → γ → PMF Bool) :
        (μ.bind fun a => ν.bind fun b => (κ b).bind fun c => g a b c) =
        (ν.bind fun b => (κ b).bind fun c => μ.bind fun a => g a b c) := by
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
    refine hscale (gen n) _ _ fun desc hdesc => le_trans ?_
      (le_of_eq (congrArg (fun p : PMF Bool => p true) (hcomm
        (PMF.uniformOfFintype (Fin (primes n).length)) (PMF.uniformOfFintype (ZMod desc.modulus)ˣ)
        (fun y => ProbComp.eval
          (A n (derivePublicParams desc.modulus (y : ZMod desc.modulus).val (primes n))))
        (fun i y eqv => PMF.pure (decide
          (rsaEval desc.modulus (withExponent desc ((primes n)[i.val]'i.isLt)).e
            (extractRootMod desc.modulus (y : ZMod desc.modulus).val (primes n) eqv.pos
              eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂) = (y : ZMod desc.modulus).val)))).symm))
    refine hscale _ _ _ fun y _ => hscale _ _ _ fun eqv _ => ?_
    by_cases hvalid : eqv.isValid
        (derivePublicParams desc.modulus (y : ZMod desc.modulus).val (primes n)) = true
    · obtain ⟨hi, -, hpow⟩ := extractRootMod_pow_modEq_of_isValid hnd hprimes hvalid
      rw [hvalid, PMF.pure_apply_self, mul_one,
        PMF.uniformOfFintype_bind_apply (α := Fin (primes n).length), Fintype.card_fin]
      exact le_mul_of_one_le_right zero_le (le_trans (by
        simp [rsaEval, withExponent, ite_eq_left (hcop desc hdesc _ (List.getElem_mem hi)),
          Eq.trans hpow (Nat.mod_eq_of_lt (ZMod.val_lt _))])
        (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ (⟨eqv.pos, hi⟩ : Fin (primes n).length))))
    · simp [Bool.eq_false_iff.mpr hvalid]
  · simp [Game.succProbability, positionBindingGame, rsaVCSetup, guoVCSetup, Game.withSetup,
      pmf_norm, Equivocation.isValid, verifyMod, derivePublicParams, Nat.eq_zero_of_not_pos hlen]

/-- **Per-parameter reduction bound to standard RSA (`rsaInversionGame`)**: combining
`succProbability_positionBindingGame_le_rsaUnitInversionGame` with Theorem 10.5
(`succProbability_rsaUnitInversionGame_le`). -/
theorem succProbability_positionBindingGame_le_rsaInversionGame (gen : RSAGen)
    (primes : ℕ → List ℕ) (A : PositionBindingAdversary) (n : ℕ)
    (hnd : (primes n).Nodup) (hprimes : ∀ e ∈ primes n, e.Prime)
    (hcop : ∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) :
    Game.succProbability (positionBindingGame (rsaVCSetup gen primes) A n) ≤
      ((primes n).length : ℝ≥0) *
        Game.succProbability (rsaInversionGame (rsaGenWithExponents gen primes)
          (unitRSAToRSA (positionBindingToRSA primes A)) n) :=
  (succProbability_positionBindingGame_le_rsaUnitInversionGame gen primes A n hnd hprimes
    hcop).trans (mul_le_mul_of_nonneg_left (succProbability_rsaUnitInversionGame_le _ _ n)
      zero_le)

/-- **Position binding from unit-preimage RSA (`RSAUnitOneWay`)**: if `RSAUnitOneWay` holds for
`rsaGenWithExponents gen primes`, `primes` is computable in polynomial time from the unary security
parameter, and eventually `primes n` consists of distinct primes coprime to `φ(N)` on the support of
`gen n`, then `rsaVCSetup gen primes` satisfies `PositionBinding`. -/
theorem positionBinding_of_rsaUnitOneWay {gen : RSAGen} {primes : ℕ → List ℕ}
    (h : RSAUnitOneWay (rsaGenWithExponents gen primes))
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop,
      (primes n).Nodup ∧ (∀ e ∈ primes n, e.Prime) ∧
        (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient)) :
    PositionBinding (rsaVCSetup gen primes) := by
  intro A hA
  have hpoly : PolynomiallyBounded fun n => (primes n).length :=
    ((show PolyBounded (fun n : ℕ => n) fun n => (encList encNat (primes n)).length from by
      simpa only [encUnary_apply, List.length_replicate] using hprimes_pt.polyBounded_length).mono
      fun n => SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
        (primes n)).polynomiallyBounded
  refine negligible_of_eventually_le
    ((h _ (isPPT_positionBindingToRSA hprimes_pt hA)).polynomiallyBounded_mul hpoly) ?_
  filter_upwards [hvalid] with n ⟨hnd, hpr, hcop⟩
  exact succProbability_positionBindingGame_le_rsaUnitInversionGame gen primes A n hnd hpr hcop

/-- **Position binding from standard RSA (`RSAOneWay`)**: if `RSAOneWay` holds for
`rsaGenWithExponents gen primes`, `primes` is computable in polynomial time from the unary security
parameter, and eventually `primes n` consists of distinct primes coprime to `φ(N)` on the support of
`gen n`, then `rsaVCSetup gen primes` satisfies `PositionBinding`. -/
theorem positionBinding_of_rsaOneWay {gen : RSAGen} {primes : ℕ → List ℕ}
    (h : RSAOneWay (rsaGenWithExponents gen primes))
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop,
      (primes n).Nodup ∧ (∀ e ∈ primes n, e.Prime) ∧
        (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient)) :
    PositionBinding (rsaVCSetup gen primes) :=
  positionBinding_of_rsaUnitOneWay h.rsaUnitOneWay hprimes_pt hvalid

/-! ### Tight reduction from position binding to Strong RSA (`StrongRSA`) -/

/-- Explicit PPT reduction from Catalano–Fiore position binding to Strong RSA: given `(n, (N, a))`,
derive `pp = derivePublicParams N a (primes n)`, run `A n pp`, and output the extracted root paired
with the prime exponent `(primes n).getD eqv.pos 0`. -/
@[expose] def positionBindingToStrongRSA (primes : ℕ → List ℕ) (A : PositionBindingAdversary) :
    StrongRSAAdversary := fun n p =>
  (fun eqv => (extractRootMod p.modulus p.base (primes n) eqv.pos eqv.msg₁ eqv.msg₂
      eqv.open₁ eqv.open₂, (primes n).getD eqv.pos 0)) <$>
    A n (derivePublicParams p.modulus p.base (primes n))

/-- `positionBindingToStrongRSA primes A` is a uniform strict PPT `StrongRSAAdversary` whenever
`primes` is computable in polynomial time and `A` is PPT. -/
theorem isPPT_positionBindingToStrongRSA {primes : ℕ → List ℕ}
    (hprimes : ComputableInPolyTime primes encUnary (encList encNat))
    {A : PositionBindingAdversary} (hA : A.IsPPT) :
    (positionBindingToStrongRSA primes A).IsPPT :=
  ((hA.preprocess
      (prepare := fun x : ℕ × GUOParams =>
        (x.1, derivePublicParams x.2.modulus x.2.base (primes x.1)))
      ((by fun_prop : ComputableInPolyTime (fun x : ℕ × GUOParams => x.1) _ _).prod
        (computableInPolyTime_derivePublicParams (by fun_prop) (by fun_prop)
          (hprimes.comp' (by fun_prop))))).map_with
    (f := fun x eqv =>
      (extractRootMod x.2.modulus x.2.base (primes x.1) eqv.pos eqv.msg₁ eqv.msg₂
        eqv.open₁ eqv.open₂, (primes x.1).getD eqv.pos 0))
    ((computableInPolyTime_extractRootMod (by fun_prop) (by fun_prop)
      (hprimes.comp' (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).prod
      (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
        (hprimes.comp' (by fun_prop)) (by fun_prop)))).congr fun _ => rfl

/-- **Tight per-parameter reduction bound to Strong RSA**: at every security parameter `n` where
`primes n` consists of distinct primes, the position-binding success probability of `A` is at most
that of `positionBindingToStrongRSA primes A` in `strongRSAGame`. -/
theorem succProbability_positionBindingGame_le_strongRSAGame (setup : ℕ → PMF GUOParams)
    (primes : ℕ → List ℕ) (A : PositionBindingAdversary) (n : ℕ)
    (hnd : (primes n).Nodup) (hprimes : ∀ e ∈ primes n, e.Prime) :
    Game.succProbability (positionBindingGame (guoVCSetup setup primes) A n) ≤
      Game.succProbability (strongRSAGame setup (positionBindingToStrongRSA primes A) n) := by
  dsimp only [positionBindingGame, guoVCSetup, strongRSAGame, Game.withSetup,
    positionBindingToStrongRSA]
  simp only [pmf_norm]
  refine Game.succProbability_bind_mono_on_support (setup n) fun p _ =>
    Game.succProbability_bind_mono_on_support _ fun eqv _ => ?_
  by_cases hvalid : eqv.isValid (derivePublicParams p.modulus p.base (primes n)) = true
  · obtain ⟨hi, hN, hpow⟩ := extractRootMod_pow_modEq_of_isValid hnd hprimes hvalid
    rw [hvalid, List.getD_eq_getElem _ 0 hi,
      (isStrongRSASolution_eq_true_iff hN _).mpr ⟨hpow, (hprimes _ (List.getElem_mem hi)).ne_one⟩]
  · simp [Game.succProbability, Bool.eq_false_iff.mpr hvalid]

/-- **Position binding from Strong RSA**: if `StrongRSA setup` holds, `primes` is computable in
polynomial time, and eventually `primes n` consists of distinct primes, then
`guoVCSetup setup primes` satisfies `PositionBinding`. -/
theorem positionBinding_of_strongRSA {setup : ℕ → PMF GUOParams} {primes : ℕ → List ℕ}
    (h : StrongRSA setup)
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop, (primes n).Nodup ∧ ∀ e ∈ primes n, e.Prime) :
    PositionBinding (guoVCSetup setup primes) := by
  intro A hA
  refine negligible_of_eventually_le (h _ (isPPT_positionBindingToStrongRSA hprimes_pt hA)) ?_
  filter_upwards [hvalid] with n ⟨hnd, hpr⟩
  exact succProbability_positionBindingGame_le_strongRSAGame setup primes A n hnd hpr

/-! ### Known-order trapdoor attack and non-vacuity of `PositionBinding` -/

/-- Explicit equivocator given a positive multiple `u n pp` of the order of `pp.base` modulo
`pp.modulus`: commits to `C = 1 % N` with opening `Λ₁ = 1 % N` to `m₁ = 0` at position `0`, and
forges opening `Λ₂ = (a ^ (e₀⁻¹ mod u))⁻¹ ^ ∏_{j ≠ 0} e_j mod N` to `m₂ = 1`. -/
@[expose] def knownOrderEquivocator (u : ℕ → PublicParams → ℕ) : PositionBindingAdversary :=
  fun n pp =>
    let r := knownOrderRoot pp.modulus (u n pp) (pp.exponents.getD 0 0) pp.base
    let Λ₂ := powMod pp.modulus (BinaryGcd.modInv r pp.modulus) (prodExceptList pp.exponents 0)
    pure ⟨1 % pp.modulus, 0, 0, 1, 1 % pp.modulus, Λ₂⟩

/-- `knownOrderEquivocator u` is uniform strict PPT whenever `u` is computable in polynomial
time. -/
theorem isPPT_knownOrderEquivocator {u : ℕ → PublicParams → ℕ}
    (hu : ComputableInPolyTime (fun p : ℕ × PublicParams => u p.1 p.2)
      (encProd encUnary encPublicParams) encNat) :
    (knownOrderEquivocator u).IsPPT := by
  have _ : ComputableInPolyTime (fun p : ℕ × PublicParams => p.2.exponents.getD 0 0)
      (encProd encUnary encPublicParams) encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by realize_ppt) (.const 0)
  realize_ppt [PositionBindingAdversary.IsPPT, knownOrderEquivocator, knownOrderRoot]

/-- Correctness of `knownOrderEquivocator` on derived parameters when `0 < N`, `es` is nonempty
with `1 < es[0]`, `a ^ u ≡ 1 [MOD N]`, and `Nat.Coprime es[0] u`. -/
theorem isValid_knownOrderEquivocator {N a u : ℕ} {es : List ℕ}
    (hN : 0 < N) (hpos : 0 < es.length) (he1 : 1 < es[0]'hpos)
    (hag : a ^ u ≡ 1 [MOD N]) (hcop : Nat.Coprime (es[0]'hpos) u) :
    Equivocation.isValid (derivePublicParams N a es)
      ⟨1 % N, 0, 0, 1, 1 % N,
        powMod N (BinaryGcd.modInv (knownOrderRoot N u (es.getD 0 0) a) N)
          (prodExceptList es 0)⟩ = true := by
  have hu : 0 < u :=
    Nat.pos_of_ne_zero fun h0 => ne_of_gt he1 ((Nat.coprime_zero_right _).mp (h0 ▸ hcop))
  have ha : Nat.Coprime a N :=
    (Nat.coprime_pow_left_iff hu a N).mp (by rw [Nat.Coprime, hag.gcd_eq, Nat.gcd_one_left])
  have hr_pow : knownOrderRoot N u (es[0]'hpos) a ^ (es[0]'hpos) ≡ a [MOD N] := by
    simpa only [Nat.ModEq, powMod_of_ne_zero hN.ne'] using powMod_knownOrderRoot hu hag hcop
  have h1_cop : Nat.Coprime (1 % N) N :=
    (ZMod.coprime_mod_iff_coprime 1 N).mpr (Nat.coprime_one_left N)
  have hinv_mod := BinaryGcd.mul_modInv_modEq_one hN
    ((Nat.coprime_pow_left_iff (by omega : 0 < es[0]'hpos) _ _).mp (hr_pow.gcd_eq.trans ha))
  have hv₂ : verifyMod (derivePublicParams N a es) (1 % N)
      (powMod N (BinaryGcd.modInv (knownOrderRoot N u (es[0]'hpos) a) N) (prodExceptList es 0))
      0 1 = true := by
    rw [verifyMod_eq_true_iff_verify hN ha]
    refine ⟨hpos, h1_cop, coprime_powMod (Nat.coprime_of_mul_modEq_one _
        (mul_comm (knownOrderRoot N u (es[0]'hpos) a) _ ▸ hinv_mod)) _, by omega,
      by
        dsimp only
        omega, Units.ext ?_⟩
    simp only [gen, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      natCast_powMod hN.ne', prodExceptList_eq es ⟨0, hpos⟩, ZMod.natCast_mod, Nat.cast_one]
    rw [← pow_mul, mul_comm (prodExcept _ _), pow_mul, ← mul_pow,
      ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr_pow, Nat.cast_pow, ← mul_pow,
      ← Nat.cast_mul, mul_comm, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hinv_mod,
      Nat.cast_one, one_pow, one_pow]
  simp only [Equivocation.isValid, Bool.and_eq_true, decide_eq_true_eq]
  rw [List.getD_eq_getElem es 0 hpos]
  exact ⟨⟨by omega,
    (verifyMod_eq_true_iff_verify hN ha es _ _ 0 0).mpr
      ⟨hpos, h1_cop, h1_cop, le_rfl, by
        dsimp only
        omega, Units.ext (by simp)⟩⟩,
    hv₂⟩

/-- **Non-vacuity / known-order refutation of `PositionBinding`**: if a polynomial-time function
`u` computes a multiple of the order of `a` modulo `N` coprime to `e₀` on the support of
`guoVCSetup setup primes n` infinitely often, then `PositionBinding` fails. -/
theorem not_positionBinding_of_knownOrder {setup : ℕ → PMF GUOParams} {primes : ℕ → List ℕ}
    {u : ℕ → PublicParams → ℕ}
    (hu : ComputableInPolyTime (fun p : ℕ × PublicParams => u p.1 p.2)
      (encProd encUnary encPublicParams) encNat)
    (h : ∃ᶠ n in Filter.atTop, ∃ hpos : 0 < (primes n).length,
      1 < (primes n)[0]'hpos ∧ ∀ p ∈ (setup n).support,
        0 < p.modulus ∧
          p.base ^ u n (derivePublicParams p.modulus p.base (primes n)) ≡ 1 [MOD p.modulus] ∧
          Nat.Coprime ((primes n)[0]'hpos) (u n (derivePublicParams p.modulus p.base (primes n)))) :
    ¬ PositionBinding (guoVCSetup setup primes) := by
  intro hpb
  refine not_negligible_of_frequently_ge one_ne_zero (h.mono fun n ⟨hpos, he1, hsupp⟩ => ?_)
    (hpb (knownOrderEquivocator u) (isPPT_knownOrderEquivocator hu))
  have heq : positionBindingGame (guoVCSetup setup primes) (knownOrderEquivocator u) n =
      PMF.pure true := by
    dsimp only [positionBindingGame, guoVCSetup, Game.withSetup, knownOrderEquivocator]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pp hpp => ?_
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hpp
    obtain ⟨hN, hag, hcop⟩ := hsupp p hp
    simp only [pmf_norm]
    exact congrArg PMF.pure (isValid_knownOrderEquivocator hN hpos he1 hag hcop)
  simp [Game.succProbability, heq]

end Cslib.Crypto.Protocols.CatalanoFioreVC
