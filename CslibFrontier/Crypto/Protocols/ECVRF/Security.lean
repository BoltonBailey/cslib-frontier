/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
public import CslibFrontier.Crypto.Protocols.DLEQVRF.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Foundations.GroupTheory.CofactorTorsion
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# RFC 9381 ECVRF Security: Malicious-Key Uniqueness and Certified DDH Pseudorandomness

This module formalizes the core security reductions for RFC 9381 Elliptic-Curve VRFs (ECVRF) over
cofactor groups (instantiated concretely on `Ed25519Point` with cofactor `h = 8` and prime subgroup
order `q = ell25519`), connecting directly to `Cslib.Crypto.Protocols.DLEQVRF` and
`PrimeOrderGroupFamily.DDH`:

1. **Cofactor Group Algebra (`CofactorGroup`, `ed25519CofactorGroup`)**:
   For any finite `AddCommGroup E` of exact cardinality `h * q` with `q` prime, `Nat.Coprime h q`,
   and base point `B` of order `q`, the prime-order subgroup `⟨B⟩` equals the `q`-torsion subgroup
   (`mem_subgroup_iff_q_smul_eq_zero`), cofactor clearing `h • ·` maps every element of `E` into
   `⟨B⟩` (`cofactor_smul_mem_subgroup`), and every (even malicious!) public key `Y : E` has a unique
   cofactor-cleared discrete logarithm `x : ZMod q` with `h • Y = x.val • B`
   (`existsUnique_cofactor_dlog`).
2. **Full Malicious-Key Cofactor-Cleared Uniqueness in the Random-Oracle Model**:
   Even when an adversary chooses an arbitrary malicious public key `Y : E` outside `⟨B⟩` (e.g.,
   with an arbitrary small-order torsion component), as long as `H ∈ ⟨B⟩` (enforced by
   `encodeToCurveTAI`'s `[h] • ·` clearing) and the VRF output is derived from the cofactor-cleared
   pre-output `h • Gamma` (enforced by RFC 9381 Section 5.2 `proof_to_hash`), any wrong-output
   forgery (`h • Gamma ≠ canonicalOutput Y H`) has at most **one** satisfying challenge `c ∈ C` per
   oracle query `(Y, H, Gamma, U, V)`. This yields:
   * `ecvrf_maliciousKey_wrongOutput_rom_le`: `≤ (Qro + 1) / |C|`;
   * `ecvrf_maliciousKey_uniqueness_rom_le`: `≤ (Qro + 2) / |C|` for arbitrary malicious keys `Y`;
   * `ecvrf_ed25519_maliciousKey_uniqueness_rom_le`: concrete instantiation on `Ed25519Point`
     (`h = 8`, `q = ell25519`, `|C| = 2 ^ 128`).
3. **Certified Uniform Strict-PPT Pseudorandomness under `PrimeOrderGroupFamily.DDH`**:
   `ecvrfRealWordGame` and `ecvrfRandomWordGame` model single-challenge, random-input, non-adaptive
   programmable-ROM pseudorandomness for cofactor-cleared ECVRF over any `PrimeOrderGroupFamily`
   with cofactor `h`, where `ecvrfRandomWordGame` draws the ideal pre-output `outputExp • g`
   directly without multiplying by `h`. Under `∀ d ∈ (setup n).support, Nat.Coprime h (F.order d)`,
   `ecvrfToDLEQVRF` and `ecvrfToDDH` (`isPPT_ecvrfToDDH`) give concrete bound
   `≤ ddhAdvantage + 9 / 2 ^ n` (`advantage_ecvrfRealWordGame_randomWordGame_le`) and asymptotic
   pseudorandomness under `PrimeOrderGroupFamily.DDH`
   (`ecvrfWord_singleChallenge_pseudorandom_of_ddh`), plus uniformity of the cofactor-cleared
   random output (`cofactor_smul_uniform_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.ECVRF.CofactorGroup`,
  `Cslib.Crypto.Protocols.ECVRF.ed25519CofactorGroup`: cofactor curve abstraction and concrete
  `Ed25519` instantiation (`h = 8`, `q = ell25519`).
* `Cslib.Crypto.Protocols.ECVRF.CofactorGroup.canonicalOutput`: unique cofactor-cleared VRF
  pre-output `x • H` defined for every (even malicious!) public key `Y : E`.
* `Cslib.Crypto.Protocols.ECVRF.ecvrfMaliciousWrongOutputGame`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfMaliciousUniquenessGame`: ROM malicious-key soundness and
  full uniqueness experiments.
* `Cslib.Crypto.Protocols.ECVRF.ECVRFChallenge`, `Cslib.Crypto.Protocols.ECVRF.encECVRFChallenge`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfRealWordGame`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfRandomWordGame`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfToDLEQVRF`, `Cslib.Crypto.Protocols.ECVRF.ecvrfToDDH`:
  cofactor-cleared word-level ECVRF games and certified uniform strict-PPT DDH reduction.

## Main results

* `Cslib.Crypto.Protocols.ECVRF.CofactorGroup.mem_subgroup_iff_q_smul_eq_zero`,
  `Cslib.Crypto.Protocols.ECVRF.CofactorGroup.cofactor_smul_mem_subgroup`,
  `Cslib.Crypto.Protocols.ECVRF.CofactorGroup.existsUnique_cofactor_dlog`: cofactor-group
  subgroup and clearing laws.
* `Cslib.Crypto.Protocols.ECVRF.ecvrf_maliciousKey_wrongOutput_rom_le`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrf_maliciousKey_uniqueness_rom_le`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrf_ed25519_maliciousKey_uniqueness_rom_le`: full malicious-key
  cofactor-cleared ROM uniqueness bounds.
* `Cslib.Crypto.Protocols.ECVRF.isOraclePPT_ecvrfToDLEQVRF`,
  `Cslib.Crypto.Protocols.ECVRF.isPPT_ecvrfToDDH`,
  `Cslib.Crypto.Protocols.ECVRF.advantage_ecvrfRealWordGame_randomWordGame_le`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfWord_singleChallenge_pseudorandom_of_ddh`: certified uniform
  strict-PPT DDH pseudorandomness for cofactor-cleared word-level ECVRF.

## References

* S. Goldberg, L. Reyzin, D. Papadopoulos, and J. Včelák, *Verifiable Random Functions (VRFs)*,
  RFC 9381, February 2023 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5 and 19.5.2.
-/

public section

namespace Cslib.Crypto.Protocols.ECVRF

open Cslib Cslib.Crypto Cslib.Crypto.Ed25519 Cslib.Crypto.Protocols.EdDSABUFF
open Cslib.Crypto.Protocols.DLEQVRF Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Cofactor Groups and `Ed25519` Instantiation -/

/-- A finite abelian group `E` of cardinality `h * q` with prime subgroup order `q`, coprime
cofactor `h`, and distinguished base point `base` of exact order `q` (capturing `edwards25519`
with `h = 8`, `edwards448` with `h = 4`, and prime-order curves with `h = 1`). -/
structure CofactorGroup where
  /-- Underlying curve group carrier. -/
  E : Type
  /-- Group structure on `E`. -/
  [addCommGroup : AddCommGroup E]
  /-- Decidable equality on `E`. -/
  [decidableEq : DecidableEq E]
  /-- Finiteness of `E`. -/
  [finite : Finite E]
  /-- Cofactor `h` (e.g. `8` for Ed25519). -/
  h : ℕ
  /-- Prime subgroup order `q` (e.g. `ell25519`). -/
  q : ℕ
  /-- Primality of `q`. -/
  [q_prime : Fact q.Prime]
  /-- Coprimality of cofactor `h` and prime subgroup order `q`. -/
  coprime_hq : Nat.Coprime h q
  /-- Exact cardinality `|E| = h * q`. -/
  card_E : Nat.card E = h * q
  /-- Canonical prime-order generator `B`. -/
  base : E
  /-- Exact additive order of `B` is `q`. -/
  addOrderOf_base : addOrderOf base = q

attribute [instance] CofactorGroup.addCommGroup CofactorGroup.decidableEq CofactorGroup.finite
  CofactorGroup.q_prime

namespace CofactorGroup

variable (G : CofactorGroup)

/-- `NeZero G.q` derived from primality. -/
instance instNeZeroQ : NeZero G.q := ⟨G.q_prime.out.ne_zero⟩

/-- The prime-order cyclic subgroup `⟨G.base⟩ ≤ G.E`. -/
abbrev subgroup : AddSubgroup G.E := AddSubgroup.zmultiples G.base

/-- `G.q • G.base = 0`. -/
@[simp, scoped grind =] theorem q_smul_base : G.q • G.base = 0 :=
  G.addOrderOf_base ▸ addOrderOf_nsmul_eq_zero G.base

/-- Every element of `G.E` is annihilated by `G.h * G.q`. -/
@[simp, scoped grind =] theorem hq_smul_eq_zero (P : G.E) : (G.h * G.q) • P = 0 := by
  have : Fintype G.E := Fintype.ofFinite G.E
  have hcard : Fintype.card G.E = G.h * G.q := by rw [← Nat.card_eq_fintype_card, G.card_E]
  simpa only [hcard] using addOrderOf_dvd_card (x := P) |> addOrderOf_dvd_iff_nsmul_eq_zero.mp

/-- `Nat.card G.subgroup = G.q`. -/
theorem natCard_subgroup : Nat.card G.subgroup = G.q := by
  rw [Nat.card_zmultiples, G.addOrderOf_base]

/-- Exact characterization of `G.subgroup` as the `G.q`-torsion subgroup of `G.E`. -/
theorem mem_subgroup_iff_q_smul_eq_zero {P : G.E} : P ∈ G.subgroup ↔ G.q • P = 0 :=
  Cslib.GroupTheory.mem_iff_nsmul_eq_zero_of_coprime_index G.subgroup G.q_prime.out.ne_zero
    G.card_E G.natCard_subgroup G.coprime_hq P

/-- Cofactor clearing `G.h • P` always lands in `G.subgroup` for every (even malicious!) `P : G.E`.
-/
@[simp] theorem cofactor_smul_mem_subgroup (P : G.E) : G.h • P ∈ G.subgroup := by
  rw [G.mem_subgroup_iff_q_smul_eq_zero, ← mul_nsmul', mul_comm, G.hq_smul_eq_zero]

scoped grind_pattern cofactor_smul_mem_subgroup => G.h • P

/-- Modular scalar multiplication on `G.subgroup`: `(a % G.q) • P = a • P`. -/
theorem nsmul_mod_q_of_mem_subgroup {P : G.E} (hP : P ∈ G.subgroup) (a : ℕ) :
    (a % G.q) • P = a • P := by
  have hall : G.q • P = 0 := G.mem_subgroup_iff_q_smul_eq_zero.mp hP
  have hdiv := Nat.div_add_mod a G.q
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_nsmul, hall, smul_zero, zero_add]

/-- Every element of `G.subgroup` has a unique discrete logarithm in `ZMod G.q` relative to
`G.base`. -/
theorem existsUnique_dlog_of_mem_subgroup {P : G.E} (hP : P ∈ G.subgroup) :
    ∃! x : ZMod G.q, x.val • G.base = P := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hP
  refine ⟨(k : ZMod G.q), ?_, ?_⟩
  · have hmod : (k : ZMod G.q).val • G.base = (k : ℤ) • G.base := by
      have hk : ((k : ZMod G.q).val : ℤ) ≡ k [ZMOD (G.q : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hk.symm
      have h1 : ((k : ZMod G.q).val : ℤ) = k + (G.q : ℤ) * m := by linarith
      rw [← natCast_zsmul, h1, add_zsmul, mul_comm (G.q : ℤ) m, mul_zsmul, natCast_zsmul,
        G.q_smul_base, zsmul_zero, add_zero]
    exact hmod
  · intro y hy
    have heq : y.val • G.base = (k : ZMod G.q).val • G.base := by
      have hk := (by
        have hmod : ((k : ZMod G.q).val : ℤ) ≡ k [ZMOD (G.q : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
        obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
        have h1 : ((k : ZMod G.q).val : ℤ) = k + (G.q : ℤ) * m := by linarith
        rw [← natCast_zsmul, h1, add_zsmul, mul_comm (G.q : ℤ) m, mul_zsmul, natCast_zsmul,
          G.q_smul_base, zsmul_zero, add_zero] : (k : ZMod G.q).val • G.base = k • G.base)
      exact hy.trans hk.symm
    have hdvd : (G.q : ℤ) ∣ (y.val : ℤ) - ((k : ZMod G.q).val : ℤ) := by
      have hord : (addOrderOf G.base : ℤ) ∣ (y.val : ℤ) - ((k : ZMod G.q).val : ℤ) := by
        rw [addOrderOf_dvd_iff_zsmul_eq_zero, sub_zsmul, natCast_zsmul, natCast_zsmul, heq,
          add_neg_cancel]
      rwa [G.addOrderOf_base] at hord
    have hcast : ((y.val : ℤ) : ZMod G.q) = (((k : ZMod G.q).val : ℤ) : ZMod G.q) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd |> Eq.symm
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hcast

/-- Every (even malicious!) public key `Y : G.E` has a unique cofactor-cleared discrete logarithm
`x : ZMod G.q` satisfying `G.h • Y = x.val • G.base`. -/
theorem existsUnique_cofactor_dlog (Y : G.E) : ∃! x : ZMod G.q, x.val • G.base = G.h • Y :=
  G.existsUnique_dlog_of_mem_subgroup (G.cofactor_smul_mem_subgroup Y)

/-- The unique cofactor-cleared discrete logarithm `x : ZMod G.q` of `G.h • Y` (defined for EVERY
`Y : G.E`, honest or malicious). -/
noncomputable def cofactorDlog (Y : G.E) : ZMod G.q :=
  Classical.choose (G.existsUnique_cofactor_dlog Y)

/-- Defining equation `G.cofactorDlog Y • G.base = G.h • Y`. -/
theorem cofactorDlog_spec (Y : G.E) : (G.cofactorDlog Y).val • G.base = G.h • Y :=
  (Classical.choose_spec (G.existsUnique_cofactor_dlog Y)).1

/-- The canonical cofactor-cleared VRF pre-output `(G.cofactorDlog Y).val • H` for any public key
`Y : G.E` (even malicious!) and subgroup input `H : G.E`. On an honest key `Y = x • B` and
`H ∈ G.subgroup`, this equals `G.h • (x • H)`. -/
noncomputable def canonicalOutput (Y H : G.E) : G.E :=
  (G.cofactorDlog Y).val • H

/-- `G.canonicalOutput Y H` lies in `G.subgroup` whenever `H ∈ G.subgroup`. -/
theorem canonicalOutput_mem_subgroup (Y : G.E) {H : G.E} (hH : H ∈ G.subgroup) :
    G.canonicalOutput Y H ∈ G.subgroup :=
  G.subgroup.nsmul_mem hH _

/-- On an honest key `Y = x.val • G.base` and `H ∈ G.subgroup`, `G.canonicalOutput Y H` equals the
cofactor-cleared honest VRF pre-output `G.h • (x.val • H)`. -/
theorem canonicalOutput_honest (x : ZMod G.q) {H : G.E} (hH : H ∈ G.subgroup) :
    G.canonicalOutput (x.val • G.base) H = G.h • (x.val • H) := by
  have huniq : G.cofactorDlog (x.val • G.base) = (G.h : ZMod G.q) * x := by
    refine (G.existsUnique_cofactor_dlog (x.val • G.base)).unique
      (G.cofactorDlog_spec (x.val • G.base)) ?_
    rw [ZMod.val_mul, G.nsmul_mod_q_of_mem_subgroup (AddSubgroup.mem_zmultiples G.base),
      ZMod.val_natCast, mul_nsmul', G.nsmul_mod_q_of_mem_subgroup
        (G.subgroup.nsmul_mem (AddSubgroup.mem_zmultiples G.base) _)]
  rw [canonicalOutput, huniq, ZMod.val_mul, G.nsmul_mod_q_of_mem_subgroup hH, ZMod.val_natCast,
    mul_nsmul', G.nsmul_mod_q_of_mem_subgroup (G.subgroup.nsmul_mem hH _)]

end CofactorGroup

/-- Concrete `CofactorGroup` instantiation for `Ed25519Point` (`h = 8`, `q = ell25519`,
`base = Ed25519.basePoint`). -/
abbrev ed25519CofactorGroup : CofactorGroup where
  E := Ed25519Point
  h := 8
  q := ell25519
  coprime_hq := by decide
  card_E := natCard_ed25519Point
  base := Ed25519.basePoint
  addOrderOf_base := addOrderOf_basePoint

/-! ### 2. Algebraic Uniqueness Lemma and Full Malicious-Key ROM Uniqueness Bounds -/

section MaliciousKeyUniqueness

variable (G : CofactorGroup) {C : Type} [Fintype C] [Nonempty C]

omit [Fintype C] [Nonempty C] in
/-- **Core Cofactor-Cleared Algebraic Soundness Lemma:**
for ANY (even malicious!) public key `Y : G.E`, ANY subgroup element `H ∈ G.subgroup`, ANY
`(Gamma, U, V)` with `G.h • Gamma ≠ G.canonicalOutput Y H`, there is at most **ONE** challenge
`c ∈ C` for which there exists `s : ZMod G.q` satisfying `U = s • B - c • Y` and
`V = s • H - c • Gamma`. -/
theorem ecvrf_cofactorCleared_challenge_unique (ι : C ↪ ZMod G.q) {Y H Gamma U V : G.E}
    (hH : H ∈ G.subgroup) (hwrong : G.h • Gamma ≠ G.canonicalOutput Y H)
    {c₁ c₂ : C} {s₁ s₂ : ZMod G.q}
    (h₁ : U = s₁.val • G.base - (ι c₁).val • Y ∧ V = s₁.val • H - (ι c₁).val • Gamma)
    (h₂ : U = s₂.val • G.base - (ι c₂).val • Y ∧ V = s₂.val • H - (ι c₂).val • Gamma) :
    c₁ = c₂ := by
  obtain ⟨a, ha, -⟩ := G.existsUnique_dlog_of_mem_subgroup hH
  have hrel : ∀ (c : C) (s : ZMod G.q),
      U = s.val • G.base - (ι c).val • Y ∧ V = s.val • H - (ι c).val • Gamma →
      (ι c).val • (G.h • Gamma - G.canonicalOutput Y H) = a.val • (G.h • U) - G.h • V := by
    intro c s ⟨hU, hV⟩
    have hHU : G.h • U = s.val • (G.h • G.base) - (ι c).val • (G.h • Y) := by
      rw [hU, smul_sub, smul_comm G.h s.val, smul_comm G.h (ι c).val]
    have hHV : G.h • V = s.val • (G.h • H) - (ι c).val • (G.h • Gamma) := by
      rw [hV, smul_sub, smul_comm G.h s.val, smul_comm G.h (ι c).val]
    have haB : a.val • (G.h • G.base) = G.h • H := by
      rw [← ha, smul_comm]
    have haY : a.val • (G.h • Y) = G.canonicalOutput Y H := by
      rw [← G.cofactorDlog_spec Y, CofactorGroup.canonicalOutput, ← ha, smul_comm]
    calc (ι c).val • (G.h • Gamma - G.canonicalOutput Y H)
        = (ι c).val • (G.h • Gamma) - (ι c).val • (a.val • (G.h • Y)) := by
            rw [smul_sub, haY]
      _ = (s.val • (G.h • H) - (ι c).val • (a.val • (G.h • Y))) -
            (s.val • (G.h • H) - (ι c).val • (G.h • Gamma)) := by abel
      _ = a.val • (s.val • (G.h • G.base) - (ι c).val • (G.h • Y)) - G.h • V := by
            rw [smul_sub, smul_comm a.val s.val, haB, smul_comm a.val (ι c).val, ← hHV]
      _ = a.val • (G.h • U) - G.h • V := by rw [← hHU]
  have heq := (hrel c₁ s₁ h₁).trans (hrel c₂ s₂ h₂).symm
  set D : G.E := G.h • Gamma - G.canonicalOutput Y H
  have hDmem : D ∈ G.subgroup :=
    G.subgroup.sub_mem (G.cofactor_smul_mem_subgroup Gamma) (G.canonicalOutput_mem_subgroup Y hH)
  have hDne : D ≠ 0 := sub_ne_zero.mpr hwrong
  have hordD : addOrderOf D = G.q :=
    addOrderOf_eq_prime (G.mem_subgroup_iff_q_smul_eq_zero.mp hDmem) hDne
  have hdvd : (G.q : ℤ) ∣ ((ι c₁).val : ℤ) - ((ι c₂).val : ℤ) := by
    have hord : (addOrderOf D : ℤ) ∣ ((ι c₁).val : ℤ) - ((ι c₂).val : ℤ) := by
      rw [addOrderOf_dvd_iff_zsmul_eq_zero, sub_zsmul, natCast_zsmul, natCast_zsmul, heq,
        add_neg_cancel]
    rwa [hordD] at hord
  have hcast : (((ι c₁).val : ℤ) : ZMod G.q) = (((ι c₂).val : ℤ) : ZMod G.q) :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd).symm
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
  exact ι.injective hcast

/-- Type of 5-tuple RFC 9381 challenge-hash queries `(Y, H, Gamma, U, V)`. -/
abbrev ECVRFQuery (G : CofactorGroup) : Type := G.E × G.E × G.E × G.E × G.E

/-- Bad random-oracle cache event for malicious-key ECVRF uniqueness: some cached query
`(Y, H, Gamma, U, V) ↦ c` has `H ∈ G.subgroup`, wrong cofactor-cleared output
`G.h • Gamma ≠ G.canonicalOutput Y H`, yet an accepting response `s : ZMod G.q`. -/
private def ECVRFWrongOutputBad (ι : C ↪ ZMod G.q)
    (cache : List (ECVRFQuery G × C)) : Prop :=
  ∃ e ∈ cache,
    e.1.2.1 ∈ G.subgroup ∧
    G.h • e.1.2.2.1 ≠ G.canonicalOutput e.1.1 e.1.2.1 ∧
    ∃ s : ZMod G.q,
      e.1.2.2.2.1 = s.val • G.base - (ι e.2).val • e.1.1 ∧
      e.1.2.2.2.2 = s.val • e.1.2.1 - (ι e.2).val • e.1.2.2.1

private lemma step_ecvrfWrongOutputBad_le (ι : C ↪ ZMod G.q) (key : ECVRFQuery G)
    (cache : List (ECVRFQuery G × C)) (hgood : ¬ECVRFWrongOutputBad G ι cache) :
    (memoize (fun _ => PMF.uniformOfFintype C) key cache).toOuterMeasure
      {x | ECVRFWrongOutputBad G ι x.2} ≤ (Fintype.card C : ℝ≥0∞)⁻¹ := by
  cases hlk : cache.lookup key with
  | some c =>
    simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, hgood]
  | none =>
    have hmap : (PMF.uniformOfFintype C >>= fun c => pure (c, (key, c) :: cache)) =
        (PMF.uniformOfFintype C).map fun c => (c, (key, c) :: cache) := PMF.bind_pure_comp _ _
    rw [memoize_of_none _ _ _ hlk, hmap, PMF.toOuterMeasure_map_apply]
    classical
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter fun c : C =>
        c ∈ (fun c => (c, (key, c) :: cache)) ⁻¹' {x | ECVRFWrongOutputBad G ι x.2}).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_ofPred_eq] at hc₁ hc₂
      obtain ⟨e₁, he₁, hH₁, hwr₁, s₁, hU₁, hV₁⟩ := hc₁
      obtain ⟨e₂, he₂, hH₂, hwr₂, s₂, hU₂, hV₂⟩ := hc₂
      rcases List.mem_cons.mp he₁ with rfl | he₁'
      · rcases List.mem_cons.mp he₂ with rfl | he₂'
        · exact ecvrf_cofactorCleared_challenge_unique G ι hH₁ hwr₁ ⟨hU₁, hV₁⟩ ⟨hU₂, hV₂⟩
        · exact absurd ⟨e₂, he₂', hH₂, hwr₂, s₂, hU₂, hV₂⟩ hgood
      · exact absurd ⟨e₁, he₁', hH₁, hwr₁, s₁, hU₁, hV₁⟩ hgood
    calc ((Finset.univ.filter _).card : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹
        ≤ 1 * (Fintype.card C : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast hcard
      _ = (Fintype.card C : ℝ≥0∞)⁻¹ := one_mul _

/-- General `Q`-query bound for `ECVRFWrongOutputBad`: any adaptive randomized program making at
most `Q` random-oracle queries triggers `ECVRFWrongOutputBad` with probability at most `Q / |C|`. -/
private theorem toOuterMeasure_ecvrfWrongOutputBad_le (ι : C ↪ ZMod G.q) {α : Type}
    {prog : ProbOracleComp (fun _ : ECVRFQuery G => C) α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) :
    (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).toOuterMeasure
      {x | ECVRFWrongOutputBad G ι x.2} ≤ (Q : ℝ≥0∞) / Fintype.card C := by
  have h := ProbOracleComp.toOuterMeasure_bad_le
    (handler := memoize (fun _ : ECVRFQuery G => PMF.uniformOfFintype C))
    (bad := ECVRFWrongOutputBad G ι)
    (fun _ => 1) (fun _ => (Fintype.card C : ℝ≥0∞)⁻¹) 0
    (fun q s hgood => by
      simpa only [Nat.cast_one, one_mul] using step_ecvrfWrongOutputBad_le G ι q s hgood)
    (fun _ _ _ _ _ _ => by simp)
    hQ hQ
    (by
      rintro ⟨e, he, _⟩
      exact List.not_mem_nil he)
  simpa only [mul_zero, add_zero, div_eq_mul_inv] using h

/-- **Malicious-Key Wrong-Output ROM Game**: adversary queries `RO : ECVRFQuery G → C` and outputs
`(Y, H, Gamma, c, s)` for an arbitrary (possibly malicious!) key `Y : G.E`; wins if `H ∈ G.subgroup`
(checked via `G.q • H = 0`), the proof verifies under `RO(Y, H, Gamma, U, V)`, and
`G.h • Gamma ≠ G.canonicalOutput Y H`. -/
noncomputable def ecvrfMaliciousWrongOutputGame [DecidableEq C] (ι : C ↪ ZMod G.q)
    (A : ProbOracleComp (fun _ : ECVRFQuery G => C) (G.E × G.E × G.E × C × ZMod G.q)) : Game :=
  (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) (do
    let (Y, H, Gamma, c, s) ← A
    let U := s.val • G.base - (ι c).val • Y
    let V := s.val • H - (ι c).val • Gamma
    let c' ← ProbOracleComp.query (Y, H, Gamma, U, V)
    return decide (G.q • H = 0 ∧ c = c' ∧ G.h • Gamma ≠ G.canonicalOutput Y H)) []).map Prod.fst

/-- **Malicious-Key Full Uniqueness ROM Game**: adversary queries `RO : ECVRFQuery G → C` and
outputs an arbitrary malicious key `Y : G.E`, subgroup input `H`, and TWO proofs
`(Gamma₁, c₁, s₁)` and `(Gamma₂, c₂, s₂)`; wins if `H ∈ G.subgroup`, BOTH proofs verify against
`RO`, and their cofactor-cleared outputs differ (`G.h • Gamma₁ ≠ G.h • Gamma₂`). -/
noncomputable def ecvrfMaliciousUniquenessGame [DecidableEq C] (ι : C ↪ ZMod G.q)
    (A : ProbOracleComp (fun _ : ECVRFQuery G => C)
      (G.E × G.E × (G.E × C × ZMod G.q) × (G.E × C × ZMod G.q))) : Game :=
  (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) (do
    let (Y, H, (Gamma₁, c₁, s₁), (Gamma₂, c₂, s₂)) ← A
    let U₁ := s₁.val • G.base - (ι c₁).val • Y
    let V₁ := s₁.val • H - (ι c₁).val • Gamma₁
    let c₁' ← ProbOracleComp.query (Y, H, Gamma₁, U₁, V₁)
    let U₂ := s₂.val • G.base - (ι c₂).val • Y
    let V₂ := s₂.val • H - (ι c₂).val • Gamma₂
    let c₂' ← ProbOracleComp.query (Y, H, Gamma₂, U₂, V₂)
    return decide (G.q • H = 0 ∧ c₁ = c₁' ∧ c₂ = c₂' ∧ G.h • Gamma₁ ≠ G.h • Gamma₂)) []).map
      Prod.fst

private lemma ecvrfMalicious_toReal_le_of_bad (ι : C ↪ ZMod G.q)
    {prog : ProbOracleComp (fun _ : ECVRFQuery G => C) Bool} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q)
    (himp : ∀ cache, (true, cache) ∈
      (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).support →
      ECVRFWrongOutputBad G ι cache) :
    (Game.succProbability
      ((ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).map
        Prod.fst) : ℝ) ≤ (Q : ℝ) / Fintype.card C := by
  have hbad := toOuterMeasure_ecvrfWrongOutputBad_le G ι hQ
  have hwin : ((ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).map
      Prod.fst) true ≤
      (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).toOuterMeasure
        {x | ECVRFWrongOutputBad G ι x.2} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun ⟨b, cache⟩ => ?_
    by_cases hmem : (b, cache) ∈
        (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).support
    · by_cases hb : (b, cache) ∈ Prod.fst ⁻¹' {true}
      · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
        subst hb
        simp [Set.indicator, himp cache hmem]
      · simp [Set.indicator, hb]
    · have hz : (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog [])
          (b, cache) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
      simp [Set.indicator, hz]
  rw [Game.coe_succProbability]
  have hreal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mpr (hwin.trans hbad)
  ennreal_to_real at hreal
  exact hreal

/-- **Malicious-Key ECVRF Wrong-Output ROM Bound**: any `Qro`-query ROM adversary produces a
verifying proof with `G.h • Gamma ≠ G.canonicalOutput Y H` (even for an arbitrary malicious key
`Y : G.E`) with probability at most `(Qro + 1) / |C|`. -/
theorem ecvrf_maliciousKey_wrongOutput_rom_le [DecidableEq C] (ι : C ↪ ZMod G.q)
    {A : ProbOracleComp (fun _ : ECVRFQuery G => C) (G.E × G.E × G.E × C × ZMod G.q)} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (ecvrfMaliciousWrongOutputGame G ι A) : ℝ) ≤
      ((Qro + 1 : ℕ) : ℝ) / Fintype.card C := by
  let prog : ProbOracleComp (fun _ : ECVRFQuery G => C) Bool := do
    let (Y, H, Gamma, c, s) ← A
    let U := s.val • G.base - (ι c).val • Y
    let V := s.val • H - (ι c).val • Gamma
    let c' ← ProbOracleComp.query (Y, H, Gamma, U, V)
    return decide (G.q • H = 0 ∧ c = c' ∧ G.h • Gamma ≠ G.canonicalOutput Y H)
  have hprogQ : prog.IsQueryBounded (Qro + 1) := by
    refine hQ.bind fun ⟨Y, H, Gamma, c, s⟩ => ?_
    change OracleComp.IsCostBounded _ _ (1 + 0)
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  refine ecvrfMalicious_toReal_le_of_bad G ι hprogQ fun cache hmem => ?_
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨⟨⟨Y, H, Gamma, c, s⟩, cache₀⟩, -, ⟨c', cache₁⟩, hc', hEq⟩ := hmem
  obtain ⟨hres, rfl⟩ := Prod.mk.inj hEq
  have hlk := (RandomOracle.mem_support_memoize_lookup _ _ hc').1
  obtain ⟨hH0, rfl, hwr⟩ := of_decide_eq_true hres.symm
  exact ⟨(_, c), List.mem_of_lookup_eq_some hlk, G.mem_subgroup_iff_q_smul_eq_zero.mpr hH0, hwr,
    s, rfl, rfl⟩

/-- **Full Malicious-Key Cofactor-Cleared ECVRF Uniqueness ROM Bound**: for ANY `Qro`-query ROM
adversary `A` outputting an arbitrary malicious key `Y : G.E`, subgroup element `H ∈ G.subgroup`,
and two verifying proofs `(Gamma₁, c₁, s₁)` and `(Gamma₂, c₂, s₂)`, the probability that their
cofactor-cleared pre-outputs differ (`G.h • Gamma₁ ≠ G.h • Gamma₂`) is at most `(Qro + 2) / |C|`. -/
theorem ecvrf_maliciousKey_uniqueness_rom_le [DecidableEq C] (ι : C ↪ ZMod G.q)
    {A : ProbOracleComp (fun _ : ECVRFQuery G => C)
      (G.E × G.E × (G.E × C × ZMod G.q) × (G.E × C × ZMod G.q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (ecvrfMaliciousUniquenessGame G ι A) : ℝ) ≤
      ((Qro + 2 : ℕ) : ℝ) / Fintype.card C := by
  let prog : ProbOracleComp (fun _ : ECVRFQuery G => C) Bool := do
    let (Y, H, (Gamma₁, c₁, s₁), (Gamma₂, c₂, s₂)) ← A
    let U₁ := s₁.val • G.base - (ι c₁).val • Y
    let V₁ := s₁.val • H - (ι c₁).val • Gamma₁
    let c₁' ← ProbOracleComp.query (Y, H, Gamma₁, U₁, V₁)
    let U₂ := s₂.val • G.base - (ι c₂).val • Y
    let V₂ := s₂.val • H - (ι c₂).val • Gamma₂
    let c₂' ← ProbOracleComp.query (Y, H, Gamma₂, U₂, V₂)
    return decide (G.q • H = 0 ∧ c₁ = c₁' ∧ c₂ = c₂' ∧ G.h • Gamma₁ ≠ G.h • Gamma₂)
  have hprogQ : prog.IsQueryBounded (Qro + 2) := by
    refine hQ.bind fun ⟨Y, H, ⟨G₁, c₁, s₁⟩, ⟨G₂, c₂, s₂⟩⟩ => ?_
    change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  refine ecvrfMalicious_toReal_le_of_bad G ι hprogQ fun cache hmem => ?_
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨⟨⟨Y, H, ⟨Gamma₁, c₁, s₁⟩, ⟨Gamma₂, c₂, s₂⟩⟩, cache₀⟩, -,
    ⟨c₁', cache₁⟩, hc₁, ⟨c₂', cache₂⟩, hc₂, hEq⟩ := hmem
  obtain ⟨hres, rfl⟩ := Prod.mk.inj hEq
  have hlk1 := RandomOracle.mem_support_memoize_lookup _ _ hc₁
  have hlk2 := RandomOracle.mem_support_memoize_lookup _ _ hc₂
  obtain ⟨hH0, rfl, rfl, hdiff⟩ := of_decide_eq_true hres.symm
  have hHsub := G.mem_subgroup_iff_q_smul_eq_zero.mpr hH0
  by_cases h1 : G.h • Gamma₁ = G.canonicalOutput Y H
  · have h2 : G.h • Gamma₂ ≠ G.canonicalOutput Y H := fun h2 => hdiff (h1.trans h2.symm)
    exact ⟨(_, c₂), List.mem_of_lookup_eq_some hlk2.1, hHsub, h2, s₂, rfl, rfl⟩
  · exact ⟨(_, c₁), List.mem_of_lookup_eq_some (hlk2.2.1 _ _ hlk1.1), hHsub, h1, s₁, rfl, rfl⟩

/-- Canonical injective embedding of 128-bit RFC 9381 challenges `Fin (2 ^ 128)` into
`ZMod ell25519`. -/
def ed25519ChallengeEmbed : Fin (2 ^ 128) ↪ ZMod ell25519 where
  toFun c := (c.val : ZMod ell25519)
  inj' a b h := by
    have ha : a.val < ell25519 := lt_trans a.isLt (by decide)
    have hb : b.val < ell25519 := lt_trans b.isLt (by decide)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact Fin.ext hval

/-- **Concrete Ed25519 Malicious-Key Cofactor-Cleared ECVRF Uniqueness Bound**: on `Ed25519Point`
(`h = 8`, `q = ell25519`, 128-bit challenges), any `Qro`-query ROM adversary breaks cofactor-cleared
VRF uniqueness (even under an arbitrary malicious public key `Y : Ed25519Point`) with probability at
most `(Qro + 2) / 2 ^ 128`. -/
theorem ecvrf_ed25519_maliciousKey_uniqueness_rom_le
    {A : ProbOracleComp (fun _ : ECVRFQuery ed25519CofactorGroup => Fin (2 ^ 128))
      (Ed25519Point × Ed25519Point ×
        (Ed25519Point × Fin (2 ^ 128) × ZMod ell25519) ×
        (Ed25519Point × Fin (2 ^ 128) × ZMod ell25519))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability
      (ecvrfMaliciousUniquenessGame ed25519CofactorGroup ed25519ChallengeEmbed A) : ℝ) ≤
      ((Qro + 2 : ℕ) : ℝ) / 2 ^ 128 := by
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    ecvrf_maliciousKey_uniqueness_rom_le ed25519CofactorGroup ed25519ChallengeEmbed hQ

end MaliciousKeyUniqueness

-- Checked negative witnesses: with a 1-element challenge space `C = Unit` (`ι₀ () = 0`), both
-- `ecvrfMaliciousWrongOutputGame` and `ecvrfMaliciousUniquenessGame` are won with probability `1`.
private example :
    let ι₀ : Unit ↪ ZMod ed25519CofactorGroup.q := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (ecvrfMaliciousWrongOutputGame ed25519CofactorGroup ι₀
      (pure ((0 : Ed25519Point), Ed25519.basePoint, Ed25519.basePoint, (), 0))) = 1 := by
  intro ι₀
  have hcan0 : ed25519CofactorGroup.canonicalOutput 0 Ed25519.basePoint = 0 := by
    have hd0 : ed25519CofactorGroup.cofactorDlog 0 = 0 :=
      (ed25519CofactorGroup.existsUnique_cofactor_dlog 0).unique
        (ed25519CofactorGroup.cofactorDlog_spec 0) (by simp)
    simp [CofactorGroup.canonicalOutput, hd0]
  have hgame : ecvrfMaliciousWrongOutputGame ed25519CofactorGroup ι₀
      (pure ((0 : Ed25519Point), Ed25519.basePoint, Ed25519.basePoint, (), 0)) = PMF.pure true := by
    unfold ecvrfMaliciousWrongOutputGame
    simp [ProbOracleComp.runWith_query, memoize_of_none _ _ [] rfl,
      Probability.PMF.uniformOfFintype_unit, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      hcan0, Ed25519.ell25519_smul_basePoint, EdDSABUFF.basePoint_not_smallOrder]
  rw [hgame]
  apply NNReal.coe_injective
  simp [Game.coe_succProbability]

private example :
    let ι₀ : Unit ↪ ZMod ed25519CofactorGroup.q := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (ecvrfMaliciousUniquenessGame ed25519CofactorGroup ι₀
      (pure ((0 : Ed25519Point), Ed25519.basePoint,
        ((0 : Ed25519Point), (), 0), (Ed25519.basePoint, (), 0)))) = 1 := by
  intro ι₀
  have hmem : ∀ (q : ECVRFQuery ed25519CofactorGroup)
      (cache : List (ECVRFQuery ed25519CofactorGroup × Unit)),
      memoize (fun _ => PMF.uniformOfFintype Unit) q cache =
        match cache.lookup q with
        | some () => PMF.pure ((), cache)
        | none => PMF.pure ((), (q, ()) :: cache) := by
    intro q cache
    cases hlk : cache.lookup q with
    | some u =>
      cases u
      simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure]
    | none =>
      simp [memoize_of_none _ _ _ hlk, Probability.PMF.uniformOfFintype_unit,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hgame : ecvrfMaliciousUniquenessGame ed25519CofactorGroup ι₀
      (pure ((0 : Ed25519Point), Ed25519.basePoint,
        ((0 : Ed25519Point), (), 0), (Ed25519.basePoint, (), 0))) = PMF.pure true := by
    unfold ecvrfMaliciousUniquenessGame
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_query, PMF.pure_bind, hmem, List.lookup_nil,
      PMF.map_bind, PMF.pure_map]
    split <;> simp [Ed25519.ell25519_smul_basePoint, Ne.symm EdDSABUFF.basePoint_not_smallOrder]
  rw [hgame]
  apply NNReal.coe_injective
  simp [Game.coe_succProbability]

/-! ### 3. Certified Uniform Strict-PPT DDH Pseudorandomness (Reusing `DLEQVRF.Security`) -/

/-- Challenge input given to a word-level cofactor-cleared ECVRF pseudorandomness distinguisher:
group parameters `d`, encoded public key `pk`, encoded subgroup input `input`, raw proof point
`gamma`, cofactor-cleared VRF pre-output `cofactorOutput = h • gamma`, and Chaum–Pedersen proof
`proof`. -/
structure ECVRFChallenge (F : PrimeOrderGroupFamily) where
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  publicKey : List Bool
  /-- Encoded subgroup input `H`. -/
  input : List Bool
  /-- Encoded raw VRF point `Gamma`. -/
  gamma : List Bool
  /-- Encoded cofactor-cleared VRF pre-output `[h] • Gamma`. -/
  cofactorOutput : List Bool
  /-- Chaum–Pedersen DLEQ proof certifying `DLOG(B, pk) = DLOG(H, Gamma)`. -/
  proof : DLEQVRFProof

/-- Encoding of `ECVRFChallenge F`: framed tuple of `groupParameters`, `publicKey`, `input`,
`gamma`, `cofactorOutput`, and `encDLEQVRFProof proof`. -/
enc_structure encECVRFChallenge (F : PrimeOrderGroupFamily) : ECVRFChallenge F where
  groupParameters : F.encDesc, publicKey : encBits, input : encBits,
  gamma : encBits, cofactorOutput : encBits, proof : encDLEQVRFProof

/-- Map a `DLEQVRFChallenge F` to the corresponding cofactor-cleared `ECVRFChallenge F` by
computing `cofactorOutput = F.smul (d, h, ch.output)`. -/
@[expose] def dleqToECVRFChallenge (F : PrimeOrderGroupFamily) (h : ℕ)
    (ch : DLEQVRFChallenge F) : ECVRFChallenge F where
  groupParameters := ch.groupParameters
  publicKey := ch.publicKey
  input := ch.input
  gamma := ch.output
  cofactorOutput := F.smul (ch.groupParameters, h, ch.output)
  proof := ch.proof

/-- `dleqToECVRFChallenge F h` is computable in polynomial time. -/
theorem computableInPolyTime_dleqToECVRFChallenge (F : PrimeOrderGroupFamily) (h : ℕ) :
    ComputableInPolyTime (dleqToECVRFChallenge F h)
      (encDLEQVRFChallenge F) (encECVRFChallenge F) := by
  realize_ppt [dleqToECVRFChallenge]

/-- Polynomial-time word-level extension of `dleqToECVRFChallenge F h` via
`ComputableInPolyTime.exists_bits_extension`. -/
noncomputable def dleqToECVRFChallengeWord (F : PrimeOrderGroupFamily) (h : ℕ) :
    List Bool → List Bool :=
  Classical.choose (computableInPolyTime_dleqToECVRFChallenge F h).exists_bits_extension

/-- `dleqToECVRFChallengeWord F h` is computable in polynomial time on raw bit words. -/
theorem computableInPolyTime_dleqToECVRFChallengeWord (F : PrimeOrderGroupFamily) (h : ℕ) :
    ComputableInPolyTime (dleqToECVRFChallengeWord F h) encBits encBits :=
  (Classical.choose_spec (computableInPolyTime_dleqToECVRFChallenge F h).exists_bits_extension).1

/-- On every encoded `DLEQVRFChallenge F`, `dleqToECVRFChallengeWord F h` produces the exact
encoded cofactor-cleared `ECVRFChallenge F`. -/
@[scoped grind =] theorem dleqToECVRFChallengeWord_enc (F : PrimeOrderGroupFamily) (h : ℕ)
    (ch : DLEQVRFChallenge F) :
    dleqToECVRFChallengeWord F h (encDLEQVRFChallenge F ch) =
      encECVRFChallenge F (dleqToECVRFChallenge F h ch) :=
  (Classical.choose_spec (computableInPolyTime_dleqToECVRFChallenge F h).exists_bits_extension).2 ch

/-- Single-challenge, random-input, non-adaptive programmable-ROM real game for cofactor-cleared
word-level ECVRF over `F` with cofactor `h`. -/
@[expose] noncomputable def ecvrfRealWordGame (F : PrimeOrderGroupFamily) (h : ℕ)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let keyPair ← dleqVRFKeyGen F n d
    let inputExp ← F.sampleExp n d
    let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
    let (evalOut, cache) ←
      ((dleqVRFEval F chalLen n d keyPair.secretKey input).runState
        (dleqWordRO (chalLen n))).run []
    let challenge : ECVRFChallenge F :=
      { groupParameters := d, publicKey := keyPair.publicKey, input,
        gamma := evalOut.output,
        cofactorOutput := F.smul (d, h, evalOut.output),
        proof := evalOut.proof }
    let (guess, _) ←
      ((A n (encECVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run cache
    return guess

/-- Single-challenge, random-input, non-adaptive programmable-ROM ideal-random game for
cofactor-cleared word-level ECVRF over `F` with cofactor `h`: draws an independent random
pre-output `cofactorOutput = outputExp • g` via `F.sampleExp n d` (within statistical distance
`1 / 2 ^ n` of uniform on `F.Carrier d`, without multiplying by `h`), sets the simulated raw proof
point `gamma = (h⁻¹ * outputExp) • g` (satisfying `h • gamma = cofactorOutput` whenever
`Nat.Coprime h (F.order d)`), and simulates the Chaum-Pedersen proof. -/
@[expose] noncomputable def ecvrfRandomWordGame (F : PrimeOrderGroupFamily) (h : ℕ)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let keyPair ← dleqVRFKeyGen F n d
    let inputExp ← F.sampleExp n d
    let outputExp ← F.sampleExp n d
    let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
    let cofactorOutput := F.encode d ((outputExp : ZMod (F.order d)) • F.generator d)
    let gamma :=
      F.encode d (((h : ZMod (F.order d))⁻¹ * (outputExp : ZMod (F.order d))) • F.generator d)
    let cWord ← BitString.sampleList (chalLen n)
    let proof ← dleqVRFSimProof F n d keyPair.publicKey input gamma cWord
    let query := encDLEQHashQuery F
      { groupParameters := d, input, publicKey := keyPair.publicKey, output := gamma,
        commitBase := proof.commitBase, commitInput := proof.commitInput }
    let challenge : ECVRFChallenge F :=
      { groupParameters := d, publicKey := keyPair.publicKey, input,
        gamma, cofactorOutput, proof }
    let (guess, _) ←
      ((A n (encECVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
        [(query, cWord)]
    return guess

/-- Explicit uniform strict oracle-PPT reduction lifting any cofactor-cleared ECVRF word
distinguisher `A` to a `DLEQVRF` word distinguisher by applying `dleqToECVRFChallengeWord F h`. -/
noncomputable def ecvrfToDLEQVRF (F : PrimeOrderGroupFamily) (h : ℕ)
    (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n w => A n (dleqToECVRFChallengeWord F h w)

/-- Explicit uniform strict-PPT DDH reduction for cofactor-cleared ECVRF obtained by composing
`DLEQVRF.dleqVRFToDDH` with `ecvrfToDLEQVRF`. -/
noncomputable def ecvrfToDDH (F : PrimeOrderGroupFamily) (h : ℕ) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) : F.DDHDistinguisher :=
  dleqVRFToDDH F chalLen (ecvrfToDLEQVRF F h A)

/-- `ecvrfToDLEQVRF F h A` is uniform strict oracle-PPT whenever `A` is uniform strict
oracle-PPT. -/
theorem isOraclePPT_ecvrfToDLEQVRF {F : PrimeOrderGroupFamily} (h : ℕ)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ecvrfToDLEQVRF F h A) := by
  have hw := computableInPolyTime_dleqToECVRFChallengeWord F h
  exact (hA.on.preprocess (prepare := fun p : ℕ × List Bool =>
    (p.1, dleqToECVRFChallengeWord F h p.2)) (by realize_ppt)).isOraclePPT

/-- `ecvrfToDDH F h chalLen A` is uniform strict PPT whenever `chalLen` is unary-polytime and `A`
is uniform strict oracle-PPT. -/
theorem isPPT_ecvrfToDDH {F : PrimeOrderGroupFamily} (h : ℕ) {chalLen : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    (ecvrfToDDH F h chalLen A).IsPPT :=
  isPPT_dleqVRFToDDH hchal (isOraclePPT_ecvrfToDLEQVRF h hA)

/-- Exact game equality between `ecvrfRealWordGame` and `dleqVRFRealWordGame` on
`ecvrfToDLEQVRF`. -/
theorem ecvrfRealWordGame_eq_dleqVRFRealWordGame (F : PrimeOrderGroupFamily) (h : ℕ)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) :
    ecvrfRealWordGame F h setup chalLen A n =
      dleqVRFRealWordGame F setup chalLen (ecvrfToDLEQVRF F h A) n := by
  simp only [ecvrfRealWordGame, dleqVRFRealWordGame, ecvrfToDLEQVRF,
    dleqToECVRFChallengeWord_enc, dleqToECVRFChallenge]

private noncomputable def ecvrfSimBranch (F : PrimeOrderGroupFamily) (h : ℕ) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) (pk input : List Bool)
    (r : ZMod (F.order d)) : Game :=
  let gamma := F.encode d (r • F.generator d)
  ProbComp.eval (do
    let cWord ← BitString.sampleList (chalLen n)
    let proof ← dleqVRFSimProof F n d pk input gamma cWord
    let query := encDLEQHashQuery F
      { groupParameters := d, input, publicKey := pk, output := gamma,
        commitBase := proof.commitBase, commitInput := proof.commitInput }
    let challenge : ECVRFChallenge F :=
      { groupParameters := d, publicKey := pk, input,
        gamma, cofactorOutput := F.smul (d, h, gamma), proof }
    let (guess, _) ←
      ((A n (encECVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
        [(query, cWord)]
    return guess)

private theorem advantage_ecvrfRandomWordGame_dleqVRFRandomWordGame_le
    (F : PrimeOrderGroupFamily) (h : ℕ) {setup : ℕ → PMF F.Desc} (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ)
    (hcop : ∀ d ∈ (setup n).support, Nat.Coprime h (F.order d)) :
    Game.advantage (ecvrfRandomWordGame F h setup chalLen A n)
      (dleqVRFRandomWordGame F setup chalLen (ecvrfToDLEQVRF F h A) n) ≤ 2 / 2 ^ n := by
  refine Game.advantage_bind_le_of_support (setup n) _ _ fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hne : (h : ZMod (F.order d)) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime h (F.order d)).mpr (hcop d hd)).ne_zero
  have hsmul (u : ZMod (F.order d)) :
      F.encode d (u • F.generator d) =
        F.smul (d, h, F.encode d (((h : ZMod (F.order d))⁻¹ * u) • F.generator d)) := by
    rw [F.smul_encode, ← mul_smul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun keyPair => ?_
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun inputExp => ?_
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  let k := ecvrfSimBranch F h chalLen A n d keyPair.publicKey
    (F.encode d ((inputExp : ZMod (F.order d)) • F.generator d))
  have h1 := F.advantage_bind_sampleExp_le n d fun u => k ((h : ZMod (F.order d))⁻¹ * u)
  have h2 := F.advantage_bind_sampleExp_le n d k
  have hunif : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
      k ((h : ZMod (F.order d))⁻¹ * u)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind k := by
    relabel_uniform (Equiv.mulLeft₀ (h : ZMod (F.order d))⁻¹ (inv_ne_zero hne))
  have hbound : Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun u =>
        k ((h : ZMod (F.order d))⁻¹ * (u : ZMod (F.order d))))
      ((ProbComp.eval (F.sampleExp n d)).bind fun r => k (r : ZMod (F.order d))) ≤
      2 / 2 ^ n := by
    refine (Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) _).trans ?_
    rw [hunif] at h1
    rw [Game.advantage_comm] at h2
    exact (add_le_add h1 h2).trans_eq (by rw [← add_div, one_add_one_eq_two])
  convert hbound using 2
  · exact congrArg (PMF.bind _) (funext fun u => by
      dsimp only [k, ecvrfSimBranch]
      rw [hsmul (u : ZMod (F.order d))])
  · exact congrArg (PMF.bind _) (funext fun r => by
      simp only [k, ecvrfSimBranch, ecvrfToDLEQVRF, dleqToECVRFChallengeWord_enc,
        dleqToECVRFChallenge])

/-- **Concrete single-challenge, random-input, non-adaptive programmable-ROM ECVRF pseudorandomness
bound under DDH**: whenever `Nat.Coprime h (F.order d)` holds on `(setup n).support`, for every
`OracleDistinguisher` `A`, its advantage between `ecvrfRealWordGame` and `ecvrfRandomWordGame` is
at most the DDH advantage of the certified reduction `ecvrfToDDH F h chalLen A` plus `9 / 2 ^ n`. -/
theorem advantage_ecvrfRealWordGame_randomWordGame_le (F : PrimeOrderGroupFamily) (h : ℕ)
    {setup : ℕ → PMF F.Desc} (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ)
    (hcop : ∀ d ∈ (setup n).support, Nat.Coprime h (F.order d)) :
    Game.advantage (ecvrfRealWordGame F h setup chalLen A n)
      (ecvrfRandomWordGame F h setup chalLen A n) ≤
    Game.advantage (F.ddhRealGame setup (ecvrfToDDH F h chalLen A) n)
      (F.ddhRandomGame setup (ecvrfToDDH F h chalLen A) n) + 9 / 2 ^ n := by
  have hreal : Game.advantage (ecvrfRealWordGame F h setup chalLen A n)
      (dleqVRFRandomWordGame F setup chalLen (ecvrfToDLEQVRF F h A) n) ≤
      Game.advantage (F.ddhRealGame setup (ecvrfToDDH F h chalLen A) n)
        (F.ddhRandomGame setup (ecvrfToDDH F h chalLen A) n) + 7 / 2 ^ n := by
    rw [ecvrfRealWordGame_eq_dleqVRFRealWordGame]
    exact advantage_dleqVRFRealWordGame_randomWordGame_le F setup chalLen (ecvrfToDLEQVRF F h A) n
  have hrand := advantage_ecvrfRandomWordGame_dleqVRFRandomWordGame_le F h chalLen A n hcop
  rw [Game.advantage_comm] at hrand
  refine (Game.advantage_triangle _
    (dleqVRFRandomWordGame F setup chalLen (ecvrfToDLEQVRF F h A) n) _).trans ?_
  calc _ ≤ (Game.advantage (F.ddhRealGame setup (ecvrfToDDH F h chalLen A) n)
          (F.ddhRandomGame setup (ecvrfToDDH F h chalLen A) n) + 7 / 2 ^ n) + 2 / 2 ^ n :=
        add_le_add hreal hrand
    _ = Game.advantage (F.ddhRealGame setup (ecvrfToDDH F h chalLen A) n)
          (F.ddhRandomGame setup (ecvrfToDDH F h chalLen A) n) + 9 / 2 ^ n := by
        rw [add_assoc, ← add_div]
        norm_num

/-- **Uniformity of the Cofactor-Cleared Random Pre-Output**: whenever `Nat.Coprime h (F.order d)`,
cofactor clearing `h • ·` is a bijection on `ZMod (F.order d)`, so `h • (r • g)` for uniform
`r : ZMod (F.order d)` has the exact same distribution as uniform `r' • g`. -/
theorem cofactor_smul_uniform_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (h : ℕ)
    (hcop : Nat.Coprime h (F.order d)) :
    (PMF.uniformOfFintype (ZMod (F.order d))).map
        (fun r => (h : ZMod (F.order d)) • (r • F.generator d)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map (fun r => r • F.generator d) := by
  have hunit : IsUnit (h : ZMod (F.order d)) := (ZMod.isUnit_iff_coprime h (F.order d)).mpr hcop
  let e : ZMod (F.order d) ≃ ZMod (F.order d) := Equiv.mulLeft₀ (h : ZMod (F.order d))
    (by
      intro hz
      have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
      have : Nontrivial (ZMod (F.order d)) := ZMod.nontrivial_iff.mpr (F.prime_order d).ne_one
      exact hunit.ne_zero hz)
  have hrelabel :
      (PMF.uniformOfFintype (ZMod (F.order d))).map (fun r => e r • F.generator d) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map (fun r => r • F.generator d) := by
    change (PMF.uniformOfFintype (ZMod (F.order d))).map ((fun r => r • F.generator d) ∘ e) = _
    rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv]
  simpa only [e, Equiv.mulLeft₀_apply, mul_smul] using hrelabel

/-- **Single-challenge, random-input, non-adaptive programmable-ROM ECVRF pseudorandomness under
DDH** (scoped identically to `DLEQVRF.dleqVRFWord_singleChallenge_pseudorandom_of_ddh`: single
random group input with no evaluation oracle on other inputs, no pre-challenge random-oracle
queries, and no input-to-group hash): whenever `Nat.Coprime h (F.order d)` holds across `(setup n)`,
`F.DDH setup` holds, and `chalLen` is unary-polytime, every uniform strict oracle-PPT distinguisher
`A` has negligible advantage between `ecvrfRealWordGame F h` and `ecvrfRandomWordGame F h`. -/
theorem ecvrfWord_singleChallenge_pseudorandom_of_ddh {F : PrimeOrderGroupFamily} (h : ℕ)
    {setup : ℕ → PMF F.Desc} {chalLen : ℕ → ℕ}
    (hcop : ∀ n, ∀ d ∈ (setup n).support, Nat.Coprime h (F.order d))
    (hDDH : F.DDH setup) (hchal : ComputableInPolyTime chalLen encUnary encUnary) :
    Game.Indistinguishable (ecvrfRealWordGame F h setup chalLen)
      (ecvrfRandomWordGame F h setup chalLen) (IsOraclePPT encBool) := by
  intro A hA
  have hddh := hDDH _ (isPPT_ecvrfToDDH h hchal hA)
  negligible using fun n =>
    advantage_ecvrfRealWordGame_randomWordGame_le F h chalLen A n (hcop n)

-- Checked inline positive and boundary witnesses for cofactor coprimality:
-- (1) at `h = 1`, `Nat.Coprime 1 (F.order d)` holds unconditionally for every setup law;
-- (2) whenever `F.order d ∣ h` (`h = k * F.order d`, e.g. `h = 0`), cofactor clearing collapses
--     every pre-output identically to `F.encode d 0` (the full `IsOraclePPT` refutation of
--     `Game.Indistinguishable` at `h = 0` is checked in `EdDSABUFFECVRFHMAC.lean`).
private example {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    Game.Indistinguishable (ecvrfRealWordGame F 1 setup id)
      (ecvrfRandomWordGame F 1 setup id) (IsOraclePPT encBool) :=
  ecvrfWord_singleChallenge_pseudorandom_of_ddh 1 (fun _ _ _ => Nat.coprime_one_left _)
    hDDH (by fun_prop)

private example (F : PrimeOrderGroupFamily) (d : F.Desc) (x : F.Carrier d) (k : ℕ) :
    F.smul (d, k * F.order d, F.encode d x) = F.encode d 0 := by
  rw [F.smul_encode]
  simp only [Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_smul]

end Cslib.Crypto.Protocols.ECVRF
