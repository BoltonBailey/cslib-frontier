/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CocksIBE
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Sampling and Jacobi-Mask Hiding for Single-Identity Cocks Quadratic-Residuosity Encryption

Probabilistic mask sampling, unit-squaring laws, and exact QNR-branch hiding lemmas supporting the
single-identity public-key IND-CPA security proof for Clifford Cocks' quadratic-residuosity
encryption scheme (*An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA
International Conference on Cryptography and Coding, 2001), as intermediate infrastructure toward
full Cocks IBE tracked in `#5293`:

* **Target Jacobi-sign unit sets (`expectedSign`, `jacobiSignSet`)**: maps `m : Bool` to `+1`
  (`false`) or `-1` (`true`) and partitions `(ZMod (d.p * d.q))ˣ` into equal halves
  `jacobiPosSet d.p d.q` and `jacobiNegSet d.p d.q` of size `(d.p - 1) * (d.q - 1) / 2`
  (`two_mul_card_jacobiSignSet`).
* **Capped strict-PPT Jacobi-sign sampler (`isJacobiSign`, `sampleJacobiSign`)**: draws
  `6 * (n + 1)` independent `(encNat N).length`-bit fair-coin blocks via `natPredRejectionSpec`,
  accepting residues `t < N` with `jacobiSym (t : ℤ) N = expectedSign m` and returning `1` on
  exhaustion. Each trial accepts with probability at least `1 / 8`, so `sampleJacobiSign` is
  uniform strict PPT (`isPPTOn_sampleJacobiSign`) and within `1 / 2 ^ (n + 1)` statistical distance
  (`CloseTo`) of the exact uniform law on `jacobiSignSet d.p d.q m` (`closeTo_sampleJacobiSign`).
* **Blum signed-squaring key law (`uniform_bool_quadResidueSet_eq_jacobiPosSet`,
  `uniform_bool_signedSq_eq_jacobiPosSet`)**: on any Blum modulus `d`, pairing a fair sign flip
  with a uniform quadratic residue gives the uniform law on `jacobiPosSet d.p d.q`, and drawing a
  fair sign flip `usePos` with a uniform unit `r` makes `if usePos then r ^ 2 else -(r ^ 2)`
  uniform on `jacobiPosSet d.p d.q`.
* **Exact QNR-branch hiding (`idealEncryptBit`, `idealEncryptPair`,
  `idealEncryptBit_eq_of_mem_positiveNonresidues`)**: when `a ∈ positiveNonresidues d.p d.q`
  (`QNR_N^{+1}`), `a` is nonsquare modulo both `d.p` and `d.q`. The CRT involution
  `t ↦ (a_p * t_p⁻¹, t_q)` maps `jacobiPosSet` bijectively onto `jacobiNegSet` while preserving
  `encryptBit a.val t = t + a * t⁻¹` identically, so
  `idealEncryptBit d a.val m₁ = idealEncryptBit d a.val m₂` for all `m₁ m₂ : Bool` with zero
  statistical distance.

## Main definitions

* `Cslib.Crypto.CocksIBE.expectedSign`, `Cslib.Crypto.CocksIBE.jacobiSignSet`: target Jacobi sign
  (`+1` for `false`, `-1` for `true`) and corresponding half of `(ZMod (p * q))ˣ`.
* `Cslib.Crypto.CocksIBE.isJacobiSign`, `Cslib.Crypto.CocksIBE.sampleJacobiSign`: acceptance
  predicate and `6 * (n + 1)`-trial capped strict-PPT Jacobi-sign rejection sampler.
* `Cslib.Crypto.CocksIBE.idealEncryptBit`, `Cslib.Crypto.CocksIBE.idealEncryptPair`: idealized
  single-branch and dual-branch Cocks ciphertext laws.

## Main results

* `Cslib.Crypto.CocksIBE.mem_jacobiSignSet_iff`,
  `Cslib.Crypto.CocksIBE.two_mul_card_jacobiSignSet`: membership characterization and exact
  half-totient cardinality of `jacobiSignSet d.p d.q m`.
* `Cslib.Crypto.CocksIBE.isPPTOn_sampleJacobiSign`,
  `Cslib.Crypto.CocksIBE.closeTo_sampleJacobiSign`: uniform strict-PPT certificate and `CloseTo`
  statistical-distance bound for Jacobi-sign sampling.
* `Cslib.Crypto.CocksIBE.uniform_bool_quadResidueSet_eq_jacobiPosSet`,
  `Cslib.Crypto.CocksIBE.uniform_bool_signedSq_eq_jacobiPosSet`: exact Blum signed-squaring
  uniformity laws on `jacobiPosSet`.
* `Cslib.Crypto.CocksIBE.idealEncryptBit_eq_of_mem_positiveNonresidues`: exact QNR-branch hiding.

## References

* Clifford Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*,
  IMA International Conference on Cryptography and Coding, 2001.
* [D. Boneh, C. Gentry, M. Hamburg, *Space-Efficient Identity Based Encryption Without
  Pairings*][BonehGentryHamburg2007], Section 2.1 (Quadratic residuosity background).
-/

public section

namespace Cslib.Crypto.CocksIBE

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

private instance (d : ModulusDesc) : NeZero (d.p * d.q) :=
  ⟨Nat.mul_ne_zero d.prime_p.ne_zero d.prime_q.ne_zero⟩

/-! ### Target Jacobi-sign unit sets and cardinality -/

/-- Target Jacobi symbol for a plaintext bit `m`: `+1` for `false` and `-1` for `true`. -/
@[expose] def expectedSign (m : Bool) : ℤ :=
  if m then -1 else 1

/-- Units modulo `p * q` matching `expectedSign m`: `jacobiPosSet p q` for `false` and
`jacobiNegSet p q` for `true`. -/
@[expose] def jacobiSignSet (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (m : Bool) :
    Finset (ZMod (p * q))ˣ :=
  if m then jacobiNegSet p q else jacobiPosSet p q

/-- A unit `u : (ZMod (p * q))ˣ` belongs to `jacobiSignSet p q m` iff its Jacobi symbol equals
`expectedSign m`. -/
theorem mem_jacobiSignSet_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (m : Bool)
    (u : (ZMod (p * q))ˣ) :
    u ∈ jacobiSignSet p q m ↔ jacobiSym (u.val.val : ℤ) (p * q) = expectedSign m := by
  cases m <;>
    simp [jacobiSignSet, expectedSign, jacobiPosSet, jacobiNegSet, jacobiSymbol_eq_jacobiSym]

private theorem jacobiSymbol_mul (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (u v : (ZMod (p * q))ˣ) :
    jacobiSymbol p q (u * v) = jacobiSymbol p q u * jacobiSymbol p q v := by
  rw [jacobiSymbol_eq_jacobiSym, jacobiSymbol_eq_jacobiSym, jacobiSymbol_eq_jacobiSym,
    Units.val_mul, ZMod.val_mul]
  push_cast
  rw [← Nat.cast_mul p q, ← jacobiSym.mod_left, jacobiSym.mul_left]

/-- Every `jacobiSignSet d.p d.q m` is nonempty for `d : ModulusDesc`. -/
noncomputable instance (d : ModulusDesc) (m : Bool) : Nonempty (jacobiSignSet d.p d.q m) := by
  cases m
  · exact (inferInstance : Nonempty (jacobiPosSet d.p d.q))
  · exact (inferInstance : Nonempty (jacobiNegSet d.p d.q))

/-- Exactly half of the units modulo `d.p * d.q` lie in `jacobiSignSet d.p d.q m`. -/
theorem two_mul_card_jacobiSignSet (d : ModulusDesc) (m : Bool) :
    2 * (jacobiSignSet d.p d.q m).card = (d.p - 1) * (d.q - 1) := by
  obtain ⟨⟨η, hηmem⟩⟩ := (inferInstance : Nonempty (jacobiNegSet d.p d.q))
  have hη : jacobiSymbol d.p d.q η = -1 := (Finset.mem_filter.mp hηmem).2
  have hcard_eq : (jacobiPosSet d.p d.q).card = (jacobiNegSet d.p d.q).card :=
    Finset.card_bijective (fun u => η * u) (Equiv.mulLeft η).bijective fun u => by
      simp only [jacobiPosSet, jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and,
        jacobiSymbol_mul, hη]
      constructor <;> intro h <;> linarith
  have hsum : (jacobiPosSet d.p d.q).card + (jacobiNegSet d.p d.q).card =
      Fintype.card (ZMod (d.p * d.q))ˣ := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun u : (ZMod (d.p * d.q))ˣ => jacobiSymbol d.p d.q u = 1)
    have hneg_eq : Finset.univ.filter
        (fun u : (ZMod (d.p * d.q))ˣ => ¬ jacobiSymbol d.p d.q u = 1) =
        jacobiNegSet d.p d.q := by
      ext u
      simp only [jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases jacobiSymbol_cases d.p d.q u with h | h <;> simp [h]
    rw [Finset.card_univ, hneg_eq] at hsplit
    exact hsplit
  have htot : Fintype.card (ZMod (d.p * d.q))ˣ = (d.p - 1) * (d.q - 1) := by
    have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    rw [ZMod.card_units_eq_totient, Nat.totient_mul hcop, Nat.totient_prime d.prime_p,
      Nat.totient_prime d.prime_q]
  cases m <;> simp only [jacobiSignSet, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ### Strict-PPT block-rejection sampler for target Jacobi-sign units -/

/-- Acceptance test modulo `N` for target Jacobi symbol `expectedSign m` on residue `t < N`. -/
@[expose] def isJacobiSign (N : ℕ) (m : Bool) (t : ℕ) : Bool :=
  decide (t < N) && decide (jacobiSym (t : ℤ) N = expectedSign m)

/-- Capped strict-PPT sampler for a unit modulo `N` with Jacobi symbol `expectedSign m`: run
`6 * (n + 1)` fair-coin blocks of `natPredRejectionSpec (encNat N).length (isJacobiSign N m)`,
falling back to `1` if all trials reject. -/
@[expose] noncomputable def sampleJacobiSign (m : Bool) (n N : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped
    (natPredRejectionSpec (encNat N).length (isJacobiSign N m)) 1 (6 * (n + 1))

private theorem computableInPolyTime_isJacobiSign {α : Type} {input : α ↪ List Bool}
    {N t : α → ℕ} {m : α → Bool}
    (hN : ComputableInPolyTime N input encNat)
    (hm : ComputableInPolyTime m input encBool)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x => isJacobiSign (N x) (m x) (t x)) input encBool := by
  have _ : ComputableInPolyTime (fun x => expectedSign (m x)) input encIntBin :=
    hm.ite (.const (-1 : ℤ)) (.const 1)
  have _ : ComputableInPolyTime (fun x => jacobiSym (t x : ℤ) (N x)) input encIntBin :=
    ComputableInPolyTime.binary_jacobiSym' ht hN
  realize_ppt [isJacobiSign]

attribute [local fun_prop] computableInPolyTime_isJacobiSign

/-- `sampleJacobiSign` is uniformly strict PPT for a Boolean sign bit, unary security parameter,
and binary modulus. -/
@[program_certificate]
theorem isPPTOn_sampleJacobiSign {α : Type} {input : α ↪ List Bool}
    {m : α → Bool} {n N : α → ℕ}
    (hm : ComputableInPolyTime m input encBool)
    (hn : ComputableInPolyTime n input encUnary)
    (hN : ComputableInPolyTime N input encNat) :
    IsPPTOn input encNat (fun x => sampleJacobiSign (m x) (n x) (N x)) := by
  refine isPPTOn_sampleBlockCapped (by realize_ppt) (by realize_ppt [natPredRejectionSpec]) ?_
    (.const 1)
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)

private theorem coprime_of_isJacobiSign (d : ModulusDesc) {m : Bool} {t : ℕ}
    (ht : isJacobiSign (d.p * d.q) m t = true) :
    t.Coprime (d.p * d.q) ∧ t < d.p * d.q := by
  simp only [isJacobiSign, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hne0 : jacobiSym (t : ℤ) (d.p * d.q) ≠ 0 := by
    rw [ht.2]; cases m <;> decide
  rw [jacobiSym.mul_right' _ d.prime_p.ne_zero d.prime_q.ne_zero,
    ← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym] at hne0
  have hnotp : ¬ d.p ∣ t := by
    intro hdvd
    apply hne0
    rw [(legendreSym.eq_zero_iff d.p _).mpr
      (by exact_mod_cast (ZMod.natCast_eq_zero_iff t d.p).mpr hdvd), zero_mul]
  have hnotq : ¬ d.q ∣ t := by
    intro hdvd
    apply hne0
    rw [(legendreSym.eq_zero_iff d.q _).mpr
      (by exact_mod_cast (ZMod.natCast_eq_zero_iff t d.q).mpr hdvd), mul_zero]
  exact ⟨Nat.Coprime.mul_right (d.prime_p.coprime_iff_not_dvd.mpr hnotp).symm
    (d.prime_q.coprime_iff_not_dvd.mpr hnotq).symm, ht.1⟩

private theorem isJacobiSign_eq_true_iff (d : ModulusDesc) (m : Bool) (t : ℕ) :
    isJacobiSign (d.p * d.q) m t = true ↔ ∃ u ∈ jacobiSignSet d.p d.q m, u.val.val = t := by
  constructor
  · intro ht
    obtain ⟨hcop, hlt⟩ := coprime_of_isJacobiSign d ht
    let u : (ZMod (d.p * d.q))ˣ := ZMod.unitOfCoprime t hcop
    have hu_val : u.val.val = t := by
      have hcoe : (u : ZMod (d.p * d.q)) = t := ZMod.coe_unitOfCoprime t hcop
      rw [hcoe, ZMod.val_natCast_of_lt hlt]
    refine ⟨u, (mem_jacobiSignSet_iff d.p d.q m u).mpr ?_, hu_val⟩
    rw [hu_val]
    exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp ht).2
  · rintro ⟨u, hu, rfl⟩
    simp only [isJacobiSign, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨u.val.val_lt, (mem_jacobiSignSet_iff d.p d.q m u).mp hu⟩

private theorem jacobiSignSet_injOn (d : ModulusDesc) (m : Bool) :
    Set.InjOn (fun u : (ZMod (d.p * d.q))ˣ => u.val.val) (jacobiSignSet d.p d.q m) := by
  intro u _ v _ huv; dsimp only at huv; ext
  rw [← ZMod.natCast_zmod_val u.val, ← ZMod.natCast_zmod_val v.val, huv]

private theorem jacobiSignSet_lt_two_pow (d : ModulusDesc) (m : Bool) :
    ∀ u ∈ jacobiSignSet d.p d.q m, u.val.val < 2 ^ (encNat (d.p * d.q)).length := fun u _ => by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact lt_trans u.val.val_lt (Nat.lt_size_self (d.p * d.q))

private theorem rejectProb_jacobiRejectionSpec_le (d : ModulusDesc) (m : Bool) :
    (natPredRejectionSpec (encNat (d.p * d.q)).length (isJacobiSign (d.p * d.q) m)).rejectProb ≤
      ((7 / 8 : ℝ≥0) : ℝ≥0∞) := by
  have hp2 := d.two_lt_p
  have hq2 := d.two_lt_q
  have hne := d.ne_pq
  have hp_odd := Nat.odd_iff.mp (d.prime_p.odd_of_ne_two (by omega))
  have hq_odd := Nat.odd_iff.mp (d.prime_q.odd_of_ne_two (by omega))
  have h15 : 2 * ((d.p - 1) * (d.q - 1)) ≥ d.p * d.q := by
    have hp1 : 1 ≤ d.p := by omega
    have hq1 : 1 ≤ d.q := by omega
    have hcase : 5 ≤ d.p ∨ 5 ≤ d.q := by omega
    zify [hp1, hq1]
    rcases hcase with hp5 | hq5 <;> nlinarith
  have hfourN : d.p * d.q ≤ 4 * (jacobiSignSet d.p d.q m).card := by
    have := two_mul_card_jacobiSignSet d m
    omega
  have hsize : 1 ≤ (d.p * d.q).size := Nat.lt_size.mpr (by have := d.one_lt_mul; omega)
  have hpow_le : 2 ^ ((d.p * d.q).size - 1) ≤ d.p * d.q :=
    Nat.lt_size.mp (by omega : (d.p * d.q).size - 1 < (d.p * d.q).size)
  have height : 2 ^ (encNat (d.p * d.q)).length ≤ 8 * (jacobiSignSet d.p d.q m).card := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hsplit : 2 ^ (d.p * d.q).size = 2 * 2 ^ ((d.p * d.q).size - 1) := by
      conv_lhs => rw [show (d.p * d.q).size = ((d.p * d.q).size - 1) + 1 by omega, pow_succ']
    omega
  simpa using rejectProb_natPredRejectionSpec_le (jacobiSignSet_injOn d m)
    (jacobiSignSet_lt_two_pow d m) (isJacobiSign_eq_true_iff d m) (k := 8) (by norm_num) height

/-- `sampleJacobiSign m n (d.p * d.q)` lies within `1 / 2 ^ (n + 1)` statistical distance
(`CloseTo`) of the exact uniform distribution on `jacobiSignSet d.p d.q m`. -/
theorem closeTo_sampleJacobiSign (d : ModulusDesc) (m : Bool) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleJacobiSign m n (d.p * d.q)))
      ((PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun u => u.val.val.val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hsix : ((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ 6 ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  have hpow :
      (natPredRejectionSpec (encNat (d.p * d.q)).length
        (isJacobiSign (d.p * d.q) m)).rejectProb ^ (6 * (n + 1)) ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    calc
      _ ≤ ((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ (6 * (n + 1)) :=
          pow_le_pow_left (rejectProb_jacobiRejectionSpec_le d m) _
      _ = (((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ 6) ^ (n + 1) := pow_mul _ 6 (n + 1)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left hsix (n + 1)
      _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_pow, one_div_pow]
  rw [sampleJacobiSign, ProbComp.eval_sampleBlockCapped]
  exact ((natPredRejectionSpec (encNat (d.p * d.q)).length
    (isJacobiSign (d.p * d.q) m)).closeTo_runCapped
    (singleLaw_natPredRejectionSpec_eq_mul (jacobiSignSet_injOn d m)
      (jacobiSignSet_lt_two_pow d m) (isJacobiSign_eq_true_iff d m))
    1 (6 * (n + 1))).mono hpow

/-! ### Blum signed-squaring key law -/

private theorem signedQuadResidue_mem_jacobiPosSet (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q)
    (usePos : Bool) {y : (ZMod (d.p * d.q))ˣ} (hy : y ∈ quadResidueSet d.p d.q) :
    (if usePos then y else -y) ∈ jacobiPosSet d.p d.q := by
  cases usePos
  · have hnr := neg_mem_positiveNonresidues_of_mem_quadResidueSet d.p d.q hblum hy
    have hsub := (Finset.mem_filter.mp hnr).2.2
    simpa only [Bool.false_eq_true, ↓reduceIte, jacobiPosSet, Finset.mem_filter,
      Finset.mem_univ, true_and] using hsub
  · simpa only [↓reduceIte] using quadResidueSet_subset_jacobiPosSet d.p d.q hy

open Classical in
private noncomputable def signedQuadResidueEquiv (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q) :
    Bool × quadResidueSet d.p d.q ≃ jacobiPosSet d.p d.q where
  toFun p := ⟨if p.1 then p.2.val else -p.2.val,
    signedQuadResidue_mem_jacobiPosSet d hblum p.1 p.2.property⟩
  invFun a :=
    if ha : a.val ∈ quadResidueSet d.p d.q then (true, ⟨a.val, ha⟩)
    else
      have hnr : a.val ∈ positiveNonresidues d.p d.q :=
        (Finset.mem_union.mp
          ((jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ a.property)).resolve_left ha
      (false, ⟨-a.val, neg_mem_quadResidueSet_of_mem_positiveNonresidues d.p d.q hblum hnr⟩)
  left_inv := fun ⟨b, ⟨y, hy⟩⟩ => by
    cases b
    · have hnot : -y ∉ quadResidueSet d.p d.q :=
        Finset.disjoint_right.mp (jacobiPosSet_eq_disjoint_union d.p d.q).2
          (neg_mem_positiveNonresidues_of_mem_quadResidueSet d.p d.q hblum hy)
      simp only [Bool.false_eq_true, ↓reduceIte, dite_false, hnot, neg_neg]
    · simp only [↓reduceIte, hy, dite_true]
  right_inv := fun ⟨a, _⟩ => by
    by_cases hqr : a ∈ quadResidueSet d.p d.q
    · simp only [hqr, ↓reduceDIte, ↓reduceIte]
    · simp only [hqr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, neg_neg]

/-- Over any Blum modulus `d`, sampling a fair sign bit `usePos` and a uniform quadratic residue
`y ∈ quadResidueSet d.p d.q` makes `if usePos then y.val else -y.val` exactly uniform on
`jacobiPosSet d.p d.q`. -/
theorem uniform_bool_quadResidueSet_eq_jacobiPosSet (d : ModulusDesc)
    (hblum : IsBlumModulus d.p d.q) :
    ((PMF.uniformOfFintype Bool).bind fun usePos =>
      (PMF.uniformOfFintype (quadResidueSet d.p d.q)).map fun y =>
        if usePos then y.val else -y.val) =
      (PMF.uniformOfFintype (jacobiPosSet d.p d.q)).map Subtype.val := by
  rw [Probability.PMF.uniformOfFintype_bind_map
    (f := fun (usePos : Bool) (y : quadResidueSet d.p d.q) => if usePos then y.val else -y.val)]
  relabel_uniform (signedQuadResidueEquiv d hblum) with p

/-- Over any Blum modulus `d`, sampling a fair sign bit `usePos` and a uniform unit `r` makes
`if usePos then r ^ 2 else -(r ^ 2)` exactly uniform on `jacobiPosSet d.p d.q`. -/
theorem uniform_bool_signedSq_eq_jacobiPosSet (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q) :
    ((PMF.uniformOfFintype Bool).bind fun usePos =>
      (PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun r =>
        if usePos then r ^ 2 else -(r ^ 2)) =
      (PMF.uniformOfFintype (jacobiPosSet d.p d.q)).map Subtype.val := by
  rw [← uniform_bool_quadResidueSet_eq_jacobiPosSet d hblum]
  congr 1; funext usePos
  rw [show (fun r : (ZMod (d.p * d.q))ˣ => if usePos then r ^ 2 else -(r ^ 2)) =
      (fun y => if usePos then y else -y) ∘ (fun r => r ^ 2) from rfl,
    ← PMF.map_comp, uniform_units_map_sq d.p d.q,
    ← Probability.PMF.uniformOfFintype_finset_map_val (quadResidueSet d.p d.q), PMF.map_comp]
  rfl

/-! ### Ideal encryption and exact QNR-branch hiding -/

/-- Idealized single-branch Cocks ciphertext law modulo `d.p * d.q`: sample `t` uniformly from
`jacobiSignSet d.p d.q m` and return `encryptBit a t.val`. -/
@[expose] noncomputable def idealEncryptBit (d : ModulusDesc) (a : ZMod (d.p * d.q))
    (m : Bool) : PMF (ZMod (d.p * d.q)) :=
  (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun t => encryptBit a t.val

/-- Idealized dual-branch Cocks ciphertext law modulo `d.p * d.q`: independent draws of
`idealEncryptBit d a m` and `idealEncryptBit d (-a) m`. -/
@[expose] noncomputable def idealEncryptPair (d : ModulusDesc) (a : ZMod (d.p * d.q))
    (m : Bool) : PMF (ZMod (d.p * d.q) × ZMod (d.p * d.q)) := do
  let c₁ ← idealEncryptBit d a m
  let c₂ ← idealEncryptBit d (-a) m
  pure (c₁, c₂)

private theorem jacobiSymbol_qnr_crt_swap (d : ModulusDesc) {a : (ZMod (d.p * d.q))ˣ}
    (ha : a ∈ positiveNonresidues d.p d.q) (t : (ZMod (d.p * d.q))ˣ) :
    let hcop := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    let e := ZMod.unitsChineseRemainder hcop
    jacobiSymbol d.p d.q (e.symm ((e a).1 * (e t).1⁻¹, (e t).2)) =
      -jacobiSymbol d.p d.q t := by
  intro hcop e
  have hacrt := (mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
    d.two_lt_p d.two_lt_q a).mp ha
  let η : (ZMod (d.p * d.q))ˣ := e.symm ((e a).1, 1)
  have hηcrt : ZMod.unitsChineseRemainder hcop η = ((e a).1, 1) := e.apply_symm_apply _
  have hη : jacobiSymbol d.p d.q η = -1 := by
    rcases jacobiSymbol_cases d.p d.q η with h1 | hm1
    · exfalso
      have hpos : η ∈ jacobiPosSet d.p d.q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rcases Finset.mem_union.mp ((jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ hpos) with hqr | hnr
      · have hsq := (ZMod.isSquare_iff_unitsChineseRemainder hcop η).mp (Finset.mem_filter.mp hqr).2
        rw [hηcrt] at hsq
        exact hacrt.1 hsq.1
      · have hnsq := (mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
          d.two_lt_p d.two_lt_q η).mp hnr
        rw [hηcrt] at hnsq
        exact hnsq.2 IsSquare.one
    · exact hm1
  let t' : (ZMod (d.p * d.q))ˣ := e.symm ((e a).1 * (e t).1⁻¹, (e t).2)
  let s : (ZMod (d.p * d.q))ˣ := e.symm (1, (e t).2)
  have hmul : t' * t = η * (s * s) := e.injective <| by
    simp only [map_mul, t', η, s, e.apply_symm_apply]
    exact Prod.ext (by simp) (by simp)
  have hjac : jacobiSymbol d.p d.q t' * jacobiSymbol d.p d.q t = -1 := by
    rw [← jacobiSymbol_mul, hmul, jacobiSymbol_mul, hη,
      jacobiSymbol_eq_one_of_isSquare d.p d.q ⟨s, rfl⟩, mul_one]
  change jacobiSymbol d.p d.q t' = -jacobiSymbol d.p d.q t
  rcases jacobiSymbol_cases d.p d.q t' with h1 | h1 <;>
    rcases jacobiSymbol_cases d.p d.q t with h2 | h2 <;>
    simp [h1, h2] at hjac ⊢

private theorem encryptBit_qnr_crt_swap (d : ModulusDesc) (a t : (ZMod (d.p * d.q))ˣ) :
    let hcop := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    let e := ZMod.unitsChineseRemainder hcop
    encryptBit (a : ZMod (d.p * d.q)) (e.symm ((e a).1 * (e t).1⁻¹, (e t).2)) =
      encryptBit (a : ZMod (d.p * d.q)) t := by
  intro hcop e
  let t' : (ZMod (d.p * d.q))ˣ := e.symm ((e a).1 * (e t).1⁻¹, (e t).2)
  have ht'_crt : e t' = ((e a).1 * (e t).1⁻¹, (e t).2) := e.apply_symm_apply _
  apply (ZMod.chineseRemainder hcop).injective
  simp only [encryptBit, map_add, map_mul]
  have hfst (u : (ZMod (d.p * d.q))ˣ) :
      ((ZMod.chineseRemainder hcop) (u : ZMod (d.p * d.q))).1 = ((e u).1 : ZMod d.p) :=
    (ZMod.coe_unitsChineseRemainder_fst hcop u).symm
  have hsnd (u : (ZMod (d.p * d.q))ˣ) :
      ((ZMod.chineseRemainder hcop) (u : ZMod (d.p * d.q))).2 = ((e u).2 : ZMod d.q) :=
    (ZMod.coe_unitsChineseRemainder_snd hcop u).symm
  have hcancel : ((e a).1 : ZMod d.p) * ((e a).1⁻¹ : (ZMod d.p)ˣ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext
  · simp only [Prod.fst_add, Prod.fst_mul, hfst]
    rw [ht'_crt, show ((e t'⁻¹).1 : (ZMod d.p)ˣ) = (e t').1⁻¹ from congrArg Prod.fst (map_inv e t'),
      ht'_crt, show ((e t⁻¹).1 : (ZMod d.p)ˣ) = (e t).1⁻¹ from congrArg Prod.fst (map_inv e t)]
    simp only [mul_inv_rev, inv_inv, Units.val_mul]
    calc
      ((e a).1 : ZMod d.p) * ((e t).1⁻¹ : (ZMod d.p)ˣ) +
          ((e a).1 : ZMod d.p) * (((e t).1 : ZMod d.p) * ((e a).1⁻¹ : (ZMod d.p)ˣ))
        = ((e a).1 : ZMod d.p) * ((e t).1⁻¹ : (ZMod d.p)ˣ) +
            (((e a).1 : ZMod d.p) * ((e a).1⁻¹ : (ZMod d.p)ˣ)) * ((e t).1 : ZMod d.p) := by ring
      _ = ((e t).1 : ZMod d.p) + ((e a).1 : ZMod d.p) * ((e t).1⁻¹ : (ZMod d.p)ˣ) := by
          rw [hcancel, one_mul, add_comm]
  · simp only [Prod.snd_add, Prod.snd_mul, hsnd]
    rw [ht'_crt, show ((e t'⁻¹).2 : (ZMod d.q)ˣ) = (e t').2⁻¹ from congrArg Prod.snd (map_inv e t'),
      ht'_crt, show ((e t⁻¹).2 : (ZMod d.q)ˣ) = (e t).2⁻¹ from congrArg Prod.snd (map_inv e t)]

/-- **Exact QNR-branch hiding**: for any `a ∈ positiveNonresidues d.p d.q`, the ideal Cocks
single-branch ciphertext distribution `idealEncryptBit d a.val m` is identically independent of
the plaintext bit `m`. -/
theorem idealEncryptBit_eq_of_mem_positiveNonresidues (d : ModulusDesc)
    {a : (ZMod (d.p * d.q))ˣ} (ha : a ∈ positiveNonresidues d.p d.q) (m₁ m₂ : Bool) :
    idealEncryptBit d (a : ZMod (d.p * d.q)) m₁ =
      idealEncryptBit d (a : ZMod (d.p * d.q)) m₂ := by
  have htf : idealEncryptBit d (a : ZMod (d.p * d.q)) true =
      idealEncryptBit d (a : ZMod (d.p * d.q)) false := by
    have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    let e := ZMod.unitsChineseRemainder hcop
    let swap : (ZMod (d.p * d.q))ˣ → (ZMod (d.p * d.q))ˣ :=
      fun t => e.symm ((e a).1 * (e t).1⁻¹, (e t).2)
    have hswap_inv (t : (ZMod (d.p * d.q))ˣ) : swap (swap t) = t := by
      apply e.injective
      simp only [swap, e.apply_symm_apply, mul_inv_rev, inv_inv]
      exact Prod.ext (by dsimp only; rw [mul_left_comm, mul_inv_cancel, mul_one]) rfl
    let eqv : jacobiSignSet d.p d.q true ≃ jacobiSignSet d.p d.q false :=
      { toFun := fun t => ⟨swap t.val, by
          have h := t.property
          simp only [jacobiSignSet, Bool.false_eq_true, ↓reduceIte, jacobiNegSet, jacobiPosSet,
            Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          rw [jacobiSymbol_qnr_crt_swap d ha t.val, h]; norm_num⟩
        invFun := fun t => ⟨swap t.val, by
          have h := t.property
          simp only [jacobiSignSet, Bool.false_eq_true, ↓reduceIte, jacobiNegSet, jacobiPosSet,
            Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          rw [jacobiSymbol_qnr_crt_swap d ha t.val, h]⟩
        left_inv := fun t => Subtype.ext (hswap_inv t.val)
        right_inv := fun t => Subtype.ext (hswap_inv t.val) }
    unfold idealEncryptBit
    relabel_uniform eqv with t
    exact (encryptBit_qnr_crt_swap d a t.val).symm
  cases m₁ <;> cases m₂ <;> simp [htf]

end Cslib.Crypto.CocksIBE
