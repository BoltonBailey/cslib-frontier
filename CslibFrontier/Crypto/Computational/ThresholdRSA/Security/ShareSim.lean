/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Scheme
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Safe-prime RSA keys, Shoup Lagrange share simulation, and root extraction

Reusable algebraic, Shamir-interpolation, share-simulation, and RSA-root extraction core for
`CslibFrontier.Crypto.Computational.ThresholdRSA.Security`:
1. Safe-prime RSA keys (`safePrimeM`, `SafePrimeRSAWitness`) giving `x ^ (2 * p' * q') = 1`.
2. Shoup Lagrange simulator (`simLagrangeInt0`, `simLagrangeIntAt`, `thresholdSimPartialWord`)
   with polynomial-time certificates and exact congruence with `partialSigShoup`.
3. Shamir bijection and simulated shares (`shamirPoly`, `simSharesOf`, `findKeyShareVal`,
   `shamirPolyOf`, `closeTo_uniform_replicate_sampleModNat`).
4. RSA-root extraction (`verify_unit_inversion`) on programmed digests `r ^ e * u ^ e mod N`.

## References

* [V. Shoup, *Practical Threshold Signatures*, EUROCRYPT 2000, §4.1–4.2][Shoup2000Threshold].
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Protocols.ThresholdRSA
open scoped BigOperators ENNReal NNReal

/-! ### 1. Safe-prime RSA keys and group exponent `2 * p' * q'` -/

/-- Canonical safe-prime subgroup order `m = ((p - 1) / 2) * ((q - 1) / 2)` extracted from an
`RSADesc`. -/
@[expose] def safePrimeM (desc : RSADesc) : ℕ :=
  ((desc.p - 1) / 2) * ((desc.q - 1) / 2)

/-- Witness that `desc` is a safe-prime RSA key suitable for `parties`-party `threshold`-threshold
Shoup RSA unforgeability: `desc.p = 2 * p' + 1`, `desc.q = 2 * q' + 1` with Sophie Germain primes
`p', q' > parties` and `1 ≤ threshold ≤ parties`. -/
structure SafePrimeRSAWitness (parties threshold : ℕ) (desc : RSADesc) where
  /-- Half-totient Sophie Germain prime for `desc.p`. -/
  p' : ℕ
  /-- Half-totient Sophie Germain prime for `desc.q`. -/
  q' : ℕ
  /-- Primality of `p'`. -/
  hp' : Nat.Prime p'
  /-- Primality of `q'`. -/
  hq' : Nat.Prime q'
  /-- Safe-prime equation for `desc.p`. -/
  hp_eq : desc.p = 2 * p' + 1
  /-- Safe-prime equation for `desc.q`. -/
  hq_eq : desc.q = 2 * q' + 1
  /-- Lower bound `parties < p'`. -/
  hparties_lt_p' : parties < p'
  /-- Lower bound `parties < q'`. -/
  hparties_lt_q' : parties < q'
  /-- Positive signing threshold. -/
  hthreshold_pos : 0 < threshold
  /-- Threshold at most party count. -/
  hthreshold_le : threshold ≤ parties

namespace SafePrimeRSAWitness

variable {parties threshold : ℕ} {desc : RSADesc}

/-- For a safe-prime RSA witness `w`, `safePrimeM desc = w.p' * w.q'`. -/
theorem m_eq (w : SafePrimeRSAWitness parties threshold desc) :
    safePrimeM desc = w.p' * w.q' := by
  simp [safePrimeM, w.hp_eq, w.hq_eq]

/-- The half-totient subgroup order `w.p' * w.q'` is strictly positive. -/
theorem m_pos (w : SafePrimeRSAWitness parties threshold desc) : 0 < w.p' * w.q' :=
  Nat.mul_pos w.hp'.pos w.hq'.pos

/-- For any safe-prime witness `w`, `safePrimeM desc ≠ 0`. -/
theorem m_ne_zero (w : SafePrimeRSAWitness parties threshold desc) : safePrimeM desc ≠ 0 := by
  rw [w.m_eq]; exact w.m_pos.ne'

private theorem ed_modEq_m (w : SafePrimeRSAWitness parties threshold desc) :
    desc.e * desc.d ≡ 1 [MOD w.p' * w.q'] := by
  have hed : desc.e * desc.d ≡ 1 [MOD desc.totient] := desc.hed
  rw [show desc.totient = 4 * (w.p' * w.q') by
    simp only [RSADesc.totient, w.hp_eq, w.hq_eq, Nat.add_sub_cancel]; ring] at hed
  exact hed.of_dvd (dvd_mul_left _ 4)

private theorem four_mul_m_le_modulus (w : SafePrimeRSAWitness parties threshold desc) :
    4 * (w.p' * w.q') ≤ desc.modulus := by
  rw [RSADesc.modulus, w.hp_eq, w.hq_eq]; nlinarith

/-- Quarter modulus `desc.modulus / 4` is strictly positive. -/
theorem modulus_div_four_pos (w : SafePrimeRSAWitness parties threshold desc) :
    0 < desc.modulus / 4 := by
  have := w.m_pos
  have := w.four_mul_m_le_modulus
  omega

/-- Lower bound `2 ^ n ≤ w.p'` implies `n ≤ desc.p.size`. -/
theorem p_size_ge (w : SafePrimeRSAWitness parties threshold desc) {n : ℕ}
    (hp' : 2 ^ n ≤ w.p') : n ≤ desc.p.size :=
  Nat.le_of_lt (Nat.lt_size.mpr (by rw [w.hp_eq]; omega))

/-- Lower bound `2 ^ n ≤ w.q'` implies `n ≤ desc.q.size`. -/
theorem q_size_ge (w : SafePrimeRSAWitness parties threshold desc) {n : ℕ}
    (hq' : 2 ^ n ≤ w.q') : n ≤ desc.q.size :=
  Nat.le_of_lt (Nat.lt_size.mpr (by rw [w.hq_eq]; omega))

private theorem zmod_pow_eq_one_mod_prime {N p r E : ℕ} [NeZero N] (hp : Nat.Prime p)
    (hpN : p ∣ N) (hp_eq : p = 2 * r + 1) (hE : 2 * r ∣ E) (x : (ZMod N)ˣ) :
    ((x ^ E : (ZMod N)ˣ) : ZMod N).val ≡ 1 [MOD p] := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let xp : (ZMod p)ˣ := Units.map (ZMod.castHom hpN (ZMod p) : ZMod N →* ZMod p) x
  rcases hE with ⟨k, rfl⟩
  have hflt : (xp : ZMod p) ^ (2 * r) = 1 := by
    rw [show 2 * r = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one xp.ne_zero
  have hcast : ((((x ^ (2 * r * k) : (ZMod N)ˣ) : ZMod N).val : ℕ) : ZMod p) = 1 := by
    rw [← map_natCast (ZMod.castHom hpN (ZMod p)), ZMod.natCast_zmod_val,
      Units.val_pow_eq_pow_val, map_pow]
    change (xp : ZMod p) ^ (2 * r * k) = 1
    rw [pow_mul, hflt, one_pow]
  exact (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simpa using hcast)

private theorem units_pow_two_mul_eq_one (w : SafePrimeRSAWitness parties threshold desc)
    (x : (ZMod desc.modulus)ˣ) : x ^ (2 * (w.p' * w.q')) = 1 := by
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq)).mp
    ⟨zmod_pow_eq_one_mod_prime (E := 2 * (w.p' * w.q')) desc.hp (dvd_mul_right _ _) w.hp_eq
      ⟨w.q', by ring⟩ x,
     zmod_pow_eq_one_mod_prime (E := 2 * (w.p' * w.q')) desc.hq (dvd_mul_left _ _) w.hq_eq
      ⟨w.p', by ring⟩ x⟩
  apply Units.ext
  rw [Units.val_one, ← ZMod.natCast_zmod_val ((x ^ (2 * (w.p' * w.q')) : (ZMod desc.modulus)ˣ) :
      ZMod desc.modulus), ← Nat.cast_one (R := ZMod desc.modulus)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

private theorem units_zpow_eq_of_modEq_two_mul (w : SafePrimeRSAWitness parties threshold desc)
    (x : (ZMod desc.modulus)ˣ) {a b : ℤ} (h : a ≡ b [ZMOD ((2 * (w.p' * w.q') : ℕ) : ℤ)]) :
    x ^ a = x ^ b :=
  zpow_eq_zpow_iff_modEq.mpr (h.of_dvd (Int.natCast_dvd_natCast.mpr
    (orderOf_dvd_of_pow_eq_one (w.units_pow_two_mul_eq_one x))))

end SafePrimeRSAWitness

/-! ### 2. Unified Shoup Lagrange simulator and exact integer interpolation -/

/-- Integer-cleared Lagrange coefficient at `0` for interpolating `f(i + 1)` from `{0} ∪ (C + 1)`.
-/
@[expose] def simLagrangeInt0 (parties : ℕ) (C : List ℕ) (i : ℕ) : ℤ :=
  ((Nat.factorial parties : ℤ) / (C.map fun c : ℕ => (c : ℤ) + 1).prod) *
    (C.map fun c : ℕ => ((c : ℤ) + 1) - ((i : ℤ) + 1)).prod

/-- Integer-cleared Lagrange coefficient at `c + 1` for interpolating `f(i + 1)` from
`{0} ∪ (C + 1)`. -/
@[expose] def simLagrangeIntAt (parties : ℕ) (C : List ℕ) (i c : ℕ) : ℤ :=
  let tail := C.filter fun c' => c' != c
  ((Nat.factorial parties : ℤ) /
    (-((c : ℤ) + 1) * (tail.map fun c' : ℕ => (c' : ℤ) - (c : ℤ)).prod)) *
    (-(((i : ℤ) + 1)) * (tail.map fun c' : ℕ => (c' : ℤ) - (i : ℤ)).prod)

private theorem lagrangeNodeDenom_dvd_factorial {parties a : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ parties) (ha : a ≤ parties) :
    (∏ x ∈ S.erase a, ((x : ℤ) - (a : ℤ))) ∣ (Nat.factorial parties : ℤ) := by
  set T := S.erase a
  let dist (x : ℕ) : ℕ := ((x : ℤ) - (a : ℤ)).natAbs
  rw [← Int.natAbs_dvd, Int.natAbs_prod, ← Finset.prod_filter_mul_prod_filter_not T (· < a)]
  have hdvd1 : (∏ x ∈ T.filter (· < a), dist x) ∣ Nat.factorial a :=
    prod_dvd_factorial_of_injOn dist
      (fun x hx y hy h => by
        have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2
        dsimp only [dist] at h; omega)
      (fun x hx => by
        have := (Finset.mem_filter.mp hx).2
        exact Finset.mem_Icc.mpr ⟨by dsimp only [dist]; omega, by dsimp only [dist]; omega⟩)
  have hdvd2 : (∏ x ∈ T.filter (fun x => ¬ x < a), dist x) ∣ Nat.factorial (parties - a) :=
    prod_dvd_factorial_of_injOn dist
      (fun x hx y hy h => by
        simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_erase] at hx hy
        dsimp only [dist] at h; omega)
      (fun x hx => by
        simp only [Finset.mem_filter, T, Finset.mem_erase] at hx
        have := hS x hx.1.2
        exact Finset.mem_Icc.mpr ⟨by dsimp only [dist]; omega, by dsimp only [dist]; omega⟩)
  exact Int.natCast_dvd_natCast.mpr
    ((mul_dvd_mul hdvd1 hdvd2).trans (Nat.factorial_mul_factorial_dvd_factorial ha))

private theorem ratCast_clearedLagrange_eq {parties a y : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ parties) (ha : a ≤ parties) {num den : ℤ}
    (hden : den = ∏ x ∈ S.erase a, ((x : ℤ) - (a : ℤ)))
    (hnum : num = ∏ x ∈ S.erase a, ((x : ℤ) - (y : ℤ))) :
    ((((Nat.factorial parties : ℤ) / den) * num : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) *
        (Lagrange.basis S (fun k : ℕ => (k : ℚ)) a).eval (y : ℚ) := by
  have hden0 : (den : ℚ) ≠ 0 := by
    exact_mod_cast hden ▸ Finset.prod_ne_zero_iff.mpr fun _ hx => by
      have := (Finset.mem_erase.mp hx).1; omega
  have hquo : (((Nat.factorial parties : ℤ) / den : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) / (den : ℚ) := by
    rw [eq_div_iff hden0, ← Int.cast_mul,
      Int.ediv_mul_cancel (hden ▸ lagrangeNodeDenom_dvd_factorial hS ha)]
  have hbasis : (Lagrange.basis S (fun k : ℕ => (k : ℚ)) a).eval (y : ℚ) =
      (num : ℚ) / (den : ℚ) := by
    rw [Lagrange.eval_basis, hnum, hden, Int.cast_prod, Int.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x _ => by
      simp only [Int.cast_sub, Int.cast_natCast]
      rw [← neg_sub (x : ℚ) (y : ℚ), ← neg_sub (x : ℚ) (a : ℚ), neg_div_neg_eq]
  rw [Int.cast_mul, hquo, hbasis]; ring

private theorem simLagrange_eval_eq {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (f : Polynomial ℤ) (hf : f.degree < (C.length + 1 : ℕ))
    (i : ℕ) :
    (Nat.factorial parties : ℤ) * f.eval ((i : ℤ) + 1) =
      simLagrangeInt0 parties C i * f.eval 0 +
        (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum := by
  refine Int.cast_injective (α := ℚ) ?_
  let S : Finset ℕ := insert 0 (C.toFinset.image (· + 1))
  have hnot0 : 0 ∉ C.toFinset.image (· + 1) := by simp
  have hS_le : ∀ x ∈ S, x ≤ parties := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.zero_le _
    · rcases Finset.mem_image.mp hx' with ⟨c, hc, rfl⟩
      exact hbound c (List.mem_toFinset.mp hc)
  have hScard : S.card = C.length + 1 := by
    rw [Finset.card_insert_of_notMem hnot0,
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      List.toFinset_card_of_nodup hnodup]
  have hfilt : ∀ c, (C.filter (· != c)).toFinset = C.toFinset.erase c := fun c => by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, Finset.mem_erase]
    tauto
  have herase : ∀ c, S.erase (c + 1) = insert 0 ((C.toFinset.erase c).image (· + 1)) := fun c => by
    ext x
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_image]
    grind
  have hrat0 : ((simLagrangeInt0 parties C i : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) *
        (Lagrange.basis S (fun k : ℕ => (k : ℚ)) 0).eval ((i + 1 : ℕ) : ℚ) := by
    refine ratCast_clearedLagrange_eq hS_le (Nat.zero_le _) ?_ ?_
    all_goals
      rw [Finset.erase_insert hnot0, Finset.prod_image (fun _ _ _ _ h => by omega),
        ← List.prod_toFinset _ hnodup]
      simp
  have hratAt : ∀ c ∈ C.toFinset, ((simLagrangeIntAt parties C i c : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) *
        (Lagrange.basis S (fun k : ℕ => (k : ℚ)) (c + 1)).eval ((i + 1 : ℕ) : ℚ) := fun c hc => by
    refine ratCast_clearedLagrange_eq hS_le (hbound c (List.mem_toFinset.mp hc)) ?_ ?_
    all_goals
      rw [herase, Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h => by omega),
        ← List.prod_toFinset _ (hnodup.filter _), hfilt]
      simp
  let fq : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have heval_int : ∀ z : ℤ, fq.eval (z : ℚ) = ((f.eval z : ℤ) : ℚ) := fun z => by simp [fq]
  have heval := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := S) (v := fun k : ℕ => (k : ℚ))
    (f := fq) (fun _ _ _ _ h => Nat.cast_injective h)
    (Polynomial.degree_map_le.trans_lt (by simpa [hScard] using hf)) ((i + 1 : ℕ) : ℚ)
  rw [← List.sum_toFinset _ hnodup]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, hrat0]
  rw [Finset.sum_congr rfl (fun c hc => by rw [hratAt c hc, mul_assoc]), ← Finset.mul_sum,
    mul_assoc, ← mul_add, ← heval_int ((i : ℤ) + 1)]
  congr 1
  rw [show fq.eval (((i : ℤ) + 1 : ℤ) : ℚ) = fq.eval ((i + 1 : ℕ) : ℚ) by norm_cast, heval,
    Finset.sum_insert hnot0, Finset.sum_image (fun _ _ _ _ h => by omega)]
  simp only [Nat.cast_zero, ← show fq.eval 0 = _ from by simpa using heval_int 0,
    Nat.cast_add, Nat.cast_one]
  exact congrArg _ (Finset.sum_congr rfl fun c _ =>
    congrArg (_ * ·) (by simpa using heval_int ((c : ℤ) + 1)))

/-- Single fold step accumulating `digest ^ (2 * share.share * λ_{i, share.index}) mod N`. -/
@[expose] def thresholdSimPartialStep (pk : ThresholdRSAPublicKey) (C : List ℕ)
    (digest i acc : ℕ) (share : ThresholdKeyShare) : ℕ :=
  if pk.rsa.N = 0 then 0
  else acc * zpowMod pk.rsa.N digest
    (2 * share.share * simLagrangeIntAt pk.parties C i share.index) % pk.rsa.N

/-- Shoup partial-signature simulator on words: computes server `i`'s `2Δ`-scaled partial signature
on `digest = u ^ e mod N` from corrupted shares `shares` and witness root `u`. -/
@[expose] def thresholdSimPartialWord (pk : ThresholdRSAPublicKey) (shares : List ThresholdKeyShare)
    (digest u i : ℕ) : ThresholdPartialSig :=
  let C := shares.map ThresholdKeyShare.index
  let base := zpowMod pk.rsa.N u (2 * simLagrangeInt0 pk.parties C i)
  ⟨i, shares.foldl (thresholdSimPartialStep pk C digest i)
    (if pk.rsa.N = 0 then 0 else base % pk.rsa.N)⟩

private theorem foldl_thresholdSimPartialStep_eq {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    (C : List ℕ) (x : (ZMod pk.rsa.N)ˣ) (i : ℕ) (l : List ThresholdKeyShare)
    (acc : (ZMod pk.rsa.N)ˣ) :
    l.foldl (thresholdSimPartialStep pk C (x : ZMod pk.rsa.N).val i) (acc : ZMod pk.rsa.N).val =
      ((acc * (l.map fun s =>
        x ^ (2 * s.share * simLagrangeIntAt pk.parties C i s.index)).prod :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  induction l generalizing acc with
  | nil => simp
  | cons s tl ih =>
    have hstep : thresholdSimPartialStep pk C (x : ZMod pk.rsa.N).val i
          (acc : ZMod pk.rsa.N).val s =
        ((acc * x ^ (2 * s.share * simLagrangeIntAt pk.parties C i s.index) :
          (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
      rw [thresholdSimPartialStep, ite_eq_right (NeZero.ne pk.rsa.N), zpowMod_unit, Units.val_mul,
        ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [List.foldl_cons, hstep, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih _

private theorem list_zpow_prod_eq_sum {G : Type*} [CommGroup G] (x : G) (l : List ℤ) :
    (l.map (x ^ ·)).prod = x ^ l.sum := by
  induction l <;> simp_all [zpow_add]

/-- Simulated partial signatures agree exactly with `partialSigShoup` on any Shamir polynomial
`f` matching `desc.d` at `0` and `shares` on `C` modulo `w.p' * w.q'`. -/
theorem thresholdSimPartialWord_eq_partialSigShoup {parties threshold : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)
    (pk : ThresholdRSAPublicKey) (hN : pk.rsa.N = desc.modulus) (hpar : pk.parties = parties)
    (u x : (ZMod desc.modulus)ˣ) (hu : u ^ desc.e = x) {f : Polynomial ℤ}
    (shares : List ThresholdKeyShare) (hnodup : (shares.map ThresholdKeyShare.index).Nodup)
    (hbound : ∀ c ∈ shares.map ThresholdKeyShare.index, c < parties)
    (hf : f.degree < ((shares.map ThresholdKeyShare.index).length + 1 : ℕ))
    (hsec : f.eval 0 ≡ (desc.d : ℤ) [ZMOD (w.p' * w.q')])
    (hshares : ∀ s ∈ shares, s.share ≡ f.eval ((s.index : ℤ) + 1) [ZMOD (w.p' * w.q')])
    (i : ℕ) :
    (thresholdSimPartialWord pk shares (x : ZMod desc.modulus).val
        (u : ZMod desc.modulus).val i).value =
      ((partialSigShoup parties x (f.eval ((i : ℤ) + 1)) :
        (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
  rcases pk with ⟨⟨N, eN⟩, par, thrN⟩
  dsimp only at hN hpar
  cases hN
  cases hpar
  set C := shares.map ThresholdKeyShare.index
  have hbase : (if desc.modulus = 0 then 0 else zpowMod desc.modulus (u : ZMod desc.modulus).val
      (2 * simLagrangeInt0 parties C i) % desc.modulus) =
      ((u ^ (2 * simLagrangeInt0 parties C i) : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    rw [ite_eq_right (NeZero.ne desc.modulus), zpowMod_unit, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [thresholdSimPartialWord]
  dsimp only
  rw [hbase, foldl_thresholdSimPartialStep_eq]
  congr 2
  have hu2 : u ^ (2 : ℤ) = x ^ (2 * f.eval 0) := by
    have h2 := (hsec.mul_left (desc.e : ℤ)).trans (Int.natCast_modEq_iff.mpr w.ed_modEq_m)
    rw [← show u ^ (2 * (desc.e : ℤ) * f.eval 0) = x ^ (2 * f.eval 0) by
      rw [mul_comm (2 : ℤ) (desc.e : ℤ), mul_assoc, zpow_mul,
        show u ^ (desc.e : ℤ) = x by exact_mod_cast hu]]
    exact (w.units_zpow_eq_of_modEq_two_mul u (by
      rcases Int.modEq_iff_dvd.mp h2 with ⟨k, hk⟩
      exact Int.modEq_iff_dvd.mpr ⟨k, by push_cast at hk ⊢; linarith⟩)).symm
  have hprod : (shares.map fun s => x ^ (2 * s.share * simLagrangeIntAt parties C i s.index)).prod =
      x ^ (2 * (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum) := by
    rw [← show (C.map fun c =>
        2 * (simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1))).sum =
      2 * (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum from by
        simpa [List.map_map, Function.comp_def] using
          List.sum_map_mul_left
            (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)) id (2 : ℤ),
      ← list_zpow_prod_eq_sum]
    simp only [C, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun s hs => w.units_zpow_eq_of_modEq_two_mul x ?_
    rcases Int.modEq_iff_dvd.mp (hshares s hs) with ⟨k, hk⟩
    refine Int.modEq_iff_dvd.mpr ⟨simLagrangeIntAt parties C i s.index * k, ?_⟩
    push_cast
    linear_combination (2 * simLagrangeIntAt parties C i s.index) * hk
  rw [zpow_mul, hu2, ← zpow_mul, hprod, ← zpow_add, partialSigShoup]
  congr 1
  rw [mul_assoc, mul_comm (f.eval 0), ← mul_add, ← simLagrange_eval_eq hnodup hbound f hf i]
  ring

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_modInv'

@[local fun_prop]
private theorem computableInPolyTime_simLagrangeInt0 {α : Type} {enc : α ↪ List Bool}
    {parties i : α → ℕ} {C : α → List ℕ}
    (hpar : ComputableInPolyTime parties enc encUnary)
    (hC : ComputableInPolyTime C enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => simLagrangeInt0 (parties a) (C a) (i a)) enc encIntBin := by
  realize_ppt [simLagrangeInt0]

@[local fun_prop]
private theorem computableInPolyTime_simLagrangeIntAt {α : Type} {enc : α ↪ List Bool}
    {parties i c : α → ℕ} {C : α → List ℕ}
    (hpar : ComputableInPolyTime parties enc encUnary)
    (hC : ComputableInPolyTime C enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => simLagrangeIntAt (parties a) (C a) (i a) (c a))
      enc encIntBin := by
  realize_ppt [simLagrangeIntAt]

/-- `thresholdSimPartialWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_thresholdSimPartialWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × List ThresholdKeyShare × ℕ × ℕ × ℕ =>
        thresholdSimPartialWord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encThresholdRSAPublicKey
        (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary))))
      encThresholdPartialSig := by
  let E := encProd encThresholdRSAPublicKey
    (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary)))
  have hmod_le : ∀ N x : ℕ, (if N = 0 then 0 else x % N) ≤ N := fun N x => by
    split_ifs with h0
    · exact Nat.zero_le _
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
  have hfold := ComputableInPolyTime.foldlWith_nat_le (encP := E) (encA := encThresholdKeyShare)
    (par := id)
    (step := fun (p : ThresholdRSAPublicKey × List ThresholdKeyShare × ℕ × ℕ × ℕ) acc s =>
      thresholdSimPartialStep p.1 (p.2.1.map ThresholdKeyShare.index) p.2.2.1 p.2.2.2.2 acc s)
    (list := fun p => p.2.1)
    (init := fun p => if p.1.rsa.N = 0 then 0
      else zpowMod p.1.rsa.N p.2.2.2.1
        (2 * simLagrangeInt0 p.1.parties (p.2.1.map ThresholdKeyShare.index) p.2.2.2.2) % p.1.rsa.N)
    (bound := fun p => p.1.rsa.N)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt [thresholdSimPartialStep]) (fun _ => hmod_le _ _) fun _ _ _ _ _ => hmod_le _ _
  exact (encThresholdPartialSig_mk_polyTime (by realize_ppt) hfold).of_enc_eq fun _ => rfl

/-! ### 3. Shamir bijection, simulated shares, and statistical sampling bounds -/

/-- Integer Shamir polynomial `d + ∑ j, coeffs_j * X^(j + 1)` over `ZMod m`. -/
@[expose] noncomputable def shamirPoly {k : ℕ} (d : ℕ) {m : ℕ}
    (coeffs : Fin k → ZMod m) : Polynomial ℤ :=
  Polynomial.C (d : ℤ) +
    ∑ j : Fin k, Polynomial.C ((coeffs j).val : ℤ) * Polynomial.X ^ (j.val + 1)

/-- Evaluating `shamirPoly d coeffs` at `0` recovers the secret `d`. -/
@[simp]
theorem shamirPoly_eval_zero {k m : ℕ} (d : ℕ) (coeffs : Fin k → ZMod m) :
    (shamirPoly d coeffs).eval 0 = (d : ℤ) := by
  simp [shamirPoly, Polynomial.eval_finsetSum]

/-- `shamirPoly d coeffs` has degree strictly less than `k + 1`. -/
theorem shamirPoly_degree_lt {k m : ℕ} (d : ℕ) (coeffs : Fin k → ZMod m) :
    (shamirPoly d coeffs).degree < (k + 1 : ℕ) := by
  unfold shamirPoly
  have hsum : (∑ j : Fin k, Polynomial.C ((coeffs j).val : ℤ) *
        Polynomial.X ^ (j.val + 1)).degree ≤ (k : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ =>
      (Polynomial.degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
  exact (Polynomial.degree_add_le _ _).trans_lt
    (max_lt (Polynomial.degree_C_le.trans_lt (by norm_cast; omega))
      (lt_of_le_of_lt hsum (by exact_mod_cast Nat.lt_succ_self k)))

/-- Evaluation map sending Shamir polynomial coefficients to their values modulo `w.p' * w.q'` on
a `(threshold - 1)`-element party list `C`. -/
@[expose] noncomputable def shamirEvalMap {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C : List ℕ)
    (hlen : C.length = threshold - 1)
    (coeffs : Fin (threshold - 1) → ZMod (w.p' * w.q')) :
    Fin (threshold - 1) → ZMod (w.p' * w.q') :=
  fun idx => (((shamirPoly desc.d coeffs).eval ((C[idx.val]'(by omega) : ℤ) + 1) : ℤ) :
    ZMod (w.p' * w.q'))

private theorem shamirEvalMap_vanish_prime {parties threshold P : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (hlen : C.length = threshold - 1)
    {c₁ c₂ : Fin (threshold - 1) → ZMod (w.p' * w.q')}
    (heq : shamirEvalMap w C hlen c₁ = shamirEvalMap w C hlen c₂)
    (hP : Nat.Prime P) (hnP : parties < P) (hPm : P ∣ w.p' * w.q') :
    ∀ j : Fin (threshold - 1), ((c₁ j).val : ZMod P) = ((c₂ j).val : ZMod P) := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  let pts : Finset (ZMod P) := insert 0 (C.toFinset.image fun c : ℕ => ((c + 1 : ℕ) : ZMod P))
  have hpts_card : pts.card = threshold := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_image, not_exists, not_and]
        intro c hc h0
        have := hbound c (List.mem_toFinset.mp hc)
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (c + 1) P).mp h0)
        omega),
      Finset.card_image_of_injOn fun a ha b hb hab => by
        have := hbound a (List.mem_toFinset.mp ha)
        have := hbound b (List.mem_toFinset.mp hb)
        have hval := congrArg ZMod.val hab
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega,
      List.toFinset_card_of_nodup hnodup, hlen, Nat.sub_add_cancel w.hthreshold_pos]
  set g : Polynomial (ZMod P) :=
    (shamirPoly desc.d c₁ - shamirPoly desc.d c₂).map (Int.castRingHom (ZMod P))
  have hg0 : g = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
    (@Subtype.val_injective (ZMod P) (· ∈ pts)) (fun z => by
      rcases Finset.mem_insert.mp z.property with h0 | hz
      · simp [g, h0, shamirPoly, Polynomial.eval_finsetSum]
      · rcases Finset.mem_image.mp hz with ⟨c, hc, hcz⟩
        obtain ⟨idx, hidx, hci⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
        have hcong : (((shamirPoly desc.d c₁).eval ((c : ℤ) + 1) : ℤ) : ZMod (w.p' * w.q')) =
            ((shamirPoly desc.d c₂).eval ((c : ℤ) + 1) : ℤ) := by
          simpa only [shamirEvalMap, hci] using congrFun heq ⟨idx, by omega⟩
        have hmodP := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).mpr
          ((Int.natCast_dvd_natCast.mpr hPm).trans
            ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcong))
        dsimp only [g]
        rw [← hcz, show ((c + 1 : ℕ) : ZMod P) = Int.castRingHom (ZMod P) ((c : ℤ) + 1) by simp,
          Polynomial.eval_map_apply]
        simpa [Polynomial.eval_sub, Int.cast_sub, sub_eq_zero] using hmodP)
    (by
      rw [Fintype.card_coe, hpts_card]
      refine Polynomial.natDegree_map_le.trans_lt ?_
      by_cases h0 : shamirPoly desc.d c₁ - shamirPoly desc.d c₂ = 0
      · simp [h0, w.hthreshold_pos]
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          ((Polynomial.degree_sub_le _ _).trans_lt (max_lt
            (by simpa [Nat.sub_add_cancel w.hthreshold_pos] using shamirPoly_degree_lt desc.d c₁)
            (by simpa [Nat.sub_add_cancel w.hthreshold_pos] using shamirPoly_degree_lt desc.d c₂))))
  intro j
  have hcoeff := congrArg (fun p : Polynomial (ZMod P) => p.coeff (j.val + 1)) hg0
  simp only [g, Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_zero, shamirPoly,
    add_sub_add_left_eq_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Nat.add_right_cancel_iff, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Int.coe_castRingHom, Int.cast_sub, sub_eq_zero] at hcoeff
  exact_mod_cast hcoeff

/-- `shamirEvalMap` is a bijection on `Fin (threshold - 1) → ZMod (w.p' * w.q')` for any
duplicate-free `(threshold - 1)`-element party list `C` below `parties`. -/
theorem shamirEvalMap_bijective {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (hlen : C.length = threshold - 1) :
    Function.Bijective (shamirEvalMap w C hlen) := by
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  have hcop : Nat.Coprime w.p' w.q' :=
    (Nat.coprime_primes w.hp' w.hq').mpr fun h => desc.hpq (by rw [w.hp_eq, w.hq_eq, h])
  refine Finite.injective_iff_bijective.mp fun c₁ c₂ heq => funext fun j => ?_
  have hp' := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (shamirEvalMap_vanish_prime w hnodup hbound hlen heq w.hp' w.hparties_lt_p'
      (dvd_mul_right _ _) j)
  have hq' := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (shamirEvalMap_vanish_prime w hnodup hbound hlen heq w.hq' w.hparties_lt_q'
      (dvd_mul_left _ _) j)
  have hmmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp', hq'⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmmod
  simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod (w.p' * w.q'))) hmmod

/-- Replacing `k` uniform shares in `ZMod (w.p' * w.q')` by `k` draws from
`ProbComp.sampleModNat (n + |N / 4|) (N / 4)` incurs statistical distance at most
`k * (3 / 2 ^ n)`. -/
theorem closeTo_uniform_replicate_sampleModNat {parties threshold n : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)
    (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q') (k : ℕ) [NeZero (w.p' * w.q')] :
    CloseTo
      ((PMF.uniformOfFintype (Fin k → ZMod (w.p' * w.q'))).map
        fun g => List.ofFn fun j => (g j).val)
      (ProbComp.eval (OracleComp.replicate k
        (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length) (desc.modulus / 4))))
      (((k : ℝ≥0) * ((3 : ℝ≥0) / (2 : ℝ≥0) ^ n) : ℝ≥0)) := by
  have : NeZero (desc.modulus / 4) := ⟨w.modulus_div_four_pos.ne'⟩
  set m := w.p' * w.q'
  set M := desc.modulus / 4
  have hN_eq : desc.modulus = 4 * m + (2 * w.p' + 2 * w.q' + 1) := by
    rw [RSADesc.modulus, w.hp_eq, w.hq_eq]
    ring
  have hstep1 : CloseTo ((PMF.uniformOfFintype (ZMod m)).map ZMod.val)
      ((PMF.uniformOfFintype (ZMod M)).map ZMod.val) ((2 : ℝ≥0∞) / 2 ^ n) := by
    refine (Probability.PMF.closeTo_uniformOfFintype_zmod_map_val_le
      (show m ≤ M by simp only [M, hN_eq]; omega)).mono ?_
    rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top _),
      div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
    exact_mod_cast show (M - m) * 2 ^ n ≤ 2 * M by
      have h1 : (M - m) * 2 ^ n ≤ (w.p' + w.q') * 2 ^ n :=
        Nat.mul_le_mul_right _ (by simp only [M, hN_eq]; omega)
      have h2 : (w.p' + w.q') * 2 ^ n ≤ 2 * m := by
        nlinarith [Nat.mul_le_mul_left w.p' hq', Nat.mul_le_mul_left w.q' hp',
          show m = w.p' * w.q' from rfl]
      have h3 : m ≤ M := by simp only [M, hN_eq]; omega
      omega
  have hstep2 : CloseTo ((PMF.uniformOfFintype (ZMod M)).map ZMod.val)
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)) ((1 : ℝ≥0∞) / 2 ^ n) := by
    rw [show n + (encNat M).length = M.size + n by
        rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len, add_comm],
      ProbComp.eval_sampleModNat_eq_map_val, ProbComp.eval_map]
    exact (closeTo_uniform_sampleModNat_residue M n).map ZMod.val
  have hiid := (((hstep1.trans hstep2).mono
    (by rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num])).iid k).map List.ofFn
  rw [Probability.PMF.iid_map, Probability.PMF.iid_uniformOfFintype, PMF.map_comp,
    ← ProbComp.eval_replicate_iid] at hiid
  rw [ENNReal.coe_mul, ENNReal.coe_div (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0)),
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact hiid

/-- Zip an extended party-index list `C'` with raw simulated share integers `rawShares`. -/
@[expose] def simSharesOf (C' : List ℕ) (rawShares : List ℕ) : List ThresholdKeyShare :=
  (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩

/-- Look up party `i`'s share value in `shares`, defaulting to `0` when absent. -/
@[expose] def findKeyShareVal (shares : List ThresholdKeyShare) (i : ℕ) : ℤ :=
  ((shares.find? fun s => s.index == i).map ThresholdKeyShare.share).getD 0

/-- `findKeyShareVal` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_findKeyShareVal {α : Type} {enc : α ↪ List Bool}
    {shares : α → List ThresholdKeyShare} {i : α → ℕ}
    (hs : ComputableInPolyTime shares enc (encList encThresholdKeyShare))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => findKeyShareVal (shares a) (i a)) enc encIntBin := by
  realize_ppt [findKeyShareVal]

/-- The unique Shamir polynomial matching `desc.d` at `0` and `rawShares` on `C'` modulo
`w.p' * w.q'`. -/
@[expose] noncomputable def shamirPolyOf {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1) : Polynomial ℤ :=
  let coeffs : Fin (threshold - 1) → ZMod (w.p' * w.q') :=
    fun j => (rawShares[j.val]'(by omega) : ZMod (w.p' * w.q'))
  shamirPoly desc.d
    ((Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)).symm coeffs)

private theorem simSharesOf_map_index (C' rawShares : List ℕ)
    (hlen : C'.length = rawShares.length) :
    (simSharesOf C' rawShares).map ThresholdKeyShare.index = C' := by
  simpa [simSharesOf, List.map_map, Function.comp_def] using List.map_fst_zip hlen.le

private theorem simSharesOf_find?_some (C' rawShares : List ℕ)
    (hlen : C'.length = rawShares.length) {c : ℕ} (hc : c ∈ C') :
    ∃ s ∈ simSharesOf C' rawShares,
      findKeyShareVal (simSharesOf C' rawShares) c = s.share ∧ s.index = c ∧
      ∃ r ∈ rawShares, s.share = (r : ℤ) := by
  cases hfind : (simSharesOf C' rawShares).find? fun s => s.index == c with
  | none =>
    have hc_idx : c ∈ (simSharesOf C' rawShares).map ThresholdKeyShare.index :=
      (simSharesOf_map_index C' rawShares hlen).symm ▸ hc
    rcases List.mem_map.mp hc_idx with ⟨s, hs, hsc⟩
    have hnone := List.find?_eq_none.mp hfind s hs
    simp [hsc] at hnone
  | some s =>
    have hmem := List.mem_of_find?_eq_some hfind
    rcases List.mem_map.mp hmem with ⟨⟨_, b⟩, hab, hsb⟩
    exact ⟨s, hmem, by simp [findKeyShareVal, hfind], by simpa using List.find?_some hfind,
      b, (List.of_mem_zip hab).2, congrArg ThresholdKeyShare.share hsb.symm⟩

/-- Every value returned by `findKeyShareVal (simSharesOf C' rawShares) c` is nonnegative and
bounded by `B` whenever every entry of `rawShares` is at most `B`. -/
theorem findKeyShareVal_simSharesOf_bounds (C' rawShares : List ℕ) {B : ℕ}
    (hB : ∀ r ∈ rawShares, r ≤ B) (c : ℕ) :
    0 ≤ findKeyShareVal (simSharesOf C' rawShares) c ∧
      (findKeyShareVal (simSharesOf C' rawShares) c).natAbs ≤ B := by
  unfold findKeyShareVal
  cases hfnd : (simSharesOf C' rawShares).find? fun x => x.index == c with
  | none => simp
  | some sh =>
    rcases List.mem_map.mp (List.mem_of_find?_eq_some hfnd) with ⟨⟨_, b⟩, hab, rfl⟩
    exact ⟨Int.natCast_nonneg b, hB b (List.of_mem_zip hab).2⟩

section SimShares

variable {parties threshold : ℕ} {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)

section
variable (C' : List ℕ) (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties)
  (hlen : C'.length = threshold - 1) (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1)

private theorem simSharesOf_mem_modEq :
    ∀ s ∈ simSharesOf C' rawShares,
      s.share ≡ (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((s.index : ℤ) + 1)
        [ZMOD (w.p' * w.q' : ℕ)] := by
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  intro s hs
  rcases List.mem_map.mp hs with ⟨⟨c, z⟩, hcz, rfl⟩
  rcases List.mem_iff_getElem.mp hcz with ⟨j, hj, hzip⟩
  have hj_len : j < rawShares.length := by simp at hj; omega
  simp only [List.getElem_zip, Prod.mk.injEq] at hzip; rcases hzip with ⟨rfl, rfl⟩
  have hmap :=
    (Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)).apply_symm_apply
      (fun idx : Fin (threshold - 1) => (rawShares[idx.val]'(by omega) : ZMod (w.p' * w.q')))
  exact ((ZMod.intCast_eq_intCast_iff _ _ _).mp <| by
    simpa only [shamirPolyOf, shamirEvalMap, Equiv.ofBijective_apply, Int.cast_natCast] using
      congrFun hmap ⟨j, by omega⟩).symm

/-- For `c ∈ C'`, `findKeyShareVal (simSharesOf C' rawShares) c` agrees with `shamirPolyOf` modulo
`w.p' * w.q'`. -/
theorem findKeyShareVal_mem_simSharesOf {c : ℕ} (hc : c ∈ C') :
    findKeyShareVal (simSharesOf C' rawShares) c ≡
      (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((c : ℤ) + 1)
        [ZMOD (w.p' * w.q' : ℕ)] := by
  obtain ⟨s, hmem, hval, hsc, _⟩ := simSharesOf_find?_some C' rawShares (by omega) hc
  simpa [hval, hsc] using simSharesOf_mem_modEq w C' hC'_nodup hC'_lt hlen rawShares hrs s hmem

/-- When all entries of `rawShares` lie in `[0, w.p' * w.q')`, `findKeyShareVal` matches the
canonical `emod` share of `shamirPolyOf`. -/
theorem findKeyShareVal_simSharesOf_eq_emod (hr_bounds : ∀ r ∈ rawShares, r < w.p' * w.q')
    {c : ℕ} (hc : c ∈ C') :
    findKeyShareVal (simSharesOf C' rawShares) c =
      (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((c : ℤ) + 1) %
        ((w.p' * w.q' : ℕ) : ℤ) := by
  obtain ⟨_, _, hval, _, b, hb, hsb⟩ := simSharesOf_find?_some C' rawShares (by omega) hc
  have hmod := findKeyShareVal_mem_simSharesOf w C' hC'_nodup hC'_lt hlen rawShares hrs hc
  rw [hval, hsb] at hmod ⊢
  rw [← Int.emod_eq_of_lt (b := ((w.p' * w.q' : ℕ) : ℤ))
    (Int.natCast_nonneg b) (by exact_mod_cast hr_bounds b hb)]
  exact hmod

end

private theorem partialSig_eq {a b : ThresholdPartialSig}
    (hi : a.index = b.index) (hv : a.value = b.value) : a = b := by
  cases a; cases b; cases hi; cases hv; rfl

/-- Congruent shares modulo `w.p' * w.q'` produce identical partial signatures on unit digests. -/
theorem partialSignWord_eq_of_modEq
    (pk : ThresholdRSAPublicKey) (hN : pk.rsa.N = desc.modulus) (hpar : pk.parties = parties)
    (i : ℕ) {s s' : ℤ} (hmod : s ≡ s' [ZMOD (w.p' * w.q' : ℕ)]) (d : (ZMod desc.modulus)ˣ) :
    thresholdPartialSignWord pk ⟨i, s⟩ (d : ZMod desc.modulus).val =
      thresholdPartialSignWord pk ⟨i, s'⟩ (d : ZMod desc.modulus).val := by
  refine partialSig_eq rfl ?_
  rw [thresholdPartialSignWord_eq_partialSigShoup pk hN i s d,
    thresholdPartialSignWord_eq_partialSigShoup pk hN i s' d, hpar]
  exact congrArg (fun g : (ZMod desc.modulus)ˣ => (g : ZMod desc.modulus).val)
    (partialSigShoup_zmod_eq_of_modEq (w.units_pow_two_mul_eq_one d) hmod)

/-- Simulated partial signatures using `simSharesOf C' rawShares` and `r ^ desc.e = d` coincide
with real partial signatures under `shamirPolyOf`. -/
theorem simPartialWord_eq_partialSignWord
    (pk : ThresholdRSAPublicKey) (hN : pk.rsa.N = desc.modulus) (hpar : pk.parties = parties)
    (C' : List ℕ) (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties)
    (hlen : C'.length = threshold - 1) (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1)
    (r d : (ZMod desc.modulus)ˣ) (hpow : r ^ desc.e = d) (i : ℕ) :
    thresholdSimPartialWord pk (simSharesOf C' rawShares) (d : ZMod desc.modulus).val
        (r : ZMod desc.modulus).val i =
      thresholdPartialSignWord pk
        ⟨i, (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((i : ℤ) + 1) %
          ((w.p' * w.q' : ℕ) : ℤ)⟩ (d : ZMod desc.modulus).val := by
  set simSh := simSharesOf C' rawShares
  have hC_idx : simSh.map ThresholdKeyShare.index = C' :=
    simSharesOf_map_index C' rawShares (by omega)
  refine partialSig_eq rfl ?_
  rw [thresholdSimPartialWord_eq_partialSigShoup w pk hN hpar r d hpow simSh (hC_idx ▸ hC'_nodup)
      (hC_idx ▸ hC'_lt) (by rw [hC_idx, hlen]; exact shamirPoly_degree_lt desc.d _)
      (by simp [shamirPolyOf]) (simSharesOf_mem_modEq w C' hC'_nodup hC'_lt hlen rawShares hrs) i,
    thresholdPartialSignWord_eq_partialSigShoup pk hN i _ d, hpar]
  exact congrArg (fun g : (ZMod desc.modulus)ˣ => (g : ZMod desc.modulus).val)
    (partialSigShoup_zmod_eq_of_modEq (w.units_pow_two_mul_eq_one d) (by simp [Int.ModEq])).symm

end SimShares

/-! ### 4. RSA unit-inversion extraction -/

/-- Any verifying threshold RSA signature `sig` on a programmed challenge digest
`dStar = rStar ^ e * u ^ e mod N` with `rStar.Coprime N` yields the RSA unit preimage `u` via
`sig.value * rStar⁻¹ mod N`. -/
theorem verify_unit_inversion {desc : RSADesc}
    (rStar : ℕ) (hr_lt : rStar < desc.modulus)
    (hcop : rStar.Coprime desc.modulus) (u : (ZMod desc.modulus)ˣ)
    {dStar : ℕ} (hd : dStar = powMod desc.modulus rStar desc.e *
      ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val % desc.modulus)
    {par thr : ℕ} {sig : ThresholdRSASig}
    (hver : thresholdVerifyWord ⟨desc.publicKey, par, thr⟩ dStar sig = true) :
    (⟨sig.value * BinaryGcd.modInv rStar desc.modulus % desc.modulus,
      Nat.mod_lt _ desc.modulus_pos⟩ : Fin desc.modulus) = desc.unitResidue u := by
  unfold thresholdVerifyWord rsaEval at hver
  rcases (decide_eq_true_eq.mp hver) with ⟨_, hsig_lt, hsig_pow⟩
  let u_r := ZMod.unitOfCoprime rStar hcop
  have hur_val : (u_r : ZMod desc.modulus).val = rStar := by
    simpa [u_r, ZMod.val_natCast] using Nat.mod_eq_of_lt hr_lt
  have hpow_zmod : (sig.value : ZMod desc.modulus) ^ desc.e =
      (((u_r * u) ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) := by
    have h1 := congrArg (Nat.cast (R := ZMod desc.modulus)) hsig_pow
    rw [show dStar % desc.modulus = dStar from
        Nat.mod_eq_of_lt (by rw [hd]; exact Nat.mod_lt _ desc.modulus_pos),
      hd] at h1
    simpa [ZMod.natCast_mod, Nat.cast_mul, natCast_powMod desc.modulus_pos.ne',
      ← hur_val, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      mul_pow] using h1
  have hu_sig : IsUnit (sig.value : ZMod desc.modulus) :=
    isUnit_iff_exists_inv.mpr ⟨(sig.value : ZMod desc.modulus) ^ (desc.e - 1) *
      (((u_r * u) ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ), by
      rw [← mul_assoc, mul_pow_sub_one desc.e_pos.ne' _, hpow_zmod, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]⟩
  have huSig_eq : hu_sig.unit = u_r * u := (rsaEval_bijective_units desc).injective (by
    ext
    simpa [Units.val_pow_eq_pow_val] using hpow_zmod)
  have hinv_r : BinaryGcd.modInv rStar desc.modulus =
      ((u_r⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val :=
    BinaryGcd.modInv_eq_zmod_inv_val desc.modulus_pos hcop
  apply Fin.ext
  dsimp only [RSADesc.unitResidue]
  rw [hinv_r,
    ← show (hu_sig.unit : ZMod desc.modulus).val = sig.value by
      change (sig.value : ZMod desc.modulus).val = sig.value
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsig_lt],
    ← ZMod.val_natCast desc.modulus, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ← Units.val_mul, huSig_eq, mul_right_comm, mul_inv_cancel, one_mul]

end Cslib.Crypto.ThresholdRSA
