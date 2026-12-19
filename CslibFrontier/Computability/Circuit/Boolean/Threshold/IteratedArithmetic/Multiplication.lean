/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Addition
public import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Nonuniform CRT iterated integer multiplication and `TC⁰` membership

Constructs an explicit depth-`≤ 48`, polynomial-size, polynomial-wire nonuniform threshold circuit
`iteratedMulCircuit m w outW` multiplying `m` unsigned `w`-bit integers and outputting the low
`outW` bits of `iteratedMulVal m w x`, and proves that the corresponding decision language
`iteratedMulLanguage` belongs to `TC0Wires` and `TC0` [BeameCookHoover1986; ReifTate1992].

Using the first `s = m * w + 1` primes `r_ν ≤ Nat.chebyshevPrimeBound s = poly(m, w)`, the
six-stage pipeline computes per-prime zero flags and discrete logarithms, reconstructs one-hot
residues modulo each `r_ν`, sums the CRT idempotent summands via `iteratedAddCircuit`, finds
`Q = ⌊S_CRT / R⌋ < s` via `constLeCircuit`, and subtracts `Q * R` in two's complement.

## References

* [P. W. Beame, S. A. Cook, H. J. Hoover, *Log depth circuits for division and related problems*]
  [BeameCookHoover1986]
* [J. H. Reif, S. R. Tate, *On threshold circuits and polynomial computation*][ReifTate1992]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Finset BitString IteratedArithmetic
open scoped IteratedArithmetic

/-- Exact unsigned integer product of `m` `w`-bit words packed into `BitString (m * w)`. -/
@[expose] def iteratedMulVal (m w : ℕ) (x : BitString (m * w)) : ℕ :=
  ∏ a : Fin m, (BitString.equivFin w (BitString.block x a) : ℕ)

/-- Evaluating `iteratedMulVal` on `packWords word` multiplies the unsigned values of the
individual word circuits. -/
theorem IteratedArithmetic.iteratedMulVal_eval_packWords {inW m W : ℕ}
    (word : Fin m → Fin W → Circuit signature inW 1) (x : BitString inW) :
    iteratedMulVal m W ((packWords word).eval interpretation x) =
      ∏ i : Fin m, (BitString.equivFin W fun j => (word i j).eval interpretation x 0 : ℕ) := by
  simp [iteratedMulVal]

/-! ### Small-prime CRT basis and discrete logarithms -/

private theorem crtPrimeBound_le (s : ℕ) : Nat.chebyshevPrimeBound s ≤ 6 * (s + 1) ^ 2 := by
  dsimp only [Nat.chebyshevPrimeBound]
  have := Nat.log_le_self 2 (s + 1)
  nlinarith

private noncomputable def crtPrime (s : ℕ) (ν : Fin s) : ℕ :=
  ((Nat.primesLE (Nat.chebyshevPrimeBound s)).orderEmbOfFin rfl)
    ⟨ν.val, lt_of_lt_of_le ν.isLt (Nat.le_card_primesLE_mul_log s)⟩

private theorem crtPrime_mem (s : ℕ) (ν : Fin s) :
    crtPrime s ν ∈ Nat.primesLE (Nat.chebyshevPrimeBound s) :=
  Finset.orderEmbOfFin_mem _ rfl _

private theorem crtPrime_prime (s : ℕ) (ν : Fin s) : (crtPrime s ν).Prime :=
  (mem_filter.1 (Nat.primesLE_eq_filter_Icc_one _ ▸ crtPrime_mem s ν)).2

private theorem crtPrime_le (s : ℕ) (ν : Fin s) : crtPrime s ν ≤ Nat.chebyshevPrimeBound s :=
  (mem_Icc.1 (mem_filter.1 (Nat.primesLE_eq_filter_Icc_one _ ▸ crtPrime_mem s ν)).1).2

private theorem crtPrime_coprime (s : ℕ) {ν μ : Fin s} (h : ν ≠ μ) :
    (crtPrime s ν).Coprime (crtPrime s μ) :=
  (Nat.coprime_primes (crtPrime_prime s ν) (crtPrime_prime s μ)).2 fun heq =>
    h (Fin.ext (Fin.mk.inj (((Nat.primesLE (Nat.chebyshevPrimeBound s)).orderEmbOfFin rfl).injective
      heq)))

private noncomputable def crtMod (s : ℕ) : ℕ :=
  ∏ ν : Fin s, crtPrime s ν

private theorem two_pow_le_crtMod (s : ℕ) : 2 ^ s ≤ crtMod s := by
  calc 2 ^ s = ∏ _ν : Fin s, (2 : ℕ) := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ ν : Fin s, crtPrime s ν := Finset.prod_le_prod fun ν _ => (crtPrime_prime s ν).two_le

private theorem crtMod_pos (s : ℕ) : 0 < crtMod s :=
  lt_of_lt_of_le (Nat.two_pow_pos s) (two_pow_le_crtMod s)

private theorem iteratedMulVal_lt_crtMod (m w : ℕ) (x : BitString (m * w)) :
    iteratedMulVal m w x < crtMod (m * w + 1) := by
  have hprod : iteratedMulVal m w x ≤ 2 ^ (m * w) := by
    calc iteratedMulVal m w x
        ≤ ∏ _a : Fin m, 2 ^ w :=
          Finset.prod_le_prod fun a _ => (BitString.equivFin w (BitString.block x a)).isLt.le
      _ = (2 ^ w) ^ m := by rw [prod_const, card_univ, Fintype.card_fin]
      _ = 2 ^ (m * w) := by rw [← pow_mul, Nat.mul_comm]
  exact lt_of_le_of_lt hprod
    ((Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)).trans_le (two_pow_le_crtMod _))

private theorem size_crtMod_le_cube {s : ℕ} (hs : 1 ≤ s) :
    Nat.size (crtMod s) ≤ 6 * (s + 1) ^ 3 := by
  have hsz : Nat.size (crtMod s) ≤ s * Nat.chebyshevPrimeBound s := by
    rw [Nat.size_le]
    have h1 : crtMod s ≤ Nat.chebyshevPrimeBound s ^ s :=
      (Finset.prod_le_prod fun ν _ => crtPrime_le s ν).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin])
    have h2 : Nat.chebyshevPrimeBound s ^ s < (2 ^ Nat.chebyshevPrimeBound s) ^ s :=
      Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
    have h3 := lt_of_le_of_lt h1 h2
    rwa [← pow_mul, Nat.mul_comm] at h3
  calc Nat.size (crtMod s) ≤ s * Nat.chebyshevPrimeBound s := hsz
    _ ≤ (s + 1) * (6 * (s + 1) ^ 2) := Nat.mul_le_mul (Nat.le_add_right s 1) (crtPrimeBound_le s)
    _ = 6 * (s + 1) ^ 3 := by ring

private noncomputable def primeGen (p : ℕ) (hp : p.Prime) : (ZMod p)ˣ :=
  letI : Fact p.Prime := ⟨hp⟩
  (IsCyclic.exists_generator (α := (ZMod p)ˣ)).choose

private theorem exists_pow_primeGen_eq (p : ℕ) (hp : p.Prime) {a : ℕ} (ha : a % p ≠ 0) :
    ∃ r : ℕ, r < p - 1 ∧ (((primeGen p hp ^ r : (ZMod p)ˣ) : ZMod p)) = (a : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) fun h0 =>
    ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).1 h0))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    ((IsCyclic.exists_generator (α := (ZMod p)ˣ)).choose_spec u)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow1 : primeGen p hp ^ (p - 1) = 1 := hcard ▸ pow_card_eq_one
  let r : ℕ := (k % (p - 1 : ℕ)).toNat
  have hr_nn : 0 ≤ k % (p - 1 : ℕ) := Int.emod_nonneg k (by exact_mod_cast hp1.ne')
  have hr_lt : r < p - 1 := by
    have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hp1)
    omega
  have hdiv : k = (p - 1 : ℕ) * (k / (p - 1 : ℕ)) + (r : ℤ) := by
    rw [Int.toNat_of_nonneg hr_nn]
    exact (Int.mul_ediv_add_emod k (p - 1 : ℕ)).symm
  have hz : primeGen p hp ^ k = primeGen p hp ^ r := by
    conv_lhs => rw [hdiv]
    rw [zpow_add, zpow_mul, zpow_natCast, hpow1, one_zpow, one_mul, zpow_natCast]
  refine ⟨r, hr_lt, ?_⟩
  rw [hz.symm.trans hk]
  rfl

private noncomputable def primeDlog (p : ℕ) (hp : p.Prime) (a : ℕ) : ℕ :=
  if h : (a % p) % p ≠ 0 then (exists_pow_primeGen_eq p hp h).choose else 0

private theorem primeDlog_mod (p : ℕ) (hp : p.Prime) (a : ℕ) :
    primeDlog p hp (a % p) = primeDlog p hp a := by
  simp only [primeDlog, Nat.mod_mod]

private theorem primeDlog_lt (p : ℕ) (hp : p.Prime) (a : ℕ) : primeDlog p hp a < p := by
  unfold primeDlog
  split_ifs with h
  · exact (exists_pow_primeGen_eq p hp h).choose_spec.1.trans (Nat.pred_lt hp.ne_zero)
  · exact hp.pos

private theorem primeGen_pow_sum_dlog_val {m : ℕ} (p : ℕ) (hp : p.Prime) (u : Fin m → ℕ)
    (hu : ∀ a : Fin m, u a % p ≠ 0) :
    (((primeGen p hp ^ (∑ a : Fin m, primeDlog p hp (u a)) : (ZMod p)ˣ) : ZMod p)).val =
      (∏ a : Fin m, u a) % p := by
  have : Fact p.Prime := ⟨hp⟩
  have heq : (((primeGen p hp ^ (∑ a : Fin m, primeDlog p hp (u a)) : (ZMod p)ˣ) : ZMod p)) =
      ((∏ a : Fin m, u a : ℕ) : ZMod p) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Units.coeHom_apply, map_prod, Nat.cast_prod]
    refine prod_congr rfl fun a _ => ?_
    have ha' : (u a % p) % p ≠ 0 := by
      rw [Nat.mod_mod]
      exact hu a
    rw [Units.coeHom_apply, primeDlog, dite_eq_left ha']
    exact (exists_pow_primeGen_eq p hp ha').choose_spec.2.trans (ZMod.natCast_mod (u a) p)
  rw [heq, ZMod.val_natCast]

private noncomputable def crtIdemp (s : ℕ) (ν : Fin s) : ℕ :=
  let Rν := ∏ μ ∈ univ.erase ν, crtPrime s μ
  have : Fact (crtPrime s ν).Prime := ⟨crtPrime_prime s ν⟩
  (Rν * ((Rν : ZMod (crtPrime s ν))⁻¹).val) % crtMod s

private theorem crtIdemp_mod_self (s : ℕ) (ν : Fin s) :
    crtIdemp s ν % crtPrime s ν = 1 := by
  have : Fact (crtPrime s ν).Prime := ⟨crtPrime_prime s ν⟩
  set Rν := ∏ μ ∈ univ.erase ν, crtPrime s μ
  have hdvd : crtPrime s ν ∣ crtMod s := Finset.dvd_prod_of_mem _ (mem_univ ν)
  have hcop : Nat.Coprime Rν (crtPrime s ν) :=
    Nat.Coprime.prod_left fun μ hμ => crtPrime_coprime s (ne_of_mem_erase hμ)
  have hne : (Rν : ZMod (crtPrime s ν)) ≠ 0 := fun h0 => by
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff Rν _).1 h0) (dvd_refl _)
    rw [hcop.gcd_eq_one] at hd
    exact (crtPrime_prime s ν).not_dvd_one hd
  dsimp only [crtIdemp]
  rw [Nat.mod_mod_of_dvd _ hdvd, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
    mul_inv_cancel₀ hne, ZMod.val_one]

private theorem crtIdemp_mod_ne (s : ℕ) {ν μ : Fin s} (h : μ ≠ ν) :
    crtIdemp s ν % crtPrime s μ = 0 := by
  have hdvd : crtPrime s μ ∣ crtMod s := Finset.dvd_prod_of_mem _ (mem_univ μ)
  have hdvdR : crtPrime s μ ∣ ∏ κ ∈ univ.erase ν, crtPrime s κ :=
    Finset.dvd_prod_of_mem _ (mem_erase.2 ⟨h, mem_univ μ⟩)
  dsimp only [crtIdemp]
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvdR _)

private theorem crt_reconstruct_mod {s P : ℕ} (hP : P < crtMod s) :
    (∑ ν : Fin s, ((P % crtPrime s ν) * crtIdemp s ν) % crtMod s) % crtMod s = P := by
  set S := ∑ ν : Fin s, ((P % crtPrime s ν) * crtIdemp s ν) % crtMod s
  have hmod (μ : Fin s) : S ≡ P [MOD crtPrime s μ] := by
    rw [Nat.ModEq, Finset.sum_nat_mod]
    have hdvd : crtPrime s μ ∣ crtMod s := Finset.dvd_prod_of_mem _ (mem_univ μ)
    have hterm (ν : Fin s) :
        (((P % crtPrime s ν) * crtIdemp s ν) % crtMod s) % crtPrime s μ =
        if ν = μ then P % crtPrime s μ else 0 := by
      rw [Nat.mod_mod_of_dvd _ hdvd]
      by_cases hνμ : ν = μ
      · subst hνμ
        rw [ite_eq_left rfl, Nat.mul_mod, crtIdemp_mod_self, mul_one, Nat.mod_mod, Nat.mod_mod]
      · rw [ite_eq_right hνμ, Nat.mul_mod, crtIdemp_mod_ne s (Ne.symm hνμ), mul_zero, Nat.zero_mod]
    simp_rw [hterm]
    rw [sum_ite_eq' univ μ (fun _ => P % crtPrime s μ), ite_eq_left (mem_univ μ), Nat.mod_mod]
  have hprod : ∀ T : Finset (Fin s), (∀ μ ∈ T, S ≡ P [MOD crtPrime s μ]) →
      S ≡ P [MOD ∏ μ ∈ T, crtPrime s μ] := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [Nat.modEq_one]
    | insert a T ha ih =>
      intro hT
      rw [Finset.prod_insert ha]
      have hcop : (crtPrime s a).Coprime (∏ μ ∈ T, crtPrime s μ) :=
        Nat.Coprime.prod_right fun μ hμ => crtPrime_coprime s fun heq => ha (heq ▸ hμ)
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
        ⟨hT a (mem_insert_self a T), ih fun μ hμ => hT μ (mem_insert_of_mem hμ)⟩
  exact Eq.trans (hprod univ fun μ _ => hmod μ) (Nat.mod_eq_of_lt hP)

/-! ### Six-stage CRT multiplication circuit -/

private noncomputable def mulModWeight (m w s : ℕ) (ν : Fin s) (a : Fin m) : Fin (m * w) → ℕ :=
  fun p =>
    let pair := finProdFinEquiv.symm p
    if pair.1 = a then 2 ^ pair.2.val % crtPrime s ν else 0

private theorem sum_mulModWeight_le (m w s : ℕ) (ν : Fin s) (a : Fin m) :
    ∑ p : Fin (m * w), mulModWeight m w s ν a p ≤ w * Nat.chebyshevPrimeBound s := by
  simp only [mulModWeight, sum_finProd_ite_fst, Equiv.symm_apply_apply]
  simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_card_nsmul (univ : Finset (Fin w)) _ (Nat.chebyshevPrimeBound s) fun _ _ =>
      (Nat.mod_lt _ (crtPrime_prime s ν).pos).le.trans (crtPrime_le s ν)

private theorem weightedSum_mulModWeight_mod (m w s : ℕ) (ν : Fin s) (a : Fin m)
    (x : BitString (m * w)) :
    (∑ p : Fin (m * w), mulModWeight m w s ν a p * (x p).toNat) % crtPrime s ν =
      (BitString.equivFin w (BitString.block x a) : ℕ) % crtPrime s ν := by
  simp only [mulModWeight, ite_mul, zero_mul, sum_finProd_ite_fst, Equiv.symm_apply_apply]
  rw [BitString.val_equivFin_eq_sum, Finset.sum_nat_mod,
    Finset.sum_nat_mod (f := fun j : Fin w => (BitString.block x a j).toNat * 2 ^ j.val)]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [BitString.block_apply]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mul_comm, ← Nat.mul_mod]

private def crtDlogBits (s : ℕ) : ℕ := Nat.size (Nat.chebyshevPrimeBound s)

private theorem two_pow_crtDlogBits_le (s : ℕ) :
    2 ^ crtDlogBits s ≤ 2 * Nat.chebyshevPrimeBound s := by
  have hpos : 0 < Nat.chebyshevPrimeBound s := by
    dsimp only [Nat.chebyshevPrimeBound]
    positivity
  have hle : crtDlogBits s ≤ Nat.log 2 (Nat.chebyshevPrimeBound s) + 1 := by
    rw [crtDlogBits, Nat.size_le]
    exact Nat.lt_pow_succ_log_self one_lt_two _
  have h1 := (Nat.pow_le_pow_right two_pos hle).trans_eq (pow_succ' 2 _)
  have h2 := Nat.pow_log_le_self 2 hpos.ne'
  omega

private noncomputable def mulStage1 (m w : ℕ) :
    Circuit signature (m * w)
      ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) :=
  let s := m * w + 1
  (packWords fun ν a =>
    weightedSymCircuit (mulModWeight m w s ν a) fun v => decide (v % crtPrime s ν = 0)).append
  (packWords fun ν ak =>
    let q := finProdFinEquiv.symm ak
    weightedSymCircuit (mulModWeight m w s ν q.1) fun v =>
      (primeDlog (crtPrime s ν) (crtPrime_prime s ν) v).testBit q.2.val)

private noncomputable def mulDlogWeight (m w : ℕ) (ν : Fin (m * w + 1)) :
    Fin ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) → ℕ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl _ => 0
    | .inr i =>
      let p := finProdFinEquiv.symm i
      let q := finProdFinEquiv.symm p.2
      if p.1 = ν then 2 ^ q.2.val else 0

private theorem sum_mulDlogWeight_le (m w : ℕ) (ν : Fin (m * w + 1)) :
    ∑ idx, mulDlogWeight m w ν idx ≤ 2 * m * Nat.chebyshevPrimeBound (m * w + 1) := by
  rw [sum_finSum]
  simp only [mulDlogWeight, Equiv.symm_apply_apply, sum_const_zero, zero_add, sum_finProd_ite_fst]
  rw [sum_finProd]
  refine (Finset.sum_le_card_nsmul univ _ (2 * Nat.chebyshevPrimeBound (m * w + 1))
    fun a _ => ?_).trans_eq ?_
  · simp only [Equiv.symm_apply_apply, Nat.sum_fin_two_pow]
    exact (Nat.sub_le _ 1).trans (two_pow_crtDlogBits_le _)
  · simp only [card_univ, Fintype.card_fin, smul_eq_mul]
    ring

private def litBit {w : ℕ} (k : Fin w) (b : Bool) : Circuit signature w 1 :=
  if b then bitWire k else notGate (bitWire k)

@[local simp] private theorem eval_litBit {w : ℕ} (k : Fin w) (b : Bool)
    (x : BitString w) (o : Fin 1) :
    (litBit k b).eval interpretation x o = decide (x k = b) := by
  cases b <;> simp [litBit]

private theorem litBit_budget {w : ℕ} (k : Fin w) (b : Bool) :
    HasBudget (litBit k b) 1 1 1 := by
  cases b
  · exact (HasBudget.bitWire k).notGate
  · exact (HasBudget.bitWire k).mono (by omega) (by omega) (by omega)

private def maskOrGate {n m : ℕ} (p : Fin m → Bool) (wire : Fin m → Fin n) :
    Circuit signature n 1 :=
  orGate fun i => if p i then bitWire (wire i) else constGate n false

private theorem eval_maskOrGate_of_oneHot {n m v : ℕ} (p : Fin m → Bool) (wire : Fin m → Fin n)
    (x : BitString n) (o : Fin 1) (hv : v < m)
    (hhot : ∀ i : Fin m, x (wire i) = decide (v = i.val)) :
    (maskOrGate p wire).eval interpretation x o = p ⟨v, hv⟩ := by
  rw [maskOrGate, eval_orGate, Bool.eq_iff_iff, decide_eq_true_iff]
  refine ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨⟨v, hv⟩, by simp [h, hhot]⟩⟩
  cases hp : p i
  · simp [hp] at hi
  · simp only [hp, ↓reduceIte, eval_bitWire, hhot, decide_eq_true_eq] at hi
    exact (Fin.ext hi.symm : i = ⟨v, hv⟩) ▸ hp

private theorem maskOrGate_budget {n m : ℕ} (p : Fin m → Bool) (wire : Fin m → Fin n) :
    HasBudget (maskOrGate p wire) 2 (m + 1) m := by
  refine (HasBudget.orGate (d := 1) (s := 1) (w := 0) fun i => ?_).mono le_rfl (by omega) (by omega)
  cases p i
  · exact HasBudget.constGate n false
  · exact (HasBudget.bitWire (wire i)).mono (by omega) (by omega) le_rfl

private theorem weightedSymCircuit_sq_budget {n B : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool)
    (h : ∑ i, w i ≤ B) (hB : 1 ≤ B) :
    HasBudget (weightedSymCircuit w f) 4 (4 * B + 5) (18 * B ^ 2) :=
  (HasBudget.weightedSymCircuit w f h).mono le_rfl le_rfl (by nlinarith)

private theorem nat_lt_iff_exists_bit {w X C : ℕ} (hX : X < 2 ^ w) (hC : C < 2 ^ w) :
    X < C ↔ ∃ j : Fin w, X.testBit j.val = false ∧ C.testBit j.val = true ∧
      ∀ k : Fin w, j.val < k.val → X.testBit k.val = C.testBit k.val := by
  have hiff : X < C ↔ toLex (BitString.highBits w X) < toLex (BitString.highBits w C) :=
    ((BitString.strictMono_highBits w).lt_iff_lt (a := ⟨X, hX⟩) (b := ⟨C, hC⟩)).symm
  rw [hiff]
  change (∃ i : Fin w, (∀ r : Fin w, r < i → BitString.highBits w X r = BitString.highBits w C r) ∧
      BitString.highBits w X i < BitString.highBits w C i) ↔ _
  simp only [BitString.highBits_apply_testBit hX, BitString.highBits_apply_testBit hC, Bool.lt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hhi, hXf, hCt⟩
    refine ⟨i.rev, hXf, hCt, fun k hk => ?_⟩
    simpa only [Fin.rev_rev] using hhi k.rev (by grind [Fin.lt_def])
  · rintro ⟨j, hXf, hCt, hhi⟩
    refine ⟨j.rev, fun r hr => hhi r.rev (by grind [Fin.lt_def]), ?_, ?_⟩
    · simpa [Fin.rev_rev] using hXf
    · simpa [Fin.rev_rev] using hCt

private def constLeCircuit (w C : ℕ) : Circuit signature w 1 :=
  if C < 2 ^ w then
    notGate <| orGate fun j : Fin w =>
      if C.testBit j.val then
        andGate fun k : Fin w =>
          if j.val < k.val then litBit k (C.testBit k.val)
          else if k = j then notGate (bitWire j)
          else constGate w true
      else constGate w false
  else
    constGate w false

private theorem eval_constLeCircuit (w C : ℕ) (x : BitString w) (o : Fin 1) :
    (constLeCircuit w C).eval interpretation x o =
      decide (C ≤ (BitString.equivFin w x : ℕ)) := by
  set X : ℕ := (BitString.equivFin w x : ℕ)
  have hXlt : X < 2 ^ w := (BitString.equivFin w x).isLt
  have htb (k : Fin w) : X.testBit k.val = x k := BitString.testBit_equivFin x k
  unfold constLeCircuit
  split_ifs with hC
  · rw [eval_notGate, eval_orGate, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_iff, ← not_lt, nat_lt_iff_exists_bit hXlt hC]
    refine not_congr (exists_congr fun j => ?_)
    cases hCj : C.testBit j.val
    · simp
    · simp only [↓reduceIte, eval_andGate, decide_eq_true_eq, true_and]
      refine ⟨fun hall => ⟨by simpa [← htb] using hall j, fun k hk => by
          simpa [hk, ← htb] using hall k⟩, fun ⟨hjX, hhi⟩ k => ?_⟩
      split_ifs with hjk hkj
      · simp [← htb, hhi k hjk]
      · subst hkj
        simp [← htb, hjX]
      · simp
  · rw [eval_constGate, eq_comm, decide_eq_false_iff_not]
    omega

private theorem constLeCircuit_budget (w C : ℕ) :
    HasBudget (constLeCircuit w C) 4 (w * (w + 1) + 2) (2 * w ^ 2 + w + 1) := by
  unfold constLeCircuit
  split_ifs
  · refine (HasBudget.orGate (d := 2) (s := w + 1) (w := 2 * w) fun j => ?_).notGate.mono
      le_rfl le_rfl (by nlinarith)
    split_ifs
    · refine (HasBudget.andGate (d := 1) (s := 1) (w := 1) fun k => ?_).mono
        le_rfl (by omega) (by omega)
      split_ifs
      · exact litBit_budget k _
      · exact (HasBudget.bitWire j).notGate
      · exact (HasBudget.constGate w true).mono le_rfl le_rfl (by omega)
    · exact (HasBudget.constGate w false).mono (by omega) (by omega) (by omega)
  · exact (HasBudget.constGate w false).mono (by omega) (by omega) (by omega)

private noncomputable def mulStage2Bit (m w : ℕ) (ν : Fin (m * w + 1))
    (c : Fin (Nat.chebyshevPrimeBound (m * w + 1))) :
    Circuit signature
      ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) 1 :=
  let s := m * w + 1
  let zeroProd := orGate fun a : Fin m =>
    bitWire (finSumFinEquiv (.inl (finProdFinEquiv (ν, a))))
  if c.val = 0 then
    zeroProd
  else if c.val < crtPrime s ν then
    and2Gate (notGate zeroProd)
      (weightedSymCircuit (mulDlogWeight m w ν) fun E =>
        decide ((((primeGen (crtPrime s ν) (crtPrime_prime s ν) ^ E :
          (ZMod (crtPrime s ν))ˣ) : ZMod (crtPrime s ν))).val = c.val))
  else
    constGate _ false

private noncomputable def mulStage2 (m w : ℕ) :
    Circuit signature
      ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1)))
      ((m * w + 1) * Nat.chebyshevPrimeBound (m * w + 1)) :=
  packWords (mulStage2Bit m w)

private noncomputable def mulStage3 (m w : ℕ) :
    Circuit signature
      ((m * w + 1) * Nat.chebyshevPrimeBound (m * w + 1))
      ((m * w + 1) * Nat.size (crtMod (m * w + 1))) :=
  let s := m * w + 1
  packWords fun ν k =>
    maskOrGate (fun c => ((c.val * crtIdemp s ν) % crtMod s).testBit k.val)
      (fun c => finProdFinEquiv (ν, c))

private noncomputable def crtSumBits (s : ℕ) : ℕ :=
  Nat.size (crtMod s) + Nat.log 2 s + 1

private noncomputable def mulStage5a (m w : ℕ) :
    Circuit signature (crtSumBits (m * w + 1))
      (crtSumBits (m * w + 1) + (m * w + 1)) :=
  let s := m * w + 1
  let R := crtMod s
  let WS := crtSumBits s
  (Circuit.id signature WS).append
    (Circuit.pi fun t : Fin s =>
      and2Gate (constLeCircuit WS (t.val * R))
        (notGate (constLeCircuit WS ((t.val + 1) * R))))

private noncomputable def mulStage5b (m w : ℕ) :
    Circuit signature (crtSumBits (m * w + 1) + (m * w + 1))
      (2 * crtSumBits (m * w + 1)) :=
  let s := m * w + 1
  let R := crtMod s
  let WS := crtSumBits s
  packWords ![fun k => bitWire (Fin.castAdd s k),
    fun k => maskOrGate (fun t : Fin s => ((2 ^ WS - t.val * R) % 2 ^ WS).testBit k.val)
      (fun t => Fin.natAdd WS t)]

private noncomputable def mulPadOut (WS outW : ℕ) : Circuit signature WS outW :=
  Circuit.pi fun j : Fin outW =>
    if hj : j.val < WS then bitWire ⟨j.val, hj⟩ else constGate WS false

/-- **Nonuniform CRT fixed-depth threshold circuit for iterated integer multiplication**
[BeameCookHoover1986; ReifTate1992]: multiplies `m` unsigned `w`-bit numbers and outputs the low
`outW` bits of their exact product in depth `≤ 48` and polynomial gate and wire count. -/
noncomputable def iteratedMulCircuit (m w outW : ℕ) : Circuit signature (m * w) outW :=
  let s := m * w + 1
  let WR := Nat.size (crtMod s)
  let WS := crtSumBits s
  (mulPadOut WS outW).comp
    ((iteratedAddCircuit 2 WS WS).comp
      ((mulStage5b m w).comp
        ((mulStage5a m w).comp
          ((iteratedAddCircuit s WR WS).comp
            ((mulStage3 m w).comp
              ((mulStage2 m w).comp (mulStage1 m w)))))))

/-! ### Correctness of `iteratedMulCircuit` -/

private theorem eval_mulStage1_stage2 (m w : ℕ) (x : BitString (m * w))
    (ν : Fin (m * w + 1)) (c : Fin (Nat.chebyshevPrimeBound (m * w + 1))) :
    ((mulStage2 m w).comp (mulStage1 m w)).eval interpretation x (finProdFinEquiv (ν, c)) =
      decide (iteratedMulVal m w x % crtPrime (m * w + 1) ν = c.val) := by
  let u : Fin m → ℕ := fun a => (BitString.equivFin w (BitString.block x a) : ℕ)
  set y1 := (mulStage1 m w).eval interpretation x
  have hy1_z (a : Fin m) :
      y1 (finSumFinEquiv (.inl (finProdFinEquiv (ν, a)))) =
        decide (u a % crtPrime (m * w + 1) ν = 0) := by
    simp only [y1, mulStage1, circuit_simps, finSumFinEquiv_apply_left, eval_packWords,
      eval_weightedSymCircuit]
    rw [weightedSum_mulModWeight_mod]
  have hy1_d (a : Fin m) (k : Fin (crtDlogBits (m * w + 1))) :
      y1 (finSumFinEquiv (.inr (finProdFinEquiv (ν, finProdFinEquiv (a, k))))) =
        (primeDlog (crtPrime (m * w + 1) ν) (crtPrime_prime (m * w + 1) ν) (u a)).testBit
          k.val := by
    simp only [y1, mulStage1, circuit_simps, finSumFinEquiv_apply_right, eval_packWords,
      Equiv.symm_apply_apply, eval_weightedSymCircuit]
    rw [← primeDlog_mod, weightedSum_mulModWeight_mod, primeDlog_mod]
  have hzero_iff :
      (orGate fun a : Fin m =>
          bitWire (finSumFinEquiv (.inl (finProdFinEquiv (ν, a))))).eval interpretation y1 0 =
          true ↔
        iteratedMulVal m w x % crtPrime (m * w + 1) ν = 0 := by
    have : Fact (crtPrime (m * w + 1) ν).Prime := ⟨crtPrime_prime (m * w + 1) ν⟩
    have hiff (n : ℕ) :
        crtPrime (m * w + 1) ν ∣ n ↔ (n : ZMod (crtPrime (m * w + 1) ν)) = 0 :=
      (ZMod.natCast_eq_zero_iff n _).symm
    simp only [eval_orGate, decide_eq_true_iff, eval_bitWire, hy1_z, ← Nat.dvd_iff_mod_eq_zero,
      hiff]
    change (∃ a : Fin m, (u a : ZMod (crtPrime (m * w + 1) ν)) = 0) ↔
      ((∏ a : Fin m, u a : ℕ) : ZMod (crtPrime (m * w + 1) ν)) = 0
    rw [Nat.cast_prod, Finset.prod_eq_zero_iff]
    simp only [mem_univ, true_and]
  have hdlog_sum :
      ∑ idx, mulDlogWeight m w ν idx * (y1 idx).toNat =
        ∑ a : Fin m, primeDlog (crtPrime (m * w + 1) ν) (crtPrime_prime (m * w + 1) ν) (u a) := by
    rw [sum_finSum]
    simp only [mulDlogWeight, Equiv.symm_apply_apply, zero_mul, sum_const_zero, zero_add,
      ite_mul, sum_finProd_ite_fst]
    rw [sum_finProd]
    refine sum_congr rfl fun a _ => ?_
    have hlt : primeDlog (crtPrime (m * w + 1) ν) (crtPrime_prime (m * w + 1) ν) (u a) <
        2 ^ crtDlogBits (m * w + 1) :=
      ((primeDlog_lt _ _ _).trans_le (crtPrime_le _ ν)).trans
        (Nat.lt_size_self (Nat.chebyshevPrimeBound (m * w + 1)))
    rw [← Nat.sum_two_pow_mul_testBit hlt]
    exact sum_congr rfl fun k _ => by simp only [Equiv.symm_apply_apply, hy1_d]
  rw [Circuit.eval_comp, mulStage2, eval_packWords]
  dsimp only [mulStage2Bit]
  split_ifs with hc0 hclt
  · rw [hc0, Bool.eq_iff_iff, decide_eq_true_iff]
    exact hzero_iff
  · rw [eval_and2Gate, eval_notGate, eval_weightedSymCircuit, hdlog_sum,
      Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      decide_eq_true_iff, decide_eq_true_iff, ne_eq]
    dsimp only [y1] at hzero_iff
    rw [not_congr hzero_iff]
    have hall_of_nz : iteratedMulVal m w x % crtPrime (m * w + 1) ν ≠ 0 →
        ∀ a : Fin m, u a % crtPrime (m * w + 1) ν ≠ 0 := fun hnz a ha =>
      hnz (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero ha)
        (Finset.dvd_prod_of_mem u (mem_univ a))))
    refine ⟨fun ⟨hnz, hval⟩ =>
        (primeGen_pow_sum_dlog_val _ (crtPrime_prime _ ν) u (hall_of_nz hnz)).symm.trans hval,
      fun heq => ⟨by omega,
        (primeGen_pow_sum_dlog_val _ (crtPrime_prime _ ν) u (hall_of_nz (by omega))).trans heq⟩⟩
  · rw [eval_constGate, eq_comm, decide_eq_false_iff_not]
    have hmodlt := Nat.mod_lt (iteratedMulVal m w x) (crtPrime_prime (m * w + 1) ν).pos
    omega

private noncomputable def crtSumVal (m w : ℕ) (x : BitString (m * w)) : ℕ :=
  ∑ ν : Fin (m * w + 1),
    ((iteratedMulVal m w x % crtPrime (m * w + 1) ν) * crtIdemp (m * w + 1) ν) %
      crtMod (m * w + 1)

private theorem crtSumVal_lt_mul (m w : ℕ) (x : BitString (m * w)) :
    crtSumVal m w x < (m * w + 1) * crtMod (m * w + 1) := by
  have hne : (univ : Finset (Fin (m * w + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, mem_univ _⟩
  calc crtSumVal m w x < ∑ _ν : Fin (m * w + 1), crtMod (m * w + 1) :=
        sum_lt_sum_of_nonempty hne fun _ _ => Nat.mod_lt _ (crtMod_pos (m * w + 1))
    _ = (m * w + 1) * crtMod (m * w + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem mul_crtMod_lt_two_pow_crtSumBits (s : ℕ) :
    s * crtMod s < 2 ^ crtSumBits s := by
  calc s * crtMod s
      < 2 ^ (Nat.log 2 s + 1) * 2 ^ Nat.size (crtMod s) :=
        Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self one_lt_two s) (Nat.lt_size_self (crtMod s))
    _ = 2 ^ crtSumBits s := by
        rw [← pow_add]
        dsimp only [crtSumBits]
        congr 1
        omega

private theorem eval_mulStage3_stage4 (m w : ℕ) (x : BitString (m * w)) :
    (BitString.equivFin (crtSumBits (m * w + 1))
      (((iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
          (crtSumBits (m * w + 1))).comp
        ((mulStage3 m w).comp ((mulStage2 m w).comp (mulStage1 m w)))).eval interpretation x) : ℕ) =
      crtSumVal m w x := by
  let s := m * w + 1
  set y2 := ((mulStage2 m w).comp (mulStage1 m w)).eval interpretation x
  set y3 := (mulStage3 m w).eval interpretation y2
  set y4 := (iteratedAddCircuit s (Nat.size (crtMod s)) (crtSumBits s)).eval interpretation y3
  have hSCRT_eq : iteratedAddVal s (Nat.size (crtMod s)) y3 = crtSumVal m w x := by
    rw [show y3 = (mulStage3 m w).eval interpretation y2 from rfl, mulStage3,
      iteratedAddVal_eval_packWords]
    refine sum_congr rfl fun ν _ => ?_
    have hclt : iteratedMulVal m w x % crtPrime s ν < Nat.chebyshevPrimeBound s :=
      (Nat.mod_lt _ (crtPrime_prime s ν).pos).trans_le (crtPrime_le s ν)
    rw [show (fun k : Fin (Nat.size (crtMod s)) =>
        (maskOrGate (fun c : Fin (Nat.chebyshevPrimeBound s) =>
          ((c.val * crtIdemp s ν) % crtMod s).testBit k.val)
          (fun c => finProdFinEquiv (ν, c))).eval interpretation y2 0) =
        fun k => (((iteratedMulVal m w x % crtPrime s ν) * crtIdemp s ν) %
          crtMod s).testBit k.val from
      funext fun k => eval_maskOrGate_of_oneHot _ _ y2 0 hclt
        (fun c => eval_mulStage1_stage2 m w x ν c),
      BitString.val_equivFin_testBit
        ((Nat.mod_lt _ (crtMod_pos s)).trans (Nat.lt_size_self (crtMod s)))]
  have hy4_eq :
      (((iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
          (crtSumBits (m * w + 1))).comp
        ((mulStage3 m w).comp ((mulStage2 m w).comp (mulStage1 m w)))).eval
          interpretation x) = y4 := by
    simp only [y4, y3, y2, Circuit.eval_comp]
    rfl
  rw [hy4_eq]
  refine val_equivFin_eq_of_testBit
    ((crtSumVal_lt_mul m w x).trans (mul_crtMod_lt_two_pow_crtSumBits s)) fun k => ?_
  simp only [y4, eval_iteratedAddCircuit, hSCRT_eq]

private theorem eval_mulStage5_stage6 (m w : ℕ) (y4 : BitString (crtSumBits (m * w + 1)))
    {SCRT : ℕ} (hy4_val : (BitString.equivFin (crtSumBits (m * w + 1)) y4 : ℕ) = SCRT)
    (hSCRT_lt_sR : SCRT < (m * w + 1) * crtMod (m * w + 1)) :
    iteratedAddVal 2 (crtSumBits (m * w + 1))
        (((mulStage5b m w).comp (mulStage5a m w)).eval interpretation y4) %
        2 ^ crtSumBits (m * w + 1) =
      SCRT % crtMod (m * w + 1) := by
  let s := m * w + 1
  let R := crtMod s
  let WS := crtSumBits s
  set y5a := (mulStage5a m w).eval interpretation y4
  let Q : ℕ := SCRT / R
  have hRpos : 0 < R := crtMod_pos s
  have hQlt : Q < s := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hSCRT_lt : SCRT < 2 ^ WS := hSCRT_lt_sR.trans (mul_crtMod_lt_two_pow_crtSumBits s)
  have hR_lt_WS : R < 2 ^ WS :=
    (Nat.lt_size_self R).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _ |>.trans
      (Nat.le_add_right _ _)))
  have hy5a_R (t : Fin s) : y5a (Fin.natAdd (crtSumBits (m * w + 1)) t) = decide (Q = t.val) := by
    simp only [y5a, mulStage5a, circuit_simps, eval_and2Gate, eval_notGate, eval_constLeCircuit,
      hy4_val]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨fun ⟨hge, hlt⟩ => ?_, fun hQt => ?_⟩
    · refine Nat.div_eq_of_lt_le hge ?_
      dsimp only [R, s]
      omega
    rw [← hQt]
    refine ⟨Nat.div_mul_le_self SCRT R, ?_⟩
    have := Nat.lt_div_mul_add (a := SCRT) (b := R) hRpos
    dsimp only [R, Q, s] at this ⊢
    rw [Nat.add_mul, one_mul]
    omega
  have hsum2 :
      iteratedAddVal 2 WS (((mulStage5b m w).comp (mulStage5a m w)).eval interpretation y4) =
        SCRT + (2 ^ WS - Q * R) % 2 ^ WS := by
    rw [Circuit.eval_comp, mulStage5b, iteratedAddVal_eval_packWords, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_bitWire]
    have h0 : (fun k : Fin WS => y5a (Fin.castAdd (m * w + 1) k)) = y4 :=
      funext fun k => by
        simp only [y5a, mulStage5a, circuit_simps, Circuit.id]
        rfl
    have h1 : (fun k : Fin WS =>
        (maskOrGate (fun t : Fin s => ((2 ^ WS - t.val * R) % 2 ^ WS).testBit k.val)
          (fun t => Fin.natAdd WS t)).eval interpretation y5a 0) =
        fun k => ((2 ^ WS - Q * R) % 2 ^ WS).testBit k.val :=
      funext fun k => eval_maskOrGate_of_oneHot _ _ y5a 0 hQlt hy5a_R
    rw [show (fun k : Fin WS => y5a (Fin.castAdd s k)) = y4 from h0, hy4_val, h1,
      BitString.val_equivFin_testBit (Nat.mod_lt _ (Nat.two_pow_pos WS))]
  rw [hsum2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hQR_le : Q * R ≤ SCRT := Nat.div_mul_le_self SCRT R
  have hdm : SCRT = Q * R + SCRT % R := by
    have := (Nat.div_add_mod SCRT R).symm
    rwa [Nat.mul_comm] at this
  have htot : SCRT + (2 ^ WS - Q * R) = SCRT % R + 2 ^ WS := by omega
  rw [htot, Nat.add_mod_right, Nat.mod_eq_of_lt ((Nat.mod_lt _ hRpos).trans hR_lt_WS)]

/-- `iteratedMulCircuit m w outW` computes the low `outW` bits of `iteratedMulVal m w x`. -/
theorem eval_iteratedMulCircuit (m w outW : ℕ) (x : BitString (m * w)) (j : Fin outW) :
    (iteratedMulCircuit m w outW).eval interpretation x j =
      (iteratedMulVal m w x).testBit j.val := by
  have hP_lt := iteratedMulVal_lt_crtMod m w x
  have hR_lt_WS : crtMod (m * w + 1) < 2 ^ crtSumBits (m * w + 1) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  set y4 := ((iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
    (crtSumBits (m * w + 1))).comp
    ((mulStage3 m w).comp ((mulStage2 m w).comp (mulStage1 m w)))).eval interpretation x
  have hadd6_mod :
      iteratedAddVal 2 (crtSumBits (m * w + 1))
          (((mulStage5b m w).comp (mulStage5a m w)).eval interpretation y4) %
          2 ^ crtSumBits (m * w + 1) =
        iteratedMulVal m w x :=
    (eval_mulStage5_stage6 m w y4 (eval_mulStage3_stage4 m w x) (crtSumVal_lt_mul m w x)).trans
      (crt_reconstruct_mod hP_lt)
  simp only [iteratedMulCircuit, Circuit.eval_comp, mulPadOut, Circuit.eval_pi]
  split_ifs with hj
  · rw [eval_bitWire, eval_iteratedAddCircuit]
    have htb := Nat.testBit_mod_two_pow
      (iteratedAddVal 2 (crtSumBits (m * w + 1))
        (((mulStage5b m w).comp (mulStage5a m w)).eval interpretation y4))
      (crtSumBits (m * w + 1)) j.val
    rw [hadd6_mod, decide_eq_true hj, Bool.true_and] at htb
    simpa only [y4, Circuit.eval_comp] using htb.symm
  · rw [eval_constGate]
    exact (Nat.testBit_lt_two_pow ((hP_lt.trans hR_lt_WS).trans_le
      (Nat.pow_le_pow_right two_pos (by omega)))).symm

/-! ### Simultaneous depth, gate-count, and wire-count budget -/

/-- Coarse polynomial bound `poly(m, w, outW)` covering both gate count and wire count of
`iteratedMulCircuit m w outW`. -/
@[expose] def iteratedMulWireBound (m w outW : ℕ) : ℕ :=
  let s := m * w + 1
  200000 * (m + 1) ^ 4 * (w + 1) ^ 4 * (s + 1) ^ 10 + outW + 20000

private theorem crtSumBits_le {s : ℕ} (hs : 1 ≤ s) : crtSumBits s ≤ 8 * (s + 1) ^ 3 := by
  dsimp only [crtSumBits]
  have h1 := size_crtMod_le_cube hs
  have h2 := Nat.log_le_self 2 s
  have hs1 : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow 3 (s + 1) (Nat.succ_pos s)
  have hs2 : s + 1 ≤ (s + 1) ^ 3 :=
    (pow_one (s + 1)).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos s) (by decide))
  omega

private theorem crtDlogBits_le (s : ℕ) : crtDlogBits s ≤ 6 * (s + 1) ^ 2 :=
  (Nat.size_le.2 Nat.lt_two_pow_self).trans (crtPrimeBound_le s)

private def mulUnitBudget (m w : ℕ) : ℕ :=
  (m + 1) ^ 4 * (w + 1) ^ 4 * ((m * w + 1) + 1) ^ 10

private theorem mulUnitBudget_ge (m w a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 10) :
    (m + 1) ^ a * (w + 1) ^ b * ((m * w + 1) + 1) ^ c ≤ mulUnitBudget m w :=
  Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos m) ha)
      (Nat.pow_le_pow_right (Nat.succ_pos w) hb))
    (Nat.pow_le_pow_right (Nat.succ_pos _) hc)

private theorem mulStage1_2_budget (m w : ℕ) :
    HasBudget ((mulStage2 m w).comp (mulStage1 m w)) 9
      (21000 * mulUnitBudget m w) (25000 * mulUnitBudget m w) := by
  set s := m * w + 1
  set S := s + 1
  have hleU {c C a b k x : ℕ}
      (hx : x ≤ c * ((m + 1) ^ a * (w + 1) ^ b * S ^ k))
      (hc : c ≤ C) (ha : a ≤ 4) (hb : b ≤ 4) (hk : k ≤ 10) : x ≤ C * mulUnitBudget m w :=
    hx.trans (Nat.mul_le_mul hc (mulUnitBudget_ge m w a b k ha hb hk))
  have hM1 (ν : Fin s) (a : Fin m) :
      ∑ p : Fin (m * w), mulModWeight m w s ν a p ≤ 6 * (w + 1) * S ^ 2 :=
    (sum_mulModWeight_le m w s ν a).trans <|
      (Nat.mul_le_mul (Nat.le_add_right w 1) (crtPrimeBound_le s)).trans_eq (by ring)
  have hpos1 : 1 ≤ 6 * (w + 1) * S ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos w)) (pow_pos (Nat.succ_pos s) 2)
  have hst1 : HasBudget (mulStage1 m w) 4
      (1000 * mulUnitBudget m w) (5000 * mulUnitBudget m w) := by
    have hL := HasBudget.packWords (word := fun ν a =>
        weightedSymCircuit (mulModWeight m w s ν a) fun v => decide (v % crtPrime s ν = 0))
      fun ν a => weightedSymCircuit_sq_budget _ _ (hM1 ν a) hpos1
    have hR := HasBudget.packWords (word := fun ν (ak : Fin (m * crtDlogBits s)) =>
        let q := finProdFinEquiv.symm ak
        weightedSymCircuit (mulModWeight m w s ν q.1) fun v =>
          (primeDlog (crtPrime s ν) (crtPrime_prime s ν) v).testBit q.2.val)
      fun ν ak => weightedSymCircuit_sq_budget _ _ (hM1 ν (finProdFinEquiv.symm ak).1) hpos1
    have hcnt : s * m + s * (m * crtDlogBits s) ≤ 7 * (m + 1) * S ^ 3 := by
      have hS13 : S ≤ S ^ 3 :=
        (pow_one S).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos s) (by decide))
      have h1 : s * m ≤ (m + 1) * S ^ 3 := by
        have hsm : s * m ≤ S * (m + 1) :=
          Nat.mul_le_mul (Nat.le_add_right s 1) (Nat.le_add_right m 1)
        nlinarith
      have h2 : s * (m * crtDlogBits s) ≤ 6 * (m + 1) * S ^ 3 :=
        (Nat.mul_le_mul (Nat.le_add_right s 1)
          (Nat.mul_le_mul (Nat.le_add_right m 1) (crtDlogBits_le s))).trans_eq (by ring)
      linarith
    have hws_s : 4 * (6 * (w + 1) * S ^ 2) + 5 ≤ 32 * (w + 1) * S ^ 2 := by
      have : 1 ≤ (w + 1) * S ^ 2 := Nat.mul_pos (Nat.succ_pos w) (pow_pos (Nat.succ_pos s) 2)
      nlinarith
    refine (hL.append hR).mono (by omega) ?_ ?_
    · exact hleU (c := 224) (a := 1) (b := 1) (k := 5)
        (((show _ = (s * m + s * (m * crtDlogBits s)) * (4 * (6 * (w + 1) * S ^ 2) + 5) by ring
          ).trans_le (Nat.mul_le_mul hcnt hws_s)).trans_eq (by ring))
        (by decide) (by decide) (by decide) (by decide)
    · exact hleU (c := 4536) (a := 1) (b := 2) (k := 7)
        (((show _ = (s * m + s * (m * crtDlogBits s)) * (18 * (6 * (w + 1) * S ^ 2) ^ 2) by ring
          ).trans_le (Nat.mul_le_mul_right _ hcnt)).trans_eq (by ring))
        (by decide) (by decide) (by decide) (by decide)
  have hst2 : HasBudget (mulStage2 m w) 5
      (20000 * mulUnitBudget m w) (20000 * mulUnitBudget m w) := by
    have hM2 (ν : Fin s) : ∑ idx, mulDlogWeight m w ν idx ≤ 12 * (m + 1) * S ^ 2 :=
      (sum_mulDlogWeight_le m w ν).trans <|
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_right m 1))
          (crtPrimeBound_le s)).trans_eq (by ring)
    have hpos2 : 1 ≤ 12 * (m + 1) * S ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos m)) (pow_pos (Nat.succ_pos s) 2)
    have hm_le : m + 3 ≤ 4 * (m + 1) ^ 2 * S ^ 4 := by
      have : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S (Nat.succ_pos s)
      have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) (m + 1)
      nlinarith
    have hbit (ν : Fin s) (c : Fin (Nat.chebyshevPrimeBound s)) :
        HasBudget (mulStage2Bit m w ν c) 5 (60 * (m + 1) * S ^ 2) (2600 * (m + 1) ^ 2 * S ^ 4) := by
      dsimp only [mulStage2Bit]
      have hz : HasBudget (orGate fun a : Fin m =>
          bitWire (n := s * m + s * (m * crtDlogBits s))
            (finSumFinEquiv (.inl (finProdFinEquiv (ν, a))))) 1 1 m :=
        (HasBudget.orGate fun _ => HasBudget.bitWire _).mono le_rfl (by omega) (by omega)
      split_ifs
      · exact hz.mono (by omega) (by nlinarith) (by nlinarith)
      · exact (hz.notGate.and2Gate (weightedSymCircuit_sq_budget _ _ (hM2 ν) hpos2)).mono
          (by omega) (by nlinarith) (by nlinarith)
      · exact (HasBudget.constGate _ false).mono (by omega) (by nlinarith) (by omega)
    have hcnt2 : s * Nat.chebyshevPrimeBound s ≤ 6 * S ^ 3 :=
      (Nat.mul_le_mul (Nat.le_add_right s 1) (crtPrimeBound_le s)).trans_eq (by ring)
    refine (HasBudget.packWords hbit).mono le_rfl ?_ ?_
    · exact hleU (c := 360) (a := 1) (b := 0) (k := 5)
        ((Nat.mul_le_mul_right _ hcnt2).trans_eq (by ring))
        (by decide) (by decide) (by decide) (by decide)
    · exact hleU (c := 15600) (a := 2) (b := 0) (k := 7)
        ((Nat.mul_le_mul_right _ hcnt2).trans_eq (by ring))
        (by decide) (by decide) (by decide) (by decide)
  exact (hst2.comp hst1).mono (by omega) (by omega) (by omega)

private theorem mulStage3_6_budget (m w outW : ℕ) :
    HasBudget (Threshold.iteratedMulCircuit m w outW) 48
      (21000 * mulUnitBudget m w + 150000 * ((m * w + 1) + 1) ^ 10 + outW + 20000)
      (25000 * mulUnitBudget m w + 150000 * ((m * w + 1) + 1) ^ 10 + outW + 20000) := by
  set s := m * w + 1
  set S := s + 1
  have hS2 : 2 ≤ S := by omega
  have hSpos : 1 ≤ S := Nat.succ_pos s
  have hWR : Nat.size (crtMod s) ≤ 6 * S ^ 3 := size_crtMod_le_cube (Nat.succ_pos _)
  have hWS : crtSumBits s ≤ 8 * S ^ 3 := crtSumBits_le (Nat.succ_pos _)
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hSpos
  have hS3 : S ≤ S ^ 3 := (pow_one S).symm.trans_le (Nat.pow_le_pow_right hSpos (by decide))
  have h2_10 : 1024 ≤ S ^ 10 := by simpa using two_pow_mul_pow_le (a := 0) (b := 10) hS2 (by decide)
  have h3_10 : 128 * S ^ 3 ≤ S ^ 10 := two_pow_mul_pow_le (a := 3) (b := 10) hS2 (by decide)
  have h5_10 : S ^ 5 ≤ S ^ 10 := Nat.pow_le_pow_right hSpos (by decide)
  have h7_10 : S ^ 7 ≤ S ^ 10 := Nat.pow_le_pow_right hSpos (by decide)
  have h9_10 : S ^ 9 ≤ S ^ 10 := Nat.pow_le_pow_right hSpos (by decide)
  have hst3 : HasBudget (mulStage3 m w) 2 (100 * S ^ 10) (100 * S ^ 10) := by
    have hPmax : Nat.chebyshevPrimeBound s ≤ 6 * S ^ 2 := crtPrimeBound_le s
    have h1 : s * Nat.size (crtMod s) ≤ 6 * S ^ 4 :=
      (Nat.mul_le_mul (Nat.le_add_right s 1) hWR).trans_eq (by ring)
    have h2 : Nat.chebyshevPrimeBound s + 1 ≤ 7 * S ^ 2 := by
      have : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hSpos
      omega
    refine (HasBudget.packWords fun _ _ => maskOrGate_budget _ _).mono le_rfl ?_ ?_
    · exact ((Nat.mul_le_mul h1 h2).trans_eq (by ring)).trans
        (Nat.mul_le_mul (by decide : 42 ≤ 100) (Nat.pow_le_pow_right hSpos (by decide : 6 ≤ 10)))
    · exact ((Nat.mul_le_mul h1 hPmax).trans_eq (by ring)).trans
        (Nat.mul_le_mul (by decide : 36 ≤ 100) (Nat.pow_le_pow_right hSpos (by decide : 6 ≤ 10)))
  have hst4 : HasBudget (iteratedAddCircuit s (Nat.size (crtMod s)) (crtSumBits s)) 14
      (20000 * S ^ 10 + 20) (20000 * S ^ 10 + 20) := by
    have hadd := iteratedAddCircuit_budget_uniform (m := s) (w := Nat.size (crtMod s))
      (outW := crtSumBits s) (M := S) (W := 8 * S ^ 3) le_rfl (by omega) hWS
    have : 60 * (8 * S ^ 3 + 2 * S) * S ^ 4 + 20 * (8 * S ^ 3) ^ 3 +
        120 * (8 * S ^ 3) * S ^ 2 = 480 * S ^ 7 + 1080 * S ^ 5 + 10240 * S ^ 9 := by ring
    exact hadd.mono le_rfl (by nlinarith) (by nlinarith)
  have hst5a : HasBudget (mulStage5a m w) 6 (200 * S ^ 10) (400 * S ^ 10) := by
    have hWS_sq : crtSumBits s ^ 2 ≤ 64 * S ^ 6 :=
      (Nat.pow_le_pow_left hWS 2).trans_eq (by ring)
    have h1_6 : 1 ≤ S ^ 6 := Nat.one_le_pow 6 S hSpos
    have h3_6 : S ^ 3 ≤ S ^ 6 := Nat.pow_le_pow_right hSpos (by decide)
    have hpi : HasBudget (Circuit.pi fun t : Fin s =>
        and2Gate (constLeCircuit (crtSumBits s) (t.val * crtMod s))
          (notGate (constLeCircuit (crtSumBits s) ((t.val + 1) * crtMod s))))
        6 (s * (168 * S ^ 6)) (s * (320 * S ^ 6)) :=
      HasBudget.pi fun _ =>
        ((constLeCircuit_budget _ _).and2Gate (constLeCircuit_budget _ _).notGate).mono
          (by omega) (by nlinarith) (by nlinarith)
    have hs1 : s * (168 * S ^ 6) ≤ 200 * S ^ 10 :=
      ((Nat.mul_le_mul_right _ (Nat.le_add_right s 1)).trans_eq (by ring)).trans
        (Nat.mul_le_mul (by decide : 168 ≤ 200) h7_10)
    have hs2 : s * (320 * S ^ 6) ≤ 400 * S ^ 10 :=
      ((Nat.mul_le_mul_right _ (Nat.le_add_right s 1)).trans_eq (by ring)).trans
        (Nat.mul_le_mul (by decide : 320 ≤ 400) h7_10)
    exact ((HasBudget.id _).append hpi).mono (by omega) (by omega) (by omega)
  have hst5b : HasBudget (mulStage5b m w) 2 (20 * S ^ 10) (20 * S ^ 10) := by
    have hpack : HasBudget (mulStage5b m w) 2 (2 * crtSumBits s * S) (2 * crtSumBits s * S) :=
      HasBudget.packWords fun i _ => by
        fin_cases i
        · exact (HasBudget.bitWire _).mono (by omega) (by omega) (by omega)
        · exact (maskOrGate_budget _ _).mono le_rfl le_rfl (Nat.le_add_right s 1)
    have hle : 2 * crtSumBits s * S ≤ 20 * S ^ 10 :=
      ((Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hWS)).trans_eq (by ring)).trans
        (Nat.mul_le_mul (by decide : 16 ≤ 20) (Nat.pow_le_pow_right hSpos (by decide : 4 ≤ 10)))
    exact hpack.mono le_rfl hle hle
  have hst6a : HasBudget (iteratedAddCircuit 2 (crtSumBits s) (crtSumBits s)) 14
      (100000 * S ^ 10 + 20) (100000 * S ^ 10 + 20) := by
    have hadd := iteratedAddCircuit_budget_uniform (m := 2) (w := crtSumBits s)
      (outW := crtSumBits s) (M := 3) (W := 10 * S ^ 3) le_rfl (by omega) (by omega)
    have : 60 * (10 * S ^ 3 + 2 * 3) * 3 ^ 4 + 20 * (10 * S ^ 3) ^ 3 +
        120 * (10 * S ^ 3) * 3 ^ 2 = 20000 * S ^ 9 + 59400 * S ^ 3 + 29160 := by ring
    exact hadd.mono le_rfl (by nlinarith) (by nlinarith)
  have hst6b : HasBudget (mulPadOut (crtSumBits s) outW) 1 outW 0 := by
    refine (HasBudget.pi (d := 1) (s := 1) (w := 0) fun _ => ?_).mono le_rfl (by omega) (by omega)
    split_ifs
    · exact (HasBudget.bitWire _).mono (by omega) (by omega) le_rfl
    · exact HasBudget.constGate _ false
  have h12 := mulStage1_2_budget m w
  refine (hst6b.comp (hst6a.comp (hst5b.comp (hst5a.comp (hst4.comp (hst3.comp h12)))))).mono
    (by omega) ?_ ?_
  · dsimp only [S, s]
    omega
  · dsimp only [S, s]
    omega

/-- Simultaneous depth-`48`, polynomial gate-count, and polynomial wire-count budget for
`iteratedMulCircuit m w outW`. -/
theorem IteratedArithmetic.iteratedMulCircuit_budget (m w outW : ℕ) :
    HasBudget (Threshold.iteratedMulCircuit m w outW) 48
      (iteratedMulWireBound m w outW) (iteratedMulWireBound m w outW) := by
  have hS10 : ((m * w + 1) + 1) ^ 10 ≤ mulUnitBudget m w := by
    simpa only [pow_zero, one_mul] using
      mulUnitBudget_ge m w 0 0 10 (by decide) (by decide) (by decide)
  have hbd : 200000 * mulUnitBudget m w + outW + 20000 = iteratedMulWireBound m w outW := by
    dsimp only [mulUnitBudget, iteratedMulWireBound]
    ring
  refine (mulStage3_6_budget m w outW).mono le_rfl ?_ ?_
  · rw [← hbd]
    omega
  · rw [← hbd]
    omega

/-- `iteratedMulCircuit m w outW` has fixed depth at most `48`. -/
theorem depth_iteratedMulCircuit_le (m w outW : ℕ) :
    (iteratedMulCircuit m w outW).depth ≤ 48 :=
  (iteratedMulCircuit_budget m w outW).depth_le

/-- Polynomial gate-count and wire-count bounds for `iteratedMulCircuit m w outW`. -/
theorem size_and_totalFanIn_iteratedMulCircuit_le (m w outW : ℕ) :
    (iteratedMulCircuit m w outW).size ≤ iteratedMulWireBound m w outW ∧
    (iteratedMulCircuit m w outW).totalFanIn ≤ iteratedMulWireBound m w outW :=
  (iteratedMulCircuit_budget m w outW).size_and_totalFanIn

/-- **Nonuniform CRT iterated integer multiplication in fixed-depth `TC⁰`**
[BeameCookHoover1986; ReifTate1992]: `m` unsigned `w`-bit numbers are multiplied in fixed depth
`≤ 48` with gate and wire counts bounded by `iteratedMulWireBound m w outW = poly(m, w, outW)`. -/
theorem exists_iteratedMul_circuit (m w outW : ℕ) :
    ∃ C : Circuit signature (m * w) outW,
      (∀ x j, C.eval interpretation x j = (iteratedMulVal m w x).testBit j.val) ∧
      C.depth ≤ 48 ∧
      C.size ≤ iteratedMulWireBound m w outW ∧
      C.totalFanIn ≤ iteratedMulWireBound m w outW :=
  ⟨iteratedMulCircuit m w outW, eval_iteratedMulCircuit m w outW,
    (iteratedMulCircuit_budget m w outW).depth_le,
    (iteratedMulCircuit_budget m w outW).size_le,
    (iteratedMulCircuit_budget m w outW).totalFanIn_le⟩

end Cslib.Circuits.Boolean.Threshold

/-! ### Iterated integer multiplication language in `TC0Wires` and `TC0` -/

namespace Cslib.Circuits.Boolean

open Finset BitString Threshold Threshold.IteratedArithmetic

/-- Input layout bound: for `k = Nat.sqrt (N / 2)`, `k² + Nat.size (k²) ≤ N`. -/
theorem mulLang_layout_le (N : ℕ) :
    Nat.sqrt (N / 2) * Nat.sqrt (N / 2) + Nat.size (Nat.sqrt (N / 2) * Nat.sqrt (N / 2)) ≤ N := by
  set k := Nat.sqrt (N / 2)
  have hk2 : k * k ≤ N / 2 := Nat.sqrt_le (N / 2)
  have hsz : Nat.size (k * k) ≤ k * k := Nat.size_le.2 Nat.lt_two_pow_self
  omega

/-- **Iterated integer multiplication decision language** [BeameCookHoover1986; ReifTate1992]:
on an input word of length `N`, let `k = ⌊√(N / 2)⌋`; read `k` unsigned `k`-bit integers from the
first `k²` bits and a bit index `i` from the next `Nat.size (k²)` bits, and accept iff `i < k²`
and bit `i` of their product is `true`. -/
@[expose] def iteratedMulLanguage : Language Bool :=
  Language.ofSlices fun N x =>
    let k := Nat.sqrt (N / 2)
    let idxW := Nat.size (k * k)
    have hlay : k * k + idxW ≤ N := mulLang_layout_le N
    let words : BitString (k * k) := fun p => x ⟨p.val, by omega⟩
    let idxBits : BitString idxW := fun r => x ⟨k * k + r.val, by omega⟩
    let idxVal : ℕ := (BitString.equivFin idxW idxBits : ℕ)
    decide (idxVal < k * k) && (iteratedMulVal k k words).testBit idxVal

private def bitSelectCircuit (M idxW : ℕ) : Circuit Threshold.signature (M + idxW) 1 :=
  orGate fun t : Fin M =>
    and2Gate (bitWire (Fin.castAdd idxW t))
      (andGate fun r : Fin idxW => litBit (Fin.natAdd M r) (t.val.testBit r.val))

private theorem eval_bitSelectCircuit {M idxW : ℕ} (hM : M ≤ 2 ^ idxW) (y : BitString (M + idxW)) :
    (bitSelectCircuit M idxW).eval Threshold.interpretation y 0 =
      let idx := (BitString.equivFin idxW (fun r => y (Fin.natAdd M r)) : ℕ)
      if h : idx < M then y (Fin.castAdd idxW ⟨idx, h⟩) else false := by
  set idxBits : BitString idxW := fun r => y (Fin.natAdd M r)
  set idxVal : ℕ := (BitString.equivFin idxW idxBits : ℕ)
  have hidx_lt : idxVal < 2 ^ idxW := (BitString.equivFin idxW idxBits).isLt
  have hidx_eq (t : Fin M) (ht : ∀ r : Fin idxW,
      (litBit (Fin.natAdd M r) (t.val.testBit r.val)).eval Threshold.interpretation y 0 = true) :
      t.val = idxVal := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < idxW
    · have hri := ht ⟨i, hi⟩
      rw [eval_litBit, decide_eq_true_eq] at hri
      exact hri.symm.trans (BitString.testBit_equivFin idxBits ⟨i, hi⟩).symm
    · rw [Nat.testBit_lt_two_pow ((t.isLt.trans_le hM).trans_le
          (Nat.pow_le_pow_right two_pos (by omega))),
        Nat.testBit_lt_two_pow (hidx_lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
  rw [bitSelectCircuit, eval_orGate, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [eval_and2Gate, eval_bitWire, eval_andGate, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with hlt
  · refine ⟨fun ⟨t, ht⟩ => (Fin.ext (hidx_eq t ht.2) : t = ⟨idxVal, hlt⟩) ▸ ht.1,
      fun hbit => ⟨⟨idxVal, hlt⟩, hbit, fun r => ?_⟩⟩
    rw [eval_litBit, decide_eq_true_eq]
    exact (BitString.testBit_equivFin idxBits r).symm
  · exact ⟨fun ⟨t, ht⟩ => absurd (hidx_eq t ht.2 ▸ t.isLt) hlt, False.elim⟩

private theorem bitSelectCircuit_budget (M idxW : ℕ) :
    HasBudget (bitSelectCircuit M idxW) 4 (M * (idxW + 2) + 1) (M * (2 * idxW + 3)) :=
  (HasBudget.orGate (d := 3) (s := idxW + 2) (w := 2 * idxW + 2) fun _ =>
    ((HasBudget.bitWire _).and2Gate (HasBudget.andGate fun _ => litBit_budget _ _)).mono
      (by omega) (by omega) (by omega)).mono le_rfl le_rfl (by nlinarith)

/-- **Iterated integer multiplication lies in `TC0Wires`** [BeameCookHoover1986; ReifTate1992]. -/
theorem iteratedMulLanguage_mem_TC0Wires : iteratedMulLanguage ∈ TC0Wires := by
  rw [TC0Wires_eq_constDepthWires_threshold]
  refine ⟨52, fun N =>
      iteratedMulWireBound N N (N * N) + (N * N) * (4 * N + 10) + 10,
    by change PolynomiallyBounded fun N : ℕ =>
        (200000 * (N + 1) ^ 4 * (N + 1) ^ 4 * ((N * N + 1) + 1) ^ 10 + N * N + 20000) +
          (N * N) * (4 * N + 10) + 10
       fun_prop, fun N => ?_⟩
  set k := Nat.sqrt (N / 2)
  set idxW := Nat.size (k * k)
  have hlay : k * k + idxW ≤ N := mulLang_layout_le N
  have hkN : k ≤ N := (Nat.sqrt_le_self (N / 2)).trans (Nat.div_le_self N 2)
  have hkk : k * k ≤ N * N := Nat.mul_le_mul hkN hkN
  let prodPart : Circuit Threshold.signature N (k * k + idxW) :=
    ((iteratedMulCircuit k k (k * k)).comp
      (Circuit.wiring Threshold.signature fun p : Fin (k * k) => ⟨p.val, by omega⟩)).append
    (Circuit.wiring Threshold.signature fun r : Fin idxW => ⟨k * k + r.val, by omega⟩)
  let C : Circuit Threshold.signature N 1 := (bitSelectCircuit (k * k) idxW).comp prodPart
  have hCB : HasBudget C 52 (iteratedMulWireBound N N (N * N) + (N * N) * (4 * N + 10) + 10)
      (iteratedMulWireBound N N (N * N) + (N * N) * (4 * N + 10) + 10) := by
    have hmono : iteratedMulWireBound k k (k * k) ≤ iteratedMulWireBound N N (N * N) := by
      dsimp only [iteratedMulWireBound]
      gcongr
    have hprodB : HasBudget prodPart 48 (iteratedMulWireBound N N (N * N))
        (iteratedMulWireBound N N (N * N)) :=
      (((iteratedMulCircuit_budget k k (k * k)).comp (HasBudget.wiring _)).append
        (HasBudget.wiring _)).mono (by omega) (by omega) (by omega)
    have hsel_s : (k * k) * (idxW + 2) + 1 ≤ (N * N) * (4 * N + 10) + 10 :=
      Nat.add_le_add (Nat.mul_le_mul hkk (by omega)) (by decide)
    have hsel_w : (k * k) * (2 * idxW + 3) ≤ (N * N) * (4 * N + 10) + 10 :=
      (Nat.mul_le_mul hkk (by omega)).trans (Nat.le_add_right _ _)
    exact ((bitSelectCircuit_budget (k * k) idxW).comp hprodB).mono
      (by omega) (by omega) (by omega)
  refine ⟨C, fun x => funext fun o => ?_, hCB.depth_le, hCB.size_le, hCB.totalFanIn_le⟩
  rw [Subsingleton.elim o 0, single_apply, iteratedMulLanguage, Language.slice_ofSlices]
  dsimp only [C]
  rw [Circuit.eval_comp, eval_bitSelectCircuit (Nat.lt_size_self (k * k)).le]
  have hyR : (fun r : Fin idxW =>
        prodPart.eval Threshold.interpretation x (Fin.natAdd (k * k) r)) =
      (fun r : Fin idxW => x ⟨k * k + r.val, by omega⟩) :=
    funext fun r => by simp [prodPart, Circuit.eval_append]
  dsimp only
  rw [hyR]
  split_ifs with hlt
  · simp only [prodPart, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      eval_iteratedMulCircuit, k, idxW, decide_eq_true hlt, Bool.true_and]
    rfl
  · symm
    rw [Bool.and_eq_false_iff]
    exact Or.inl (decide_eq_false hlt)

/-- **Iterated integer multiplication lies in `TC0`** [BeameCookHoover1986; ReifTate1992]. -/
theorem iteratedMulLanguage_mem_TC0 : iteratedMulLanguage ∈ TC0 :=
  TC0Wires_subset_TC0 iteratedMulLanguage_mem_TC0Wires

end Cslib.Circuits.Boolean
