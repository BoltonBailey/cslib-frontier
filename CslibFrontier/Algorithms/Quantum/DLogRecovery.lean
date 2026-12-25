/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.OrderRecovery
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# From two phase estimates to a discrete logarithm

The classical post-processing of Shor's algorithm for discrete logarithms ([Shor][Shor1997], §6),
for Kitaev's circuit with two blocks of tests
(`Cslib.Quantum.exists_kitaevRegDiscreteLog_phaseDecode`).
Let `g` have order `r` modulo `N > 1` and `h ≡ g ^ ℓ (mod N)`. The first phase estimate `θ₁` is
close to `s / r` with `s` coprime to `r`, and the second `θ₂` is close to `(s ℓ mod r) / r`.

The continued-fraction recovery of `Cslib.Quantum.exists_recoverDyadic_phaseCell` returns `s / r`
on the cell of `θ₁` or a neighbour. From a fraction `s / r`, `round (θ₂ r) mod r` is `s ℓ mod r`,
and multiplying by `s⁻¹ mod r` gives a number congruent to `ℓ` modulo `r`.
`Cslib.Quantum.dlogCandidate` tries the three cells and returns the first candidate `ℓ'` with
`g ^ ℓ' ≡ h (mod N)`, so a wrong cell never produces a wrong answer
(`Cslib.Quantum.pow_dlogCandidate`). It is computable in polynomial time
(`Cslib.Quantum.dlogCandidate_polyTime`).

**Scope.** Part of the discrete-logarithm step of the Shor plan (issue 20506). The order `r` is
never output, only a logarithm: a number below `N` congruent to `ℓ` modulo `r`.

## Main definitions

* `Cslib.Quantum.isLog`: the check `g ^ ℓ ≡ h (mod N)`.
* `Cslib.Quantum.dlogCandidate`: the logarithm from two phase estimates.

## Main results

* `Cslib.Quantum.pow_dlogCandidate`: the post-processing succeeds on close phase estimates.
* `Cslib.Quantum.dlogCandidate_lt`: the output is below `N`.
* `Cslib.Quantum.isLog_polyTime`: the check is polynomial-time.
* `Cslib.Quantum.dlogCandidate_polyTime`: the post-processing is polynomial-time.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §6
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM Cslib.ForMathlib.Rat

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The logarithm from a fraction `q = s / r` and a phase `θ₂` close to `(s ℓ mod r) / r`:
`(round (θ₂ r) mod r) · s⁻¹ mod r`. -/
private def logOfFraction (θ₂ q : ℚ) : ℕ :=
  (round (θ₂ * q.den) % (q.den : ℤ)).toNat * BinaryGcd.modInv q.num.toNat q.den % q.den

/-- The check of a logarithm: `g ^ ℓ ≡ h (mod N)`. -/
@[expose] def isLog (N g h ℓ : ℕ) : Bool :=
  powMod N g ℓ == h % N

/-- The logarithm candidate from cell `c` of the first phase, else `0`. -/
private def cellLog (N : ℕ) (θ₂ : ℚ) (c : ℕ) : ℕ :=
  ((recoverDyadic N c).map (logOfFraction θ₂)).getD 0

/-- **Shor's classical post-processing for discrete logarithms.** From phase estimates `θ₁` and
`θ₂`, recover candidate fractions `s / r` from the cell of `θ₁` and its two neighbours, and return
the first `logOfFraction θ₂ (s / r)` that passes the check `isLog N g h`, else the last one. -/
def dlogCandidate (N g h : ℕ) (θ₁ θ₂ : ℚ) : ℕ :=
  if isLog N g h (cellLog N θ₂ (phaseCell N θ₁ 0)) then cellLog N θ₂ (phaseCell N θ₁ 0)
  else if isLog N g h (cellLog N θ₂ (phaseCell N θ₁ 1)) then cellLog N θ₂ (phaseCell N θ₁ 1)
  else cellLog N θ₂ (phaseCell N θ₁ (recoveryScale N - 1))

/-- The check is `g ^ ℓ = h` in `ZMod N`. -/
theorem isLog_iff {N g h ℓ : ℕ} (hN : N ≠ 0) : isLog N g h ℓ = true ↔ (g : ZMod N) ^ ℓ = h := by
  rw [isLog, beq_iff_eq, powMod_of_ne_zero hN, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow]

/-- **The logarithm from the right fraction.** For `0 < r` and `s` coprime to `r`, if `θ₂` is
within `δ` of `(s ℓ mod r) / r` on the circle with `r δ < 1 / 2`, then
`logOfFraction θ₂ (s / r) ≡ ℓ (mod r)`. -/
private theorem logOfFraction_modEq {r s ℓ : ℕ} (hr : 0 < r) (hcop : Nat.Coprime s r) {θ₂ : ℚ}
    {δ : ℝ} (hθ : ‖(θ₂ : ℝ) - (s * ℓ % r : ℕ) / r‖ₒ ≤ δ) (hδ : r * δ < 1 / 2) :
    logOfFraction θ₂ ((s : ℚ) / r) ≡ ℓ [MOD r] := by
  have hr0 : (0 : ℚ) < r := by exact_mod_cast hr
  have hden : ((s : ℚ) / r).den = r := Int.ofNat.inj <| by
    simpa using Rat.den_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast hr0) hcop
  have hnum : ((s : ℚ) / r).num = s := by
    simpa using Rat.num_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast hr0) hcop
  set u := s * ℓ % r
  set x : ℚ := θ₂ - u / r
  have hcast : ((x : ℚ) : ℝ) = (θ₂ : ℝ) - ((u : ℕ) : ℝ) / (r : ℝ) := by
    push_cast [x]
    rfl
  rw [← hcast, UnitAddCircle.norm_eq, Rat.round_cast] at hθ
  have hx : |x - round x| * r < 1 / 2 := by
    refine (Rat.cast_lt (K := ℝ)).mp ?_
    push_cast
    nlinarith [abs_nonneg ((x : ℝ) - ((round x : ℤ) : ℝ))]
  -- `round (θ₂ r) = u + round x · r`
  have hround : round (θ₂ * r) = u + round x * r := by
    rw [round_eq_iff]
    have hxr : θ₂ * r - (u + round x * r : ℤ) = (x - round x) * r := by
      simp only [x]
      push_cast
      field_simp
      ring
    have := abs_lt.mp (show |(x - round x) * r| < 1 / 2 by rwa [abs_mul, abs_of_pos hr0])
    push_cast at hxr ⊢
    constructor <;> linarith
  have hu : (round (θ₂ * r) % (r : ℤ)).toNat = u := by
    rw [hround, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast Nat.mod_lt _ hr), Int.toNat_natCast]
  rw [logOfFraction, hden, hnum, Int.toNat_natCast, hu]
  calc u * BinaryGcd.modInv s r % r ≡ u * BinaryGcd.modInv s r [MOD r] := Nat.mod_modEq _ _
    _ ≡ s * ℓ * BinaryGcd.modInv s r [MOD r] := (Nat.mod_modEq _ _).mul_right _
    _ = ℓ * (s * BinaryGcd.modInv s r) := by ring
    _ ≡ ℓ * 1 [MOD r] := (BinaryGcd.mul_modInv_modEq_one hr hcop).mul_left _
    _ = ℓ := mul_one ℓ

/-- The output passes the check if some candidate does. -/
private theorem isLog_dlogCandidate {N g h : ℕ} {θ₁ θ₂ : ℚ} {d : ℕ}
    (hd : d = 0 ∨ d = 1 ∨ d = recoveryScale N - 1)
    (hc : isLog N g h (cellLog N θ₂ (phaseCell N θ₁ d)) = true) :
    isLog N g h (dlogCandidate N g h θ₁ θ₂) = true := by
  unfold dlogCandidate
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · rcases hd with rfl | rfl | rfl <;> simp_all

/-- The post-processing succeeds for `N > 1` and `s < r`. -/
private theorem pow_dlogCandidate_of_lt {N g h r s ℓ : ℕ} (hN : 1 < N)
    (hr : orderOf (g : ZMod N) = r) (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) (hs : s < r)
    (hcop : Nat.Coprime s r) {θ₁ θ₂ : ℚ}
    (h₁ : ‖(θ₁ : ℝ) - s / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N))
    (h₂ : ‖(θ₂ : ℝ) - (s * ℓ % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N)) :
    (g : ZMod N) ^ dlogCandidate N g h θ₁ θ₂ = h := by
  have : NeZero N := ⟨by omega⟩
  have hfin : IsOfFinOrder (g : ZMod N) := orderOf_pos_iff.mp (by omega)
  -- `r < N`: the order of a unit is at most `φ(N) < N`.
  have hrN : r < N := by
    have h1 : orderOf hfin.isUnit.unit ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
    rw [← orderOf_units, IsUnit.unit_spec, hr, ZMod.card_units_eq_totient] at h1
    exact h1.trans_lt (Nat.totient_lt N hN)
  obtain ⟨d, hd, hrec⟩ := exists_recoverDyadic_phaseCell hrN.le hs h₁
  have hscale : ((N : ℝ) ^ 2) ≤ 2 ^ (2 * Nat.clog 2 N) := by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two N) 2).trans_eq
      (by rw [← pow_mul, mul_comm])
  have hδ : (r : ℝ) * (1 / 2 ^ (2 * Nat.clog 2 N)) < 1 / 2 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hrN' : (r : ℝ) < N := by exact_mod_cast hrN
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmod := logOfFraction_modEq (by omega) hcop h₂ hδ
  have hcand : isLog N g h (cellLog N θ₂ (phaseCell N θ₁ d)) = true := by
    rw [cellLog, hrec, Option.map_some, Option.getD_some, isLog_iff (NeZero.ne N), hh,
      hfin.pow_eq_pow_iff_modEq, hr]
    exact hmod
  exact (isLog_iff (NeZero.ne N)).mp (isLog_dlogCandidate hd hcand)

/-- **Shor's post-processing for discrete logarithms succeeds.** Let `g` have order `r > 0`
modulo `N` and `h ≡ g ^ ℓ (mod N)`. If `θ₁` is within `2 ^ -(2 ⌈log₂ N⌉)` of `s / r` and `θ₂`
within `2 ^ -(2 ⌈log₂ N⌉)` of `(s ℓ mod r) / r` on the circle, for some `s` coprime to `r`, then
`g ^ dlogCandidate N g h θ₁ θ₂ ≡ h (mod N)`. -/
theorem pow_dlogCandidate {N g h r s ℓ : ℕ} (hr : orderOf (g : ZMod N) = r) (hr0 : 0 < r)
    (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) (hcop : Nat.Coprime s r) {θ₁ θ₂ : ℚ}
    (h₁ : ‖(θ₁ : ℝ) - s / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N))
    (h₂ : ‖(θ₂ : ℝ) - (s * ℓ % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N)) :
    (g : ZMod N) ^ dlogCandidate N g h θ₁ θ₂ = h := by
  rcases lt_or_ge 1 N with hN | hN
  · -- replace `s` by `s mod r`, which changes neither hypothesis
    refine pow_dlogCandidate_of_lt (s := s % r) hN hr hh (Nat.mod_lt _ hr0)
      (by rwa [Nat.Coprime, ← Nat.gcd_rec r s, Nat.gcd_comm]) ?_ (by rwa [Nat.mod_mul_mod])
    have hs : (θ₁ : ℝ) - (s % r : ℕ) / r = (θ₁ : ℝ) - s / r + (s / r : ℕ) := by
      have := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div s r)
      push_cast at this
      field_simp
      linarith
    rwa [hs, UnitAddCircle.norm_eq, round_add_natCast, Int.cast_add, Int.cast_natCast,
      add_sub_add_right_eq_sub, ← UnitAddCircle.norm_eq]
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · -- in `ZMod 0 = ℤ` only `1` has positive finite order
      have hg : g ^ r = 1 := by exact_mod_cast hr ▸ pow_orderOf_eq_one (g : ZMod 0)
      obtain rfl : g = 1 := (Nat.pow_eq_one.mp hg).resolve_right hr0.ne'
      rw [hh, Nat.cast_one, one_pow, one_pow]
    · exact Subsingleton.elim _ _

/-- The candidate of a cell is below `N`. -/
private theorem cellLog_lt {N : ℕ} (hN : 0 < N) (θ₂ : ℚ) (c : ℕ) : cellLog N θ₂ c < N := by
  unfold cellLog
  cases hq : recoverDyadic N c with
  | none => exact hN
  | some q =>
    exact (Nat.mod_lt _ q.den_pos).trans_le (recoverDyadic_mem_cell hq).1

/-- **The output is below `N`**, so it fits in the bits of `N`. -/
theorem dlogCandidate_lt {N : ℕ} (hN : 0 < N) (g h : ℕ) (θ₁ θ₂ : ℚ) :
    dlogCandidate N g h θ₁ θ₂ < N := by
  unfold dlogCandidate
  split_ifs <;> exact cellLog_lt hN _ _

/-! ### Polynomial time -/

private theorem logOfFraction_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ => logOfFraction p.1 p.2) (encProd encRat encRat)
      encNat := by
  have hmi := @ComputableInPolyTime.binary_modInv'
  unfold logOfFraction
  polytime

private theorem cellLog_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × ℕ => cellLog p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encRat) encNat) encNat := by
  have hrec := recoverDyadic_polyTime
  have hlog := logOfFraction_polyTime
  unfold cellLog
  polytime

/-- The check `g ^ ℓ ≡ h (mod N)` is polynomial-time, from `N`, `g`, `h` and `ℓ` in binary. -/
@[fun_prop]
theorem isLog_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => isLog p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encNat (encProd encNat encNat)) encNat) encBool := by
  unfold isLog
  exact .beq (computableInPolyTime_powMod (by polytime) (by polytime) (by polytime))
    (.binary_mod' (by polytime) (by polytime))

/-- **The post-processing is polynomial-time**, from `N`, `g` and `h` in binary and the two phase
estimates as binary rationals. -/
@[fun_prop]
theorem dlogCandidate_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ =>
        dlogCandidate p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encNat (encProd encNat encNat)) (encProd encRat encRat)) encNat := by
  have hcell := cellLog_polyTime
  have hphase := phaseCell_polyTime
  have hscale := recoveryScale_polyTime
  have hpm := @computableInPolyTime_powMod
  unfold dlogCandidate isLog
  polytime

end Cslib.Quantum
