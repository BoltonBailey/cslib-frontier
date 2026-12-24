/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.KitaevOrderFinding
public import CslibFrontier.Computability.Circuit.Quantum.RegisterModExp
import CslibFrontier.Algorithms.Quantum.KitaevDecoding

/-!
# Kitaev's circuit for discrete logarithms

Shor's algorithm for discrete logarithms ([Shor 1997][Shor1997], §6) with Kitaev's phase
estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5) instead of the quantum Fourier
transform. Let `g` have order `r` modulo `N` and `h ≡ g ^ ℓ (mod N)`. Two blocks of Hadamard tests
run against one work register started at `|1⟩`: tests of the first block apply controlled
multiplications by `g ^ (2^i)`, tests of the second block by `h ^ (2^i)`. Since multiplying by
`h ^ (2^i)` is multiplying by `g ^ (ℓ 2^i)`, this is Kitaev's circuit on the orbit of `g` with
exponents `2^i` in the first block and `ℓ 2^i` in the second
(`Cslib.Quantum.measureProb_kitaevCodes`). Its outcome law is the uniform mixture over `s` of
independent tests whose phase is `s / r` in the first block and `s ℓ / r` in the second.

With `N`, `g` and `h` in the register and circuits built from the sizes alone
(`Cslib.Quantum.exists_powModReg₂Family`), the first block decodes to within `2^-(m + 2)` of
`s / r` and the second to within `2^-(m + 2)` of `(s ℓ mod r) / r`, for some `s < r` coprime to
`r`, with probability at least `φ(r) / r · (1 - 8 m exp (-K / 800))`
(`Cslib.Quantum.exists_kitaevRegDiscreteLog_phaseDecode`). From the two phases, `r` and `s` come
from continued fractions and `ℓ mod r` from `s⁻¹ mod r`.

**Scope.** This is the second step of the discrete-logarithm part of the Shor plan (issue 20506).
The classical recovery of `ℓ` and the uniform family with the instance at the start of the register
are separate steps.

## Main definitions

* `Cslib.Quantum.dlogLayout`: the placement of the two blocks of tests on the control qubits.
* `Cslib.Quantum.dlogExpsG`, `Cslib.Quantum.dlogExpsH`, `Cslib.Quantum.dlogMask`: the exponents of
  `g` and `h` of each test and its phase gates.

## Main results

* `Cslib.Quantum.exists_kitaevRegDiscreteLog_phaseDecode`: uniform circuits whose two decoded
  phases are close to `s / r` and `s ℓ / r` with `s` coprime to `r`, with the stated probability.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997]
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The placement of the tests: the test `x` of Kitaev's layout is on control qubit
`kitaevLayout m K x` in the block `β = false` (base `g`) and on `m * 2 * K + kitaevLayout m K x` in
the block `β = true` (base `h`). -/
@[expose] def dlogLayout (m K : ℕ) :
    Bool × ((Fin m × Bool) × Fin K) ≃ Fin (m * 2 * K + m * 2 * K) :=
  (Equiv.boolProdEquivSum _).trans
    ((Equiv.sumCongr (kitaevLayout m K) (kitaevLayout m K)).trans finSumFinEquiv)

/-- The exponents of `g`: `2^i` in the first block, `0` in the second. -/
@[expose] def dlogExpsG (m K : ℕ) : List ℕ :=
  List.ofFn (Fin.append (kitaevExp m K) fun _ : Fin (m * 2 * K) => 0)

/-- The exponents of `h`: `0` in the first block, `2^i` in the second. -/
@[expose] def dlogExpsH (m K : ℕ) : List ℕ :=
  List.ofFn (Fin.append (fun _ : Fin (m * 2 * K) => 0) (kitaevExp m K))

/-- The control qubits of the sine tests in both blocks, which get a phase gate. -/
@[expose] def dlogMask (m K : ℕ) : List Bool :=
  List.ofFn (Fin.append (fun j => match (kitaevLayout m K).symm j with | ((_, b), _) => b)
    fun j => match (kitaevLayout m K).symm j with | ((_, b), _) => b)

private theorem getD_ofFn {L : ℕ} (F : Fin L → Bool) (j : Fin L) :
    (List.ofFn F).getD j false = F j := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_true, Fin.eta,
    Option.getD_some]

private theorem dlogLayout_false (m K : ℕ) (x : (Fin m × Bool) × Fin K) :
    dlogLayout m K (false, x) = Fin.castAdd (m * 2 * K) (kitaevLayout m K x) :=
  rfl

private theorem dlogLayout_true (m K : ℕ) (x : (Fin m × Bool) × Fin K) :
    dlogLayout m K (true, x) = Fin.natAdd (m * 2 * K) (kitaevLayout m K x) :=
  rfl

/-- `2 ^ a v + u < 2 ^ (a + b)` for `u < 2 ^ a` and `v < 2 ^ b`. -/
private theorem two_pow_mul_add_lt {a b u v : ℕ} (hu : u < 2 ^ a) (hv : v < 2 ^ b) :
    2 ^ a * v + u < 2 ^ (a + b) :=
  calc 2 ^ a * v + u < 2 ^ a * (v + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hv
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm

/-- `g ^ a h ^ b ≡ g ^ (a + ℓ b) (mod N)` for `h ≡ g ^ ℓ`. -/
private theorem powMod_mul_powMod {N g h ℓ : ℕ} (hN : 1 < N)
    (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) (a b : ℕ) :
    powMod N g a * powMod N h b % N = powMod N g (a + ℓ * b) := by
  have hN0 : N ≠ 0 := by omega
  rw [powMod_of_ne_zero hN0, powMod_of_ne_zero hN0, powMod_of_ne_zero hN0,
    ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, hh, ← pow_mul, ← pow_add, mul_comm ℓ]

/-- **Discrete logarithms with Kitaev's circuit, phase-decoding step.** There are uniform classical
circuits `C (n, es, fs)`, built from a width `n` (in unary) and exponents `es`, `fs` (in binary)
alone, such that for `N > 1`, `g` of positive order `r` modulo `N` and `h ≡ g ^ ℓ (mod N)`, all
below `2 ^ n`, measuring Kitaev's circuit around them with two blocks of `K` repetitions of each
test at each level `i < m`, started in `|0…0⟩|N⟩|g⟩|h⟩|1⟩|0…0⟩`, gives with probability at least
`φ(r) / r · (1 - 8 m exp (-K / 800))` some `s < r` coprime to `r` such that the phase decoded from
the first block is within `2^-(m + 2)` of `s / r` and the phase decoded from the second block is
within `2^-(m + 2)` of `(s ℓ mod r) / r` on the circle. -/
theorem exists_kitaevRegDiscreteLog_phaseDecode :
    ∃ (w : ℕ × List ℕ × List ℕ → ℕ) (C : ℕ × List ℕ × List ℕ → List GateCode)
      (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encUnary (encProd (encList encNat) (encList encNat)))
        encUnary ∧
      ComputableInPolyTime C (encProd encUnary (encProd (encList encNat) (encList encNat)))
        (encList encGateCode) ∧
      (∀ n es fs, 2 * (es.length + 4 * n) ≤ w (n, es, fs)) ∧
      (∀ n es fs, (C (n, es, fs)).length ≤
        6 * p.eval (encProd encUnary (encProd (encList encNat) (encList encNat))
          (n, es, fs)).length + 5 * (es.length + 4 * n)) ∧
      (∀ a, GateCode.IsClassical (w a) (C a)) ∧
      ∀ (n m K W : ℕ), w (n, dlogExpsG m K, dlogExpsH m K) ≤ W → 0 < m →
        ∀ (N g h : ℕ), 1 < N → N < 2 ^ n → g < 2 ^ n → h < 2 ^ n →
        ∀ (r : ℕ) [NeZero r], orderOf (g : ZMod N) = r →
        ∀ ℓ : ℕ, (h : ZMod N) = (g : ZMod N) ^ ℓ →
        (Nat.totient r / r : ℝ) * (1 - 8 * m * exp (-(K : ℝ) / 800)) ≤
          measureProb
            (Circuit.run (Circuit.ofPhaseCodes W
              (kitaevCodes (m * 2 * K + m * 2 * K) (dlogMask m K)
                (C (n, dlogExpsG m K, dlogExpsH m K))))
              (inputState W (List.replicate (m * 2 * K + m * 2 * K) false ++ lowBits n N ++
                lowBits n g ++ lowBits n h ++ lowBits n 1)))
            (univ.filter fun X => ∃ s < r, Nat.Coprime s r ∧
              ‖phaseDecode (fun i k => readBit X (dlogLayout m K (false, (i, k)))) - s / r‖ₒ ≤
                1 / 2 ^ (m + 2) ∧
              ‖phaseDecode (fun i k => readBit X (dlogLayout m K (true, (i, k)))) -
                (s * ℓ % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (m + 2)) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ := exists_powModReg₂Family
  refine ⟨w, C, p, hw, hC, hle, hlen, hcls,
    fun n m K W hW hm N g h hN hNn hgn hhn r _ hr ℓ hh => ?_⟩
  have hg : Nat.Coprime g N :=
    (ZMod.isUnit_iff_coprime g N).mp (orderOf_pos_iff.mp (by rw [hr]; exact NeZero.pos r)).isUnit
  have hlt (k : ℕ) : powMod N g k < N := by
    rw [powMod_of_ne_zero (by omega)]
    exact Nat.mod_lt _ (by omega)
  have hf0 : powMod N g 0 = 1 := by
    rw [powMod_of_ne_zero (by omega), pow_zero, Nat.mod_eq_of_lt hN]
  -- The registers `N`, `g`, `h` and the value as one number.
  let f (k : ℕ) : ℕ := 2 ^ n * (2 ^ n * (2 ^ n * powMod N g k + h) + g) + N
  have hbits (k : ℕ) : lowBits (n + (n + (n + n))) (f k) =
      lowBits n N ++ lowBits n g ++ lowBits n h ++ lowBits n (powMod N g k) := by
    rw [lowBits_two_pow_mul_add _ _ _ _ hNn, lowBits_two_pow_mul_add _ _ _ _ hgn,
      lowBits_two_pow_mul_add _ _ _ _ hhn]
    simp only [List.append_assoc]
  have hf (k k' : ℕ) : f k = f k' ↔ k ≡ k' [MOD r] := by
    rw [← powMod_eq_powMod_iff hg hr]
    simp only [f, Nat.add_right_cancel_iff, Nat.mul_left_cancel_iff (Nat.two_pow_pos n)]
  have hfn (k : ℕ) : f k < 2 ^ (n + (n + (n + n))) :=
    two_pow_mul_add_lt hNn (two_pow_mul_add_lt hgn (two_pow_mul_add_lt hhn ((hlt k).trans hNn)))
  have hWt : m * 2 * K + m * 2 * K + (n + (n + (n + n))) ≤ W := by
    have := (hle n (dlogExpsG m K) (dlogExpsH m K)).trans hW
    rw [show (dlogExpsG m K).length = m * 2 * K + m * 2 * K by simp [dlogExpsG]] at this
    omega
  -- The exponents of the tests as powers of `g`.
  set e : Fin (m * 2 * K + m * 2 * K) → ℕ :=
    Fin.append (kitaevExp m K) (fun i => ℓ * kitaevExp m K i) with he_def
  have hsum (b : Fin (m * 2 * K + m * 2 * K) → Bool) :
      selectedSum (List.ofFn b) (dlogExpsG m K) + ℓ * selectedSum (List.ofFn b) (dlogExpsH m K) =
        ∑ j, if b j then e j else 0 := by
    simp only [dlogExpsG, dlogExpsH, selectedSum_ofFn, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, e, ite_self, sum_const_zero, add_zero, zero_add, mul_sum, mul_ite,
      mul_zero]
  have hCb (b : Fin (m * 2 * K + m * 2 * K) → Bool) : Circuit.eval (Circuit.ofCodes W
      (C (n, dlogExpsG m K, dlogExpsH m K)))
      (ket (inputState W (List.ofFn b ++ lowBits (n + (n + (n + n))) (f 0)))) =
        ket (inputState W (List.ofFn b ++
          lowBits (n + (n + (n + n))) (f (∑ j, if b j then e j else 0)))) := by
    rw [hbits, hbits, hf0, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      hket n _ _ W hW N g h 1 hNn hgn hhn (by omega) (List.ofFn b)
        (by simp [dlogExpsG]), powMod_mul_powMod hN hh, hsum]
    have hcop := coprime_powMod hg (∑ j, if b j then e j else 0)
    simp [mulModValue, hN, Nat.Coprime.gcd_eq_one hcop, Nat.mod_eq_of_lt (hlt _)]
  have key := measureProb_kitaevCodes (dlogMask m K) hWt hf hfn e hCb
  have hgetD (x : (Fin m × Bool) × Fin K) (β : Bool) :
      (dlogMask m K).getD (dlogLayout m K (β, x)) false = x.1.2 := by
    cases β
    · rw [dlogMask, getD_ofFn, dlogLayout_false, Fin.append_left, Equiv.symm_apply_apply]
    · rw [dlogMask, getD_ofFn, dlogLayout_true, Fin.append_right, Equiv.symm_apply_apply]
  refine totient_mul_le_measureProb_phaseDecode₂ hm ℓ (dlogLayout m K) e
    (fun j => (dlogMask m K).getD j false)
    (fun i b k => by
      rw [dlogLayout_false, he_def, Fin.append_left, kitaevExp, Equiv.symm_apply_apply])
    (fun i b k => by
      rw [dlogLayout_true, he_def, Fin.append_right, kitaevExp, Equiv.symm_apply_apply])
    (fun β i b k => hgetD ((i, b), k) β) _ fun c => ?_
  have := key c
  rwa [hbits, hf0, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc] at this

end Cslib.Quantum
