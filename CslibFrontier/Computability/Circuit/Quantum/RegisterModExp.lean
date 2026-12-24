/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.ModularMultiplication
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Modular exponentiation with the modulus in the register

`Cslib.Quantum.exists_powModFamily` builds its circuits from the modulus `N` and the base `x`.
A uniform circuit family in the sense of `Cslib.Quantum.UniformCircuitFamily` is built from the
input length alone, with the instance in the register. Here `N` and the bases are read from the
register.

The general form is `Cslib.Quantum.exists_mulModRegFamily`. For polynomial-time functions `N` and
`M` of a register prefix `u`, uniform classical circuits map `|u⟩|y⟩|0…0⟩` to `|u⟩|y'⟩|0…0⟩`,
where `y' = M u · y mod N u` when `y < N u` and `gcd(M u, N u) = 1`, and `y' = y` otherwise. The
circuits come from the in-place compiler `Cslib.Quantum.exists_inPlaceFamily_param`, with the
inverse multiplication computed by the extended Euclidean algorithm from the register contents.

Two instances follow, for `t` control bits `b`, exponents `eⱼ`, `fⱼ` in binary, and registers of
`n` bits:
* `|b⟩|N⟩|x⟩|y⟩ ↦ |b⟩|N⟩|x⟩|x^k y mod N⟩` with `k = ∑_{j : bⱼ} eⱼ`
  (`Cslib.Quantum.exists_powModRegFamily`, for order finding);
* `|b⟩|N⟩|g⟩|h⟩|y⟩ ↦ |b⟩|N⟩|g⟩|h⟩|g^k h^l y mod N⟩` with also `l = ∑_{j : bⱼ} fⱼ`
  (`Cslib.Quantum.exists_powModReg₂Family`, for discrete logarithms).

**Scope.** This is step 5a of the Shor plan (issue 20506) and the first step of its discrete
logarithm part.

## Main results

* `Cslib.Quantum.exists_mulModRegFamily`: controlled modular multiplication by a multiplier
  computed from the register.
* `Cslib.Quantum.exists_powModRegFamily`: multiply controlled modular exponentiation with the
  modulus and the base in the register.
* `Cslib.Quantum.exists_powModReg₂Family`: the same with two bases and two exponent lists.
* `Cslib.BitString.lowBits_two_pow_mul_add`: registers side by side as one number.
-/

public section

open Cslib Cslib.BitString Turing.MultiTapeTM

namespace Cslib.Quantum

open GateCode

/-- Multiplication of the `n` value bits after a prefix of length `P` by `M u` modulo `N u`,
where `u` is the prefix; for `inv = true`, by the inverse of `M u` modulo `N u`. -/
private def mulModRegBits (P n : ℕ) (N M : List Bool → ℕ) (inv : Bool) (word : List Bool) :
    List Bool :=
  word.take P ++ lowBits n
    (mulModValue (N (word.take P)) (M (word.take P))
      (if inv then BinaryGcd.modInv (M (word.take P)) (N (word.take P)) else M (word.take P))
      true (lsbValue ((word.drop P).take n)))

/-- `mulModRegBits` on a prefix `u` and the bits `r` of a value. -/
private theorem mulModRegBits_append {P n : ℕ} (N M : List Bool → ℕ) (inv : Bool)
    {u r : List Bool} (hu : u.length = P) (hr : r.length ≤ n) :
    mulModRegBits P n N M inv (u ++ r) = u ++ lowBits n
      (mulModValue (N u) (M u) (if inv then BinaryGcd.modInv (M u) (N u) else M u) true
        (lsbValue r)) := by
  rw [mulModRegBits, List.take_left' hu, List.drop_left' hu, List.take_of_length_le hr]

/-- Controlled multiplication keeps values below `2 ^ n` when `N < 2 ^ n`. -/
private theorem mulModValue_lt_pow {N b m n : ℕ} (c : Bool) (hN : N < 2 ^ n) {y : ℕ}
    (hy : y < 2 ^ n) : mulModValue N b m c y < 2 ^ n := by
  unfold mulModValue
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Nat.mod_lt _ (by omega)).trans hN
  · exact hy

/-- The inverse multiplication undoes the multiplication. -/
private theorem mulModRegBits_true_false {P n : ℕ} {N M : List Bool → ℕ}
    (hN : ∀ u : List Bool, u.length = P → N u < 2 ^ n) {word : List Bool}
    (hlen : word.length = P + n) :
    mulModRegBits P n N M true (mulModRegBits P n N M false word) = word := by
  have hw : word = word.take P ++ word.drop P := (List.take_append_drop _ _).symm
  have hu : (word.take P).length = P := by simp [hlen]
  have hr : (word.drop P).length = n := by simp [hlen]
  have hR : lsbValue (word.drop P) < 2 ^ n := hr ▸ lsbValue_lt _
  rw [hw, mulModRegBits_append N M false hu hr.le, mulModRegBits_append N M true hu (by simp),
    lsbValue_lowBits (mulModValue_lt_pow _ (hN _ hu) hR)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mulModValue_modInv, ← hr, lowBits_lsbValue]

/-- **Controlled modular multiplication by a multiplier computed from the register.** Let `N`
and `M` be polynomial-time functions of a parameter `a` and a prefix `u` of `P a` bits, with
`N a u < 2 ^ (n a)`. Uniform classical circuits over NOT, CNOT and Toffoli map
`|u⟩|y⟩|0…0⟩`, with `y < 2 ^ (n a)` in `n a` bits, to `|u⟩|y'⟩|0…0⟩`, where
`y' = M a u · y mod N a u` when `y < N a u` and `gcd(M a u, N a u) = 1`, and `y' = y`
otherwise. -/
theorem exists_mulModRegFamily {α : Type} {enc : α ↪ List Bool} {P n : α → ℕ}
    {N M : α → List Bool → ℕ}
    (hP : ComputableInPolyTime P enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hNp : ComputableInPolyTime (fun q : α × List Bool => N q.1 q.2) (encProd enc encBits) encNat)
    (hMp : ComputableInPolyTime (fun q : α × List Bool => M q.1 q.2) (encProd enc encBits) encNat)
    (hN : ∀ a (u : List Bool), u.length = P a → N a u < 2 ^ n a) :
    ∃ (w : α → ℕ) (C : α → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encGateCode) ∧
      (∀ a, 2 * (P a + n a) ≤ w a) ∧
      (∀ a, (C a).length ≤ 6 * p.eval (enc a).length + 5 * (P a + n a)) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ a W, w a ≤ W → ∀ (u : List Bool) (y : ℕ), u.length = P a → y < 2 ^ n a →
        (Circuit.ofCodes W (C a)).eval (ket (inputState W (u ++ lowBits (n a) y))) =
          ket (inputState W
            (u ++ lowBits (n a) (mulModValue (N a u) (M a u) (M a u) true y)))) := by
  have hbits (inv : Bool) : ComputableInPolyTime
      (fun q : α × List Bool => mulModRegBits (P q.1) (n q.1) (N q.1) (M q.1) inv q.2)
      (encProd enc encBits) encBits := by
    have hu : ComputableInPolyTime (fun q : α × List Bool => (q.1, q.2.take (P q.1)))
        (encProd enc encBits) (encProd enc encBits) := by polytime
    have hN' := hNp.comp hu
    have hM' := hMp.comp hu
    have hv : ComputableInPolyTime (fun q : α × List Bool =>
        mulModValue (N q.1 (q.2.take (P q.1))) (M q.1 (q.2.take (P q.1)))
          (if inv then BinaryGcd.modInv (M q.1 (q.2.take (P q.1))) (N q.1 (q.2.take (P q.1)))
            else M q.1 (q.2.take (P q.1)))
          true (lsbValue ((q.2.drop (P q.1)).take (n q.1))))
        (encProd enc encBits) encNat := by
      cases inv <;> polytime [mulModValue]
    have := ComputableInPolyTime.bitsLow (width := fun q : α × List Bool => n q.1) (by polytime) hv
    polytime [mulModRegBits]
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ :=
    exists_inPlaceFamily_param (enc := enc) (n := fun a => P a + n a)
      (F := fun q => mulModRegBits (P q.1) (n q.1) (N q.1) (M q.1) false q.2)
      (G := fun q => mulModRegBits (P q.1) (n q.1) (N q.1) (M q.1) true q.2)
      (by polytime) (hbits false) (hbits true)
      (fun a x => by
        dsimp only
        rw [ofFn_ofList (by simp [mulModRegBits]),
          mulModRegBits_true_false (hN a) (by simp), ofList_ofFn])
  refine ⟨w, C, p, hw, hC, hle, hlen, hcls, fun a W hW u y hu hy => ?_⟩
  have hlen' : (u ++ lowBits (n a) y).length = P a + n a := by simp [hu]
  have := hket a W hW (ofList _ (u ++ lowBits (n a) y))
  rw [ofFn_ofList hlen', mulModRegBits_append _ _ false hu (by simp), lsbValue_lowBits hy,
    ofFn_ofList (by simp [hu])] at this
  simpa only [Bool.false_eq_true, ↓reduceIte] using this

/-- The selected exponent sum is computed in polynomial time. -/
private theorem computableInPolyTime_selectedSum {γ : Type} {encγ : γ ↪ List Bool}
    {word : γ → List Bool} {es : γ → List ℕ} (hword : ComputableInPolyTime word encγ encBits)
    (hes : ComputableInPolyTime es encγ (encList encNat)) :
    ComputableInPolyTime (fun q => selectedSum (word q) (es q)) encγ encNat := by
  have hz : ComputableInPolyTime (fun q => (word q).zip (es q)) encγ
      (encList (encProd encBool encNat)) :=
    (ComputableInPolyTime.zip encBool encNat).comp
      ((ComputableInPolyTime.bitsToList.comp hword).prod hes)
  unfold selectedSum
  polytime

/-- The low `a + b` bits of `2 ^ a * v + u`, for `u < 2 ^ a`, are those of `u` followed by those of
`v`: the register contents `|u⟩|v⟩` as one number. -/
theorem _root_.Cslib.BitString.lowBits_two_pow_mul_add (a b u v : ℕ) (hu : u < 2 ^ a) :
    lowBits (a + b) (2 ^ a * v + u) = lowBits a u ++ lowBits b v := by
  simp only [lowBits, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [Nat.testBit_two_pow_mul_add _ hu, ite_eq_left_iff.2 fun h => absurd (List.mem_range.1 hi) h]
  · refine List.map_congr_left fun j _ => ?_
    simp [Nat.testBit_two_pow_mul_add _ hu]

/-- The modulus, read from the `n` bits after the first `t` bits. -/
private def regModulus (t n : ℕ) (u : List Bool) : ℕ := lsbValue ((u.drop t).take n)

/-- The modulus read from a prefix is below `2 ^ n`. -/
private theorem regModulus_lt (t n : ℕ) (u : List Bool) : regModulus t n u < 2 ^ n :=
  (lsbValue_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by simp))

/-- The `i`-th `n`-bit register of `b ++ lowBits n v₀ ++ ⋯`, read back. -/
private theorem lsbValue_take_drop_lowBits {t n v : ℕ} (b r : List Bool) (hb : b.length = t)
    (hv : v < 2 ^ n) : lsbValue (((b ++ lowBits n v ++ r).drop t).take n) = v := by
  rw [List.append_assoc, List.drop_left' hb, List.take_left' (by simp), lsbValue_lowBits hv]

/-- **Multiply controlled modular exponentiation with the modulus in the register**: for a width
`n` and exponents `e₀, …, e_{t-1}` in binary, uniform classical circuits over NOT, CNOT and Toffoli
map `|b⟩|N⟩|x⟩|y⟩|0…0⟩`, with `t` control bits `b` and `N`, `x` and `y` below `2 ^ n` in `n` bits
each, to `|b⟩|N⟩|x⟩|y'⟩|0…0⟩`, where `y' = x^k y mod N` for `k = ∑_{j : bⱼ} eⱼ` when `y < N` and
`gcd(x^k mod N, N) = 1`, and `y' = y` otherwise. -/
theorem exists_powModRegFamily :
    ∃ (w : ℕ × List ℕ → ℕ) (C : ℕ × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode) ∧
      (∀ n es, 2 * (es.length + 3 * n) ≤ w (n, es)) ∧
      (∀ n es, (C (n, es)).length ≤
        6 * p.eval (encProd encUnary (encList encNat) (n, es)).length + 5 * (es.length + 3 * n)) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ n es W, w (n, es) ≤ W → ∀ N x y, N < 2 ^ n → x < 2 ^ n → y < 2 ^ n →
        ∀ b : List Bool, b.length = es.length →
        (Circuit.ofCodes W (C (n, es))).eval
          (ket (inputState W (b ++ lowBits n N ++ lowBits n x ++ lowBits n y))) =
          ket (inputState W (b ++ lowBits n N ++ lowBits n x ++ lowBits n
            (mulModValue N (powMod N x (selectedSum b es)) (powMod N x (selectedSum b es))
              true y)))) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ :=
    exists_mulModRegFamily (enc := encProd encUnary (encList encNat))
      (P := fun a => a.2.length + 2 * a.1) (n := fun a => a.1)
      (N := fun a u => regModulus a.2.length a.1 u)
      (M := fun a u => powMod (regModulus a.2.length a.1 u)
        (lsbValue ((u.drop (a.2.length + a.1)).take a.1)) (selectedSum u a.2))
      (by polytime) (by polytime) (by polytime [regModulus])
      (computableInPolyTime_powMod (by polytime [regModulus]) (by polytime)
        (computableInPolyTime_selectedSum (by polytime) (by polytime)))
      (fun a u _ => regModulus_lt _ _ u)
  have hk (n : ℕ) (es : List ℕ) : es.length + 3 * n = es.length + 2 * n + n := by omega
  refine ⟨w, C, p, hw, hC, fun n es => hk n es ▸ hle (n, es),
    fun n es => hk n es ▸ hlen (n, es), hcls, fun n es W hW N x y hN hx hy b hb => ?_⟩
  have hu : (b ++ lowBits n N ++ lowBits n x).length = es.length + 2 * n := by simp [hb]; omega
  have hNr : regModulus es.length n (b ++ lowBits n N ++ lowBits n x) = N := by
    rw [regModulus, lsbValue_take_drop_lowBits _ _ hb hN]
  have hxr : lsbValue (((b ++ lowBits n N ++ lowBits n x).drop (es.length + n)).take n) = x := by
    rw [List.drop_left' (by simp [hb] : (b ++ lowBits n N).length = es.length + n),
      List.take_of_length_le (by simp), lsbValue_lowBits hx]
  have := hket (n, es) W hW _ y hu hy
  rw [hNr, hxr] at this
  simpa only [List.append_assoc, selectedSum_append es hb] using this

/-- The encoding of the parameters and the register prefix of the two-base family: the width in
unary, the two exponent lists, and the register bits. -/
private abbrev encReg₂ : (ℕ × List ℕ × List ℕ) × List Bool ↪ List Bool :=
  encProd (encProd encUnary (encProd (encList encNat) (encList encNat))) encBits

/-- **Two-base controlled modular exponentiation with the modulus in the register**: for a width
`n` and exponents `e₀, …, e_{t-1}` and `f₀, …, f_{t-1}` in binary, uniform classical circuits over
NOT, CNOT and Toffoli map `|b⟩|N⟩|g⟩|h⟩|y⟩|0…0⟩`, with `t` control bits `b` and `N`, `g`, `h` and
`y` below `2 ^ n` in `n` bits each, to `|b⟩|N⟩|g⟩|h⟩|y'⟩|0…0⟩`, where `y' = g^k h^l y mod N` for
`k = ∑_{j : bⱼ} eⱼ` and `l = ∑_{j : bⱼ} fⱼ` when `y < N` and `g^k h^l mod N` is coprime to `N`,
and `y' = y` otherwise. -/
theorem exists_powModReg₂Family :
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
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ n es fs W, w (n, es, fs) ≤ W → ∀ N g h y, N < 2 ^ n → g < 2 ^ n → h < 2 ^ n →
        y < 2 ^ n → ∀ b : List Bool, b.length = es.length →
        (Circuit.ofCodes W (C (n, es, fs))).eval
          (ket (inputState W (b ++ lowBits n N ++ lowBits n g ++ lowBits n h ++ lowBits n y))) =
          ket (inputState W (b ++ lowBits n N ++ lowBits n g ++ lowBits n h ++ lowBits n
            (mulModValue N
              (powMod N g (selectedSum b es) * powMod N h (selectedSum b fs) % N)
              (powMod N g (selectedSum b es) * powMod N h (selectedSum b fs) % N) true y)))) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ :=
    exists_mulModRegFamily (enc := encProd encUnary (encProd (encList encNat) (encList encNat)))
      (P := fun a => a.2.1.length + 3 * a.1) (n := fun a => a.1)
      (N := fun a u => regModulus a.2.1.length a.1 u)
      (M := fun a u => powMod (regModulus a.2.1.length a.1 u)
          (lsbValue ((u.drop (a.2.1.length + a.1)).take a.1)) (selectedSum u a.2.1) *
        powMod (regModulus a.2.1.length a.1 u)
          (lsbValue ((u.drop (a.2.1.length + 2 * a.1)).take a.1))
          (selectedSum (u.take a.2.1.length) a.2.2) % regModulus a.2.1.length a.1 u)
      (by polytime) (by polytime) (by polytime [regModulus])
      (by
        have hN : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × List Bool =>
            regModulus q.1.2.1.length q.1.1 q.2) encReg₂ encNat := by polytime [regModulus]
        have h1 := computableInPolyTime_powMod hN
          (by polytime : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × List Bool =>
            lsbValue ((q.2.drop (q.1.2.1.length + q.1.1)).take q.1.1)) encReg₂ encNat)
          (computableInPolyTime_selectedSum (encγ := encReg₂) (word := fun q => q.2)
            (es := fun q => q.1.2.1) (by polytime) (by polytime))
        have h2 := computableInPolyTime_powMod hN
          (by polytime : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × List Bool =>
            lsbValue ((q.2.drop (q.1.2.1.length + 2 * q.1.1)).take q.1.1)) encReg₂ encNat)
          (computableInPolyTime_selectedSum (encγ := encReg₂)
            (word := fun q => q.2.take q.1.2.1.length) (es := fun q => q.1.2.2)
            (by polytime) (by polytime))
        polytime)
      (fun a u _ => regModulus_lt _ _ u)
  have hk (n : ℕ) (es : List ℕ) : es.length + 4 * n = es.length + 3 * n + n := by omega
  refine ⟨w, C, p, hw, hC, fun n es fs => hk n es ▸ hle (n, es, fs),
    fun n es fs => hk n es ▸ hlen (n, es, fs), hcls,
    fun n es fs W hW N g h y hN hg hh hy b hb => ?_⟩
  have hu : (b ++ lowBits n N ++ lowBits n g ++ lowBits n h).length = es.length + 3 * n := by
    simp [hb]; omega
  have hNr : regModulus es.length n (b ++ lowBits n N ++ lowBits n g ++ lowBits n h) = N := by
    rw [regModulus, List.append_assoc (b ++ lowBits n N), lsbValue_take_drop_lowBits _ _ hb hN]
  have hgr : lsbValue (((b ++ lowBits n N ++ lowBits n g ++ lowBits n h).drop
      (es.length + n)).take n) = g := by
    rw [lsbValue_take_drop_lowBits _ _ (by simp [hb] : (b ++ lowBits n N).length = _) hg]
  have hhr : lsbValue (((b ++ lowBits n N ++ lowBits n g ++ lowBits n h).drop
      (es.length + 2 * n)).take n) = h := by
    rw [List.drop_left' (by simp [hb]; omega : (b ++ lowBits n N ++ lowBits n g).length = _),
      List.take_of_length_le (by simp), lsbValue_lowBits hh]
  have hb' : (b ++ lowBits n N ++ lowBits n g ++ lowBits n h).take es.length = b := by
    simp only [List.append_assoc]
    exact List.take_left' hb
  have := hket (n, es, fs) W hW _ y hu hy
  dsimp only at this
  rw [hNr, hgr, hhr, hb'] at this
  simpa only [List.append_assoc, selectedSum_append es hb] using this

end Cslib.Quantum
