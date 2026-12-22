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
input length alone, with the instance in the register. Here `N` and `x` are read from the register:
for a width `n` and exponents `e₀, …, e_{t-1}`, uniform classical circuits map
`|N⟩|x⟩|b⟩|y⟩|0…0⟩`, with `N`, `x` and `y` in `n` bits each and `t` control bits `b`, to
`|N⟩|x⟩|b⟩|y'⟩|0…0⟩`, where `y' = x^k y mod N` for `k = ∑_{j : bⱼ} eⱼ` when `y < N` and
`gcd(x^k mod N, N) = 1`, and `y' = y` otherwise (`Cslib.Quantum.exists_powModRegFamily`).

The circuits come from the in-place compiler `Cslib.Quantum.exists_inPlaceFamily_param`, with the
inverse multiplication computed by the extended Euclidean algorithm from the register contents.

**Scope.** This is step 5a of the Shor plan (issue 20506).

## Main results

* `Cslib.Quantum.exists_powModRegFamily`: multiply controlled modular exponentiation with the
  modulus and the base in the register.
-/

public section

open Cslib Cslib.BitString Turing.MultiTapeTM

namespace Cslib.Quantum

open GateCode

/-- Multiplication of the value bits by `x ^ (∑_{j : bⱼ} eⱼ)` modulo `N`, with `N` and `x` read
from the first `2 n` bits and the controls `b` from the next `es.length` bits; for `inv = true`,
by its inverse modulo `N`. -/
private def powModRegBits (n : ℕ) (es : List ℕ) (inv : Bool) (word : List Bool) : List Bool :=
  word.take (2 * n + es.length) ++ lowBits n
    (mulModValue (lsbValue (word.take n))
      (powMod (lsbValue (word.take n)) (lsbValue ((word.drop n).take n))
        (selectedSum (word.drop (2 * n)) es))
      (if inv then BinaryGcd.modInv (powMod (lsbValue (word.take n))
          (lsbValue ((word.drop n).take n)) (selectedSum (word.drop (2 * n)) es))
          (lsbValue (word.take n))
        else powMod (lsbValue (word.take n)) (lsbValue ((word.drop n).take n))
          (selectedSum (word.drop (2 * n)) es))
      true (lsbValue ((word.drop (2 * n + es.length)).take n)))

/-- `powModRegBits` on the bits of `N`, `x`, the controls `b` and a value `r`. -/
private theorem powModRegBits_append (n : ℕ) (es : List ℕ) (inv : Bool) {u v b r : List Bool}
    (hu : u.length = n) (hv : v.length = n) (hb : b.length = es.length) (hr : r.length ≤ n) :
    powModRegBits n es inv (u ++ v ++ b ++ r) = u ++ v ++ b ++ lowBits n
      (mulModValue (lsbValue u) (powMod (lsbValue u) (lsbValue v) (selectedSum b es))
        (if inv then BinaryGcd.modInv (powMod (lsbValue u) (lsbValue v) (selectedSum b es))
            (lsbValue u)
          else powMod (lsbValue u) (lsbValue v) (selectedSum b es)) true (lsbValue r)) := by
  have h1 : (u ++ v ++ b ++ r).take n = u := by
    rw [List.append_assoc, List.append_assoc]
    exact List.take_left' hu
  have h2 : ((u ++ v ++ b ++ r).drop n).take n = v := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' hu]
    exact List.take_left' hv
  have h3 : (u ++ v ++ b ++ r).drop (2 * n) = b ++ r := by
    rw [List.append_assoc (u ++ v)]
    exact List.drop_left' (by simp [hu, hv]; omega)
  have h4 : (u ++ v ++ b ++ r).take (2 * n + es.length) = u ++ v ++ b :=
    List.take_left' (by simp [hu, hv, hb]; omega)
  have h5 : (u ++ v ++ b ++ r).drop (2 * n + es.length) = r :=
    List.drop_left' (by simp [hu, hv, hb]; omega)
  unfold powModRegBits
  rw [h1, h2, h3, h4, h5, List.take_of_length_le hr, selectedSum_append es hb]

/-- `powModRegBits` is computable in polynomial time. -/
private theorem computableInPolyTime_powModRegBits (inv : Bool) :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool => powModRegBits q.1.1 q.1.2 inv q.2)
      (encProd (encProd encUnary (encList encNat)) encBits) encBits := by
  have hz : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool =>
      (q.2.drop (2 * q.1.1)).zip q.1.2)
      (encProd (encProd encUnary (encList encNat)) encBits)
      (encList (encProd encBool encNat)) :=
    (ComputableInPolyTime.zip encBool encNat).comp
      ((ComputableInPolyTime.bitsToList.comp (by polytime)).prod (by polytime))
  have hk : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool =>
      powMod (lsbValue (q.2.take q.1.1)) (lsbValue ((q.2.drop q.1.1).take q.1.1))
        (selectedSum (q.2.drop (2 * q.1.1)) q.1.2))
      (encProd (encProd encUnary (encList encNat)) encBits) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by unfold selectedSum; polytime)
  have hv : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool =>
      mulModValue (lsbValue (q.2.take q.1.1))
        (powMod (lsbValue (q.2.take q.1.1)) (lsbValue ((q.2.drop q.1.1).take q.1.1))
          (selectedSum (q.2.drop (2 * q.1.1)) q.1.2))
        (if inv then BinaryGcd.modInv (powMod (lsbValue (q.2.take q.1.1))
            (lsbValue ((q.2.drop q.1.1).take q.1.1)) (selectedSum (q.2.drop (2 * q.1.1)) q.1.2))
            (lsbValue (q.2.take q.1.1))
          else powMod (lsbValue (q.2.take q.1.1)) (lsbValue ((q.2.drop q.1.1).take q.1.1))
            (selectedSum (q.2.drop (2 * q.1.1)) q.1.2))
        true (lsbValue ((q.2.drop (2 * q.1.1 + q.1.2.length)).take q.1.1)))
      (encProd (encProd encUnary (encList encNat)) encBits) encNat := by
    cases inv <;> polytime [mulModValue]
  have := ComputableInPolyTime.bitsLow (width := fun q : (ℕ × List ℕ) × List Bool => q.1.1)
    (by polytime) hv
  polytime [powModRegBits]

/-- Controlled multiplication keeps values below `2 ^ n` when `N < 2 ^ n`. -/
private theorem mulModValue_lt_pow {N b m n : ℕ} (c : Bool) (hN : N < 2 ^ n) {y : ℕ}
    (hy : y < 2 ^ n) : mulModValue N b m c y < 2 ^ n := by
  unfold mulModValue
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Nat.mod_lt _ (by omega)).trans hN
  · exact hy

/-- The inverse multiplication undoes the multiplication. -/
private theorem powModRegBits_true_false (n : ℕ) (es : List ℕ) {word : List Bool}
    (hlen : word.length = 3 * n + es.length) :
    powModRegBits n es true (powModRegBits n es false word) = word := by
  set u := word.take n
  set v := (word.drop n).take n
  set b := ((word.drop n).drop n).take es.length
  set r := ((word.drop n).drop n).drop es.length
  have hw : word = u ++ v ++ b ++ r := by
    simp only [u, v, b, r, List.append_assoc, List.take_append_drop]
  have hu : u.length = n := by simp [u, hlen]; omega
  have hv : v.length = n := by simp [v, hlen]; omega
  have hb : b.length = es.length := by simp [b, hlen]; omega
  have hr : r.length = n := by simp [r, hlen]; omega
  have hU : lsbValue u < 2 ^ n := hu ▸ lsbValue_lt u
  have hR : lsbValue r < 2 ^ n := hr ▸ lsbValue_lt r
  rw [hw, powModRegBits_append n es false hu hv hb hr.le,
    powModRegBits_append n es true hu hv hb (by simp),
    lsbValue_lowBits (mulModValue_lt_pow _ hU hR)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mulModValue_modInv, ← hr, lowBits_lsbValue]

/-- **Multiply controlled modular exponentiation with the modulus in the register**: for a width
`n` and exponents `e₀, …, e_{t-1}` in binary, uniform classical circuits over NOT, CNOT and Toffoli
map `|N⟩|x⟩|b⟩|y⟩|0…0⟩`, with `N`, `x` and `y` below `2 ^ n` in `n` bits each and `t` control bits
`b`, to `|N⟩|x⟩|b⟩|y'⟩|0…0⟩`, where `y' = x^k y mod N` for `k = ∑_{j : bⱼ} eⱼ` when `y < N` and
`gcd(x^k mod N, N) = 1`, and `y' = y` otherwise. -/
theorem exists_powModRegFamily :
    ∃ (w : ℕ × List ℕ → ℕ) (C : ℕ × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode) ∧
      (∀ n es, 2 * (3 * n + es.length) ≤ w (n, es)) ∧
      (∀ n es, (C (n, es)).length ≤
        6 * p.eval (encProd encUnary (encList encNat) (n, es)).length + 5 * (3 * n + es.length)) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ n es W, w (n, es) ≤ W → ∀ N x y, N < 2 ^ n → x < 2 ^ n → y < 2 ^ n →
        ∀ b : List Bool, b.length = es.length →
        (Circuit.ofCodes W (C (n, es))).eval
          (ket (inputState W (lowBits n N ++ lowBits n x ++ b ++ lowBits n y))) =
          ket (inputState W (lowBits n N ++ lowBits n x ++ b ++ lowBits n
            (mulModValue N (powMod N x (selectedSum b es)) (powMod N x (selectedSum b es))
              true y)))) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ :=
    exists_inPlaceFamily_param (enc := encProd encUnary (encList encNat))
      (n := fun a => 3 * a.1 + a.2.length)
      (F := fun q => powModRegBits q.1.1 q.1.2 false q.2)
      (G := fun q => powModRegBits q.1.1 q.1.2 true q.2)
      (by polytime) (computableInPolyTime_powModRegBits false)
      (computableInPolyTime_powModRegBits true)
      (fun a x => by
        dsimp only
        rw [ofFn_ofList (by simp [powModRegBits]; omega), powModRegBits_true_false _ _ (by simp),
          ofList_ofFn])
  refine ⟨w, C, p, hw, hC, fun n es => ?_, fun n es => ?_, hcls,
    fun n es W hW N x y hN hx hy b hb => ?_⟩
  · simpa [Nat.add_comm, Nat.add_assoc] using hle (n, es)
  · simpa using hlen (n, es)
  · have hlen' : (lowBits n N ++ lowBits n x ++ b ++ lowBits n y).length =
        3 * (n, es).1 + (n, es).2.length := by simp [hb]; omega
    have := hket (n, es) W hW (ofList _ (lowBits n N ++ lowBits n x ++ b ++ lowBits n y))
    rw [ofFn_ofList hlen', powModRegBits_append _ _ _ (by simp) (by simp) hb (by simp),
      lsbValue_lowBits hy, lsbValue_lowBits hN, lsbValue_lowBits hx,
      ofFn_ofList (by simp [hb]; omega)] at this
    simpa only [Bool.false_eq_true, ↓reduceIte] using this

end Cslib.Quantum
