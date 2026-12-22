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
`|b⟩|N⟩|x⟩|y⟩|0…0⟩`, with `t` control bits `b` and `N`, `x` and `y` in `n` bits each, to
`|b⟩|N⟩|x⟩|y'⟩|0…0⟩`, where `y' = x^k y mod N` for `k = ∑_{j : bⱼ} eⱼ` when `y < N` and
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

/-- Multiplication of the value bits by `x ^ (∑_{j : bⱼ} eⱼ)` modulo `N`, with the controls `b`
read from the first `es.length` bits and `N` and `x` from the next `2 n` bits; for `inv = true`,
by its inverse modulo `N`. -/
private def powModRegBits (n : ℕ) (es : List ℕ) (inv : Bool) (word : List Bool) : List Bool :=
  word.take (es.length + 2 * n) ++ lowBits n
    (mulModValue (lsbValue ((word.drop es.length).take n))
      (powMod (lsbValue ((word.drop es.length).take n))
        (lsbValue ((word.drop (es.length + n)).take n)) (selectedSum word es))
      (if inv then BinaryGcd.modInv (powMod (lsbValue ((word.drop es.length).take n))
          (lsbValue ((word.drop (es.length + n)).take n)) (selectedSum word es))
          (lsbValue ((word.drop es.length).take n))
        else powMod (lsbValue ((word.drop es.length).take n))
          (lsbValue ((word.drop (es.length + n)).take n)) (selectedSum word es))
      true (lsbValue ((word.drop (es.length + 2 * n)).take n)))

/-- `powModRegBits` on the controls `b`, the bits of `N` and `x`, and a value `r`. -/
private theorem powModRegBits_append (n : ℕ) (es : List ℕ) (inv : Bool) {b u v r : List Bool}
    (hb : b.length = es.length) (hu : u.length = n) (hv : v.length = n) (hr : r.length ≤ n) :
    powModRegBits n es inv (b ++ u ++ v ++ r) = b ++ u ++ v ++ lowBits n
      (mulModValue (lsbValue u) (powMod (lsbValue u) (lsbValue v) (selectedSum b es))
        (if inv then BinaryGcd.modInv (powMod (lsbValue u) (lsbValue v) (selectedSum b es))
            (lsbValue u)
          else powMod (lsbValue u) (lsbValue v) (selectedSum b es)) true (lsbValue r)) := by
  have h1 : ((b ++ u ++ v ++ r).drop es.length).take n = u := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' hb]
    exact List.take_left' hu
  have h2 : ((b ++ u ++ v ++ r).drop (es.length + n)).take n = v := by
    rw [List.append_assoc (b ++ u), List.drop_left' (by simp [hb, hu])]
    exact List.take_left' hv
  have h3 : selectedSum (b ++ u ++ v ++ r) es = selectedSum b es := by
    rw [List.append_assoc, List.append_assoc, selectedSum_append es hb]
  have h4 : (b ++ u ++ v ++ r).take (es.length + 2 * n) = b ++ u ++ v :=
    List.take_left' (by simp [hu, hv, hb]; omega)
  have h5 : (b ++ u ++ v ++ r).drop (es.length + 2 * n) = r :=
    List.drop_left' (by simp [hu, hv, hb]; omega)
  unfold powModRegBits
  rw [h1, h2, h3, h4, h5, List.take_of_length_le hr]

/-- `powModRegBits` is computable in polynomial time. -/
private theorem computableInPolyTime_powModRegBits (inv : Bool) :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool => powModRegBits q.1.1 q.1.2 inv q.2)
      (encProd (encProd encUnary (encList encNat)) encBits) encBits := by
  have hz : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool => q.2.zip q.1.2)
      (encProd (encProd encUnary (encList encNat)) encBits)
      (encList (encProd encBool encNat)) :=
    (ComputableInPolyTime.zip encBool encNat).comp
      ((ComputableInPolyTime.bitsToList.comp (by polytime)).prod (by polytime))
  have hk : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool =>
      powMod (lsbValue ((q.2.drop q.1.2.length).take q.1.1))
        (lsbValue ((q.2.drop (q.1.2.length + q.1.1)).take q.1.1)) (selectedSum q.2 q.1.2))
      (encProd (encProd encUnary (encList encNat)) encBits) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by unfold selectedSum; polytime)
  have hv : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Bool =>
      mulModValue (lsbValue ((q.2.drop q.1.2.length).take q.1.1))
        (powMod (lsbValue ((q.2.drop q.1.2.length).take q.1.1))
          (lsbValue ((q.2.drop (q.1.2.length + q.1.1)).take q.1.1)) (selectedSum q.2 q.1.2))
        (if inv then BinaryGcd.modInv (powMod (lsbValue ((q.2.drop q.1.2.length).take q.1.1))
            (lsbValue ((q.2.drop (q.1.2.length + q.1.1)).take q.1.1)) (selectedSum q.2 q.1.2))
            (lsbValue ((q.2.drop q.1.2.length).take q.1.1))
          else powMod (lsbValue ((q.2.drop q.1.2.length).take q.1.1))
            (lsbValue ((q.2.drop (q.1.2.length + q.1.1)).take q.1.1)) (selectedSum q.2 q.1.2))
        true (lsbValue ((q.2.drop (q.1.2.length + 2 * q.1.1)).take q.1.1)))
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
    (hlen : word.length = es.length + 3 * n) :
    powModRegBits n es true (powModRegBits n es false word) = word := by
  set b := word.take es.length
  set u := (word.drop es.length).take n
  set v := ((word.drop es.length).drop n).take n
  set r := ((word.drop es.length).drop n).drop n
  have hw : word = b ++ u ++ v ++ r := by
    simp only [b, u, v, r, List.append_assoc, List.take_append_drop]
  have hb : b.length = es.length := by simp [b, hlen]
  have hu : u.length = n := by simp [u, hlen]; omega
  have hv : v.length = n := by simp [v, hlen]; omega
  have hr : r.length = n := by simp [r, hlen]; omega
  have hU : lsbValue u < 2 ^ n := hu ▸ lsbValue_lt u
  have hR : lsbValue r < 2 ^ n := hr ▸ lsbValue_lt r
  rw [hw, powModRegBits_append n es false hb hu hv hr.le,
    powModRegBits_append n es true hb hu hv (by simp),
    lsbValue_lowBits (mulModValue_lt_pow _ hU hR)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mulModValue_modInv, ← hr, lowBits_lsbValue]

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
    exists_inPlaceFamily_param (enc := encProd encUnary (encList encNat))
      (n := fun a => a.2.length + 3 * a.1)
      (F := fun q => powModRegBits q.1.1 q.1.2 false q.2)
      (G := fun q => powModRegBits q.1.1 q.1.2 true q.2)
      (by polytime) (computableInPolyTime_powModRegBits false)
      (computableInPolyTime_powModRegBits true)
      (fun a x => by
        dsimp only
        rw [ofFn_ofList (by simp [powModRegBits]; omega), powModRegBits_true_false _ _ (by simp),
          ofList_ofFn])
  refine ⟨w, C, p, hw, hC, fun n es => hle (n, es), fun n es => hlen (n, es), hcls,
    fun n es W hW N x y hN hx hy b hb => ?_⟩
  have hlen' : (b ++ lowBits n N ++ lowBits n x ++ lowBits n y).length =
      (n, es).2.length + 3 * (n, es).1 := by simp [hb]; omega
  have := hket (n, es) W hW (ofList _ (b ++ lowBits n N ++ lowBits n x ++ lowBits n y))
  rw [ofFn_ofList hlen', powModRegBits_append _ _ _ hb (by simp) (by simp) (by simp),
    lsbValue_lowBits hy, lsbValue_lowBits hN, lsbValue_lowBits hx,
    ofFn_ofList (by simp [hb]; omega)] at this
  simpa only [Bool.false_eq_true, ↓reduceIte] using this

end Cslib.Quantum
