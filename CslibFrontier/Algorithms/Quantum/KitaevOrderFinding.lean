/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.KitaevCircuit
public import CslibFrontier.Algorithms.Quantum.PhaseDecoder
import CslibFrontier.Algorithms.Quantum.KitaevDecoding

/-!
# Order finding with Kitaev's circuit

Kitaev's circuit for order finding (`Cslib.Quantum.exists_kitaevOrderFindingFamily`) with `K`
repetitions of the cosine and the sine test at each level `ℓ < m`, laid out on the control qubits
by `Cslib.Quantum.kitaevLayout`. The test `kitaevLayout m K ((ℓ, b), k)` has exponent `2^ℓ`
(`Cslib.Quantum.kitaevExps`) and a phase gate iff it is a sine test (`Cslib.Quantum.kitaevMask`).

Decoding the measured control qubits (`Cslib.Quantum.phaseDecode`) gives a phase within
`2^-(m + 2)` of `s / r` on the circle, for some `s < r` coprime to the order `r` of `x` modulo
`N`, with probability at least `φ(r) / r · (1 - 4 m exp (-K / 800))`
(`Cslib.Quantum.exists_kitaevOrderFinding_phaseDecode`).

**Scope.** This is the end of step 4c of the Shor plan (issue 20506). Recovering `r` from the
phase by continued fractions, and the use of `r` for factoring, are separate steps.

## Main definitions

* `Cslib.Quantum.kitaevLayout`: the placement of the tests on the control qubits.
* `Cslib.Quantum.kitaevExp`, `Cslib.Quantum.kitaevExps`, `Cslib.Quantum.kitaevMask`: their
  exponents and phase gates.

## Main results

* `Cslib.Quantum.totient_mul_le_measureProb_kitaevLayout`: decoding a state whose control
  qubits have the outcome law of Kitaev's circuit with this layout.
* `Cslib.Quantum.exists_kitaevOrderFinding_phaseDecode`: uniform circuits whose decoded outcome
  is close to `s / r` with `s` coprime to `r`, with the stated probability.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The placement of the tests: the `k`-th repetition of the cosine (`b = false`) or sine
(`b = true`) test at level `ℓ` is on control qubit `kitaevLayout m K ((ℓ, b), k)`. -/
@[expose] def kitaevLayout (m K : ℕ) : (Fin m × Bool) × Fin K ≃ Fin (m * 2 * K) :=
  (Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans
    finProdFinEquiv) (Equiv.refl (Fin K))).trans finProdFinEquiv

/-- The exponent `2^ℓ` of control qubit `j`. -/
@[expose] def kitaevExp (m K : ℕ) (j : Fin (m * 2 * K)) : ℕ :=
  match (kitaevLayout m K).symm j with
    | ((ℓ, _), _) => 2 ^ (ℓ : ℕ)

/-- The exponents `2^ℓ` of all control qubits. -/
@[expose] def kitaevExps (m K : ℕ) : List ℕ :=
  List.ofFn (kitaevExp m K)

/-- The control qubits of the sine tests, which get a phase gate. -/
@[expose] def kitaevMask (m K : ℕ) : List Bool :=
  List.ofFn fun j => match (kitaevLayout m K).symm j with
    | ((_, b), _) => b

/-- **Decoding the layout.** If the control qubits of a state have the outcome law of Kitaev's
circuit with exponents `kitaevExp m K` and phase gates `kitaevMask m K`, the decoded phase is within
`2^-(m + 2)` of `s / r` for some `s < r` coprime to `r` with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))`. -/
theorem totient_mul_le_measureProb_kitaevLayout {W m K r : ℕ} [NeZero r] (hm : 0 < m)
    (ψ : EuclideanSpace ℂ (Fin W → Bool))
    (hψ : ∀ c : Fin (m * 2 * K) → Bool,
      measureProb ψ (univ.filter fun X => ∀ j : Fin (m * 2 * K), readBit X j = c j) =
        (r : ℝ)⁻¹ * ∑ s : ZMod r, ∏ j, (1 + (((if c j then -1 else 1) *
          (if (kitaevMask m K).getD j false then Complex.I else 1)) *
            ZMod.stdAddChar (s * (kitaevExp m K j : ZMod r))).re) / 2) :
    (Nat.totient r / r : ℝ) * (1 - 4 * m * exp (-(K : ℝ) / 800)) ≤
      measureProb ψ (univ.filter fun X => ∃ s < r, Nat.Coprime s r ∧
        ‖phaseDecode (fun i k => readBit X (kitaevLayout m K (i, k))) - s / r‖ₒ ≤
          1 / 2 ^ (m + 2)) := by
  set σ := kitaevLayout m K
  have he (x : (Fin m × Bool) × Fin K) : kitaevExp m K (σ x) = 2 ^ (x.1.1 : ℕ) := by
    simp only [kitaevExp, σ, Equiv.symm_apply_apply]
  have hmask (x : (Fin m × Bool) × Fin K) : (kitaevMask m K).getD (σ x) false = x.1.2 := by
    simp only [kitaevMask, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.eta]
    simp only [σ, Equiv.symm_apply_apply, Fin.is_lt, dite_true, Option.getD_some]
  refine totient_mul_le_measureProb_phaseDecode hm σ _ fun c => ?_
  rw [hψ c]
  congr 2
  refine funext fun s => ?_
  rw [← σ.prod_comp, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine prod_congr rfl fun ℓ _ => prod_congr rfl fun b _ => prod_congr rfl fun k _ => ?_
  rw [hmask, he]

/-- **Order finding with Kitaev's circuit.** There are uniform classical circuits `C` such that,
for `N > 1` and `x` of order `r > 0` modulo `N`, measuring Kitaev's circuit with `K` repetitions of
each test at each level `ℓ < m` and decoding the control qubits gives a phase within `2^-(m + 2)`
of `s / r` on the circle, for some `s < r` coprime to `r`, with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))`. -/
theorem exists_kitaevOrderFinding_phaseDecode :
    ∃ (w : (ℕ × ℕ) × List ℕ → ℕ) (C : (ℕ × ℕ) × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w
        (encProd (encProd encNat encNat) (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd (encProd encNat encNat) (encList encNat))
        (encList encGateCode) ∧
      (∀ N x es, 2 * (es.length + N.size) ≤ w ((N, x), es)) ∧
      (∀ N x es, (C ((N, x), es)).length ≤
        6 * p.eval (encProd (encProd encNat encNat) (encList encNat) ((N, x), es)).length +
          5 * (es.length + N.size)) ∧
      (∀ a, GateCode.IsClassical (w a) (C a)) ∧
      ∀ (N x m K W : ℕ), w ((N, x), kitaevExps m K) ≤ W → 1 < N → 0 < m →
        ∀ (r : ℕ) [NeZero r], orderOf (x : ZMod N) = r →
        (Nat.totient r / r : ℝ) * (1 - 4 * m * exp (-(K : ℝ) / 800)) ≤
          measureProb
            (Circuit.run (Circuit.ofPhaseCodes W
              (kitaevCodes (m * 2 * K) (kitaevMask m K) (C ((N, x), kitaevExps m K))))
              (inputState W (List.replicate (m * 2 * K) false ++ lowBits N.size 1)))
            (univ.filter fun X => ∃ s < r, Nat.Coprime s r ∧
              ‖phaseDecode (fun i k => readBit X (kitaevLayout m K (i, k))) - s / r‖ₒ ≤
                1 / 2 ^ (m + 2)) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hlaw⟩ := exists_kitaevOrderFindingFamily
  refine ⟨w, C, p, hw, hC, hle, hlen, hcls, fun N x m K W hW hN hm r _ hr => ?_⟩
  exact totient_mul_le_measureProb_kitaevLayout hm _
    (hlaw N x (kitaevExp m K) (kitaevMask m K) W hW hN r hr)

end Cslib.Quantum
