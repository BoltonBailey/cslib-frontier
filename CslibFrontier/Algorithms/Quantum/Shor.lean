/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Computability.Circuit.Quantum.SearchAmplify
public import Mathlib.NumberTheory.Divisors
import CslibFrontier.Algorithms.Quantum.KitaevRandomBase
import CslibFrontier.Algorithms.Quantum.KitaevRepeat
import CslibFrontier.Algorithms.Quantum.ShorSelect
import CslibFrontier.Algorithms.Quantum.RepeatSelect
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Shor's algorithm

**Shor's theorem**: a polynomial-time uniform family of quantum circuits over the Hadamard, NOT,
CNOT and Toffoli gates factors integers with bounded error
(`Cslib.Quantum.exists_uniformCircuitFamily_factor`). On the binary numeral `x` (least
significant bit first) of a composite number `N`, the circuit leaves a divisor of `N` other than
`1` and `N` on the qubits `0, …, |x| - 1` with probability at least `2 / 3`.

The circuit is an instance of the repeat-and-select circuit
(`Cslib.Quantum.exists_uniformCircuitFamily_repeatSelect`) on inputs of length `n`.

1. **Blocks**: `k = 24 n` blocks of `W + n` qubits, each started on `|0…0⟩|N⟩|0…0⟩|1⟩`.
2. **Order finding**: in every block, order finding with a random base from Hadamard gates
   (`Cslib.Quantum.exists_kitaevRandomBase_factor`, with `m = 2 n` and `K = 800 (n + 3)`) finds a
   divisor of `N` other than `1` and `N` with probability at least `1 / (12 n)` when `N` is not
   a prime power. Some block of the `24 n` succeeds with probability at least
   `1 - e ^ (-2) ≥ 2 / 3` (`Cslib.Quantum.two_thirds_le_kitaevRepeat_bound`).
3. **Selection**: the polynomial-time selection `Cslib.Quantum.shorOutput` picks the first divisor
   among the integer roots of `N` and the candidates of all blocks. The roots find a factor of
   every prime power that is not prime.

**Scope.** Step 5e of the Shor plan (issue 20506): factoring as a search problem, with an explicit
input encoding and success probability, and with no gate-approximation cost. The `BQP` decision
version is `Cslib.Complexity.FACTORING_mem_BQP`
(`CslibFrontier/Algorithms/Quantum/ShorDecision.lean`); discrete logarithms are a follow-up.
Registered as `shor-factoring`.

**Deviations from [Shor][Shor1997].** The circuit outputs one divisor other than `1` and `N`,
not a full factorization. Order finding uses Kitaev's phase estimation with the phase gate `S`,
compiled exactly into Hadamard, NOT, CNOT and Toffoli gates by Aharonov's real encoding, in place
of Shor's quantum Fourier transform with approximated rotations. The polynomial bound on the
circuit size is existential, not explicit. Inputs are binary numerals, least significant bit
first, and may end in `false` padding. The classical post-processing runs inside the circuit.

## Main definitions

* `Cslib.Quantum.factorOk`: the check of Shor's search, a nontrivial divisor.

## Main results

* `Cslib.Quantum.exists_uniformCircuitFamily_factor`: Shor's theorem.
* `Cslib.Quantum.exists_uniformCircuitFamily_factor_pow`: Shor's theorem with error
  `(1 / 3) ^ c |x|` for a polynomial-time `c`, by repeating the search
  (`Cslib.Quantum.UniformCircuitFamily.exists_searchAmplify`).

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5 (arXiv:quant-ph/9508027v2, pp. 15–19)
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002], §13.5
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-! ### Shor's circuit -/

/-- The order-finding exponent list of Shor's circuit on inputs of length `n`. -/
private abbrev shorExps (n : ℕ) : List ℕ := kitaevExps (2 * n) (800 * (n + 3))

/-- The gates of one block of `W + n` qubits of Shor's circuit: the `t = 4 n · 800 (n + 3)`
control qubits, the modulus `N` on the `n` qubits after them, then the work register, and the
`n` qubits of the base after the first `W`. A random base from Hadamard gates on the qubits
`W, …, W + n - 1`, copied to the `n` qubits after the modulus, is followed by Kitaev's order
finding. -/
private def shorBlockCodes (C : ℕ × List ℕ → List GateCode) (W n : ℕ) : List PhaseGateCode :=
  (randomBaseCodes W (2 * n * 2 * (800 * (n + 3)) + n) n).map (⟨false, ·⟩) ++
    kitaevCodes (2 * n * 2 * (800 * (n + 3))) (kitaevMask (2 * n) (800 * (n + 3)))
      (C (n, shorExps n))

open ComputableInPolyTime in
private theorem shorBlockCodes_polyTime {C : ℕ × List ℕ → List GateCode} {w : ℕ × List ℕ → ℕ}
    (hC : ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode))
    (hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary) :
    ComputableInPolyTime (fun n => shorBlockCodes C (w (n, shorExps n)) n) encUnary
      (encList encPhaseGateCode) := by
  have hm : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by polytime
  have hK : ComputableInPolyTime (fun n => 800 * (n + 3)) encUnary encUnary := by polytime
  have ht := unary_mul' (unary_mul' hm (const 2)) hK
  have := computableInPolyTime_randomBaseCodes hW (unary_add' ht id') id'
  have := computableInPolyTime_kitaevCodes ht (computableInPolyTime_kitaevMask hm hK)
    (hC.comp (id'.prod (computableInPolyTime_kitaevExps hm hK)))
  polytime [shorBlockCodes]

/-- **One block finds a factor**, read from its measured bits `l`: `gcd (x, N)` or
`orderFactor N x φ` is a divisor of `N` other than `1` and `N`, for the base `x` on the `n` bits
from `W` on and the phase estimate `φ` from the first `4 n · 800 (n + 3)` bits. -/
private abbrev ShorBlockFinds (n W N : ℕ) (l : List Bool) : Prop :=
  Nat.gcd (lsbValue ((l.drop W).take n)) N ∈ N.properDivisors.erase 1 ∨
    orderFactor N (lsbValue ((l.drop W).take n))
        (phaseDecodeBits (2 * n) (800 * (n + 3)) (l.take (2 * n * 2 * (800 * (n + 3))))) ∈
      N.properDivisors.erase 1

/-- Reading `c` qubits from `a` on is a slice of the list of all qubits. -/
private theorem ofFn_readBit_add {B a c : ℕ} (h : a + c ≤ B) (Z : Fin B → Bool) :
    (List.ofFn fun i : Fin c => readBit Z (a + i)) = ((List.ofFn Z).drop a).take c := by
  rw [← take_drop_ofFn_readBit (V := B) h]
  exact congrArg _ (congrArg _ (congrArg List.ofFn (funext fun i => readBit_of_lt Z i.isLt)))

/-- The start state of a block of Shor's circuit, with the modulus `N` given by its numeral `x`:
the trailing zeros of `1` drop out. -/
private theorem inputState_shorBlock {n t B : ℕ} (hn : 0 < n) {x : List Bool} (hx : x.length = n) :
    inputState B (List.replicate t false ++ lowBits n (lsbValue x) ++ lowBits n 0 ++ lowBits n 1) =
      inputState B (List.replicate t false ++ x ++ List.replicate (2 * n - n) false ++ [true]) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : lowBits (m + 1) 0 = List.replicate (m + 1) false :=
    List.ext_getElem (by simp) fun i _ _ => by simp [lowBits]
  have h1 : lowBits (m + 1) 1 = [true] ++ List.replicate m false := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    rcases i with _ | i <;> simp [lowBits, Nat.testBit_succ]
  rw [← hx, lowBits_lsbValue, hx, h0, h1, show 2 * (m + 1) - (m + 1) = m + 1 by omega,
    ← List.append_assoc, inputState_append_replicate_false]

/-- **The success probability of one block**: from the start state, one block finds a factor of
`N`, not a prime power, with probability at least `(1 - 8 n exp (-(n + 3))) / (6 n)`. -/
private theorem le_measureProb_shorBlock {w : ℕ × List ℕ → ℕ} {C : ℕ × List ℕ → List GateCode}
    (hrun : ∀ (n m K W : ℕ), w (n, kitaevExps m K) ≤ W → 2 * n ≤ m + 2 →
        ∀ N : ℕ, 1 < N → ¬ IsPrimePow N → N < 2 ^ n →
        1 / (6 * n) * (1 - 4 * m * exp (-(K : ℝ) / 800)) ≤
          measureProb
            (Circuit.run (Circuit.ofPhaseCodes (W + n)
              ((randomBaseCodes W (m * 2 * K + n) n).map (fun g => ⟨false, g⟩) ++
                kitaevCodes (m * 2 * K) (kitaevMask m K) (C (n, kitaevExps m K))))
              (inputState (W + n) (List.replicate (m * 2 * K) false ++ lowBits n N ++
                lowBits n 0 ++ lowBits n 1)))
            (univ.filter fun X =>
              Nat.gcd (lsbValue (List.ofFn fun i : Fin n => readBit X (W + i))) N ∈
                N.properDivisors.erase 1 ∨
              orderFactor N (lsbValue (List.ofFn fun i : Fin n => readBit X (W + i)))
                (phaseDecodeBits m K (List.ofFn fun j : Fin (m * 2 * K) => readBit X j)) ∈
                N.properDivisors.erase 1))
    (htW : ∀ n, 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ w (n, shorExps n))
    {x : List Bool} (hN : 1 < lsbValue x) (hpp : ¬ IsPrimePow (lsbValue x)) :
    1 / (6 * (x.length : ℝ)) * (1 - 4 * ((2 * x.length : ℕ) : ℝ) *
        exp (-((800 * (x.length + 3) : ℕ) : ℝ) / 800)) ≤
      measureProb (Circuit.run (Circuit.ofPhaseCodes (w (x.length, shorExps x.length) + x.length)
          (shorBlockCodes C (w (x.length, shorExps x.length)) x.length))
        (inputState (w (x.length, shorExps x.length) + x.length)
          (List.replicate (2 * x.length * 2 * (800 * (x.length + 3))) false ++ x ++
            List.replicate (2 * x.length - x.length) false ++ [true])))
        (univ.filter fun Z => ShorBlockFinds x.length (w (x.length, shorExps x.length))
          (lsbValue x) (List.ofFn Z)) := by
  set n := x.length
  have hn : 0 < n := List.length_pos_iff.mpr fun h => by simp [h, lsbValue] at hN
  set W := w (n, shorExps n)
  have hW := htW n
  rw [← inputState_shorBlock hn rfl]
  refine (hrun n (2 * n) (800 * (n + 3)) W le_rfl (by omega) _ hN hpp (lsbValue_lt x)).trans
    (le_of_eq (congrArg _ (filter_congr fun Z _ => ?_)))
  have hB : (List.ofFn fun j : Fin (2 * n * 2 * (800 * (n + 3))) => readBit Z j) =
      (List.ofFn Z).take (2 * n * 2 * (800 * (n + 3))) := by
    simpa using ofFn_readBit_add (a := 0) (by omega) Z
  rw [ofFn_readBit_add (show W + n ≤ W + n from le_rfl), hB]

/-- **The selection finds a factor** when `N` is a prime power that is not prime, or when some
block finds one. -/
private theorem lsbValue_shorOutput_mem_of_block {n W k : ℕ} {x : List Bool}
    (htW : 2 * n * 2 * (800 * (n + 3)) ≤ W) (bits : List Bool) (htake : bits.take n = x)
    (h : IsPrimePow (lsbValue x) ∧ ¬ (lsbValue x).Prime ∨
      ∃ j < k, ShorBlockFinds n W (lsbValue x) ((bits.drop (n + j * (W + n))).take (W + n))) :
    lsbValue (shorOutput n (2 * n) (800 * (n + 3)) W k bits) ∈
      (lsbValue x).properDivisors.erase 1 := by
  rw [← htake] at h ⊢
  refine lsbValue_shorOutput_mem (h.imp id fun ⟨j, hj, hj'⟩ => ⟨j, hj, ?_⟩)
  have hA : (((bits.drop (n + j * (W + n))).take (W + n)).drop W).take n =
      (bits.drop (n + j * (W + n) + W)).take n := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.add_sub_cancel_left, min_self]
  have hB : ((bits.drop (n + j * (W + n))).take (W + n)).take (2 * n * 2 * (800 * (n + 3))) =
      (bits.drop (n + j * (W + n))).take (2 * n * 2 * (800 * (n + 3))) := by
    rw [List.take_take, min_eq_left (by omega)]
  unfold ShorBlockFinds at hj'
  rwa [hA, hB] at hj'

/-- **Shor's theorem**: integer factoring is solved with bounded error in polynomial time on a
quantum computer. A polynomial-time uniform family of quantum circuits over the Hadamard, NOT,
CNOT and Toffoli gates finds, for every input `x` that is the binary numeral (least significant
bit first) of a composite number `N`, a divisor of `N` other than `1` and `N` on its first `|x|`
qubits with probability at least `2 / 3`. -/
theorem exists_uniformCircuitFamily_factor :
    ∃ F : UniformCircuitFamily, ∀ x : List Bool, 1 < lsbValue x → ¬ (lsbValue x).Prime →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
          (inputState (F.width x.length) x))
        (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  obtain ⟨w, C, -, hw, hC, hwle, -, hcl, hrun⟩ := exists_kitaevRandomBase_factor
  have hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary :=
    hw.comp (ComputableInPolyTime.id'.prod
      (computableInPolyTime_kitaevExps (by polytime) (by polytime)))
  have htW (n : ℕ) : 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ w (n, shorExps n) := by
    have := hwle n (shorExps n)
    rw [show (shorExps n).length = 2 * n * 2 * (800 * (n + 3)) by simp [kitaevExps]] at this
    omega
  have hF := shorOutput_polyTime (n := id) (m := fun n => 2 * n) (K := fun n => 800 * (n + 3))
    (k := fun n => 24 * n) ComputableInPolyTime.id' (by polytime) (by polytime) hW (by polytime)
  obtain ⟨G, hG⟩ := exists_uniformCircuitFamily_repeatSelect (B := fun n => w (n, shorExps n) + n)
    (t := fun n => 2 * n * 2 * (800 * (n + 3))) (u := fun n => 2 * n) (k := fun n => 24 * n)
    (blk := fun n => shorBlockCodes C (w (n, shorExps n)) n)
    (F := fun q => shorOutput q.1 (2 * q.1) (800 * (q.1 + 3)) (w (q.1, shorExps q.1)) (24 * q.1)
      q.2)
    (ComputableInPolyTime.unary_add' hW ComputableInPolyTime.id') (by polytime) (by polytime)
    (by polytime) (shorBlockCodes_polyTime hC hW) hF (fun _ _ => length_shorOutput ..)
    (fun n => wellFormed_randomBase_kitaevCodes (by have := htW n; omega) _
      fun g hg => (hcl _ g hg).2) (fun n => by omega) (fun n hk => by have := htW n; omega)
  refine ⟨G, fun x hN hp => ?_⟩
  have hn : 0 < x.length := List.length_pos_iff.mpr fun h => by simp [h, lsbValue] at hN
  have hsel := lsbValue_shorOutput_mem_of_block (n := x.length)
    (W := w (x.length, shorExps x.length)) (k := 24 * x.length) (x := x)
    ((Nat.le_add_right _ _).trans (htW x.length))
  by_cases hpp : IsPrimePow (lsbValue x)
  · refine le_trans ?_ (hG x (fun _ => True)
      (fun l => lsbValue l ∈ (lsbValue x).properDivisors.erase 1) 1 ?_ fun bits _ htake _ =>
      hsel bits htake (.inl ⟨hpp, hp⟩))
    · rw [sub_self, zero_pow (by omega)]
      norm_num
    · rw [filter_true_of_mem fun _ _ => trivial, measureProb_univ, Circuit.norm_run, one_pow]
  exact (two_thirds_le_kitaevRepeat_bound hn).trans (hG x
    (ShorBlockFinds x.length (w (x.length, shorExps x.length)) (lsbValue x))
    (fun l => lsbValue l ∈ (lsbValue x).properDivisors.erase 1) _ (le_measureProb_shorBlock hrun htW
    hN hpp) fun bits _ htake hj => hsel bits htake (.inr hj))

/-- **The check of Shor's search**: the number of `q.2` divides the number of `q.1` and lies
strictly between `1` and it, both read as binary numerals (`Cslib.BitString.lsbValue`). -/
@[expose] def factorOk (q : List Bool × List Bool) : Bool :=
  decide (1 < lsbValue q.2 ∧ lsbValue q.2 < lsbValue q.1 ∧ lsbValue q.1 % lsbValue q.2 = 0)

/-- `factorOk` accepts exactly the divisors of the number of `x` other than `1` and itself. -/
theorem factorOk_eq_true {x y : List Bool} :
    factorOk (x, y) = true ↔ lsbValue y ∈ (lsbValue x).properDivisors.erase 1 := by
  simp only [factorOk, decide_eq_true_eq, mem_erase, Nat.mem_properDivisors,
    Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h1, hlt, hd⟩
    exact ⟨by omega, hd, hlt⟩
  · rintro ⟨h1, hd, hlt⟩
    refine ⟨?_, hlt, hd⟩
    by_contra h0
    obtain h0 | h0 : lsbValue y = 0 ∨ lsbValue y = 1 := by omega
    · rw [h0, Nat.mod_zero] at hd
      omega
    · exact h1 h0

/-- `factorOk` is computable in polynomial time. -/
theorem computableInPolyTime_factorOk :
    ComputableInPolyTime factorOk (encProd encBits encBits) encBool := by
  polytime [factorOk]

/-- The success probability of a search with the check `factorOk`: the first `|x|` qubits hold a
divisor of the number of `x` other than `1` and itself. -/
theorem UniformCircuitFamily.searchProb_factorOk (G : UniformCircuitFamily) (x : List Bool) :
    G.searchProb factorOk x =
      measureProb (Circuit.run (Circuit.ofCodes (G.width x.length) (G.gates x.length))
        (inputState (G.width x.length) x))
      (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
        (lsbValue x).properDivisors.erase 1) :=
  congrArg (measureProb _) (filter_congr fun _ _ => factorOk_eq_true)

open Turing.MultiTapeTM in
/-- **Shor's algorithm with small error.** For every polynomial-time `c`, a uniform family of
quantum circuits finds, for every input `x` that is the binary numeral of a composite number `N`, a
divisor of `N` other than `1` and `N` on its first `|x|` qubits with probability at least
`1 - (1 / 3) ^ c |x|`. -/
theorem exists_uniformCircuitFamily_factor_pow {c : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary encUnary) :
    ∃ F : UniformCircuitFamily, ∀ x : List Bool, 1 < lsbValue x → ¬ (lsbValue x).Prime →
      1 - (1 / 3) ^ c x.length ≤
        measureProb (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
          (inputState (F.width x.length) x))
        (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily_factor
  obtain ⟨G, hG⟩ := F.exists_searchAmplify computableInPolyTime_factorOk hc
  refine ⟨G, fun x hN hp => ?_⟩
  have h := hG x (2 / 3) ((hF x hN hp).trans_eq (F.searchProb_factorOk x).symm)
  rwa [G.searchProb_factorOk, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at h

end Cslib.Quantum
