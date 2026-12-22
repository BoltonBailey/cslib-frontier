/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# In-place reversible permutations and controlled modular multiplication

Bennett's compute–copy–uncompute compilation (`CslibFrontier/Computability/Circuit/Quantum/
ReversibleArith.lean`) XORs `f(x)` into a fresh register. When `f` is a bijection with a
polynomial-time inverse `g`, it becomes an **in-place** permutation `|x⟩ ↦ |f(x)⟩`
(`Cslib.Quantum.exists_inPlaceFamily_param`): compute `f(x)` into a second block, uncompute `x`
from it with `g` (`Cslib.Quantum.eval_uncompute_of_inverse`), and swap the two blocks
(`Cslib.Quantum.blockSwapCodes`). This is the standard construction of reversible modular
multiplication ([Nielsen, Chuang][NielsenChuang2010], §5.3.1 and Box 5.2).

The instance used by order finding in Shor's algorithm ([Shor][Shor1997], §3) is controlled
multiplication by `b` modulo `N` (`Cslib.Quantum.exists_controlledMulModFamily`): on a control bit
`c` and the `N.size` bits of `y`, it writes `b y mod N` when `c` is set, `y < N` and
`gcd(b, N) = 1`, and leaves the register unchanged otherwise. Guarding on `gcd(b, N) = 1` makes the
map a bijection for every parameter; its inverse multiplies by `b⁻¹ mod N`, computed by the
extended Euclidean algorithm `Turing.MultiTapeTM.BinaryGcd.modInv`. The circuits are classical
(NOT, CNOT and Toffoli), uniformly generated in polynomial time from `N` and `b` in binary, with
gate counts polynomial in their bit lengths; all ancillas return to `|0⟩`.

Phase estimation needs the powers of this multiplication controlled by several qubits
(`Cslib.Quantum.exists_powModFamily`): on control bits `b₀, …, b_{t-1}` and the bits of `y`, it
multiplies by `x ^ k mod N` for the selected exponent `k = ∑_{j : bⱼ} eⱼ`
(`Cslib.Quantum.selectedSum`), with the exponents `eⱼ` given in binary and `x ^ k mod N` computed by
repeated squaring (`Turing.MultiTapeTM.powMod`). It is one in-place permutation rather than `t`
singly controlled multiplications, so that no gate depends on precomputed powers.

**Scope.** This is a step toward Shor's factoring algorithm (tracked in issue 20506): the use of
these circuits in phase estimation is not part of this module.

## Main definitions

* `Cslib.Quantum.blockSwapCodes`: swaps the bit blocks `0 .. n - 1` and `n .. 2n - 1`.
* `Cslib.Quantum.mulModValue`, `Cslib.Quantum.mulModBits`: controlled multiplication modulo `N`,
  on numbers and on bits.
* `Cslib.Quantum.selectedSum`: the exponent `k` selected by control bits.

## Main results

* `Cslib.Quantum.exists_reversibleXorSwappedFamily_param`: the swapped-register form of
  `Cslib.Quantum.exists_reversibleXorFamily_param`.
* `Cslib.Quantum.exists_inPlaceFamily_param`: in-place uniform circuits for polynomial-time
  bijections with polynomial-time inverses.
* `Cslib.Quantum.mulModValue_modInv`: multiplying by `b⁻¹ mod N` undoes multiplying by `b`.
* `Cslib.Quantum.exists_controlledMulModFamily`: uniform circuits for controlled multiplication
  modulo `N`.
* `Cslib.Quantum.exists_powModFamily`: uniform circuits for multiplication by `x ^ k mod N`
  controlled by `t` qubits.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §3
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
-/

public section

open Cslib Cslib.BitString Turing.MultiTapeTM

namespace Cslib.Quantum

open GateCode Circuits Circuits.Boolean Turing.MultiTapeTM

/-- Swap the bit blocks `0 .. n - 1` and `n .. 2n - 1`, bit by bit with three CNOT gates each. -/
@[expose] def blockSwapCodes (n : ℕ) : List GateCode :=
  (List.range n).flatMap fun i => swapWireCodes i (n + i)

/-- The block swap is a well-formed classical circuit on `2n` or more qubits. -/
theorem isClassical_blockSwapCodes {n W : ℕ} (hW : 2 * n ≤ W) :
    IsClassical W (blockSwapCodes n) :=
  IsClassical.flatMap fun i hi => by
    have := List.mem_range.mp hi
    exact isClassical_swapWireCodes (by omega) (by omega) (by omega)

/-- After the first `k` swaps, bit `p` holds the bit of `x` at the image of `p`. -/
private theorem readBit_classicalRun_blockSwap_prefix {n W : ℕ} (hW : 2 * n ≤ W) (k : ℕ)
    (hk : k ≤ n) (x : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun ((List.range k).flatMap fun i => swapWireCodes i (n + i)) x) p =
      readBit x (if p < k then n + p else if n ≤ p ∧ p < n + k then p - n else p) := by
  induction k generalizing p with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, classicalRun_nil]
    congr 1
    split_ifs <;> omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, classicalRun_append, List.flatMap_singleton]
    by_cases h1 : p = k
    · subst h1
      rw [readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega), ih (by omega)]
      congr 1
      split_ifs <;> omega
    · by_cases h2 : p = n + k
      · subst h2
        rw [readBit_classicalRun_swapWireCodes_right (by omega) (by omega) (by omega),
          ih (by omega)]
        congr 1
        split_ifs <;> omega
      · rw [readBit_classicalRun_swapWireCodes_of_ne h1 h2, ih (by omega)]
        congr 1
        split_ifs <;> omega

/-- Bit `p` after the block swap is the bit of `x` at the swapped position. -/
theorem readBit_classicalRun_blockSwapCodes {n W : ℕ} (hW : 2 * n ≤ W) (x : Fin W → Bool)
    (p : ℕ) :
    readBit (classicalRun (blockSwapCodes n) x) p =
      readBit x (if p < n then n + p else if p < 2 * n then p - n else p) := by
  rw [blockSwapCodes, readBit_classicalRun_blockSwap_prefix hW n le_rfl]
  congr 1
  split_ifs <;> omega


/-- The block swap uses three CNOT gates per bit. -/
@[simp] theorem length_blockSwapCodes (n : ℕ) : (blockSwapCodes n).length = 3 * n := by
  simp [blockSwapCodes, List.length_flatMap, List.sum_replicate, List.map_const', mul_comm]

/-- Swapping the blocks of `|0⟩|y⟩` gives `|y⟩|0⟩`. -/
theorem classicalRun_blockSwapCodes_inputState {n W : ℕ} (hW : 2 * n ≤ W) (y : BitString n) :
    classicalRun (blockSwapCodes n)
        (inputState W (List.ofFn (0 : BitString n) ++ List.ofFn y)) =
      inputState W (List.ofFn y) := by
  refine funext_readBit fun p => ?_
  rw [readBit_classicalRun_blockSwapCodes hW, readBit_inputState (by simp; omega),
    readBit_inputState (by simp; omega)]
  split_ifs with h1 h2
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    simp [h1]
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    simp only [show ¬ p < n by omega, List.getElem?_ofFn]
    split_ifs <;> first | rfl | contradiction
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    simp [show ¬ p < n by omega, show ¬ p < n + n by omega]

/-- Trailing zeros do not change an input state. -/
private theorem inputState_append_zero {W n : ℕ} (l : List Bool) :
    inputState W (l ++ List.ofFn (0 : BitString n)) = inputState W l := by
  funext i
  unfold inputState
  exact (congrArg (fun t => (l ++ t).getD i.val false) (List.ofFn_const n false)).trans
    (List.getD_append_replicate l false n i.val)


/-- The swapped-register form of `Cslib.Quantum.exists_reversibleXorFamily_param`: a
polynomial-time function family `G` compiles into uniform classical circuits mapping
`|u⟩|v⟩|0…0⟩` to `|u ⊕ G(v)⟩|v⟩|0…0⟩`. -/
theorem exists_reversibleXorSwappedFamily_param {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {G : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hG : ComputableInPolyTime G (encProd enc encBits) encBits) :
    ∃ (w : α → ℕ) (C : α → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encGateCode) ∧
      (∀ a, n a + m a ≤ w a) ∧
      (∀ a, (C a).length ≤ 6 * p.eval (enc a).length + n a) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ a W, w a ≤ W → ∀ (u : BitString (n a)) (v : BitString (m a)),
        (Circuit.ofCodes W (C a)).eval
          (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
          ket (inputState W (List.ofFn (u + Cslib.BitString.ofList (n a) (G (a, List.ofFn v))) ++
            List.ofFn v))) := by
  obtain ⟨circuits, hcode, hsem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hm hn hG
  obtain ⟨p, hp⟩ := (ComputableInPolyTime.polyBounded
    ((ComputableInPolyTime.length_list encGate).comp hcode.fst')).exists_polynomial
  refine ⟨fun a => bennettXorWidth (m a) (n a) (circuits a).code,
    fun a => bennettXorCodesSwapped (n a) (m a) (circuits a).code, p,
    computableInPolyTime_bennettXorWidth hm hn hcode,
    computableInPolyTime_bennettXorCodesSwapped hn hm hcode,
    fun a => by simp only [bennettXorWidth]; omega,
    fun a => (length_bennettXorCodesSwapped_le _ _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hp a)) _),
    fun a => isClassical_bennettXorCodesSwapped le_rfl, fun a W hW u v => ?_⟩
  simpa only [(funext (hsem a v) :
    (circuits a).eval interpretation v = Cslib.BitString.ofList (n a) (G (a, List.ofFn v)))]
    using eval_reversibleXorSwapped_ket (circuits a) hW u v

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The block swap is generated in polynomial time from the block length in unary. -/
@[fun_prop]
theorem computableInPolyTime_blockSwapCodes {n : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun c => blockSwapCodes (n c)) enc (encList encGateCode) := by
  polytime [blockSwapCodes, swapWireCodes]

end PolyTime

/-- **In-place reversible permutation**: if a polynomial-time map `F` on `n`-bit strings has a
polynomial-time inverse `G`, then uniform classical circuits map `|x⟩|0…0⟩` to `|F x⟩|0…0⟩`.
They compute `F x` into a second block (`exists_reversibleXorFamily_param`), uncompute `x` from it
with `G` (`exists_reversibleXorSwappedFamily_param`, `eval_uncompute_of_inverse`) and swap the
two blocks (`blockSwapCodes`). -/
theorem exists_inPlaceFamily_param {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {F G : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits)
    (hG : ComputableInPolyTime G (encProd enc encBits) encBits)
    (hinv : ∀ a (x : BitString (n a)),
      Cslib.BitString.ofList (n a)
        (G (a, List.ofFn (Cslib.BitString.ofList (n a) (F (a, List.ofFn x))))) = x) :
    ∃ (w : α → ℕ) (C : α → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encGateCode) ∧
      (∀ a, 2 * n a ≤ w a) ∧
      (∀ a, (C a).length ≤ 6 * p.eval (enc a).length + 5 * n a) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ a W, w a ≤ W → ∀ x : BitString (n a),
        (Circuit.ofCodes W (C a)).eval (ket (inputState W (List.ofFn x))) =
          ket (inputState W
            (List.ofFn (Cslib.BitString.ofList (n a) (F (a, List.ofFn x)))))) := by
  obtain ⟨wF, CF, pF, hwF, hCF, hleF, hlenF, hclsF, hketF⟩ :=
    exists_reversibleXorFamily_param hn hn hF
  obtain ⟨wG, CG, pG, hwG, hCG, hleG, hlenG, hclsG, hketG⟩ :=
    exists_reversibleXorSwappedFamily_param hn hn hG
  refine ⟨fun a => wF a + wG a, fun a => CF a ++ CG a ++ blockSwapCodes (n a), pF + pG,
    by polytime, by polytime,
    fun a => by
      have := hleF a
      dsimp only
      omega,
    fun a => by
      simp only [List.length_append, length_blockSwapCodes, Polynomial.eval_add]
      have := hlenF a
      have := hlenG a
      omega,
    fun a => IsClassical.append.mpr ⟨IsClassical.append.mpr
      ⟨fun g hg => ⟨(hclsF a g hg).1, (hclsF a g hg).2.mono (Nat.le_add_right _ _)⟩,
        fun g hg => ⟨(hclsG a g hg).1, (hclsG a g hg).2.mono (Nat.le_add_left _ _)⟩⟩,
      isClassical_blockSwapCodes (by have := hleF a; dsimp only; omega)⟩,
    fun a W hW x => ?_⟩
  dsimp only at hW ⊢
  have h2n : 2 * n a ≤ W := by have := hleF a; omega
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
    ← inputState_append_zero (n := n a) (List.ofFn x),
    eval_uncompute_of_inverse (fun x y => hketF a W (by omega) x y)
      (fun u v => hketG a W (by omega) u v) (hinv a x),
    Circuit.eval_ofCodes_ket (isClassical_blockSwapCodes h2n),
    classicalRun_blockSwapCodes_inputState h2n]


/-! ### Controlled modular multiplication -/

/-- The register value after controlled multiplication by `m` modulo `N`: `m y mod N` when the
control `c` is set, `y < N` and `gcd(b, N) = 1`, and `y` otherwise. Guarding on `gcd(b, N) = 1`
makes it a bijection for every `b`. -/
@[expose] def mulModValue (N b m : ℕ) (c : Bool) (y : ℕ) : ℕ :=
  if c && decide (y < N) && Nat.gcd b N == 1 then m * y % N else y

/-- Controlled multiplication keeps values below `2 ^ N.size`. -/
theorem mulModValue_lt {N b m : ℕ} (c : Bool) {y : ℕ} (hy : y < 2 ^ N.size) :
    mulModValue N b m c y < 2 ^ N.size := by
  unfold mulModValue
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Nat.mod_lt _ (by omega)).trans (Nat.lt_size_self N)
  · exact hy

/-- With the control set, `7 · 2 ≡ 14 (mod 15)`; with it clear, the register is unchanged. -/
private example : mulModValue 15 7 7 true 2 = 14 ∧ mulModValue 15 7 7 false 2 = 2 := by decide

/-- Multiplying by `b⁻¹ mod N` undoes multiplying by `b`. -/
theorem mulModValue_modInv (N b : ℕ) (c : Bool) (y : ℕ) :
    mulModValue N b (BinaryGcd.modInv b N) c (mulModValue N b b c y) = y := by
  unfold mulModValue
  by_cases h : (c && decide (y < N) && Nat.gcd b N == 1) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hc, hy⟩, hg⟩ := h
    have hN : 0 < N := by omega
    have hinv := BinaryGcd.mul_modInv_modEq_one hN (Nat.coprime_iff_gcd_eq_one.mpr hg)
    simp only [hc, hy, hg, decide_true, beq_self_eq_true, Bool.and_self, ite_true,
      Nat.mod_lt _ hN]
    calc BinaryGcd.modInv b N * (b * y % N) % N
        = (b * BinaryGcd.modInv b N) * y % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm (BinaryGcd.modInv b N)]
      _ = 1 * y % N := Nat.ModEq.mul_right y hinv
      _ = y := by rw [one_mul, Nat.mod_eq_of_lt hy]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr (fun h' => absurd h' h)]

/-- Controlled multiplication by `m` modulo `N` on the bits of a control and of `y`. -/
@[expose] def mulModBits (N b m : ℕ) (word : List Bool) : List Bool :=
  word.headD false :: lowBits N.size
    (mulModValue N b m (word.headD false) (lsbValue ((word.drop 1).take N.size)))

/-- `mulModBits` outputs a control bit and `N.size` value bits. -/
@[simp] theorem length_mulModBits (N b m : ℕ) (word : List Bool) :
    (mulModBits N b m word).length = N.size + 1 := by
  simp [mulModBits]

/-- `mulModBits` on a control bit `c` and the bits `r` of a value. -/
theorem mulModBits_cons (N b m : ℕ) (c : Bool) (r : List Bool) (hr : r.length ≤ N.size) :
    mulModBits N b m (c :: r) = c :: lowBits N.size (mulModValue N b m c (lsbValue r)) := by
  simp [mulModBits, List.take_of_length_le hr]

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- `mulModBits` is computable in polynomial time. -/
theorem computableInPolyTime_mulModBits {N b m : γ → ℕ} {word : γ → List Bool}
    (hN : ComputableInPolyTime N enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hm : ComputableInPolyTime m enc encNat) (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => mulModBits (N a) (b a) (m a) (word a)) enc encBits := by
  have hv : ComputableInPolyTime (fun a => mulModValue (N a) (b a) (m a) ((word a).headD false)
      (lsbValue (((word a).drop 1).take (N a).size))) enc encNat := by
    polytime [mulModValue]
  have := ComputableInPolyTime.bitsLow (width := fun a => (N a).size) (by polytime) hv
  polytime [mulModBits]

end PolyTime

/-- **Controlled modular multiplication circuits**: for `N` and `b` in binary, uniform classical
circuits over NOT, CNOT and Toffoli on `w (N, b)` qubits map `|c⟩|y⟩|0…0⟩`, with `y < 2 ^ N.size`
in `N.size` bits, to `|c⟩|y'⟩|0…0⟩`, where `y' = b y mod N` when `c` is set, `y < N` and
`gcd(b, N) = 1`, and `y' = y` otherwise. -/
theorem exists_controlledMulModFamily :
    ∃ (w : ℕ × ℕ → ℕ) (C : ℕ × ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encNat encNat) encUnary ∧
      ComputableInPolyTime C (encProd encNat encNat) (encList encGateCode) ∧
      (∀ a, 2 * (a.1.size + 1) ≤ w a) ∧
      (∀ a, (C a).length ≤ 6 * p.eval (encProd encNat encNat a).length + 5 * (a.1.size + 1)) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ a W, w a ≤ W → ∀ (c : Bool) (y : ℕ), y < 2 ^ a.1.size →
        (Circuit.ofCodes W (C a)).eval (ket (inputState W (c :: lowBits a.1.size y))) =
          ket (inputState W (c :: lowBits a.1.size (mulModValue a.1 a.2 a.2 c y)))) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ :=
    exists_inPlaceFamily_param (enc := encProd encNat encNat) (n := fun a => a.1.size + 1)
      (F := fun q => mulModBits q.1.1 q.1.2 q.1.2 q.2)
      (G := fun q => mulModBits q.1.1 q.1.2 (BinaryGcd.modInv q.1.2 q.1.1) q.2)
      (by polytime)
      (computableInPolyTime_mulModBits (by polytime) (by polytime) (by polytime) (by polytime))
      (computableInPolyTime_mulModBits (by polytime) (by polytime) (by polytime) (by polytime))
      (fun a x => by
        dsimp only
        rw [ofFn_ofList (by simp), List.ofFn_succ (f := x), mulModBits_cons _ _ _ _ _ (by simp),
          mulModBits_cons _ _ _ _ _ (by simp),
          lsbValue_lowBits (mulModValue_lt _
            (by simpa using lsbValue_lt (List.ofFn fun i : Fin a.1.size => x i.succ))),
          mulModValue_modInv]
        have hl := lowBits_lsbValue (List.ofFn fun i : Fin a.1.size => x i.succ)
        rw [List.length_ofFn] at hl
        rw [hl, ← List.ofFn_succ, ofList_ofFn])
  refine ⟨w, C, p, hw, hC, hle, hlen, hcls, fun a W hW c y hy => ?_⟩
  have hlen' : (c :: lowBits a.1.size y).length = a.1.size + 1 := by simp
  have := hket a W hW (ofList _ (c :: lowBits a.1.size y))
  rwa [ofFn_ofList hlen', mulModBits_cons _ _ _ _ _ (by simp), lsbValue_lowBits hy,
    ofFn_ofList (by simp)] at this

/-! ### Multiply controlled modular exponentiation -/

/-- The exponent `∑_{j : bⱼ} eⱼ` selected by the control bits `b` from the exponents `e`. -/
@[expose] def selectedSum (word : List Bool) (es : List ℕ) : ℕ :=
  ((word.zip es).map fun q => if q.1 then q.2 else 0).sum

/-- Only the first `es.length` control bits are read. -/
theorem selectedSum_append {b : List Bool} (es : List ℕ) (hb : b.length = es.length)
    (r : List Bool) : selectedSum (b ++ r) es = selectedSum b es := by
  unfold selectedSum
  conv_lhs => rw [← List.append_nil es, List.zip_append hb, List.zip_nil_right, List.append_nil]

/-- The exponent selected from `e₀, …, e_{t-1}` by the control bits `b`. -/
theorem selectedSum_ofFn {t : ℕ} (b : Fin t → Bool) (e : Fin t → ℕ) :
    selectedSum (List.ofFn b) (List.ofFn e) = ∑ j, if b j then e j else 0 :=
  List.sum_map_zip_ofFn b e _

/-- Multiplication of the value bits by `x ^ (∑_{j : bⱼ} eⱼ)` modulo `N`, controlled by the bits
`b` of the first `es.length` qubits; for `inv = true`, by its inverse modulo `N`. -/
private def powModBits (N x : ℕ) (es : List ℕ) (inv : Bool) (word : List Bool) : List Bool :=
  word.take es.length ++ lowBits N.size
    (mulModValue N (powMod N x (selectedSum word es))
      (if inv then BinaryGcd.modInv (powMod N x (selectedSum word es)) N
        else powMod N x (selectedSum word es))
      true (lsbValue ((word.drop es.length).take N.size)))

/-- `powModBits` on control bits `b` and the bits `r` of a value. -/
private theorem powModBits_append (N x : ℕ) (es : List ℕ) (inv : Bool) {b r : List Bool}
    (hb : b.length = es.length) (hr : r.length ≤ N.size) :
    powModBits N x es inv (b ++ r) = b ++ lowBits N.size
      (mulModValue N (powMod N x (selectedSum b es))
        (if inv then BinaryGcd.modInv (powMod N x (selectedSum b es)) N
          else powMod N x (selectedSum b es)) true (lsbValue r)) := by
  rw [powModBits, selectedSum_append es hb, ← hb, List.take_left, List.drop_left,
    List.take_of_length_le hr]

/-- `powModBits` is computable in polynomial time. -/
private theorem computableInPolyTime_powModBits (inv : Bool) :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × List Bool =>
        powModBits q.1.1.1 q.1.1.2 q.1.2 inv q.2)
      (encProd (encProd (encProd encNat encNat) (encList encNat)) encBits) encBits := by
  have hz : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × List Bool => q.2.zip q.1.2)
      (encProd (encProd (encProd encNat encNat) (encList encNat)) encBits)
      (encList (encProd encBool encNat)) :=
    (ComputableInPolyTime.zip encBool encNat).comp
      ((ComputableInPolyTime.bitsToList.comp (by polytime)).prod (by polytime))
  have hk : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × List Bool =>
      powMod q.1.1.1 q.1.1.2 (selectedSum q.2 q.1.2))
      (encProd (encProd (encProd encNat encNat) (encList encNat)) encBits) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by unfold selectedSum; polytime)
  have hv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × List Bool =>
      mulModValue q.1.1.1 (powMod q.1.1.1 q.1.1.2 (selectedSum q.2 q.1.2))
        (if inv then BinaryGcd.modInv (powMod q.1.1.1 q.1.1.2 (selectedSum q.2 q.1.2)) q.1.1.1
          else powMod q.1.1.1 q.1.1.2 (selectedSum q.2 q.1.2))
        true (lsbValue ((q.2.drop q.1.2.length).take q.1.1.1.size)))
      (encProd (encProd (encProd encNat encNat) (encList encNat)) encBits) encNat := by
    cases inv <;> polytime [mulModValue]
  have := ComputableInPolyTime.bitsLow (width := fun q : ((ℕ × ℕ) × List ℕ) × List Bool =>
    q.1.1.1.size) (by polytime) hv
  polytime [powModBits]

/-- **Multiply controlled modular exponentiation circuits**: for `N`, `x` and exponents
`e₀, …, e_{t-1}` in binary, uniform classical circuits over NOT, CNOT and Toffoli map
`|b⟩|y⟩|0…0⟩`, with `t` control bits `b` and `y < 2 ^ N.size` in `N.size` bits, to
`|b⟩|y'⟩|0…0⟩`, where `y' = x^k y mod N` for `k = ∑_{j : bⱼ} eⱼ` when `y < N` and
`gcd(x^k mod N, N) = 1`, and `y' = y` otherwise. -/
theorem exists_powModFamily :
    ∃ (w : (ℕ × ℕ) × List ℕ → ℕ) (C : (ℕ × ℕ) × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd (encProd encNat encNat) (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd (encProd encNat encNat) (encList encNat))
        (encList encGateCode) ∧
      (∀ N x es, 2 * (es.length + N.size) ≤ w ((N, x), es)) ∧
      (∀ N x es, (C ((N, x), es)).length ≤
        6 * p.eval (encProd (encProd encNat encNat) (encList encNat) ((N, x), es)).length +
          5 * (es.length + N.size)) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ N x es W, w ((N, x), es) ≤ W → ∀ (b : List Bool), b.length = es.length →
        ∀ y, y < 2 ^ N.size →
        (Circuit.ofCodes W (C ((N, x), es))).eval (ket (inputState W (b ++ lowBits N.size y))) =
          ket (inputState W (b ++ lowBits N.size
            (mulModValue N (powMod N x (selectedSum b es)) (powMod N x (selectedSum b es))
              true y)))) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ :=
    exists_inPlaceFamily_param (enc := encProd (encProd encNat encNat) (encList encNat))
      (n := fun a => a.2.length + a.1.1.size)
      (F := fun q => powModBits q.1.1.1 q.1.1.2 q.1.2 false q.2)
      (G := fun q => powModBits q.1.1.1 q.1.1.2 q.1.2 true q.2)
      (by polytime) (computableInPolyTime_powModBits false) (computableInPolyTime_powModBits true)
      (fun a x => by
        dsimp only
        have hsplit := List.take_append_drop a.2.length (List.ofFn x)
        set b := (List.ofFn x).take a.2.length with hbdef
        set r := (List.ofFn x).drop a.2.length with hrdef
        have hb : b.length = a.2.length := by simp [hbdef]
        have hr : r.length = a.1.1.size := by simp [hrdef]
        have hy := lsbValue_lt r
        rw [hr] at hy
        rw [← hsplit, powModBits_append _ _ _ _ hb hr.le, ofFn_ofList (by simp [hb]),
          powModBits_append _ _ _ _ hb (by simp)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lsbValue_lowBits (mulModValue_lt _ hy), mulModValue_modInv]
        have hl := lowBits_lsbValue r
        rw [hr] at hl
        rw [hl, hsplit, ofList_ofFn])
  refine ⟨w, C, p, hw, hC, fun N x es => hle ((N, x), es), fun N x es => hlen ((N, x), es),
    hcls, fun N x es W hW b hb y hy => ?_⟩
  have hlen' : (b ++ lowBits N.size y).length = es.length + N.size := by simp [hb]
  have := hket ((N, x), es) W hW (ofList _ (b ++ lowBits N.size y))
  rw [ofFn_ofList hlen', powModBits_append _ _ _ _ hb (by simp), lsbValue_lowBits hy,
    ofFn_ofList (by simp [hb])] at this
  simpa only [Bool.false_eq_true, ↓reduceIte] using this

end Cslib.Quantum
