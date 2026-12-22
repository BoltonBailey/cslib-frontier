/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.OrderRecovery
public import CslibFrontier.Algorithms.Quantum.PhaseDecoderBits
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Algorithms.Quantum.KitaevFactor
import CslibFrontier.Algorithms.Quantum.OrderToFactor
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Totient
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# Order finding with a random base

Shor's algorithm draws the base `x` at random ([Shor][Shor1997], §5). In a circuit the base comes
from Hadamard gates: the random base codes (`Cslib.Quantum.randomBaseCodes`) put `n` extra qubits
into uniform superposition and copy them into the base register with CNOT gates. The circuit that
follows never touches the extra qubits, so its runs for different bases have disjoint supports and
the measurement sees the uniform mixture over `x < 2 ^ n` of the runs on the basis input `x`
(`Cslib.Quantum.measureProb_randomBaseCodes`, from `Cslib.Quantum.measureProb_sum_embedState`).

For `N > 1` that is not a prime power and `N ≤ 2 ^ n`, at least a sixth of the bases split
`N` (`Cslib.Quantum.two_pow_le_six_mul_card_splitting`): either `gcd (x, N)` is already a divisor
other than `1` and `N`, or `x` is a unit of even order `r` with `x ^ (r / 2) ≠ -1`. In the second
case Kitaev's order finding and the classical post-processing succeed with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))` (`Cslib.Quantum.exists_kitaevRegOrderFinding_factor`), and
`φ(r) / r ≥ 1 / n` for `0 < r < 2 ^ n` (`Nat.le_totient_mul_log_add_one`). Together
(`Cslib.Quantum.exists_kitaevRandomBase_factor`): one run finds a divisor other than `1` and `N`
with probability at least `(1 - 4 m exp (-K / 800)) / (6 n)`, which is `Ω(1 / n)` once
`K = Ω(log m)`.

**Scope.** Step 5d of the Shor plan (issue 20506), first part. One run succeeds with probability
`Ω(1 / n)` for `K = Ω(log m)`. The later steps of the plan repeat it `O(n)` times, decide prime
powers classically, and move the instance to the start of the register. The constants are not
optimized.

## Main definitions

* `Cslib.Quantum.randomBaseCodes`: Hadamard gates on fresh qubits, copied into a register.

## Main results

* `Cslib.Quantum.measureProb_randomBaseCodes`: a random base measures like the uniform mixture of
  the runs on each base.
* `Cslib.Quantum.wellFormed_randomBase_kitaevCodes`: the random base codes and Kitaev's circuit
  are well formed on the widened register.
* `Cslib.Quantum.exists_kitaevRandomBase_factor`: one run of order finding with a random base
  yields a divisor other than `1` and `N` with probability `Ω(1 / n)` for `K = Ω(log m)`.
* `Cslib.Quantum.computableInPolyTime_randomBaseCodes`: the random base codes are computed in
  polynomial time.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-- Hadamard gates on the `n` qubits from `W`, then CNOT gates copying them onto the `n` qubits
from `o`. -/
@[expose] def randomBaseCodes (W o n : ℕ) : List GateCode :=
  hadamardCodes W n ++ (List.range n).map fun i => ⟨false, o + i, [W + i]⟩

/-- Reading the register `glue e z Z` for the first `W` of `W + n` qubits. -/
private theorem readBit_glue_castAddEmb {W n : ℕ} (z : Fin W → Bool) (Z : Fin (W + n) → Bool)
    (p : ℕ) :
    readBit (glue (Fin.castAddEmb n) z Z) p = if p < W then readBit z p else readBit Z p := by
  split_ifs with hp
  · rw [readBit_of_lt _ hp, readBit_of_lt _ (by omega)]
    exact glue_apply_emb (Fin.castAddEmb n) z Z ⟨p, hp⟩
  · exact GateCode.readBit_glue_of_forall_ne _ _ _ fun i h => hp (h ▸ i.isLt)

/-- After the random base codes on `|a 0…0 b⟩` with Hadamard outcome `r`, the register holds
`a r b` on its first `W` qubits and `r` on the last `n`. -/
private theorem classicalRun_randomBase {W n : ℕ} {a b : List Bool}
    (hab : a.length + n + b.length ≤ W) (r : Fin n → Bool) :
    GateCode.classicalRun ((List.range n).map fun i => ⟨false, a.length + i, [W + i]⟩)
      (glue (blockEmb W le_rfl) r (inputState (W + n) (a ++ lowBits n 0 ++ b))) =
      glue (Fin.castAddEmb n) (inputState W (a ++ List.ofFn r ++ b))
        (glue (blockEmb W le_rfl) r fun _ => false) := by
  have hcopy := GateCode.readBit_classicalRun_cnotCopy (m := W + n) (k := n)
    (fun i => a.length + i) (fun i => W + i) (fun _ _ => by omega) (fun _ _ _ _ h => by omega)
    (fun _ _ _ _ => by omega)
    (glue (blockEmb W le_rfl) r (inputState (W + n) (a ++ lowBits n 0 ++ b)))
  have hrec (Y : Fin (W + n) → Bool) (p : ℕ) : readBit (glue (blockEmb W le_rfl) r Y) p =
      if h : W ≤ p ∧ p < W + n then r ⟨p - W, by omega⟩ else readBit Y p := by
    split_ifs with h
    · rw [readBit_of_lt _ h.2, glue_blockEmb_apply, dite_eq_left (by simpa using h)]
    · exact GateCode.readBit_glue_of_forall_ne _ _ _ fun i hi => h (by simp at hi; omega)
  refine funext_readBit fun p => ?_
  rw [readBit_glue_castAddEmb]
  by_cases hp : a.length ≤ p ∧ p < a.length + n
  · obtain ⟨i, hi, rfl⟩ : ∃ i < n, p = a.length + i := ⟨p - a.length, by omega, by omega⟩
    rw [hcopy.1 i hi, hrec, hrec, dite_eq_right (by omega), dite_eq_left (by omega),
      ite_eq_left (by omega), readBit_inputState (by simp; omega),
      readBit_inputState (by simp; omega)]
    simp [List.getElem?_append_right, List.getElem?_append_left, lowBits, hi,
      show W + i - W = i by omega]
  · rw [hcopy.2 p fun i hi h => hp (by omega), hrec]
    split_ifs with h1 h2 h2
    · omega
    · rw [hrec, dite_eq_left h1]
    · rw [readBit_inputState (by simp; omega), readBit_inputState (by simp; omega)]
      rcases Nat.lt_or_ge p a.length with h3 | h3
      · simp [List.getElem?_append_left, h3]
      · have h4 : n ≤ p - a.length := by omega
        simp [List.getElem?_append_right, h3, h4]
    · rw [hrec, dite_eq_right h1, readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

/-- **A random base from Hadamard gates.** The random base codes draw `n` uniform bits on the qubits
from `W` and copy them onto the `n` qubits after a prefix `a`; a circuit `gs` then runs on the first
`W` qubits, started in `|a 0…0 b⟩`. An event `P` of the drawn number and the first `W` qubits has
the average over `x < 2 ^ n` of the probabilities of `P x` when `gs` runs on `|a x b⟩`. -/
theorem measureProb_randomBaseCodes {W n : ℕ} {a b : List Bool}
    (hab : a.length + n + b.length ≤ W) {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed W) (P : ℕ → (Fin W → Bool) → Prop)
    [∀ x, DecidablePred (P x)] :
    measureProb (Circuit.run (Circuit.ofPhaseCodes (W + n)
        ((randomBaseCodes W a.length n).map (fun g => ⟨false, g⟩) ++ gs))
        (inputState (W + n) (a ++ lowBits n 0 ++ b)))
      (univ.filter fun X => P (lsbValue (List.ofFn fun i : Fin n => readBit X (W + i)))
        (X ∘ Fin.castAddEmb n)) =
    ∑ x ∈ range (2 ^ n), measureProb (Circuit.run (Circuit.ofPhaseCodes W gs)
        (inputState W (a ++ lowBits n x ++ b))) (univ.filter (P x)) / 2 ^ n := by
  set e : Fin W ↪ Fin (W + n) := Fin.castAddEmb n
  set Z : (Fin n → Bool) → Fin (W + n) → Bool := fun r => glue (blockEmb W le_rfl) r fun _ => false
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hsplit : Circuit.ofPhaseCodes (W + n)
      ((randomBaseCodes W a.length n).map (fun g => ⟨false, g⟩) ++ gs) =
      Circuit.ofCodes (W + n) (randomBaseCodes W a.length n) ++
        (Circuit.ofPhaseCodes W gs).mapWires e := by
    rw [← Circuit.ofPhaseCodes_map_relabel e id (fun _ => rfl) hgs, ← Circuit.ofPhaseCodes_map]
    simp [Circuit.ofPhaseCodes, List.filterMap_append]
  have hcl : GateCode.IsClassical (W + n)
      ((List.range n).map fun i => ⟨false, a.length + i, [W + i]⟩) :=
    GateCode.isClassical_cnotCopy _ _ (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ _ => by omega)
  have hprep : Circuit.eval (Circuit.ofCodes (W + n) (randomBaseCodes W a.length n))
      (ket (inputState (W + n) (a ++ lowBits n 0 ++ b))) =
      ∑ r, s ^ n • embedState e (Z r) (ket (inputState W (a ++ List.ofFn r ++ b))) := by
    rw [randomBaseCodes, Circuit.ofCodes_append, Circuit.eval_append,
      eval_hadamardCodes_ket le_rfl _ fun i => ?_, map_sum]
    · refine sum_congr rfl fun r _ => ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl, classicalRun_randomBase hab, embedState_ket]
    · have hlen : (a ++ lowBits n 0 ++ b).length ≤ (blockEmb W le_rfl i : ℕ) := by
        simp only [blockEmb_apply_val, List.length_append, length_lowBits]
        omega
      exact List.getD_eq_default _ _ hlen
  have hZ (r r' : Fin n → Bool) (h : AgreeOff e (Z r) (Z r')) : r = r' := by
    funext i
    have := h (blockEmb W le_rfl i) fun j hj => by
      have := j.isLt
      simp only [e, Fin.ext_iff, Fin.coe_castAddEmb, Fin.val_castAdd, blockEmb_apply_val] at hj
      omega
    simpa [Z] using this
  have hs : ‖s ^ n‖ ^ 2 = 1 / 2 ^ n := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]
  rw [Circuit.run, hsplit, Circuit.eval_append, hprep, map_sum]
  simp_rw [map_smul, Circuit.eval_mapWires_embedState]
  rw [measureProb_sum_embedState e Z hZ, ← Fin.sum_univ_eq_sum_range, ← (equivFin n).sum_comp]
  refine sum_congr rfl fun r _ => ?_
  rw [hs, measureProb_embedState, lowBits_eq_ofFn_equivFin_symm, Equiv.symm_apply_apply,
    one_div_mul_eq_div]
  congr 2
  refine filter_congr fun z _ => ?_
  have hrec : (fun i : Fin n => readBit (glue e z (Z r)) (W + i)) = r := by
    funext i
    rw [readBit_glue_castAddEmb, ite_eq_right (by omega), readBit_of_lt _ (by omega)]
    convert glue_apply_emb (blockEmb W le_rfl) r (fun _ => false) i using 2
    exact Fin.ext (by simp [Nat.add_comm])
  simp only [mem_filter, mem_univ, true_and, lsbValue_ofFn, glue_comp, hrec]

/-- **The random base and Kitaev's circuit fit.** The random base codes for a base register at
`t + n` and Kitaev's circuit with `t` controls around well-formed codes on `W ≥ t + 2 n` qubits
are well formed on `W + n` qubits. -/
theorem wellFormed_randomBase_kitaevCodes {W n t : ℕ} (h : t + 2 * n ≤ W) (mask : List Bool)
    {C : List GateCode} (hC : ∀ g ∈ C, g.WellFormed W) :
    ∀ c ∈ (randomBaseCodes W (t + n) n).map (fun g => ⟨false, g⟩) ++ kitaevCodes t mask C,
      c.WellFormed (W + n) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hg with hg | hg
    · exact wellFormed_hadamardCodes le_rfl g hg
    · exact (GateCode.isClassical_cnotCopy (fun i => t + n + i) (fun i => W + i)
        (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) g hg).2
  · exact wellFormed_kitaevCodes (by omega) mask (fun g hg => (hC g hg).mono (by omega)) c hc

/-- **Averaging over a random base.** Let `N > 1` not be a prime power, with `N ≤ 2 ^ n`. If
every base `x < 2 ^ n` that splits `N` (a proper gcd with `N`, or a unit of even order `r` with
`x ^ (r / 2) ≠ -1`) has score at least `c`, and every score is nonnegative, then the average score
over `x < 2 ^ n` is at least `c / 6`. -/
private theorem div_six_le_sum_div_of_splitting {N n : ℕ} (h1 : 1 < N) (hpp : ¬ IsPrimePow N)
    (hn : N ≤ 2 ^ n) {f : ℕ → ℝ} (hf0 : ∀ x, 0 ≤ f x) {c : ℝ}
    (hf : ∀ x : ℕ, x < 2 ^ n → (x : ZMod N) ≠ 0 ∧ ¬ Nat.Coprime x N ∨
      Nat.Coprime x N ∧ Even (orderOf (x : ZMod N)) ∧
        (x : ZMod N) ^ (orderOf (x : ZMod N) / 2) ≠ -1 → c ≤ f x) :
    c / 6 ≤ ∑ x ∈ range (2 ^ n), f x / 2 ^ n := by
  set G := (range (2 ^ n)).filter fun x : ℕ => (x : ZMod N) ≠ 0 ∧ ¬ Nat.Coprime x N ∨
    Nat.Coprime x N ∧ Even (orderOf (x : ZMod N)) ∧ (x : ZMod N) ^ (orderOf (x : ZMod N) / 2) ≠ -1
  have hsum : 0 ≤ ∑ x ∈ range (2 ^ n), f x / 2 ^ n :=
    sum_nonneg fun _ _ => div_nonneg (hf0 _) (by positivity)
  rcases lt_or_ge c 0 with hc | hc
  · linarith
  have h6 : 2 ^ n ≤ 6 * #G := two_pow_le_six_mul_card_splitting h1 hpp hn
  have h6' : (2 : ℝ) ^ n ≤ 6 * #G := by exact_mod_cast h6
  calc c / 6 ≤ #G * c / 2 ^ n := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
    _ = ∑ x ∈ G, c / 2 ^ n := by rw [sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ∑ x ∈ G, f x / 2 ^ n := sum_le_sum fun x hx => div_le_div_of_nonneg_right
        (hf x (mem_range.mp (mem_filter.mp hx).1) (mem_filter.mp hx).2) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => div_nonneg (hf0 _) (by positivity)

/-- **A factor from order finding with a random base.** There are uniform classical circuits
`C (n, es)`, built from a width `n` (in unary) and exponents `es` (in binary) alone, such that the
following holds for `N > 1` that is not a prime power, with `N < 2 ^ n`. Start
`|0…0⟩|N⟩|0…0⟩|1⟩` on `W` qubits and `n` more zero qubits, draw a base `x < 2 ^ n` with Hadamard
gates on the last `n` qubits and copy it into the base register, run Kitaev's circuit around
`C (n, kitaevExps m K)` with `2 n ≤ m + 2`, and measure. Then `gcd (x, N)` or
`orderFactor N x (phaseDecodeBits m K bits)`, from the bits of the control qubits, is a divisor of
`N` other than `1` and `N` with probability at least `(1 - 4 m exp (-K / 800)) / (6 n)`. -/
theorem exists_kitaevRandomBase_factor :
    ∃ (w : ℕ × List ℕ → ℕ) (C : ℕ × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode) ∧
      (∀ n es, 2 * (es.length + 3 * n) ≤ w (n, es)) ∧
      (∀ n es, (C (n, es)).length ≤
        6 * p.eval (encProd encUnary (encList encNat) (n, es)).length + 5 * (es.length + 3 * n)) ∧
      (∀ a, GateCode.IsClassical (w a) (C a)) ∧
      ∀ (n m K W : ℕ), w (n, kitaevExps m K) ≤ W → 2 * n ≤ m + 2 →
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
                N.properDivisors.erase 1) := by
  obtain ⟨w, C, p, hw, hC, hwle, hlen, hcl, hrun⟩ := exists_kitaevRegOrderFinding_factor
  refine ⟨w, C, p, hw, hC, hwle, hlen, hcl, fun n m K W hW hmn N hN hpp hNn => ?_⟩
  set t := m * 2 * K
  set ε := 1 - 4 * m * exp (-(K : ℝ) / 800)
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hNn; omega
  rcases lt_or_ge ε 0 with hε | hε
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hε.le).trans (measureProb_nonneg _ _)
  have hWw : 2 * (t + 3 * n) ≤ W := by simpa [kitaevExps, t] using (hwle n _).trans hW
  set a := List.replicate t false ++ lowBits n N
  have hab : a.length + n + (lowBits n 1).length ≤ W := by
    simp only [a, List.length_append, List.length_replicate, length_lowBits]
    omega
  set P : ℕ → (Fin W → Bool) → Prop := fun x Y =>
    Nat.gcd x N ∈ N.properDivisors.erase 1 ∨
      orderFactor N x (phaseDecodeBits m K (List.ofFn fun j : Fin t => readBit Y j)) ∈
        N.properDivisors.erase 1
  have hev : (univ.filter fun X : Fin (W + n) → Bool =>
      Nat.gcd (lsbValue (List.ofFn fun i : Fin n => readBit X (W + i))) N ∈
        N.properDivisors.erase 1 ∨
      orderFactor N (lsbValue (List.ofFn fun i : Fin n => readBit X (W + i)))
        (phaseDecodeBits m K (List.ofFn fun j : Fin t => readBit X j)) ∈
        N.properDivisors.erase 1) =
      univ.filter fun X => P (lsbValue (List.ofFn fun i : Fin n => readBit X (W + i)))
        (X ∘ Fin.castAddEmb n) := by
    refine filter_congr fun X _ => ?_
    have : (List.ofFn fun j : Fin t => readBit X j) =
        List.ofFn fun j : Fin t => readBit (X ∘ Fin.castAddEmb n) j := by
      congr 1 with j
      rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
      rfl
    simp only [P, this]
  have hlenA : t + n = a.length := by simp [a]
  have key := measureProb_randomBaseCodes (b := lowBits n 1) hab
    (wellFormed_kitaevCodes (t := t) (by omega) (kitaevMask m K)
      fun g hg => (hcl _ g hg).2.mono hW) P
  rw [hev, hlenA]
  refine le_trans ?_ key.ge
  -- each base that splits `N` succeeds with probability at least `ε / n`
  have hgood (x : ℕ) (hx : x < 2 ^ n) (hs : (x : ZMod N) ≠ 0 ∧ ¬ Nat.Coprime x N ∨
      Nat.Coprime x N ∧ Even (orderOf (x : ZMod N)) ∧
        (x : ZMod N) ^ (orderOf (x : ZMod N) / 2) ≠ -1) :
      1 / n * ε ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes W
        (kitaevCodes t (kitaevMask m K) (C (n, kitaevExps m K))))
        (inputState W (a ++ lowBits n x ++ lowBits n 1))) (univ.filter (P x)) := by
    have : NeZero N := ⟨by omega⟩
    rcases hs with ⟨h0, hcop⟩ | ⟨hcop, he, hne⟩
    · -- a common factor: the gcd is proper whatever the measurement
      have hg : Nat.gcd x N ∈ N.properDivisors.erase 1 := by
        refine mem_erase.mpr ⟨hcop, Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_right _ _,
          lt_of_le_of_ne (Nat.gcd_le_right _ (by omega)) fun h => h0 ?_⟩⟩
        rw [ZMod.natCast_eq_zero_iff]
        exact h ▸ Nat.gcd_dvd_left x N
      rw [filter_true_of_mem fun Y _ => Or.inl hg, measureProb_univ, Circuit.norm_run, one_pow]
      have hε1 : ε ≤ 1 := sub_le_self _ (by positivity)
      have hn1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn
      nlinarith
    · -- a good unit: Kitaev's order finding
      have hr0 : 0 < orderOf (x : ZMod N) := by
        rw [← ZMod.coe_unitOfCoprime x hcop, orderOf_units]
        exact orderOf_pos _
      have hrN : orderOf (x : ZMod N) ≤ N := orderOf_le_card_univ.trans (ZMod.card N).le
      have hφ : 1 / (n : ℝ) ≤ Nat.totient (orderOf (x : ZMod N)) / orderOf (x : ZMod N) := by
        have hlog := Nat.log_lt_of_lt_pow (b := 2) hr0.ne' (show _ < 2 ^ n by omega)
        have : (orderOf (x : ZMod N) : ℝ) ≤ Nat.totient (orderOf (x : ZMod N)) * n :=
          mod_cast (Nat.le_totient_mul_log_add_one _).trans (Nat.mul_le_mul_left _ (by omega))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      refine (mul_le_mul_of_nonneg_right hφ hε).trans ((hrun n m K W hW hmn N x hN hNn hx
        _ rfl he hne).trans (measureProb_mono _ fun X hX => ?_))
      simp only [mem_filter, mem_univ, true_and] at hX ⊢
      exact Or.inr hX
  have h6 : 1 / (6 * n : ℝ) * ε = 1 / n * ε / 6 := by ring
  rw [h6]
  exact div_six_le_sum_div_of_splitting hN hpp hNn.le (fun _ => measureProb_nonneg _ _) hgood

open Turing.MultiTapeTM in
/-- The random base codes are computed in polynomial time. -/
theorem computableInPolyTime_randomBaseCodes {γ : Type} {enc : γ ↪ List Bool} {W o n : γ → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => randomBaseCodes (W a) (o a) (n a)) enc
      (encList encGateCode) := by
  have := computableInPolyTime_hadamardCodes hW hn
  polytime [randomBaseCodes]

end Cslib.Quantum

end
