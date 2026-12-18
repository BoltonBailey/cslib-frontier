/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Computability.Circuit.Quantum.SingleQubitLayer
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Sign.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concatenated Steane code `[[7^k, 1, 3^k]]` and transversal Parity Halving circuit

This module formalizes the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane CSS quantum
error-correcting code [Steane1996], its exact recursive majority/syndrome decoder for `7`-ary
sparse fault sets, its orthonormal logical basis states `steaneKet k b`, exact transversal phase
(`S` / `S^†`) and Hadamard (`H`) gate actions, the logical GHZ advice state `steaneGHzState m k`,
and the depth-2 arity-`≤ 2` transversal Parity Halving circuit
`steaneParityHalvingLayeredCircuit m k` [WattsKothariSchaefferTal2019;
BravyiGossetKonigTomamichel2020] together with its exact noiseless output amplitude and support
characterizations.

The base `[7, 4, 3]` Hamming code cosets `hamming7Code false` and `hamming7Code true` partition
`Cslib.Code.parityCheckCode (Cslib.Code.hammingCheckMatrix 7)` by total parity `Cslib.parity 7`,
so distance-`1` decoding reuses `Cslib.Code.three_le_minDist_hammingParityCheckCode`.

## Main definitions

* `Cslib.Quantum.repeatInput`, `Cslib.Quantum.steaneSubSlice`: input-repetition and
  `7 ^ (k + 1) = 7 * 7 ^ k` sub-block slicing helpers (built on `Cslib.BitString.block` and
  `Cslib.BitString.blocksEquiv`).
* `Cslib.Quantum.hamming7Code`, `Cslib.Quantum.hamming7Dec`: the base `[7, 4, 3]` Hamming code
  `Cslib.Code.parityCheckCode (Cslib.Code.hammingCheckMatrix 7)` split into its even-weight
  (`[7, 3, 4]` simplex) and odd-weight cosets, and its distance-`1` decoder.
* `Cslib.Quantum.steaneCode`, `Cslib.Quantum.steaneCard`, `Cslib.Quantum.steaneDec`,
  `Cslib.Quantum.IsGoodFaultSet`: the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane code, its
  coset cardinality, its recursive decoder, and the recursive `7`-ary sparse fault-set predicate.
* `Cslib.Quantum.steaneKet`, `Cslib.Quantum.steanePhaseGate`, `Cslib.Quantum.steaneGHzState`,
  `Cslib.Quantum.steaneParityHalvingLayeredCircuit`: logical Steane basis states, level-dependent
  phase gate (`phaseS` for even `k`, `phaseS⁻¹` for odd `k`), `m`-block logical GHZ state, and the
  depth-2 arity-`≤ 2` transversal Parity Halving layered circuit on `m * 7 ^ k + m * 7 ^ k` qubits.

## Main results

* `Cslib.Quantum.card_hamming7Code`, `Cslib.Quantum.weight_hamming7Code_false`,
  `Cslib.Quantum.weight_hamming7Code_true`, `Cslib.Quantum.hamming7_hadamard_sum`,
  `Cslib.Quantum.hamming7Dec_of_dist_le_one`: exact weight, character-sum, and distance-`1`
  decoding properties of the base `[7, 4, 3]` code.
* `Cslib.Quantum.card_steaneCode`, `Cslib.Quantum.steaneCode_disjoint`,
  `Cslib.Quantum.steaneDec_of_agreeOff_good`: exact cardinality, disjointness, and recursive
  decoding under good `7`-ary sparse fault sets for all concatenation levels `k`.
* `Cslib.Quantum.norm_steaneKet`, `Cslib.Quantum.steane_phase_prod`,
  `Cslib.Quantum.steane_hadamard_sum`, `Cslib.Quantum.norm_steaneGHzState`: unit norms and exact
  transversal phase and Hadamard actions on `steaneCode k`.
* `Cslib.Quantum.eval_steaneParityHalving_apply`,
  `Cslib.Quantum.ideal_steaneParityHalving_support`: exact noiseless output amplitude formula and
  output support characterization for transversal Steane Parity Halving.

## References

* [A. M. Steane, *Multiple-particle interference and quantum error correction*][Steane1996]
* [A. B. Watts, R. Kothari, L. Schaeffer, A. Tal, *Exponential Separation between Shallow Quantum
  Circuits and Unbounded Fan-In Shallow Classical Circuits*][WattsKothariSchaefferTal2019]
* [S. Bravyi, D. Gosset, R. König, M. Tomamichel, *Quantum advantage with noisy shallow
  circuits*][BravyiGossetKonigTomamichel2020]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Cslib.BitString

/-! ### Section 1: Block-slicing and input-repetition helpers -/

/-- Repeat each bit of `x : BitString m` across `B` consecutive coordinates. -/
@[expose] def repeatInput (m B : ℕ) (x : BitString m) : BitString (m * B) :=
  BitString.blocksEquiv.symm fun i _ => x i

/-- Extract the `r`-th level-`k` sub-block of length `7 ^ k` from a `7 ^ (k + 1)`-bit string. -/
@[expose] def steaneSubSlice (k : ℕ) (y : Fin (7 ^ (k + 1)) → Bool) (r : Fin 7) :
    Fin (7 ^ k) → Bool :=
  BitString.block (y ∘ finCongr (pow_succ' 7 k).symm) r

private def steaneIdxEquiv (k : ℕ) : Fin 7 × Fin (7 ^ k) ≃ Fin (7 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 7 k).symm)

private def steaneSplitEquiv (k : ℕ) :
    BitString (7 ^ (k + 1)) ≃ (Fin 7 → BitString (7 ^ k)) :=
  (Equiv.arrowCongr (finCongr (pow_succ' 7 k)) (Equiv.refl Bool)).trans BitString.blocksEquiv

private theorem prod_sign_eq_parityOn {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    (∏ i ∈ s, if f i then (-1 : ℂ) else 1) = if Cslib.parityOn s f then (-1 : ℂ) else 1 := by
  have h (b : Bool) : (if b then (-1 : ℂ) else 1) = (BitString.signVal b : ℂ) := by cases b <;> simp
  simp only [h, ← Complex.ofReal_prod, ← BitString.signVal_parityOn]

/-! ### Section 2: Base `[7, 4, 3]` Hamming / Steane code -/

/-- The two logical cosets of the `[7, 4, 3]` Hamming / Steane code: `hamming7Code false` is the
8-element even-weight `[7, 3, 4]` simplex code (weights `0` and `4`), and `hamming7Code true` is
its odd-weight coset shifted by `1111111` (weights `3` and `7`). Together they partition
`Cslib.Code.parityCheckCode (Cslib.Code.hammingCheckMatrix 7)` by `Cslib.parity 7`. -/
@[expose] def hamming7Code (b : Bool) : Finset (BitString 7) :=
  Finset.univ.filter fun v =>
    v ∈ Cslib.Code.parityCheckCode (Cslib.Code.hammingCheckMatrix 7) ∧ Cslib.parity 7 v = b

/-- A 7-bit word lies in `hamming7Code b` iff it lies in the `[7, 4, 3]` Hamming code
`Cslib.Code.parityCheckCode (Cslib.Code.hammingCheckMatrix 7)` and has parity `b`. -/
theorem mem_hamming7Code_iff {b : Bool} {v : BitString 7} :
    v ∈ hamming7Code b ↔
      v ∈ Cslib.Code.parityCheckCode (Cslib.Code.hammingCheckMatrix 7) ∧ Cslib.parity 7 v = b := by
  simp [hamming7Code]

/-- The two logical cosets `hamming7Code false` and `hamming7Code true` are disjoint. -/
theorem hamming7Code_disjoint : Disjoint (hamming7Code false) (hamming7Code true) := by
  rw [Finset.disjoint_left]
  intro w h0 h1
  exact Bool.false_ne_true
    ((mem_hamming7Code_iff.mp h0).2.symm.trans (mem_hamming7Code_iff.mp h1).2)

/-- Explicit linear parameterization of the `[7, 4, 3]` Hamming code: for logical bit `b` and
3-bit message `a`, `hamming7Word b a` is `b · 1111111 ⊕ a₀ g₀ ⊕ a₁ g₁ ⊕ a₂ g₂` with generators
`g₀ = [0,0,0,1,1,1,1]`, `g₁ = [0,1,1,0,0,1,1]`, `g₂ = [1,0,1,0,1,0,1]`. -/
private def hamming7Word (b : Bool) (a : Fin 3 → Bool) : BitString 7
  | ⟨0, _⟩ => b ^^ a 2
  | ⟨1, _⟩ => b ^^ a 1
  | ⟨2, _⟩ => (b ^^ a 1) ^^ a 2
  | ⟨3, _⟩ => b ^^ a 0
  | ⟨4, _⟩ => (b ^^ a 0) ^^ a 2
  | ⟨5, _⟩ => (b ^^ a 0) ^^ a 1
  | ⟨6, _⟩ => ((b ^^ a 0) ^^ a 1) ^^ a 2

private theorem hamming7Word_injective (b : Bool) : Function.Injective (hamming7Word b) := by
  intro a₁ a₂ h
  have h0 : (b ^^ a₁ 2) = (b ^^ a₂ 2) := congrFun h 0
  have h1 : (b ^^ a₁ 1) = (b ^^ a₂ 1) := congrFun h 1
  have h3 : (b ^^ a₁ 0) = (b ^^ a₂ 0) := congrFun h 3
  funext i
  fin_cases i
  · cases b <;> cases a₁ 0 <;> cases a₂ 0 <;> simp_all
  · cases b <;> cases a₁ 1 <;> cases a₂ 1 <;> simp_all
  · cases b <;> cases a₁ 2 <;> cases a₂ 2 <;> simp_all

private theorem mem_hamming7Code_syndrome_iff (b : Bool) (v : BitString 7) :
    v ∈ hamming7Code b ↔
      (((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = false ∧
       ((v 1 ^^ v 2) ^^ (v 5 ^^ v 6)) = false ∧
       ((v 0 ^^ v 2) ^^ (v 4 ^^ v 6)) = false ∧
       ((((((v 0 ^^ v 1) ^^ v 2) ^^ v 3) ^^ v 4) ^^ v 5) ^^ v 6) = b) := by
  have hrow (k : Fin (Nat.clog 2 (7 + 1))) :
      Cslib.Code.hammingCheckMatrix 7 k ⬝ᵥ v =
        ∑ j : Fin 7, (((j.val + 1).testBit k.val) && v j) := by
    simp [dotProduct, Cslib.Code.hammingCheckMatrix, BitString.indexBits, Bool.mul_eq_and]
  have hclog : Nat.clog 2 (7 + 1) = 3 := by decide
  have hker : v ∈ Cslib.Code.parityCheckCode (Cslib.Code.hammingCheckMatrix 7) ↔
      ((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = false ∧
      ((v 1 ^^ v 2) ^^ (v 5 ^^ v 6)) = false ∧
      ((v 0 ^^ v 2) ^^ (v 4 ^^ v 6)) = false := by
    rw [Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct]
    simp only [hrow, Fin.sum_univ_seven, Bool.add_eq_xor, Bool.zero_eq_false]
    rw [← (finCongr hclog).symm.forall_congr_right]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, finCongr_symm, finCongr_apply,
      Fin.val_cast, Fin.val_zero, Fin.val_succ]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;>
      cases v 6 <;> decide
  have hpar : Cslib.parity 7 v =
      ((((((v 0 ^^ v 1) ^^ v 2) ^^ v 3) ^^ v 4) ^^ v 5) ^^ v 6) := by
    rw [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_seven]
    simp only [Bool.add_eq_xor]
  rw [mem_hamming7Code_iff, hker, hpar, and_assoc, and_assoc]

private theorem hamming7_parity_helper (v0 v1 v2 v3 v4 v5 v6 b : Bool)
    (hs0 : ((v3 ^^ v4) ^^ (v5 ^^ v6)) = false)
    (hs1 : ((v1 ^^ v2) ^^ (v5 ^^ v6)) = false)
    (hs2 : ((v0 ^^ v2) ^^ (v4 ^^ v6)) = false)
    (hpar : ((((((v0 ^^ v1) ^^ v2) ^^ v3) ^^ v4) ^^ v5) ^^ v6) = b) :
    (b ^^ (v1 ^^ v2)) = v0 ∧
    (b ^^ (v0 ^^ v2)) = v1 ∧
    ((b ^^ (v0 ^^ v2)) ^^ (v1 ^^ v2)) = v2 ∧
    (b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) = v3 ∧
    ((b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) ^^ (v1 ^^ v2)) = v4 ∧
    ((b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) ^^ (v0 ^^ v2)) = v5 ∧
    (((b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) ^^ (v0 ^^ v2)) ^^ (v1 ^^ v2)) = v6 := by
  revert v0 v1 v2 v3 v4 v5 v6 b hs0 hs1 hs2 hpar
  decide

private theorem hamming7Code_eq_image (b : Bool) :
    hamming7Code b = Finset.univ.image (hamming7Word b) := by
  ext v
  rw [mem_hamming7Code_syndrome_iff, Finset.mem_image]
  constructor
  · rintro ⟨hs0, hs1, hs2, hpar⟩
    refine ⟨fun | 0 => (v 0 ^^ v 1) ^^ (v 2 ^^ v 3) | 1 => v 0 ^^ v 2 | 2 => v 1 ^^ v 2,
      Finset.mem_univ _, ?_⟩
    rcases hamming7_parity_helper (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) b
      hs0 hs1 hs2 hpar with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · rintro ⟨a, -, rfl⟩
    dsimp only [hamming7Word]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      cases b <;> cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- Each logical coset of the `[7, 4, 3]` Hamming code has cardinality `8`. -/
theorem card_hamming7Code (b : Bool) : (hamming7Code b).card = 8 := by
  rw [hamming7Code_eq_image, Finset.card_image_of_injective _ (hamming7Word_injective b),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Every codeword in `hamming7Code false` has Hamming weight divisible by `4` (`0` or `4`). -/
theorem weight_hamming7Code_false {w : BitString 7} (hw : w ∈ hamming7Code false) :
    BitString.weight w % 4 = 0 := by
  rw [hamming7Code_eq_image] at hw
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
  rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_seven]
  dsimp only [hamming7Word]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- Every codeword in `hamming7Code true` has Hamming weight congruent to `3` modulo `4` (`3` or
`7`). -/
theorem weight_hamming7Code_true {w : BitString 7} (hw : w ∈ hamming7Code true) :
    BitString.weight w % 4 = 3 := by
  rw [hamming7Code_eq_image] at hw
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
  rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_seven]
  dsimp only [hamming7Word]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- Exact Walsh-Hadamard character sum over `hamming7Code b`: equals `8` on `hamming7Code false`,
`(-1)^b * 8` on `hamming7Code true`, and `0` outside the `[7, 4, 3]` Hamming code. -/
theorem hamming7_hadamard_sum (b : Bool) (v : BitString 7) :
    ∑ w ∈ hamming7Code b,
      (if (∑ j : Fin 7, if v j && w j then (1 : ℕ) else 0) % 2 = 1 then (-1 : ℂ) else 1) =
      if v ∈ hamming7Code false then 8
      else if v ∈ hamming7Code true then (if b then -8 else 8)
      else 0 := by
  conv_lhs => rw [hamming7Code_eq_image]
  rw [Finset.sum_image (fun _ _ _ _ h => hamming7Word_injective b h)]
  let s : Fin 3 → Bool := fun
    | 0 => (v 3 ^^ v 4) ^^ (v 5 ^^ v 6)
    | 1 => (v 1 ^^ v 2) ^^ (v 5 ^^ v 6)
    | 2 => (v 0 ^^ v 2) ^^ (v 4 ^^ v 6)
  let sp : Bool := (((((v 0 ^^ v 1) ^^ v 2) ^^ v 3) ^^ v 4) ^^ v 5) ^^ v 6
  have hterm (a : Fin 3 → Bool) :
      (if (∑ j : Fin 7, if v j && hamming7Word b a j then (1 : ℕ) else 0) % 2 = 1 then
        (-1 : ℂ) else 1) =
      (if b && sp then (-1 : ℂ) else 1) * ∏ i : Fin 3, (if a i && s i then (-1 : ℂ) else 1) := by
    have hdot : Cslib.parityOn Finset.univ (fun j : Fin 7 => v j && hamming7Word b a j) =
        ((((b && sp) ^^ (a 0 && s 0)) ^^ (a 1 && s 1)) ^^ (a 2 && s 2)) := by
      rw [Cslib.parityOn_eq_sum, Fin.sum_univ_seven]
      simp only [hamming7Word, s, sp, ← Bool.add_eq_xor, ← Bool.mul_eq_and]
      ring
    have hiff : ((∑ j : Fin 7, if v j && hamming7Word b a j then (1 : ℕ) else 0) % 2 = 1) ↔
        Cslib.parityOn Finset.univ (fun j : Fin 7 => v j && hamming7Word b a j) = true := by
      simp [Cslib.parityOn, Finset.sum_boole]
    have hsign (c : Bool) : (if c then (-1 : ℂ) else 1) = (BitString.signVal c : ℂ) := by
      cases c <;> simp
    rw [if_congr hiff rfl rfl, hdot, Fin.prod_univ_three]
    simp only [hsign, BitString.signVal_xor, Complex.ofReal_mul, mul_assoc]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i x => if x && s i then (-1 : ℂ) else 1)]
  simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Fin.prod_univ_three]
  by_cases hall : s 0 = false ∧ s 1 = false ∧ s 2 = false
  · rcases hall with ⟨h0, h1, h2⟩
    cases hsp : sp
    · have hvf : v ∈ hamming7Code false :=
        (mem_hamming7Code_syndrome_iff false v).mpr ⟨h0, h1, h2, hsp⟩
      rw [ite_eq_left hvf]
      simp only [h0, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · have hvt : v ∈ hamming7Code true :=
        (mem_hamming7Code_syndrome_iff true v).mpr ⟨h0, h1, h2, hsp⟩
      have hvnf : v ∉ hamming7Code false := fun hf =>
        Finset.disjoint_left.mp hamming7Code_disjoint hf hvt
      rw [ite_eq_right hvnf, ite_eq_left hvt]
      simp only [h0, h1, h2, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      cases b <;> norm_num
  · have hvn (c : Bool) : v ∉ hamming7Code c := fun hc =>
      hall ⟨((mem_hamming7Code_syndrome_iff c v).mp hc).1,
        ((mem_hamming7Code_syndrome_iff c v).mp hc).2.1,
        ((mem_hamming7Code_syndrome_iff c v).mp hc).2.2.1⟩
    rw [ite_eq_right (hvn false), ite_eq_right (hvn true)]
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2
    · exact absurd ⟨hs0, hs1, hs2⟩ hall
    all_goals simp

/-- Distance-`1` logical decoder for the base `[7, 4, 3]` Hamming code: outputs `true` iff `y` is
within Hamming distance `1` of some odd-weight codeword in `hamming7Code true`. -/
@[expose] def hamming7Dec (y : BitString 7) : Bool :=
  decide (∃ u ∈ hamming7Code true, hammingDist y u ≤ 1)

/-- Any string within Hamming distance `1` of a codeword in `hamming7Code b` decodes to `b`. -/
theorem hamming7Dec_of_dist_le_one {b : Bool} {u y : BitString 7} (hu : u ∈ hamming7Code b)
    (hd : hammingDist y u ≤ 1) :
    hamming7Dec y = b := by
  cases b
  · rw [hamming7Dec, decide_eq_false_iff_not]
    rintro ⟨u', hu', hd'⟩
    have h : u' = u := Cslib.Code.eq_of_hammingDist_le_of_two_mul_lt_minDist (e := 1) (w := y)
      ((by norm_num : (2 : ℕ∞) * 1 < 3).trans_le
        (Cslib.Code.three_le_minDist_hammingParityCheckCode 7))
      (mem_hamming7Code_iff.mp hu').1 (mem_hamming7Code_iff.mp hu).1
      (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm])
    exact Finset.disjoint_left.mp hamming7Code_disjoint hu (h ▸ hu')
  · exact decide_eq_true ⟨u, hu, hd⟩

/-! ### Section 3: Concatenated Steane code `[[7^k, 1, 3^k]]`, decoder, and good fault sets -/

/-- The `k`-times concatenated `[[7^k, 1, 3^k]]` Steane CSS code coset for logical bit `b`:
at level `0` it is the singleton `{fun _ => b}`; at level `k + 1` it consists of strings whose
`7` level-`k` sub-blocks belong to `steaneCode k (w r)` for some `w ∈ hamming7Code b`. -/
@[expose] def steaneCode : (k : ℕ) → Bool → Finset (BitString (7 ^ k))
  | 0, b => { fun _ => b }
  | k + 1, b =>
      Finset.univ.filter fun y =>
        ∃ w ∈ hamming7Code b, ∀ r : Fin 7, steaneSubSlice k y r ∈ steaneCode k (w r)

/-- Number of basis strings in each logical coset `steaneCode k b`: `1` at level `0` and
`8 * (steaneCard k) ^ 7` at level `k + 1`. -/
@[expose] def steaneCard : ℕ → ℕ
  | 0 => 1
  | k + 1 => 8 * (steaneCard k) ^ 7

private theorem steaneCard_pos (k : ℕ) : 0 < steaneCard k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    unfold steaneCard
    positivity

private theorem steaneCode_word_unique {k : ℕ}
    (hdisj : Disjoint (steaneCode k false) (steaneCode k true))
    {y : BitString (7 ^ (k + 1))} {w₀ w₁ : BitString 7}
    (hsub₀ : ∀ r : Fin 7, steaneSubSlice k y r ∈ steaneCode k (w₀ r))
    (hsub₁ : ∀ r : Fin 7, steaneSubSlice k y r ∈ steaneCode k (w₁ r)) :
    w₀ = w₁ := by
  funext r
  by_contra hne
  cases h0 : w₀ r <;> cases h1 : w₁ r
  · exact hne (h0.trans h1.symm)
  · exact Finset.disjoint_left.mp hdisj (h0 ▸ hsub₀ r) (h1 ▸ hsub₁ r)
  · exact Finset.disjoint_left.mp hdisj (h1 ▸ hsub₁ r) (h0 ▸ hsub₀ r)
  · exact hne (h0.trans h1.symm)

/-- The two logical cosets `steaneCode k false` and `steaneCode k true` are disjoint at every
concatenation level `k`. -/
theorem steaneCode_disjoint (k : ℕ) : Disjoint (steaneCode k false) (steaneCode k true) := by
  induction k with
  | zero =>
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [steaneCode, Finset.mem_singleton] at h0 h1
    exact Bool.false_ne_true (congrFun (h0.symm.trans h1) ⟨0, by norm_num⟩)
  | succ k ih =>
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    obtain ⟨w₀, hw₀, hsub₀⟩ := h0
    obtain ⟨w₁, hw₁, hsub₁⟩ := h1
    have heq : w₀ = w₁ := steaneCode_word_unique ih hsub₀ hsub₁
    subst heq
    exact Finset.disjoint_left.mp hamming7Code_disjoint hw₀ hw₁

private theorem mem_steaneCode_iff_eq_decide {k : ℕ} {w : BitString (7 ^ k)}
    (hw : w ∈ steaneCode k false ∨ w ∈ steaneCode k true) (c : Bool) :
    w ∈ steaneCode k c ↔ c = decide (w ∈ steaneCode k true) := by
  rcases hw with h0 | h1
  · have hnt := Finset.disjoint_left.mp (steaneCode_disjoint k) h0
    cases c <;> simp [h0, hnt]
  · have hnf : w ∉ steaneCode k false := fun h0 =>
      Finset.disjoint_left.mp (steaneCode_disjoint k) h0 h1
    cases c <;> simp [h1, hnf]

private theorem steaneCode_succ_eq_biUnion (k : ℕ) (b : Bool) :
    steaneCode (k + 1) b =
      (hamming7Code b).biUnion fun w =>
        (Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image (steaneSplitEquiv k).symm := by
  ext y
  simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨w, hw, hsub⟩
    exact ⟨w, hw, steaneSplitEquiv k y, hsub, Equiv.symm_apply_apply _ y⟩
  · rintro ⟨w, hw, g, hg, rfl⟩
    refine ⟨w, hw, fun r => ?_⟩
    have hslice : steaneSubSlice k ((steaneSplitEquiv k).symm g) r = g r :=
      congrFun ((steaneSplitEquiv k).apply_symm_apply g) r
    rw [hslice]
    exact hg r

private theorem steaneCode_succ_biUnion_disjoint (k : ℕ) (b : Bool) :
    ((hamming7Code b : Set (BitString 7))).PairwiseDisjoint fun w =>
      (Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image (steaneSplitEquiv k).symm := by
  intro w₁ _ w₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hy₁
  obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_image.mp hy₂
  have hg : g₁ = g₂ := (steaneSplitEquiv k).symm.injective heq.symm
  subst hg
  apply hne
  funext r
  have h1 := Fintype.mem_piFinset.mp hg₁ r
  have h2 := Fintype.mem_piFinset.mp hg₂ r
  cases hw1 : w₁ r <;> cases hw2 : w₂ r
  · rfl
  · exact absurd (hw2 ▸ h2) (Finset.disjoint_left.mp (steaneCode_disjoint k) (hw1 ▸ h1))
  · exact absurd (hw1 ▸ h1) (Finset.disjoint_left.mp (steaneCode_disjoint k) (hw2 ▸ h2))
  · rfl

/-- Exact cardinality of each logical coset `steaneCode k b`. -/
theorem card_steaneCode (k : ℕ) (b : Bool) : (steaneCode k b).card = steaneCard k := by
  induction k generalizing b with
  | zero =>
    simp only [steaneCode, Finset.card_singleton, steaneCard]
  | succ k ih =>
    rw [steaneCode_succ_eq_biUnion, Finset.card_biUnion (steaneCode_succ_biUnion_disjoint k b)]
    have hpiece : ∀ w ∈ hamming7Code b,
        ((Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image
          (steaneSplitEquiv k).symm).card = (steaneCard k) ^ 7 := fun w _ => by
      rw [Finset.card_image_of_injective _ (steaneSplitEquiv k).symm.injective,
        Fintype.card_piFinset]
      simp only [ih, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hpiece, Finset.sum_const, card_hamming7Code, smul_eq_mul, steaneCard]

/-- Recursive decoder for the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane code. -/
@[expose] def steaneDec : (k : ℕ) → BitString (7 ^ k) → Bool
  | 0, y => y ⟨0, by norm_num⟩
  | k + 1, y => hamming7Dec (fun r => steaneDec k (steaneSubSlice k y r))

/-- A fault indicator `f : Fin (7 ^ k) → Bool` (`true` marks a faulty qubit) is **good** for the
`k`-times concatenated Steane code if at level `0` the single qubit is fault-free, and at level
`k + 1` at most one of the `7` level-`k` sub-blocks fails to be good. -/
@[expose] def IsGoodFaultSet : (k : ℕ) → (Fin (7 ^ k) → Bool) → Prop
  | 0, f => f ⟨0, by norm_num⟩ = false
  | k + 1, f => ∃ r₀ : Fin 7, ∀ r : Fin 7, r ≠ r₀ → IsGoodFaultSet k (steaneSubSlice k f r)

/-- Computable `Decidable` instance for `IsGoodFaultSet`. -/
instance instDecidableIsGoodFaultSet :
    ∀ (k : ℕ) (f : Fin (7 ^ k) → Bool), Decidable (IsGoodFaultSet k f)
  | 0, _ => inferInstanceAs (Decidable (_ = _))
  | k + 1, f =>
      haveI := instDecidableIsGoodFaultSet k
      inferInstanceAs (Decidable (∃ r₀ : Fin 7, ∀ r : Fin 7, r ≠ r₀ →
        IsGoodFaultSet k (steaneSubSlice k f r)))

/-- **Exact recursive decoding under good `7`-ary sparse fault sets**: if `u ∈ steaneCode k b`,
`f` is a good fault set at level `k`, and `y` agrees with `u` on every fault-free coordinate
(`f j = false`), then `steaneDec k y = b`. -/
theorem steaneDec_of_agreeOff_good {k : ℕ} {b : Bool} {u y f : BitString (7 ^ k)}
    (hu : u ∈ steaneCode k b) (hf : IsGoodFaultSet k f)
    (hagree : ∀ j, f j = false → y j = u j) :
    steaneDec k y = b := by
  induction k generalizing b with
  | zero =>
    simp only [steaneCode, Finset.mem_singleton] at hu
    subst hu
    exact hagree ⟨0, by norm_num⟩ hf
  | succ k ih =>
    simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨w, hw, hsub⟩ := hu
    obtain ⟨r₀, hr₀⟩ := hf
    have hsub_bad : (Finset.univ.filter fun r : Fin 7 =>
          steaneDec k (steaneSubSlice k y r) ≠ w r) ⊆ {r₀} := by
      intro r hr
      rw [Finset.mem_singleton]
      by_contra hne
      exact (Finset.mem_filter.mp hr).2 (ih (hsub r) (hr₀ r hne) (fun j hj => hagree _ hj))
    exact hamming7Dec_of_dist_le_one hw ((Finset.card_le_card hsub_bad).trans (by simp))

/-! ### Section 4: Logical Steane states `steaneKet`, transversal `S_k` and `H` -/

/-- Logical basis state `|b_L⟩` of the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane code:
uniform superposition over `steaneCode k b`. -/
@[expose] noncomputable def steaneKet (k : ℕ) (b : Bool) : Qubits (7 ^ k) :=
  WithLp.toLp 2 fun u =>
    if u ∈ steaneCode k b then (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Each logical Steane basis state `steaneKet k b` has unit Euclidean norm. -/
theorem norm_steaneKet (k : ℕ) (b : Bool) : ‖steaneKet k b‖ = 1 := by
  have hpos : (0 : ℝ) < (steaneCard k : ℝ) := Nat.cast_pos.mpr (steaneCard_pos k)
  have hsq : ‖steaneKet k b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ u : BitString (7 ^ k),
        ‖(steaneKet k b).ofLp u‖ ^ 2 =
          if u ∈ steaneCode k b then (steaneCard k : ℝ)⁻¹ else 0 := fun u => by
      dsimp only [steaneKet]
      split_ifs with hu
      · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          inv_pow, Real.sq_sqrt hpos.le]
      · simp only [norm_zero, zero_pow two_ne_zero]
    simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, card_steaneCode, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (steaneKet k b)]

private noncomputable def steanePhaseVal (k : ℕ) : ℂ :=
  if k % 2 = 0 then Complex.I else -Complex.I

/-- Single-qubit phase gate `S_k` (`Gate.phaseS` for even `k`, `Gate.phaseS⁻¹` for odd `k`). -/
@[expose] noncomputable def steanePhaseGate (k : ℕ) : Gate 1 :=
  if k % 2 = 0 then Gate.phaseS else Gate.phaseS⁻¹

private theorem steanePhaseGate_apply (k : ℕ) (y x : Fin 1 → Bool) :
    (steanePhaseGate k : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then steanePhaseVal k else 1) else 0 := by
  unfold steanePhaseGate steanePhaseVal
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte, Gate.phaseS_apply]
  · simp only [hk, ↓reduceIte]
    change ((Gate.phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ) y x = _
    rw [Matrix.conjTranspose_apply, Gate.phaseS_apply]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [Complex.conj_I]

private theorem neg_I_pow_of_mod_four {n : ℕ} :
    ((-Complex.I) ^ n : ℂ) =
      if n % 4 = 0 then 1
      else if n % 4 = 1 then -Complex.I
      else if n % 4 = 2 then -1
      else Complex.I := by
  have h4 : ((-Complex.I) ^ 4 : ℂ) = 1 := by
    calc ((-Complex.I) ^ 4 : ℂ) = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
      _ = 1 := by norm_num
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 4
  · simp
  · simp
  · simp [Complex.I_sq]
  · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      ↓reduceIte]
    calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
      _ = (-1) * (-Complex.I) := by rw [neg_sq, Complex.I_sq]
      _ = Complex.I := by ring

/-- **Exact transversal phase eigenvalue identity**: applying `S_k^{⊗ 7^k}` to any codeword
`u ∈ steaneCode k b` multiplies it by the exact logical phase `if b then Complex.I else 1`. -/
theorem steane_phase_prod {k : ℕ} {b : Bool} {u : BitString (7 ^ k)} (hu : u ∈ steaneCode k b) :
    ∏ j : Fin (7 ^ k), (if u j then (if k % 2 = 0 then Complex.I else -Complex.I) else 1) =
      if b then Complex.I else 1 := by
  induction k generalizing b with
  | zero =>
    simp only [steaneCode, Finset.mem_singleton] at hu
    subst hu
    rw [show (7 ^ 0 : ℕ) = 1 from rfl, Fin.prod_univ_one]
    simp only [Nat.zero_mod, ↓reduceIte]
  | succ k ih =>
    simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨w, hw, hsub⟩ := hu
    rw [← Fintype.prod_equiv (steaneIdxEquiv k) _ _ (fun _ => rfl), Fintype.prod_prod_type]
    have hconj_val : (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) =
        (starRingEnd ℂ) (if k % 2 = 0 then Complex.I else -Complex.I) := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp only [hk, hk1, one_ne_zero, ↓reduceIte, Complex.conj_I]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, one_ne_zero, ↓reduceIte, map_neg, Complex.conj_I, neg_neg]
    have hinner : ∀ r : Fin 7,
        (∏ j : Fin (7 ^ k),
          if u (steaneIdxEquiv k (r, j)) then
            (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) else 1) =
        if w r then -Complex.I else 1 := fun r => by
      have hconj := congrArg (starRingEnd ℂ) (ih (hsub r))
      rw [map_prod] at hconj
      have hterm (j : Fin (7 ^ k)) :
          (starRingEnd ℂ) (if steaneSubSlice k u r j then
              (if k % 2 = 0 then Complex.I else -Complex.I) else 1) =
            if u (steaneIdxEquiv k (r, j)) then
              (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) else 1 := by
        change (starRingEnd ℂ) (if u (steaneIdxEquiv k (r, j)) then _ else 1) = _
        cases u (steaneIdxEquiv k (r, j))
        · simp
        · simpa only [↓reduceIte] using hconj_val.symm
      rw [Finset.prod_congr rfl fun j _ => (hterm j).symm, hconj]
      cases w r <;> simp
    simp only [hinner, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    change (-Complex.I) ^ BitString.weight w = if b then Complex.I else 1
    rw [neg_I_pow_of_mod_four]
    cases b
    · simp only [weight_hamming7Code_false hw, ↓reduceIte, Bool.false_eq_true]
    · simp only [weight_hamming7Code_true hw, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]

private theorem steane_hadamard_raw_sum (k : ℕ) (b : Bool) (v : BitString (7 ^ k)) :
    ∑ u ∈ steaneCode k b, ∏ j : Fin (7 ^ k), (if v j && u j then (-1 : ℂ) else 1) =
      ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) *
        (if v ∈ steaneCode k false then 1
         else if v ∈ steaneCode k true then (if b then -1 else 1)
         else 0) := by
  induction k generalizing b with
  | zero =>
    have h0 : ∀ j : Fin (7 ^ 0), j = 0 := fun j => Fin.eq_zero j
    simp only [steaneCode, Finset.sum_singleton, pow_zero, Nat.sub_self, Nat.zero_div, one_mul,
      Finset.mem_singleton, funext_iff, h0, forall_const]
    cases v 0 <;> cases b <;> simp
  | succ k ih =>
    rw [steaneCode_succ_eq_biUnion, Finset.sum_biUnion (steaneCode_succ_biUnion_disjoint k b)]
    have hpiece (w : BitString 7) :
        (∑ u ∈ (Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image
            (steaneSplitEquiv k).symm,
          ∏ j : Fin (7 ^ (k + 1)), (if v j && u j then (-1 : ℂ) else 1)) =
        ∏ r : Fin 7, ∑ u' ∈ steaneCode k (w r),
          ∏ j : Fin (7 ^ k), (if steaneSubSlice k v r j && u' j then (-1 : ℂ) else 1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => (steaneSplitEquiv k).symm.injective h),
        Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Fintype.prod_equiv (steaneIdxEquiv k) _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => ?_
      have hg : (steaneSplitEquiv k).symm g (steaneIdxEquiv k (r, j)) = g r j :=
        congrFun (congrFun ((steaneSplitEquiv k).apply_symm_apply g) r) j
      rw [hg]; rfl
    simp_rw [hpiece, ih]
    by_cases hall : ∀ r : Fin 7,
        steaneSubSlice k v r ∈ steaneCode k false ∨ steaneSubSlice k v r ∈ steaneCode k true
    · let t : BitString 7 := fun r => decide (steaneSubSlice k v r ∈ steaneCode k true)
      have ht_mem (r : Fin 7) : steaneSubSlice k v r ∈ steaneCode k (t r) :=
        (mem_steaneCode_iff_eq_decide (hall r) (t r)).mpr rfl
      have hfactor (w : BitString 7) :
          (∏ r : Fin 7, ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) *
            (if steaneSubSlice k v r ∈ steaneCode k false then 1
             else if steaneSubSlice k v r ∈ steaneCode k true then (if w r then -1 else 1)
             else 0)) =
          ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) ^ 7 *
            (if (∑ r : Fin 7, if t r && w r then (1 : ℕ) else 0) % 2 = 1 then (-1 : ℂ) else 1) := by
        have hpar : ((∑ r : Fin 7, if t r && w r then (1 : ℕ) else 0) % 2 = 1) ↔
            Cslib.parityOn Finset.univ (fun r => t r && w r) = true := by
          simp [Cslib.parityOn, Finset.sum_boole]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          if_congr hpar rfl rfl, ← prod_sign_eq_parityOn]
        refine congrArg _ (Finset.prod_congr rfl fun r _ => ?_)
        rw [if_congr (mem_steaneCode_iff_eq_decide (hall r) false) rfl
          (if_congr (mem_steaneCode_iff_eq_decide (hall r) true) rfl rfl)]
        change (if false = t r then (1 : ℂ)
          else if true = t r then (if w r then -1 else 1) else 0) = _
        cases t r <;> simp
      rw [Finset.sum_congr rfl fun w _ => hfactor w, ← Finset.mul_sum, hamming7_hadamard_sum b t]
      have hmem_iff (c : Bool) : t ∈ hamming7Code c ↔ v ∈ steaneCode (k + 1) c := by
        simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ht => ⟨t, ht, ht_mem⟩, fun ⟨w, hw, hsub⟩ => by
          rwa [← steaneCode_word_unique (steaneCode_disjoint k) hsub ht_mem]⟩
      have h8 : ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) ^ 7 * 8 = (2 : ℂ) ^ ((7 ^ (k + 1) - 1) / 2) := by
        have hodd : 7 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
        have hpos : 1 ≤ 7 ^ k := Nat.one_le_pow k 7 (by norm_num)
        rw [← pow_mul, show (8 : ℂ) = (2 : ℂ) ^ 3 by norm_num, ← pow_add,
          show (7 ^ k - 1) / 2 * 7 + 3 = (7 ^ (k + 1) - 1) / 2 by rw [pow_succ']; omega]
      rw [if_congr (hmem_iff false) rfl (if_congr (hmem_iff true) rfl rfl)]
      split_ifs <;> simp [← h8, mul_neg]
    · push Not at hall
      obtain ⟨r₀, hr₀0, hr₀1⟩ := hall
      have hvn (c : Bool) : v ∉ steaneCode (k + 1) c := by
        simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro w _ hsub
        cases hwr : w r₀ <;> [exact hr₀0 (hwr ▸ hsub r₀); exact hr₀1 (hwr ▸ hsub r₀)]
      rw [ite_eq_right (hvn false), ite_eq_right (hvn true), mul_zero]
      exact Finset.sum_eq_zero fun w _ =>
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀0, hr₀1])

/-- **Exact transversal Hadamard action on `steaneCode k`**: applying `H^{⊗ 7^k}` to `steaneKet k b`
yields `(1 / √2) * (steaneKet k false + (-1)^b * steaneKet k true)`. -/
theorem steane_hadamard_sum (k : ℕ) (b : Bool) (v : BitString (7 ^ k)) :
    ∑ u ∈ steaneCode k b,
      (∏ j : Fin (7 ^ k), (if v j && u j then (-1 : ℂ) else 1)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) *
        (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((steaneKet k false).ofLp v + (if b then -1 else 1) * (steaneKet k true).ofLp v) := by
  simp_rw [mul_assoc, ← Finset.sum_mul, steane_hadamard_raw_sum]
  have hpow2 : (2 : ℂ) ^ ((7 ^ k - 1) / 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hodd : 7 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have hpos : 1 ≤ 7 ^ k := Nat.one_le_pow k 7 (by norm_num)
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    conv_lhs =>
      arg 2
      rw [show 7 ^ k = 2 * ((7 ^ k - 1) / 2) + 1 by omega, pow_add, pow_mul, hsq, pow_one]
    rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), one_mul]
  calc _ = ((2 : ℂ) ^ ((7 ^ k - 1) / 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k)) *
          (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) *
          (if v ∈ steaneCode k false then 1
           else if v ∈ steaneCode k true then (if b then -1 else 1)
           else 0) := by ring
    _ = _ := by
        rw [hpow2]
        dsimp only [steaneKet]
        by_cases hv0 : v ∈ steaneCode k false
        · simp [hv0, Finset.disjoint_left.mp (steaneCode_disjoint k) hv0]
        · by_cases hv1 : v ∈ steaneCode k true
          · simp [hv0, hv1]
          · simp [hv0, hv1]

/-! ### Section 5: Logical GHZ state and depth-2 arity-`≤ 2` Parity Halving circuit -/

/-- The `m`-block logical GHZ state `(|0_L⟩^{⊗ m} + |1_L⟩^{⊗ m}) / √2` encoded in the `k`-times
concatenated `[[7^k, 1, 3^k]]` Steane code on `m * 7 ^ k` qubits. -/
@[expose] noncomputable def steaneGHzState (m k : ℕ) : Qubits (m * 7 ^ k) :=
  WithLp.toLp 2 fun u =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((∏ i : Fin m, (steaneKet k false).ofLp (BitString.block u i)) +
        (∏ i : Fin m, (steaneKet k true).ofLp (BitString.block u i)))

/-- The logical GHZ state `steaneGHzState m k` has unit norm for every `1 ≤ m`. -/
theorem norm_steaneGHzState {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : ‖steaneGHzState m k‖ = 1 := by
  have hdisj_prod : ∀ u : BitString (m * 7 ^ k),
      (∏ i : Fin m, (steaneKet k false).ofLp (BitString.block u i)) = 0 ∨
      (∏ i : Fin m, (steaneKet k true).ofLp (BitString.block u i)) = 0 := fun u => by
    by_cases h0 : BitString.block u ⟨0, hm⟩ ∈ steaneCode k false
    · right
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
      simp only [steaneKet, ite_eq_right (Finset.disjoint_left.mp (steaneCode_disjoint k) h0)]
    · left
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
      simp only [steaneKet, ite_eq_right h0]
  have hnorm_branch : ∀ b : Bool,
      ∑ u : BitString (m * 7 ^ k),
        ‖∏ i : Fin m, (steaneKet k b).ofLp (BitString.block u i)‖ ^ 2 = 1 := fun b => by
    rw [Fintype.sum_equiv (BitString.blocksEquiv (m := m) (k := 7 ^ k)) _
      (fun g => ∏ i : Fin m, ‖(steaneKet k b).ofLp (g i)‖ ^ 2)
      (fun u => by rw [norm_prod, Finset.prod_pow]; rfl),
      ← Fintype.prod_sum (fun (_ : Fin m) (w : BitString (7 ^ k)) => ‖(steaneKet k b).ofLp w‖ ^ 2)]
    have h1 : ∑ w : BitString (7 ^ k), ‖(steaneKet k b).ofLp w‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_steaneKet, one_pow]
    simp only [h1, Finset.prod_const_one]
  have hsq : ‖steaneGHzState m k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (u : BitString (m * 7 ^ k)) :
        ‖(steaneGHzState m k).ofLp u‖ ^ 2 =
          (2 : ℝ)⁻¹ *
            (‖∏ i : Fin m, (steaneKet k false).ofLp (BitString.block u i)‖ ^ 2 +
             ‖∏ i : Fin m, (steaneKet k true).ofLp (BitString.block u i)‖ ^ 2) := by
      dsimp only [steaneGHzState]
      rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rcases hdisj_prod u with h0 | h1
      · rw [h0, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
      · rw [h1, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hnorm_branch]
    norm_num
  nlinarith [norm_nonneg (steaneGHzState m k)]

/-- The depth-2 arity-`≤ 2` transversal Parity Halving layered circuit on `m * 7 ^ k + m * 7 ^ k`
qubits: layer 1 applies controlled `steanePhaseGate k` across each `(inWire r, dataWire r)` pair,
and layer 2 applies `Gate.hadamard` on each data wire. -/
@[expose] noncomputable def steaneParityHalvingLayeredCircuit (m k : ℕ) :
    List (List (PlacedGate (m * 7 ^ k + m * 7 ^ k))) :=
  pairDisjointLayeredCircuit (M := m * 7 ^ k)
    (fun _ => Gate.controlled (steanePhaseGate k)) (fun _ => Gate.hadamard)

/-- Constant depth `2`. -/
theorem steaneParityHalvingLayeredCircuit_depth (m k : ℕ) :
    (steaneParityHalvingLayeredCircuit m k).length = 2 :=
  pairDisjointLayeredCircuit_depth _ _

/-- Every layer of `steaneParityHalvingLayeredCircuit m k` consists of pairwise wire-disjoint
gates. -/
theorem steaneParityHalvingLayeredCircuit_disjoint (m k : ℕ) :
    ∀ L ∈ steaneParityHalvingLayeredCircuit m k, IsDisjointLayer L :=
  pairDisjointLayeredCircuit_pairwise _ _

/-- Every gate in every layer of `steaneParityHalvingLayeredCircuit m k` has arity at most `2`. -/
theorem steaneParityHalvingLayeredCircuit_arity (m k : ℕ) :
    ∀ L ∈ steaneParityHalvingLayeredCircuit m k, ∀ g ∈ L, g.arity ≤ 2 :=
  pairDisjointLayeredCircuit_arity _ _

private noncomputable def steaneLogicalProd (m k : ℕ) (b : Bool) : Qubits (m * 7 ^ k) :=
  WithLp.toLp 2 fun u => ∏ i : Fin m, (steaneKet k b).ofLp (BitString.block u i)

private theorem matrix_steanePhaseLayer (m k : ℕ) (y u : Fin (m * 7 ^ k + m * 7 ^ k) → Bool) :
    (Circuit.matrix (pairDisjointLayer1 (M := m * 7 ^ k) fun _ =>
        Gate.controlled (steanePhaseGate k)) : Matrix _ _ ℂ) y u =
      if y = u then
        ∏ r : Fin (m * 7 ^ k),
          if u ⟨r.val, by omega⟩ && u ⟨m * 7 ^ k + r.val, by omega⟩ then
            steanePhaseVal k
          else 1
      else 0 := by
  let N := m * 7 ^ k
  let embs : List (Fin 2 ↪ Fin (N + N)) := (List.finRange N).map (pairEmb N)
  let g0 : PlacedGate 2 :=
    PlacedGate.mk 2 (Gate.controlled (steanePhaseGate k)) (Function.Embedding.refl _)
  have hcirc : (pairDisjointLayer1 (M := N) fun _ => Gate.controlled (steanePhaseGate k)) =
      embs.flatMap (Circuit.mapWires · [g0]) := by
    simp only [pairDisjointLayer1, embs, g0, List.flatMap_map, Circuit.mapWires_cons,
      Circuit.mapWires_nil, PlacedGate.mapWires, Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise fun e e' => ∀ i j, e i ≠ e' j :=
    List.pairwise_map.mpr ((List.nodup_finRange N).imp fun hne i j => pairEmb_disjoint hne i j)
  rw [hcirc, Circuit.matrix_flatMap_mapWires [g0] embs hpair, ite_eq_left (fun q hq => by
    obtain ⟨r, i, hri⟩ := pairEmb_surj N q
    exact absurd hri (hq (pairEmb N r) (List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩) i))]
  have hsingle (r : Fin N) :
      (Circuit.matrix [g0] : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ pairEmb N r) (u ∘ pairEmb N r) =
      if y ∘ pairEmb N r = u ∘ pairEmb N r then
        if u (pairEmb N r 0) && u (pairEmb N r 1) then steanePhaseVal k else 1
      else 0 := by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, g0,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id,
      Gate.controlled_apply, steanePhaseGate_apply, funext_iff, Fin.forall_fin_two,
      Function.comp_apply]
    have hbool (a b c d : Bool) :
        (if a = b then
          if b = true then if c = d then if d = true then steanePhaseVal k else 1 else 0
          else if c = d then 1 else 0
        else 0) =
        if a = b ∧ c = d then if (b && d) = true then steanePhaseVal k else 1 else 0 := by
      cases a <;> cases b <;> cases c <;> cases d <;> simp
    exact hbool _ _ _ _
  by_cases hyu : y = u
  · subst hyu
    rw [ite_eq_left rfl, ← Fin.prod_ofFn, List.ofFn_eq_map]
    dsimp only [embs]
    rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
    rw [Function.comp_apply, hsingle r, ite_eq_left rfl, pairEmb_zero, pairEmb_one]
  · rw [ite_eq_right hyu]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hyu
    obtain ⟨r, i, hri⟩ := pairEmb_surj N q
    refine List.prod_eq_zero (List.mem_map.mpr ⟨pairEmb N r,
      List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩, ?_⟩)
    rw [hsingle r, ite_eq_right fun heq => hq (hri ▸ congrFun heq i)]

private theorem eval_steanePhaseLayer_logicalProd (m k : ℕ) (x : BitString m) (b : Bool) :
    Circuit.eval (pairDisjointLayer1 (M := m * 7 ^ k) fun _ => Gate.controlled (steanePhaseGate k))
        (tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k b)) =
      (if b then Complex.I ^ (BitString.weight x) else 1) •
        tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k b) := by
  let N := m * 7 ^ k
  set x_rep := repeatInput m (7 ^ k) x
  ext y
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  simp only [matrix_steanePhaseLayer, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  dsimp only [tensorInputState, steaneLogicalProd]
  by_cases hyx : y ∘ blockEmb 0 (by omega) = x_rep
  · rw [ite_eq_left hyx]
    let u : BitString N := y ∘ blockEmb N le_rfl
    by_cases hcode : ∀ i : Fin m, BitString.block u i ∈ steaneCode k b
    · have hy_in (r : Fin N) : y ⟨r.val, by omega⟩ = x_rep r := by
        rw [show (⟨r.val, by omega⟩ : Fin (N + N)) = blockEmb (m := N) 0 (by omega) r from
          Fin.ext (by simp [blockEmb_apply_val])]
        exact congrFun hyx r
      have hy_data (r : Fin N) : y ⟨N + r.val, by omega⟩ = u r := by
        rw [show (⟨N + r.val, by omega⟩ : Fin (N + N)) = blockEmb N le_rfl r from
          Fin.ext (by simp [blockEmb_apply_val]; omega)]
        rfl
      rw [Finset.prod_congr rfl (fun r _ => by rw [hy_in r, hy_data r]),
        ← Fintype.prod_equiv (finProdFinEquiv (m := m) (n := 7 ^ k)) _ _ (fun _ => rfl),
        Fintype.prod_prod_type]
      have hblock (i : Fin m) :
          (∏ j : Fin (7 ^ k),
            if x_rep (finProdFinEquiv (i, j)) && u (finProdFinEquiv (i, j)) then
              steanePhaseVal k else 1) =
          if x i then (if b then Complex.I else 1) else 1 := by
        simp only [x_rep, repeatInput, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
        cases x i
        · simp
        · simp only [Bool.true_and, steanePhaseVal]
          exact steane_phase_prod (hcode i)
      cases b
      · simp only [hblock, Bool.false_eq_true, ↓reduceIte, ite_self, Finset.prod_const_one, one_mul]
      · simp only [hblock, ↓reduceIte, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, BitString.weight]
    · push Not at hcode
      obtain ⟨i₀, hi₀⟩ := hcode
      have hzero : ∏ i : Fin m,
          (steaneKet k b).ofLp (BitString.block (y ∘ blockEmb (m * 7 ^ k) le_rfl) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by dsimp only [steaneKet]; exact ite_eq_right hi₀)
      rw [hzero]
      cases b <;> simp
  · rw [ite_eq_right hyx, mul_zero, mul_zero]
    cases b <;> simp

private theorem eval_hadamardLayer_steaneLogicalProd (m k : ℕ) (b : Bool)
    (v : BitString (m * 7 ^ k)) :
    (Circuit.eval (singleLayerCircuit fun _ : Fin (m * 7 ^ k) => Gate.hadamard)
        (steaneLogicalProd m k b)).ofLp v =
      ∏ i : Fin m,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (BitString.block v i) +
            (if b then -1 else 1) * (steaneKet k true).ofLp (BitString.block v i))) := by
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ← singleLayer_eq_matrix]
  simp only [singleLayer_apply, Gate.hadamard_apply, steaneLogicalProd]
  rw [Fintype.sum_equiv (BitString.blocksEquiv (m := m) (k := 7 ^ k)) _
    (fun g => ∏ i : Fin m,
      ((∏ j : Fin (7 ^ k), (if BitString.block v i j && g i j then (-1 : ℂ) else 1)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) * (steaneKet k b).ofLp (g i)))
    (fun u => by
      rw [← Fintype.prod_equiv (finProdFinEquiv (m := m) (n := 7 ^ k)) _ _ (fun _ => rfl),
        Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl),
    ← Fintype.prod_sum (fun (i : Fin m) (u' : BitString (7 ^ k)) =>
      (∏ j : Fin (7 ^ k), (if BitString.block v i j && u' j then (-1 : ℂ) else 1)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) * (steaneKet k b).ofLp u')]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (steaneCode k b))
    (fun u' _ hnot => by simp only [steaneKet, ite_eq_right hnot, mul_zero])]
  exact (Finset.sum_congr rfl fun u' hu' => by
    simp only [steaneKet, ite_eq_left hu']).trans (steane_hadamard_sum k b _)

private theorem pairDisjointLayer2_hadamard_eq_mapWires (N : ℕ) :
    pairDisjointLayer2 (M := N) (fun _ => Gate.hadamard) =
      Circuit.mapWires (blockEmb N le_rfl) (singleLayerCircuit fun _ => Gate.hadamard) := by
  rw [singleLayerCircuit_eq]
  simp only [pairDisjointLayer2, Circuit.mapWires, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, PlacedGate.mapWires]
  congr 1
  ext q
  simp only [pairDataWireEmb, Function.Embedding.trans_apply, wire1_apply, singleWireEmb_apply,
    blockEmb_apply_val]
  omega

private theorem I_pow_even_weight {m : ℕ} (x : BitString m) (hx : Cslib.parity m x = false) :
    Complex.I ^ (BitString.weight x) =
      if decide ((BitString.weight x / 2) % 2 = 1) then (-1 : ℂ) else 1 := by
  have heven : BitString.weight x % 2 = 0 := by
    have hpar : ¬ BitString.weight x % 2 = 1 := decide_eq_false_iff_not.mp hx
    omega
  conv_lhs =>
    rw [show BitString.weight x = 2 * (BitString.weight x / 2) by omega, pow_mul, Complex.I_sq]
  rcases Nat.even_or_odd (BitString.weight x / 2) with h | h
  · rw [h.neg_one_pow, decide_eq_false (by rw [Nat.even_iff.mp h]; decide)]; rfl
  · rw [h.neg_one_pow, decide_eq_true (Nat.odd_iff.mp h)]; rfl

/-- **Exact noiseless output amplitude of transversal Steane Parity Halving**: for every `m`,
concatenation level `k`, input `x : BitString m`, and basis outcome `v`, the output amplitude
vanishes off `v ∘ blockEmb 0 = repeatInput m (7 ^ k) x` and otherwise equals `(1 / √2)` times the
interference of the `b = false` and `I^{weight x}`-weighted `b = true` logical Hadamard branches. -/
theorem eval_steaneParityHalving_apply {m : ℕ} (k : ℕ) (x : BitString m)
    (v : Fin (m * 7 ^ k + m * 7 ^ k) → Bool) :
    (Circuit.eval (steaneParityHalvingLayeredCircuit m k).flatten
        (tensorInputState (repeatInput m (7 ^ k) x) (steaneGHzState m k))).ofLp v =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if v ∘ blockEmb 0 (by omega) = repeatInput m (7 ^ k) x then
          (∏ i : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((steaneKet k false).ofLp (BitString.block (v ∘ blockEmb (m * 7 ^ k) le_rfl) i) +
              (steaneKet k true).ofLp (BitString.block (v ∘ blockEmb (m * 7 ^ k) le_rfl) i))) +
          Complex.I ^ (BitString.weight x) *
          (∏ i : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((steaneKet k false).ofLp (BitString.block (v ∘ blockEmb (m * 7 ^ k) le_rfl) i) +
              (-1) * (steaneKet k true).ofLp (BitString.block (v ∘ blockEmb (m * 7 ^ k) le_rfl) i)))
        else 0) := by
  have hghz : steaneGHzState m k =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (steaneLogicalProd m k false + steaneLogicalProd m k true) := by
    ext u
    simp only [steaneGHzState, steaneLogicalProd, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hhad (b : Bool) :
      Circuit.eval (pairDisjointLayer2 (M := m * 7 ^ k) fun _ => Gate.hadamard)
          (tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k b)) =
        tensorInputState (repeatInput m (7 ^ k) x)
          (Circuit.eval (singleLayerCircuit fun _ => Gate.hadamard) (steaneLogicalProd m k b)) := by
    rw [pairDisjointLayer2_hadamard_eq_mapWires, tensorInputState_eq_embedState,
      Circuit.eval_mapWires_embedState, ← tensorInputState_eq_embedState]
  rw [hghz, tensorInputState_smul, tensorInputState_add]
  simp only [steaneParityHalvingLayeredCircuit, pairDisjointLayeredCircuit, List.flatten_cons,
    List.flatten_nil, List.append_nil, Circuit.eval_append, map_smul, map_add]
  rw [eval_steanePhaseLayer_logicalProd m k x false, eval_steanePhaseLayer_logicalProd m k x true]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, hhad, WithLp.ofLp_smul,
    WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  congr 1
  dsimp only [tensorInputState]
  split_ifs
  · simp [eval_hadamardLayer_steaneLogicalProd]
  · simp

/-- **Exact noiseless output support characterization for transversal Steane Parity Halving**:
for every `m`, concatenation level `k`, and even-weight input `x : BitString m`, every
computational-basis outcome `v` with nonzero amplitude in the output state of
`steaneParityHalvingLayeredCircuit m k` decodes blockwise to a codeword tuple `z : BitString m`
whose parity equals `decide ((BitString.weight x / 2) % 2 = 1)`. -/
theorem ideal_steaneParityHalving_support {m : ℕ} (k : ℕ) (x : BitString m)
    (hx : Cslib.parity m x = false) (v : Fin (m * 7 ^ k + m * 7 ^ k) → Bool)
    (hv : (Circuit.eval (steaneParityHalvingLayeredCircuit m k).flatten
        (tensorInputState (repeatInput m (7 ^ k) x) (steaneGHzState m k))).ofLp v ≠
      0) :
    ∃ z : BitString m,
      Cslib.parity m z = decide ((BitString.weight x / 2) % 2 = 1) ∧
      ∀ i : Fin m, BitString.block (v ∘ blockEmb (m * 7 ^ k) le_rfl) i ∈ steaneCode k (z i) := by
  rw [eval_steaneParityHalving_apply] at hv
  set v_data := v ∘ blockEmb (m * 7 ^ k) le_rfl
  have hvx : v ∘ blockEmb 0 (by omega) = repeatInput m (7 ^ k) x :=
    by_contra fun hne => hv (by simp [hne])
  rw [ite_eq_left hvx] at hv
  have hall (i : Fin m) :
      BitString.block v_data i ∈ steaneCode k false ∨
        BitString.block v_data i ∈ steaneCode k true := by
    by_contra hnot
    push Not at hnot
    have hzero (s : ℂ) :
        ∏ j : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (BitString.block v_data j) +
            s * (steaneKet k true).ofLp (BitString.block v_data j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [steaneKet, hnot.1, hnot.2])
    have hzero1 :
        ∏ j : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (BitString.block v_data j) +
            (steaneKet k true).ofLp (BitString.block v_data j)) = 0 := by
      simpa using hzero 1
    exact hv (by rw [hzero1, hzero (-1)]; simp)
  let z : BitString m := fun i => decide (BitString.block v_data i ∈ steaneCode k true)
  refine ⟨z, ?_, fun i => (mem_steaneCode_iff_eq_decide (hall i) (z i)).mpr rfl⟩
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ)
  have hbranch (b : Bool) :
      (∏ i : Fin m, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((steaneKet k false).ofLp (BitString.block v_data i) +
          (if b then (-1 : ℂ) else 1) * (steaneKet k true).ofLp (BitString.block v_data i))) =
      (if b && Cslib.parity m z then (-1 : ℂ) else 1) * c ^ m := by
    have hterm (i : Fin m) :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (BitString.block v_data i) +
            (if b then (-1 : ℂ) else 1) * (steaneKet k true).ofLp (BitString.block v_data i)) =
        (if b && z i then (-1 : ℂ) else 1) * c := by
      dsimp only [steaneKet, c]
      rw [if_congr (mem_steaneCode_iff_eq_decide (hall i) false) rfl rfl,
        if_congr (mem_steaneCode_iff_eq_decide (hall i) true) rfl rfl]
      change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((if false = z i then _ else 0) +
        (if b then (-1 : ℂ) else 1) * (if true = z i then _ else 0)) = _
      cases b <;> cases z i <;> simp
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    cases b
    · simp
    · simp only [Bool.true_and, prod_sign_eq_parityOn, Cslib.parity]
  have hfalse := hbranch false
  have htrue := hbranch true
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Bool.false_and, Bool.true_and] at hfalse htrue
  rw [hfalse, htrue, I_pow_even_weight x hx] at hv
  have hsum_ne : (1 : ℂ) +
      (if decide ((BitString.weight x / 2) % 2 = 1) then (-1 : ℂ) else 1) *
        (if Cslib.parity m z then (-1 : ℂ) else 1) ≠ 0 :=
    fun h => hv (by linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c ^ m * h)
  by_contra hne
  cases hpar : Cslib.parity m z <;> cases hwt : decide ((BitString.weight x / 2) % 2 = 1) <;>
    simp_all

end Cslib.Quantum
