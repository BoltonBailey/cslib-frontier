/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.ExactLengthVerifier
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomization
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.DerandomizerSize
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.FormulaVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardPSPACE
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# The easy-witness lemma

**The easy-witness lemma** of Impagliazzo, Kabanets and Wigderson
([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2; [MurrayWilliams2018], Lemma 1.1)
(`Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`): if `NEXP ⊆ P/poly`, then every
verifier `V` that runs in time `2 ^ poly(|x|)` on witnesses of an exact length `ℓ x < 2 ^ poly(|x|)`
has easy witnesses: there is a `c` such that every instance `x` with a witness that `V` accepts has
an accepted witness made of the first `ℓ x` bits of the truth table of a De Morgan circuit with at
most `c * (|x| + 1) ^ c` gates.

For verifiers of languages in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`), suppose not. Then
`NEXP ⊆ P/poly` gives `PSPACE ⊆ P/poly`, hence `PSPACE ⊆ MA`
(`PSPACE_subset_MA_of_PSPACE_subset_PPoly`); the instances without easy witnesses give, for
every language in `MA`, circuits of size `C (n + 1) ^ c₀` at infinitely many lengths, for one
exponent `c₀` (`frequently_small_of_hardWitnesses`); and some language in `PSPACE` needs more
than `(n + 1) ^ (c₀ + 1)` gates at all large lengths (`exists_mem_PSPACE_eventually_lt`), which is
a contradiction. A verifier with longer witnesses becomes a verifier for `NE` on the instances `x`
padded to length `(|x| + 1) ^ k`.

For the formulas of a polynomial-time succinct 3-CNF reduction `R` of a problem `H`, the lemma
applied to the verifier of the satisfying truth tables of the formula of `x`
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on the instances
`delimit x`, gives witness circuits of polynomial size
(`Cslib.Complexity.EasyWitness.succinctWitness_of_NEXP_subset_PPoly`), the form that the proof of
`NEXP ⊄ ACC⁰` uses.

## Main results

* `Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`: the easy-witness lemma.
* `Cslib.Complexity.EasyWitness.succinctWitness_of_NEXP_subset_PPoly`: polynomial-size witness
  circuits for succinct formulas.
* `Cslib.Complexity.EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly`: polynomial-size
  witness circuits for arbitrary polynomial-time De Morgan succinct 3-CNF decoders.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version][Williams2014]
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

open Circuits Circuits.Boolean Filter

/-- The easy-witness lemma for the verifiers of languages in `NE`. -/
private theorem easyWitness_NEVerifier
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    (V : NEVerifier) :
    ∃ c : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x → V.verify (x, y) = true →
      ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c₀, hsmall⟩ := frequently_small_of_hardWitnesses hN V hcon
  obtain ⟨K, hKP, hKhard⟩ := exists_mem_PSPACE_eventually_lt (c₀ + 1)
  have hS : ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ PPoly :=
    fun L hL => hN L (EXP_subset_NEXP (PSPACE_subset_EXP hL))
  obtain ⟨C, hC⟩ := hsmall K (PSPACE_subset_MA_of_PSPACE_subset_PPoly hS hKP)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hKhard
  obtain ⟨n, hn, hle⟩ := hC (max N₁ C)
  have hlt := hN₁ n (le_of_max_le_left hn)
  have hpow : (n + 1) ^ (c₀ + 1) = (n + 1) * (n + 1) ^ c₀ := pow_succ' _ _
  nlinarith [Nat.one_le_pow c₀ (n + 1) (Nat.succ_pos n), le_of_max_le_right hn]

/-! ### Verifiers with exponentially long witnesses -/

/-- A polynomial time bound of a verifier is exponential on witnesses of exponential length. -/
private theorem exists_time_le_of_polyTime {ℓ : List Bool → ℕ} {B : ℕ}
    (hℓ : ∀ w, ℓ w + 1 ≤ 2 ^ (B * (w.length + 1))) {T : List Bool × List Bool → ℕ} {C d : ℕ}
    (hT : ∀ a, T a ≤ C * ((encProd encBits encBits a).length + 1) ^ d) :
    ∃ C' k, ∀ w y, y.length = ℓ w → T (w, y) ≤ C' * 2 ^ (k * w.length) := by
  refine ⟨C * 2 ^ (d * (B + 3)), d * (B + 3), fun w y hy => ?_⟩
  have hX : (encProd encBits encBits (w, y)).length + 1 ≤ 2 ^ ((B + 3) * (w.length + 1)) := by
    have hlen : (encProd encBits encBits (w, y)).length = 2 * w.length + 1 + y.length := by enc_len
    have h1 := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_add_left w.length (B * (w.length + 1))))
    have h2 := (hy ▸ hℓ w).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ w.length))
    have h4 : 4 * 2 ^ (B * (w.length + 1) + w.length) ≤ 2 ^ ((B + 3) * (w.length + 1)) :=
      (by rw [pow_add]; ring : 4 * _ = 2 ^ (B * (w.length + 1) + w.length + 2)).trans_le
        (Nat.pow_le_pow_right two_pos (by nlinarith))
    omega
  exact ((hT _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX d))).trans_eq <| by
    rw [← pow_mul, mul_assoc C, ← pow_add]
    congr 2
    ring

/-- Padding a verifier whose witness length and running time are `2 ^ poly(|x|)`: on the words
`delimit x ++ z` with `|z| = (|x| + 1) ^ k` it is a verifier for a language in `NE`. -/
private theorem exists_NEVerifier_padded (V : ExactLengthVerifier) {B k : ℕ}
    (hV : ∀ x y, y.length = V.witnessLen x →
      V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k)) :
    ∃ V' : NEVerifier, ∀ w, isPadded k w = true →
      V'.witnessLen w = V.witnessLen (undelimit w) ∧
        ∀ y, V'.verify (w, y) = V.verify (undelimit w, y) := by
  have hexp (w : List Bool) (hw : isPadded k w = true) :
      2 ^ (B * ((undelimit w).length + 1) ^ k) ≤ 2 ^ (B * (w.length + 1)) := by
    have hz : (dropDelimited w).length = ((undelimit w).length + 1) ^ k := of_decide_eq_true hw
    have := length_undelimit_add_dropDelimited_le w
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
  have hℓ (w : List Bool) : (if isPadded k w = true then V.witnessLen (undelimit w) else 0) + 1 ≤
      2 ^ (B * (w.length + 1)) := by
    split_ifs with hw
    · have := hV (undelimit w) (List.replicate (V.witnessLen (undelimit w)) false) (by simp)
      have := hexp w hw
      omega
    · exact Nat.one_le_two_pow
  have hℓp : ComputableInPolyTime
      (fun w => if isPadded k w = true then V.witnessLen (undelimit w) else 0) encBits encNat := by
    have h1 := V.witnessLen_polyTime
    have h2 := computableInPolyTime_isPadded k
    polytime
  obtain ⟨dg, _, hdg⟩ := (show ComputableInPolyTime
    (fun q : List Bool × List Bool => (undelimit q.1, q.2))
    (encProd encBits encBits) (encProd encBits encBits) by polytime).exists_degree
  obtain ⟨dc, _, hdc⟩ :=
    ((computableInPolyTime_isPadded k).comp (.fst encBits encBits)).exists_degree
  obtain ⟨df, _, hdf⟩ := (show ComputableInPolyTime (fun _ : List Bool × List Bool => false)
    (encProd encBits encBits) encBool by polytime).exists_degree
  have hO := hdc.inO.ite (V.verify_computableInO.comp hdg.inO) hdf.inO
  -- the polynomial part of the running time
  obtain ⟨C₁, k₁, h₁⟩ := exists_time_le_of_polyTime hℓ
    (T := fun q => ((encProd encBits encBits q).length + 1) ^ dc +
      (((encProd encBits encBits q).length + 1) ^ dg +
        ((encProd encBits encBits q).length + 1) ^ df)) (C := 3) (d := dc + dg + df) fun a => by
    have h (e : ℕ) (he : e ≤ dc + dg + df) :=
      Nat.pow_le_pow_right (Nat.succ_pos (encProd encBits encBits a).length) he
    linarith [h dc (by omega), h dg (by omega), h df (by omega)]
  refine ⟨⟨⟨_, _, _, _, hℓp, hO⟩, ⟨B, hℓ⟩, C₁ + 2 ^ B, k₁ + B, fun w y hy => ?_⟩,
    fun w hw => by simp [hw]⟩
  have h1 := h₁ w y hy
  have h2 : (if isPadded k w = true then V.time (undelimit w, y) else 0) ≤
      2 ^ (B * (w.length + 1)) := by
    split_ifs with hw
    · linarith [hV (undelimit w) y (by simpa [hw] using hy), hexp w hw]
    · exact Nat.zero_le _
  have h4 : C₁ * 2 ^ (k₁ * w.length) ≤ C₁ * 2 ^ ((k₁ + B) * w.length) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega)))
  have h5 : 2 ^ (B * (w.length + 1)) ≤ 2 ^ B * 2 ^ ((k₁ + B) * w.length) :=
    (Nat.pow_le_pow_right two_pos (by nlinarith)).trans_eq (pow_add 2 _ _)
  have := add_mul C₁ (2 ^ B) (2 ^ ((k₁ + B) * w.length))
  simp only [Function.comp_apply] at h1 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- **The easy-witness lemma** ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2;
[MurrayWilliams2018], Lemma 1.1). If `NEXP ⊆ P/poly`, then for every verifier `V` with witnesses of
length `ℓ x` and with `ℓ x` and its running time below `2 ^ poly(|x|)`, there is a `c` such that
every `x` with a witness `y` that `V` accepts has an accepted witness made of the first `ℓ x` bits
of the truth table of a Boolean function on `⌈log₂ (ℓ x)⌉` inputs with at most
`c * (|x| + 1) ^ c` gates.

* [Williams2014], Theorem 5.2, which it takes from [ImpagliazzoKabanetsWigderson2002], states that
  every language in `NEXP` has universal witness circuits of polynomial size: for every correct
  exponential-time verifier there is a `c` bounding the circuit size for each instance.
* [MurrayWilliams2018], Lemma 1.1, states the lemma for verifiers of problems in `NTIME[2 ^ n]`
  under circuits of size `s(n)`, with a bound `s(s(n ^ k) ^ k) ^ k` whose `k` is the same for all
  verifiers. Here the hypothesis is `NEXP ⊆ P/poly`, the case of polynomial `s`, and `c` depends
  on `V`.
* [ImpagliazzoKabanetsWigderson2002], Theorem 31 (authors' version of May 22, 2002), gives under
  `NEXP ⊆ P/poly` a witness circuit of size at most `n ^ d` for every sufficiently large accepted
  instance of length `n`, with `d` depending on the language.
* A verifier (`Cslib.Complexity.EasyWitness.ExactLengthVerifier`) is a function of the instance and
  a witness of length exactly `ℓ x`, with `ℓ` computable in polynomial time into binary, computed on
  multi-tape machines. Definition 2.2 of [MurrayWilliams2018] instead lets witnesses have any
  length `O(t(n))`.
* Circuits are De Morgan circuits (`Cslib.Circuits.Boolean.signature`), measured by their number
  of gates. A witness circuit is a Boolean function whose truth table, in the order of
  `MCSP.truthTable` (input `j` is bit `j` of the position, least significant first) and cut to
  `ℓ x` bits, is an accepted witness. -/
theorem easyWitness_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    (V : ExactLengthVerifier)
    (hV : ∃ B k : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x →
      V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k)) :
    ∃ c : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x → V.verify (x, y) = true →
      ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true := by
  obtain ⟨B, k, hV⟩ := hV
  obtain ⟨V', hV'⟩ := exists_NEVerifier_padded V hV
  obtain ⟨c, hc⟩ := easyWitness_NEVerifier hN V'
  refine ⟨max (c * 3 ^ c) ((k + 1) * c), fun x y hy hVy => ?_⟩
  set w := delimit x ++ List.replicate ((x.length + 1) ^ k) false
  have hok : isPadded k w = true := decide_eq_true (by
    simp [w, dropDelimited_delimit_append, undelimit_delimit_append])
  have hlenw : w.length + 1 ≤ 3 * (x.length + 1) ^ (k + 1) := by
    have hwl : w.length = 2 * x.length + 1 + (x.length + 1) ^ k := by enc_len [w]
    have h1 : x.length + 1 ≤ (x.length + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    have h2 : (x.length + 1) ^ k ≤ (x.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ k)
    omega
  obtain ⟨hℓ, hv⟩ := hV' w hok
  simp only [w, undelimit_delimit_append] at hℓ hv
  obtain ⟨f, hf, hfV⟩ := hc w y (hℓ ▸ hy) (hv y ▸ hVy)
  rw [← hℓ]
  refine ⟨f, hf.trans ?_, by rwa [hv] at hfV⟩
  exact ((Nat.mul_le_mul_left c ((Nat.pow_le_pow_left hlenw c).trans_eq
    (by rw [Nat.mul_pow, ← pow_mul]))).trans_eq (mul_assoc _ _ _).symm).trans
    (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

/-! ### Succinct formulas -/

/-- **Polynomial-size witness circuits for succinct formulas from `NEXP ⊆ P/poly`**, a
consequence of the easy-witness lemma (`easyWitness_of_NEXP_subset_PPoly`): if `NEXP ⊆ P/poly`,
then for every polynomial-time succinct 3-CNF reduction `R` of a problem `H` there is a `c` such
that the formula of every `x ∈ H` is satisfied by the assignment, with variables read in binary, of
a De Morgan circuit with at most `c * (|x| + 1) ^ c` gates. This is the easy-witness lemma for the
verifier of the satisfying truth tables of the formulas
(`CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on the instances `delimit x`; the
tables of `x` have linearly many input bits, so that verifier is a verifier for `NE`. -/
theorem succinctWitness_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H) :
    ∃ c : ℕ, ∀ x ∈ H, ∃ C : Circuit signature (R.variableBits x) 1,
      C.size ≤ c * (x.length + 1) ^ c ∧
      (R.formula x).eval (fun v => C.eval interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true := by
  have hok : ComputableInPolyTime (fun _ : List Bool => true) encBits encBool := by polytime
  -- the verifier of the formulas of `undelimit w` is a verifier for `NE`
  have hlen (w : List Bool) :
      R.tableLen (fun _ => true) w + 1 ≤ 2 ^ ((7 + R.slack) * (w.length + 1)) := by
    have hb : R.tableBits (undelimit w) ≤ (6 + R.slack) * (w.length + 1) :=
      (R.tableBits_le_mul _).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (length_undelimit_le w) 1))
    simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, ↓reduceIte]
    have h1 : 2 ^ R.tableBits (undelimit w) + 1 ≤ 2 ^ ((6 + R.slack) * (w.length + 1) + 1) := by
      rw [pow_succ]
      linarith [Nat.pow_le_pow_right two_pos hb,
        Nat.one_le_two_pow (n := (6 + R.slack) * (w.length + 1))]
    exact h1.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  obtain ⟨T, S, hTp, -, hO⟩ := (R.computableInPolyTime_tableVerifier hok).exists_computableInO
  obtain ⟨CT, dT, hTle⟩ := hTp.exists_le
  obtain ⟨c, hc⟩ := easyWitness_NEVerifier hN
    ⟨⟨R.tableLen (fun _ => true), R.tableVerifier (fun _ => true), T, S,
      R.computableInPolyTime_tableLen hok, hO⟩, ⟨7 + R.slack, hlen⟩,
      exists_time_le_of_polyTime hlen hTle⟩
  refine ⟨max (c * 2 ^ c + 2) c, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = delimit x := ⟨_, rfl⟩
  have hw1 : undelimit w = x := by rw [hw, undelimit_delimit]
  have hlenw : w.length + 1 = 2 * (x.length + 1) := by enc_len [hw]
  subst hw1
  obtain ⟨T₁, hT₁, hTV₁⟩ := R.exists_tableVerifier_eq_true (ok := fun _ => true) (w := w) rfl hx
  obtain ⟨f, hfc, hfV⟩ := hc w T₁ hT₁ hTV₁
  obtain ⟨C, hCs, hCsat⟩ := R.exists_circuit_of_tableVerifier (ok := fun _ => true) rfl hfV
  refine ⟨C, hCs.trans ?_, hCsat⟩
  set m := (undelimit w).length
  have h1 : complexity interpretation (single f) + 2 ≤ (c * 2 ^ c + 2) * (m + 1) ^ c := by
    rw [hlenw, Nat.mul_pow] at hfc
    nlinarith [Nat.one_le_pow c (m + 1) (Nat.succ_pos m)]
  exact h1.trans (Nat.mul_le_mul (le_max_left _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

/-- **Polynomial-size witness circuits for De Morgan succinct 3-CNF decoders from
`NEXP ⊆ P/poly`** ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2).
If `NEXP ⊆ P/poly`, then for every polynomial-time uniform De Morgan succinct 3-CNF decoder
family `D : ∀ x, Circuit signature (q x) (3 * (r x + 1))` (with `q` and `r` computable in
polynomial time in unary), there is a constant `c` such that every satisfiable instance
`SuccinctVerifier.toCNF (D x)` admits a satisfying assignment of De Morgan circuit complexity at
most `c * (|x| + 1) ^ c`. -/
theorem succinctDecoderWitness_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    {q r : List Bool → ℕ}
    (D : ∀ x, Circuit signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ∃ c : ℕ, ∀ x, (SuccinctVerifier.toCNF (D x)).Satisfiable →
      ∃ f : BooleanFunction (r x),
        (SuccinctVerifier.toCNF (D x)).eval f = true ∧
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c := by
  let m (x : List Bool) : ℕ := max (r x) (q x)
  let cl (u : (List Bool × List Bool) × ℕ) : Logic.PL.Clause ℕ :=
    AlgorithmsToLowerBounds.clauseOfOutputs (r u.1.1)
      (evalCircuitOutputs (D u.1.1).code (BitString.lowBits (q u.1.1) u.2))
  let verify (p : List Bool × List Bool) : Bool :=
    (List.range p.2.length).all fun ci =>
      !decide (ci < 2 ^ q p.1) || (cl (p, ci)).eval fun v => p.2.getD v false
  have hverify_pt : ComputableInPolyTime verify (encProd encBits encBits) encBool := by
    let encU := encProd (encProd encBits encBits) encUnary
    have hclauseOK : ComputableInPolyTime
        (fun u : (List Bool × List Bool) × ℕ => (cl u).eval fun v => u.1.2.getD v false)
        encU encBool :=
      Logic.PL.Clause.computableInPolyTime_eval
        (AlgorithmsToLowerBounds.computableInPolyTime_clauseOfOutputs (by polytime)
          (ComputableInPolyTime.bitsToList.comp
            (computableInPolyTime_evalCircuitOutputs (by polytime)
              (ComputableInPolyTime.bitsLow (by polytime)
                (ComputableInPolyTime.unary_to_binary.comp (by polytime))))))
        (ComputableInPolyTime.listGetD_binary false (by polytime) (by polytime))
    have hlt := ComputableInPolyTime.unary_lt_two_pow' (encIn := encU)
      (by polytime : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.2) _ _)
      (by polytime : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => q u.1.1) _ _)
    exact (ComputableInPolyTime.allWithInput (by polytime) (by polytime)).of_enc_eq fun _ => rfl
  have hm_pt : ComputableInPolyTime m encBits encUnary := by polytime [m]
  obtain ⟨dV, _, hdV⟩ := hverify_pt.exists_degree
  obtain ⟨Cm, dm, hCm⟩ := hm_pt.polyBounded.exists_le
  let V : ExactLengthVerifier :=
    ⟨fun x => 2 ^ m x, verify, fun p => ((encProd encBits encBits p).length + 1) ^ dV,
      fun p => ((encProd encBits encBits p).length + 1) ^ dV,
      ComputableInPolyTime.binary_two_pow.comp hm_pt, hdV.inO⟩
  have hV_bd : ∃ B k : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x →
      V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k) := by
    refine ⟨(dV + 2) * (Cm + 4), max dm 1, fun x y hy => ?_⟩
    dsimp only [V] at hy ⊢
    have hmx' : m x + x.length + 3 ≤ (Cm + 4) * (x.length + 1) ^ max dm 1 := by
      have hmx : m x ≤ Cm * (x.length + 1) ^ dm := by simpa only [encBits_apply] using hCm x
      nlinarith [Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left dm 1),
        Nat.le_self_pow (by omega : max dm 1 ≠ 0) (x.length + 1)]
    have hlen : (encProd encBits encBits (x, y)).length = 2 * x.length + 1 + y.length := by enc_len
    have hp : (encProd encBits encBits (x, y)).length + 1 ≤ 2 ^ (m x + x.length + 3) := by
      linarith [Nat.lt_two_pow_self (n := x.length), pow_add 2 (m x + x.length) 3,
        Nat.two_pow_pos (m x + x.length),
        Nat.pow_le_pow_right two_pos (Nat.le_add_right (m x) x.length),
        Nat.pow_le_pow_right two_pos (Nat.le_add_left x.length (m x))]
    set E := (dV + 1) * (m x + x.length + 3) with hE
    have htime : ((encProd encBits encBits (x, y)).length + 1) ^ dV ≤ 2 ^ E :=
      ((Nat.pow_le_pow_left hp dV).trans_eq (by rw [← pow_mul, mul_comm])).trans
        (Nat.pow_le_pow_right two_pos (by nlinarith))
    exact (show _ < 2 ^ (E + 2) by
      linarith [Nat.two_pow_pos E, pow_add 2 E 2,
        Nat.pow_le_pow_right two_pos (show m x ≤ E by nlinarith)]).trans_le
      (Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (dV + 2) hmx']))
  have hverify_iff (x T : List Bool) (hT : T.length = 2 ^ m x) :
      verify (x, T) = true ↔
        (SuccinctVerifier.toCNF (D x)).eval
          (fun y => T.getD (BitString.equivFin (r x) y : ℕ) false) = true := by
    rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
    simp only [verify, cl, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    refine ⟨fun hall idx => ?_, fun hall ci _ => (lt_or_ge ci (2 ^ q x)).elim (fun hci =>
      Or.inr <| by
        rw [BitString.lowBits_eq_ofFn_equivFin_symm (q x) ⟨ci, hci⟩,
          AlgorithmsToLowerBounds.eval_clauseOfOutputs]
        exact hall _) Or.inl⟩
    have h1 := (hall _ ((BitString.equivFin (q x) idx).isLt.trans_le
      (hT ▸ Nat.pow_le_pow_right two_pos (le_max_right (r x) (q x))))).resolve_left (by omega)
    rwa [BitString.lowBits_eq_ofFn_equivFin_symm (q x) (BitString.equivFin (q x) idx),
      Equiv.symm_apply_apply, AlgorithmsToLowerBounds.eval_clauseOfOutputs] at h1
  have hget_tt (x : List Bool) (g : BooleanFunction (m x)) (y : BitString (r x)) :
      (List.ofFn (MCSP.truthTable (m x) g)).getD (BitString.equivFin (r x) y : ℕ) false =
        g (substitute (padInputs (r x) (m x)) y) := by
    have hlt : (BitString.equivFin (r x) y : ℕ) < 2 ^ m x :=
      (BitString.equivFin (r x) y).isLt.trans_le (Nat.pow_le_pow_right two_pos (le_max_left _ _))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      MCSP.truthTable_apply]
    refine congrArg g (funext fun i => ?_)
    simp only [BitString.equivFin_symm_apply, substitute, padInputs]
    split_ifs with hi
    · exact BitString.testBit_equivFin y ⟨i.val, hi⟩
    · exact Nat.testBit_lt_two_pow
        ((BitString.equivFin (r x) y).isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨c, hc⟩ := easyWitness_of_NEXP_subset_PPoly hN V hV_bd
  refine ⟨c + 2, fun x ⟨a, ha⟩ => ?_⟩
  let a' : BooleanFunction (m x) := fun u => a fun i => u (Fin.castLE (le_max_left (r x) (q x)) i)
  obtain ⟨f₀, hf₀_comp, hf₀_ver⟩ := hc x (List.ofFn (MCSP.truthTable (m x) a')) List.length_ofFn <|
    (hverify_iff x _ List.length_ofFn).mpr <| by
      simpa only [hget_tt, a', substitute, padInputs, Fin.val_castLE, Fin.is_lt, ↓reduceDIte,
        Sum.elim_inl, Fin.eta] using ha
  have hclog : Nat.clog 2 (V.witnessLen x) = m x := Nat.clog_pow 2 (m x) one_lt_two
  generalize Nat.clog 2 (V.witnessLen x) = m' at f₀ hf₀_comp hf₀_ver hclog
  subst hclog
  rw [List.take_of_length_le (by simp [V])] at hf₀_ver
  refine ⟨fun y => f₀ (substitute (padInputs (r x) (m x)) y),
    by simpa only [hget_tt] using (hverify_iff x _ List.length_ofFn).mp hf₀_ver,
    (complexity_substitute_le (padInputs (r x) (m x)) f₀).trans ?_⟩
  nlinarith [Nat.one_le_pow c (x.length + 1) (Nat.succ_pos _),
    Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_add_right c 2)]

end Cslib.Complexity.EasyWitness
