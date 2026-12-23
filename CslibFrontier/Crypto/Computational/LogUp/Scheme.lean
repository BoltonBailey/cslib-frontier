/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.LogUp
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Explicit-input word algorithms and identity-check reductions after Bayer-Groth and LogUp

This module formalizes the **explicit-input, uncommitted, non-succinct, single-column prime-field**
multiset-product and logarithmic-derivative identity-check steps, with binary-encoded word
instances, deterministic polynomial-time field arithmetic (`ComputableInPolyTime`), plain-model
interactive check reductions (`Cslib.Interactive.Reduction`), and compiled function-oracle
verifiers (`Cslib.Probability.FunctionOracleComp`) building directly on
`Cslib.Crypto.Protocols.LogUp`.

It **falls short of Haböck's LogUp polynomial IOP** ([Habock2022], IACR ePrint 2022/1530) and
**falls short of Bayer and Groth's committed grand-product argument** (EUROCRYPT 2012): full
committed PIOP / succinct argument constructions and security remain open.

1. **Explicit-input multiset-product identity-check step after Bayer-Groth (`GrandProdInstance`,
   `grandProdEvalWord`, `grandProdCheckWord`, `grandProdExplicitCheckReduction`,
   `grandProdExplicitWordVerifier`):** tests multiset equality of two explicit binary residue lists
   `left, right` modulo a binary modulus `modulus` by drawing a scalar challenge `γ` and comparing
   `∏ (γ + x) mod q` directly in the clear (zero prover messages and zero prover queries).
2. **Explicit-input logarithmic-derivative identity-check step after Haböck (`LogUpInstance`,
   `logUpMultsWord`, `logUpWitnessEvalWord`, `logUpTableEvalWord`,
   `logUpExplicitCheckReduction`, `logUpExplicitWordVerifier`,
   `logUpExplicitHonestWordProver`):** given explicit public columns `witness` and `table`, the
   prover sends binary multiplicities `m` for a deduplicated table `table` (`table.Nodup` mod `q`,
   `witness.length < q`, `∀ j, m[j] < q`), and the verifier draws a challenge `β`, rejects poles
   `(β + x) % q = 0`, and evaluates both full logarithmic-derivative sums
   `∑ (β + f_i)⁻¹ = ∑ m_j (β + t_j)⁻¹ (mod q)` directly via `BinaryGcd.modInv`.

Completeness and soundness theorems for these explicit-input checks, lazy-ROM Fiat-Shamir
identity-check bounds, `IP` membership on explicit-list prime-modulus promise domains, and boundary
refutations live in `CslibFrontier.Crypto.Computational.LogUp.Security`.

## Scope

Carrying forward the standalone univariate scope of `CslibFrontier.Crypto.Protocols.LogUp`:

* Both `GrandProdInstance` (`left`, `right`) and `LogUpInstance` (`witness`, `table`) hand the
  full columns to the verifier in the clear (`OracleSpec.empty`, `witness := Unit`): polynomial
  commitment schemes, PIOP/polynomial oracles, hiding/zero-knowledge blinding, and succinct
  verification are out of scope (`logUpNodupCheckWord` checks table distinctness quadratically and
  the verifier evaluates both full rational sums directly).
* `grandProdExplicitCheckSpec F = [.verifier F]` has zero prover messages and
  `grandProdExplicitWordVerifier` makes zero prover queries.
* `logUpExplicitCheckSpec q` carries only a pre-challenge multiplicity vector `m : List ℕ` (which
  `logUpMultsWord` already computes in deterministic polynomial time directly from the verifier's
  own public input `LogUpInstance`); post-`β` helper/reciprocal polynomials and multivariate
  sumcheck over the boolean hypercube (cf. `Cslib.Interactive.Sumcheck`) are out of scope.
* Single-column prime fields `ZMod q` only: extension fields are out of scope; for algebraic
  multi-column batching and subtable decomposition see
  `CslibFrontier.Crypto.Protocols.LogUp.BatchedAndSubtable`.
* `grandProdExplicitCheckReduction` checks existence of *some* permutation (`Multiset.ofList`
  equality), not PLONK's prescribed wiring permutation; `logUpExplicitCheckCond` enforces explicit
  pole avoidance and characteristic guards `f.length < q` and `∀ j, m[j] < q`.
* No primary-source `register_result` entry is claimed.

## Main definitions

* `Cslib.Crypto.LogUp.GrandProdInstance`, `Cslib.Crypto.LogUp.PrimeGrandProdInstance`,
  `Cslib.Crypto.LogUp.encGrandProdInstance`, `Cslib.Crypto.LogUp.encPrimeGrandProdInstance`:
  binary-encoded explicit-input grand-product instances and prime-modulus promise domain.
* `Cslib.Crypto.LogUp.LogUpInstance`, `Cslib.Crypto.LogUp.PrimeLogUpInstance`,
  `Cslib.Crypto.LogUp.encLogUpInstance`, `Cslib.Crypto.LogUp.encPrimeLogUpInstance`:
  binary-encoded explicit-input LogUp instances and prime-modulus promise domain.
* `Cslib.Crypto.LogUp.grandProdCheckWord`, `Cslib.Crypto.LogUp.logUpWellFormedWord`,
  `Cslib.Crypto.LogUp.logUpMultsWord`, `Cslib.Crypto.LogUp.logUpFracCheckWord`:
  deterministic word-level modular evaluators and checkers.
* `Cslib.Crypto.LogUp.grandProdExplicitCheckReduction`,
  `Cslib.Crypto.LogUp.logUpExplicitCheckCond`, `Cslib.Crypto.LogUp.logUpExplicitCheckReduction`:
  plain-model explicit-input identity-check reductions and verification predicate.
* `Cslib.Crypto.LogUp.grandProdExplicitWordVerifier`,
  `Cslib.Crypto.LogUp.logUpExplicitWordVerifier`,
  `Cslib.Crypto.LogUp.logUpExplicitHonestWordProver`: compiled function-oracle explicit-input
  check verifiers and honest multiplicity prover.

## Main results

* `Cslib.Crypto.LogUp.grandProdCheckWord_iff`, `Cslib.Crypto.LogUp.logUpWellFormedWord_iff`,
  `Cslib.Crypto.LogUp.logUpFracCheckWord_iff`: exact `ZMod` bridges for the word checkers.
* `Cslib.Crypto.LogUp.computableInPolyTime_grandProdCheckWord`,
  `Cslib.Crypto.LogUp.computableInPolyTime_logUpWellFormedWord`,
  `Cslib.Crypto.LogUp.computableInPolyTime_logUpMultsWord`,
  `Cslib.Crypto.LogUp.computableInPolyTime_logUpFracCheckWord`: binary polynomial-time
  certificates for the deterministic word algorithms.
* `Cslib.Crypto.LogUp.isOraclePPTOn_grandProdExplicitWordVerifier`,
  `Cslib.Crypto.LogUp.isOraclePPTOn_grandProdExplicitWordVerifier_default`,
  `Cslib.Crypto.LogUp.isOraclePPTOn_logUpExplicitWordVerifier`,
  `Cslib.Crypto.LogUp.isOraclePPTOn_logUpExplicitWordVerifier_default`: strict oracle-PPT
  certificates for the explicit-input word verifiers.
-/

public section

open Cslib.BitString Cslib.Complexity Cslib.Interactive Cslib.ProbComp Cslib.Probability
  Cslib.Crypto.Protocols.LogUp Turing.MultiTapeTM
open Cslib.Interactive.Spec
open scoped BigOperators ENNReal

namespace Cslib.Crypto.LogUp

/-! ### Instances and binary encodings -/

/-- Binary-encoded explicit-input instance for an uncommitted multiset-product equality check over
`ZMod modulus` (both columns are passed to the verifier in the clear). -/
structure GrandProdInstance where
  /-- Binary field modulus `q`. -/
  modulus : ℕ
  /-- Left multiset column represented as natural-number residues modulo `q`. -/
  left : List ℕ
  /-- Right multiset column represented as natural-number residues modulo `q`. -/
  right : List ℕ
  deriving DecidableEq, Repr

/-- Framed binary encoding of a list of binary natural numbers (`encList encNat`). -/
abbrev encNatList : List ℕ ↪ List Bool :=
  encList encNat

/-- Binary tuple encoding for `GrandProdInstance`. -/
enc_structure encGrandProdInstance : GrandProdInstance where
  modulus : encNat,
  left : encNatList,
  right : encNatList

/-- Promise domain of prime-modulus `GrandProdInstance` inputs. -/
@[expose] def PrimeGrandProdInstance : Type :=
  {inst : GrandProdInstance // Nat.Prime inst.modulus}

/-- Injective bit-word encoding of `PrimeGrandProdInstance`. -/
@[expose] def encPrimeGrandProdInstance : PrimeGrandProdInstance ↪ List Bool :=
  ⟨fun a => encGrandProdInstance a.val,
    fun _ _ h => Subtype.ext (encGrandProdInstance.injective h)⟩

/-- Validity predicate for `GrandProdInstance`: `1 < modulus` and the two columns represent
equal multisets over `ZMod modulus`. -/
@[expose] def GrandProdInstance.Valid (inst : GrandProdInstance) : Prop :=
  1 < inst.modulus ∧
    Multiset.ofList (inst.left.map (Nat.cast : ℕ → ZMod inst.modulus)) =
      Multiset.ofList (inst.right.map (Nat.cast : ℕ → ZMod inst.modulus))

/-- Binary-encoded explicit-input instance for an uncommitted single-column prime-field
logarithmic-derivative lookup check (`witness ⊆ table` in `ZMod modulus`, both given in the clear).
-/
structure LogUpInstance where
  /-- Binary field modulus `q`. -/
  modulus : ℕ
  /-- Witness column elements as natural-number residues modulo `q`. -/
  witness : List ℕ
  /-- Lookup table entries as natural-number residues modulo `q`. -/
  table : List ℕ
  deriving DecidableEq, Repr

/-- Binary tuple encoding for `LogUpInstance`. -/
enc_structure encLogUpInstance : LogUpInstance where
  modulus : encNat,
  witness : encNatList,
  table : encNatList

/-- Promise domain of prime-modulus `LogUpInstance` inputs. -/
@[expose] def PrimeLogUpInstance : Type :=
  {inst : LogUpInstance // Nat.Prime inst.modulus}

/-- Injective bit-word encoding of `PrimeLogUpInstance`. -/
@[expose] def encPrimeLogUpInstance : PrimeLogUpInstance ↪ List Bool :=
  ⟨fun a => encLogUpInstance a.val,
    fun _ _ h => Subtype.ext (encLogUpInstance.injective h)⟩

/-- Decidable structural pre-conditions checked directly by the LogUp verifier: `1 < modulus`,
deduplicated table modulo `modulus`, and `witness.length < modulus`. -/
@[expose] def LogUpInstance.WellFormed (inst : LogUpInstance) : Prop :=
  1 < inst.modulus ∧
    (inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).Nodup ∧
    inst.witness.length < inst.modulus

/-- Full validity predicate for `LogUpInstance`: well-formedness plus lookup containment of every
witness residue modulo `modulus` inside the table residues. -/
@[expose] def LogUpInstance.Valid (inst : LogUpInstance) : Prop :=
  inst.WellFormed ∧
    ∀ x ∈ inst.witness, (x : ZMod inst.modulus) ∈ inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)

/-! ### Word-level modular evaluators -/

/-- Default fair-coin bit width `2 * q.size + 64` for sampling a scalar modulo `q`, giving
approximation error at most `1 / (q * 2 ^ 64)` whenever `0 < q`. -/
@[expose] def defaultCoinWidth (q : ℕ) : ℕ :=
  2 * q.size + 64

/-- Fold step for modular grand-product evaluation, keeping accumulator bounded by `p.1`. -/
private def grandProdStep (p : ℕ × ℕ) (acc x : ℕ) : ℕ :=
  if p.1 = 0 then 0 else (acc * (p.2 + x)) % p.1

/-- Modular grand-product evaluator `∏_{x ∈ xs} (γ + x) mod q` (`0` when `q = 0`). -/
@[expose] def grandProdEvalWord (q γ : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => if q = 0 then 0 else (acc * (γ + x)) % q) (if q = 0 then 0 else 1 % q)

/-- Verifier equality test for two modular grand products with `1 < q`. -/
@[expose] def grandProdCheckWord (q γ : ℕ) (left right : List ℕ) : Bool :=
  decide (1 < q) && decide (grandProdEvalWord q γ left = grandProdEvalWord q γ right)

/-- Check pairwise distinctness of table residues modulo `q`. -/
@[expose] def logUpNodupCheckWord (q : ℕ) (t : List ℕ) : Bool :=
  if q = 0 then false
  else
    let mods := t.map (· % q)
    mods.all fun x => decide (mods.count x = 1)

/-- Executable structural pre-condition check for `LogUpInstance`. -/
@[expose] def logUpWellFormedWord (inst : LogUpInstance) : Bool :=
  decide (1 < inst.modulus) &&
    logUpNodupCheckWord inst.modulus inst.table &&
    decide (inst.witness.length < inst.modulus)

/-- Honest multiplicity vector computing, for each `y ∈ t`, the number of occurrences of `y % q`
in `f.map (· % q)`. -/
@[expose] def logUpMultsWord (q : ℕ) (f t : List ℕ) : List ℕ :=
  if q = 0 then []
  else
    let fm := f.map (· % q)
    t.map fun y => fm.count (y % q)

/-- Tight bit-length budget `t.length * (2 * q.size + 1)` for a framed multiplicity list
`encList encNat m` whose `t.length` entries are `< q`. -/
@[expose] def multListLimit (q : ℕ) (t : List ℕ) : ℕ :=
  t.length * (2 * q.size + 1)

/-- Total polynomial-time decoder for a prover's framed binary multiplicity list. -/
@[expose] def decodeMultsWord (raw : List Bool) : List ℕ :=
  (Decoder.list Decoder.nat).decode raw

/-- Admissibility check on decoded prover multiplicities: matching length and entries `< q`. -/
@[expose] def logUpMultsAdmissibleWord (q : ℕ) (t m : List ℕ) : Bool :=
  decide (m.length = t.length) && m.all fun c => decide (c < q)

/-- Check that `β + x ≢ 0 [MOD q]` for every `x ∈ xs` (pole avoidance). -/
@[expose] def logUpPoleFreeWord (q β : ℕ) (xs : List ℕ) : Bool :=
  if q = 0 then false else xs.all fun x => decide ((β + x) % q ≠ 0)

/-- Fold step for `logUpWitnessEvalWord`. -/
private def logUpWitnessStep (p : ℕ × ℕ) (acc x : ℕ) : ℕ :=
  if p.1 = 0 then 0 else (acc + BinaryGcd.modInv ((p.2 + x) % p.1) p.1) % p.1

/-- Word-level LogUp witness rational sum `∑_{x ∈ f} ((β + x) % q)⁻¹ mod q` computed using
extended-Euclidean modular inversion `BinaryGcd.modInv`. -/
@[expose] def logUpWitnessEvalWord (q β : ℕ) (f : List ℕ) : ℕ :=
  f.foldl (fun acc x => if q = 0 then 0 else (acc + BinaryGcd.modInv ((β + x) % q) q) % q) 0

/-- Fold step for `logUpTableEvalWord`. -/
private def logUpTableStep (p : ℕ × ℕ) (acc : ℕ) (ym : ℕ × ℕ) : ℕ :=
  if p.1 = 0 then 0 else (acc + ym.2 * BinaryGcd.modInv ((p.2 + ym.1) % p.1) p.1) % p.1

/-- Word-level LogUp table rational sum `∑_j m_j * ((β + t_j) % q)⁻¹ mod q` computed using
extended-Euclidean modular inversion `BinaryGcd.modInv`. -/
@[expose] def logUpTableEvalWord (q β : ℕ) (t m : List ℕ) : ℕ :=
  (t.zip m).foldl
    (fun acc ym => if q = 0 then 0 else (acc + ym.2 * BinaryGcd.modInv ((β + ym.1) % q) q) % q) 0

/-- Full pole-free fractional-equality check on decoded multiplicities `m`. -/
@[expose] def logUpFracCheckWord (q β : ℕ) (f t m : List ℕ) : Bool :=
  logUpPoleFreeWord q β f && logUpPoleFreeWord q β t &&
    decide (logUpWitnessEvalWord q β f = logUpTableEvalWord q β t m)

/-! ### Exact modular algebra and `ZMod` bridges -/

private theorem grandProdEvalWord_foldl_eq {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) (acc : ℕ) :
    ((xs.foldl (grandProdStep (q, γ)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) * (xs.map fun x : ℕ => (γ : ZMod q) + x).prod := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ih (grandProdStep (q, γ) acc x)]
    simp only [grandProdStep, hq.ne', ↓reduceIte]
    push_cast [ZMod.natCast_mod]
    ring

private theorem grandProdEvalWord_foldl_lt {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) (acc : ℕ)
    (hacc : acc < q) :
    xs.foldl (grandProdStep (q, γ)) acc < q := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    simp only [grandProdStep, hq.ne', ↓reduceIte]
    exact Nat.mod_lt _ hq

private theorem grandProdEvalWord_lt {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) :
    grandProdEvalWord q γ xs < q :=
  grandProdEvalWord_foldl_lt hq xs (if q = 0 then 0 else 1 % q)
    (by simp only [hq.ne', ↓reduceIte]; exact Nat.mod_lt 1 hq)

private theorem natCast_grandProdEvalWord {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) :
    (grandProdEvalWord q γ xs : ZMod q) = (xs.map fun x : ℕ => (γ : ZMod q) + x).prod := by
  change ((xs.foldl (grandProdStep (q, γ)) (if q = 0 then 0 else 1 % q) : ℕ) : ZMod q) = _
  rw [grandProdEvalWord_foldl_eq hq]
  simp [hq.ne', ZMod.natCast_mod]

theorem grandProdCheckWord_iff {q γ : ℕ} (hq : 1 < q) (left right : List ℕ) :
    grandProdCheckWord q γ left right = true ↔
      (left.map fun x : ℕ => (γ : ZMod q) + x).prod =
        (right.map fun x : ℕ => (γ : ZMod q) + x).prod := by
  have hpos : 0 < q := by omega
  have hl : (grandProdEvalWord q γ left : ZMod q).val = grandProdEvalWord q γ left :=
    ZMod.val_natCast_of_lt (grandProdEvalWord_lt hpos left)
  have hr : (grandProdEvalWord q γ right : ZMod q).val = grandProdEvalWord q γ right :=
    ZMod.val_natCast_of_lt (grandProdEvalWord_lt hpos right)
  simp only [grandProdCheckWord, decide_eq_true hq, Bool.true_and, decide_eq_true_eq]
  constructor
  · intro h
    rw [← natCast_grandProdEvalWord hpos, ← natCast_grandProdEvalWord hpos, h]
  · intro h
    rw [← hl, ← hr, natCast_grandProdEvalWord hpos, natCast_grandProdEvalWord hpos, h]

theorem logUpNodupCheckWord_iff {q : ℕ} (hq : 0 < q) (t : List ℕ) :
    logUpNodupCheckWord q t = true ↔ (t.map (Nat.cast : ℕ → ZMod q)).Nodup := by
  simp only [logUpNodupCheckWord, hq.ne', ↓reduceIte, List.all_eq_true, decide_eq_true_eq,
    List.mem_map]
  have hcnt (y : ℕ) : (t.map (· % q)).count (y % q) =
      (t.map (Nat.cast : ℕ → ZMod q)).count (y : ZMod q) := by
    simp only [List.count_eq_countP, List.countP_map]
    refine congrArg (List.countP · t) (funext fun x => ?_)
    exact Bool.eq_iff_iff.mpr (by
      simpa [beq_iff_eq] using (ZMod.natCast_eq_natCast_iff' x y q).symm)
  constructor
  · intro h
    rw [List.nodup_iff_count_le_one]
    intro z
    by_cases hz : z ∈ t.map (Nat.cast : ℕ → ZMod q)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have hcount := h (y % q) ⟨y, hy, rfl⟩
      rw [← hcnt y]
      omega
    · simp [List.count_eq_zero_of_not_mem hz]
  · intro hnodup z ⟨y, hy, hz⟩
    subst hz
    have hle : (t.map (· % q)).count (y % q) ≤ 1 := by
      rw [hcnt y]
      exact List.nodup_iff_count_le_one.mp hnodup _
    have hpos : 0 < (t.map (· % q)).count (y % q) :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
    omega

theorem logUpWellFormedWord_iff (inst : LogUpInstance) :
    logUpWellFormedWord inst = true ↔ inst.WellFormed := by
  unfold logUpWellFormedWord LogUpInstance.WellFormed
  by_cases hq : 1 < inst.modulus
  · simp [hq, logUpNodupCheckWord_iff (by omega : 0 < inst.modulus)]
  · simp [hq]

theorem logUpMultsWord_length {q : ℕ} (hq : 0 < q) (f t : List ℕ) :
    (logUpMultsWord q f t).length = t.length := by
  simp [logUpMultsWord, hq.ne']

theorem logUpMultsWord_mem_lt {q : ℕ} {f : List ℕ} (hf : f.length < q) (t : List ℕ) :
    ∀ c ∈ logUpMultsWord q f t, c < q := by
  intro c hc
  by_cases hq : q = 0
  · subst hq
    simp [logUpMultsWord] at hc
  · simp only [logUpMultsWord, hq, ↓reduceIte, List.mem_map] at hc
    obtain ⟨y, _, rfl⟩ := hc
    exact (List.count_le_length.trans (by simp)).trans_lt hf

theorem length_encList_logUpMultsWord_le {q : ℕ} {f : List ℕ} (hf : f.length < q) (t : List ℕ) :
    (encList encNat (logUpMultsWord q f t)).length ≤ multListLimit q t := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · omega
  · have hlen := (logUpMultsWord_length hq f t).le
    refine length_encList_le_mul encNat hlen fun c hc => ?_
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      Nat.size_le_size (logUpMultsWord_mem_lt hf t c hc).le

@[simp] theorem decodeMultsWord_encList (m : List ℕ) :
    decodeMultsWord (encList encNat m) = m :=
  (Decoder.list Decoder.nat).decode_enc m

theorem logUpPoleFreeWord_iff {q β : ℕ} (hq : 0 < q) (xs : List ℕ) :
    logUpPoleFreeWord q β xs = true ↔ ∀ x ∈ xs, (β : ZMod q) + x ≠ 0 := by
  simp only [logUpPoleFreeWord, hq.ne', ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
  constructor <;> intro h x hx
  · exact fun h0 => h x hx (by
      have hmod := ZMod.val_natCast_of_lt (Nat.mod_lt (β + x) hq)
      have hcast : (((β + x) % q : ℕ) : ZMod q) = 0 := by
        simpa [ZMod.natCast_mod, Nat.cast_add] using h0
      rw [hcast, ZMod.val_zero] at hmod
      exact hmod.symm)
  · intro hmod
    apply h x hx
    have hdvd : q ∣ β + x := Nat.dvd_of_mod_eq_zero hmod
    simpa [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (β + x) q).mpr hdvd

private theorem modInv_mod_eq_zmod_inv_val {q a : ℕ} (hp : Nat.Prime q)
    (ha : (a : ZMod q) ≠ 0) :
    BinaryGcd.modInv (a % q) q = ((a : ZMod q)⁻¹).val := by
  have hndvd : ¬ q ∣ a := fun hdvd => ha ((ZMod.natCast_eq_zero_iff a q).mpr hdvd)
  have hmod_ne : a % q ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hcop : Nat.Coprime (a % q) q :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd =>
      hmod_ne (Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt a hp.pos))).symm
  rw [BinaryGcd.modInv_eq_zmod_inv_val hp.pos hcop]
  simp [ZMod.natCast_mod]

private theorem logUpWitnessEvalWord_foldl_eq {q β : ℕ} (hp : Nat.Prime q) (f : List ℕ)
    (hpole : ∀ x ∈ f, (β : ZMod q) + x ≠ 0) (acc : ℕ) :
    letI : Fact q.Prime := ⟨hp⟩
    ((f.foldl (logUpWitnessStep (q, β)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) + logUpWitnessEval (f.map Nat.cast) (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  induction f generalizing acc with
  | nil => simp [logUpWitnessEval]
  | cons x xs ih =>
    have hx : (β : ZMod q) + x ≠ 0 := hpole x List.mem_cons_self
    have hxs : ∀ y ∈ xs, (β : ZMod q) + y ≠ 0 := fun y hy => hpole y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons, List.map_cons, logUpWitnessEval, List.map_cons, List.sum_cons]
    rw [ih hxs (logUpWitnessStep (q, β) acc x)]
    simp only [logUpWitnessStep, hp.ne_zero, ↓reduceIte]
    have hcast : ((β + x : ℕ) : ZMod q) ≠ 0 := by simpa [Nat.cast_add] using hx
    have hinv : (BinaryGcd.modInv ((β + x) % q) q : ZMod q) = ((β : ZMod q) + x)⁻¹ := by
      rw [modInv_mod_eq_zmod_inv_val hp hcast]
      simp [Nat.cast_add]
    push_cast [ZMod.natCast_mod, hinv]
    rw [logUpWitnessEval]
    ring

private theorem logUpWitnessEvalWord_foldl_lt {q : ℕ} (hq : 0 < q) (β : ℕ) (f : List ℕ) (acc : ℕ)
    (hacc : acc < q) :
    f.foldl (logUpWitnessStep (q, β)) acc < q := by
  induction f generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    simp only [logUpWitnessStep, hq.ne', ↓reduceIte]
    exact Nat.mod_lt _ hq

private theorem logUpWitnessEvalWord_lt {q β : ℕ} (hq : 0 < q) (f : List ℕ) :
    logUpWitnessEvalWord q β f < q :=
  logUpWitnessEvalWord_foldl_lt hq β f 0 hq

private theorem natCast_logUpWitnessEvalWord {q β : ℕ} (hp : Nat.Prime q) {f : List ℕ}
    (hpole : ∀ x ∈ f, (β : ZMod q) + x ≠ 0) :
    letI : Fact q.Prime := ⟨hp⟩
    (logUpWitnessEvalWord q β f : ZMod q) = logUpWitnessEval (f.map Nat.cast) (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  change ((f.foldl (logUpWitnessStep (q, β)) 0 : ℕ) : ZMod q) = _
  rw [logUpWitnessEvalWord_foldl_eq hp f hpole 0]
  simp

private lemma logUpTableEval_cons {F : Type*} [Field F] (a : F) (ts : List F)
    (m : Fin (a :: ts).length → ℕ) (β : F) :
    logUpTableEval (a :: ts) m β =
      (m ⟨0, Nat.succ_pos _⟩ : F) * (β + a)⁻¹ +
        logUpTableEval ts (fun j => m ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) β := by
  unfold logUpTableEval
  have h := Fin.sum_univ_succ (fun j : Fin (ts.length + 1) =>
    (m ⟨j.val, j.isLt⟩ : F) * (β + (a :: ts)[j.val]'(j.isLt))⁻¹)
  simpa using h

private theorem logUpTableEvalWord_foldl_eq {q β : ℕ} (hp : Nat.Prime q)
    (t m : List ℕ) (hlen : m.length = t.length)
    (hpole : ∀ y ∈ t, (β : ZMod q) + y ≠ 0) (acc : ℕ) :
    letI : Fact q.Prime := ⟨hp⟩
    (((t.zip m).foldl (logUpTableStep (q, β)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) +
        logUpTableEval (t.map Nat.cast)
          (fun j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length => m.getD j.val 0)
          (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  induction t generalizing m acc with
  | nil => simp [logUpTableEval]
  | cons y ys ih =>
    cases m with
    | nil => simp at hlen
    | cons c ms =>
      have hlen' : ms.length = ys.length := by simpa using hlen
      have hy : (β : ZMod q) + y ≠ 0 := hpole y List.mem_cons_self
      have hys : ∀ z ∈ ys, (β : ZMod q) + z ≠ 0 := fun z hz => hpole z (List.mem_cons_of_mem _ hz)
      rw [List.zip_cons_cons, List.foldl_cons, ih ms hlen' hys]
      simp only [logUpTableStep, hp.ne_zero, ↓reduceIte]
      have hcast : ((β + y : ℕ) : ZMod q) ≠ 0 := by simpa [Nat.cast_add] using hy
      have hinv : (BinaryGcd.modInv ((β + y) % q) q : ZMod q) = ((β : ZMod q) + y)⁻¹ := by
        rw [modInv_mod_eq_zmod_inv_val hp hcast]
        simp [Nat.cast_add]
      have hsum : logUpTableEval ((y :: ys).map Nat.cast)
          (fun j : Fin ((y :: ys).map (Nat.cast : ℕ → ZMod q)).length => (c :: ms).getD j.val 0)
          (β : ZMod q) =
          (c : ZMod q) * ((β : ZMod q) + y)⁻¹ +
            logUpTableEval (ys.map Nat.cast)
              (fun j : Fin (ys.map (Nat.cast : ℕ → ZMod q)).length => ms.getD j.val 0)
              (β : ZMod q) := by
        rw [List.map_cons, logUpTableEval_cons]
        simp
      rw [hsum]
      push_cast [ZMod.natCast_mod, hinv]
      ring

private theorem logUpTableEvalWord_foldl_lt {q : ℕ} (hq : 0 < q) (β : ℕ) (tm : List (ℕ × ℕ))
    (acc : ℕ) (hacc : acc < q) :
    tm.foldl (logUpTableStep (q, β)) acc < q := by
  induction tm generalizing acc with
  | nil => exact hacc
  | cons p ps ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    simp only [logUpTableStep, hq.ne', ↓reduceIte]
    exact Nat.mod_lt _ hq

private theorem logUpTableEvalWord_lt {q β : ℕ} (hq : 0 < q) (t m : List ℕ) :
    logUpTableEvalWord q β t m < q :=
  logUpTableEvalWord_foldl_lt hq β (t.zip m) 0 hq

private theorem natCast_logUpTableEvalWord {q β : ℕ} (hp : Nat.Prime q) {t m : List ℕ}
    (hlen : m.length = t.length) (hpole : ∀ y ∈ t, (β : ZMod q) + y ≠ 0) :
    letI : Fact q.Prime := ⟨hp⟩
    (logUpTableEvalWord q β t m : ZMod q) =
      logUpTableEval (t.map Nat.cast)
        (fun j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length => m.getD j.val 0)
        (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  change (((t.zip m).foldl (logUpTableStep (q, β)) 0 : ℕ) : ZMod q) = _
  rw [logUpTableEvalWord_foldl_eq hp t m hlen hpole 0]
  simp

theorem logUpFracCheckWord_iff {q β : ℕ} (hp : Nat.Prime q) {f t m : List ℕ}
    (hlen : m.length = t.length) :
    letI : Fact q.Prime := ⟨hp⟩
    logUpFracCheckWord q β f t m = true ↔
      (∀ x ∈ f, (β : ZMod q) + x ≠ 0) ∧
      (∀ y ∈ t, (β : ZMod q) + y ≠ 0) ∧
      logUpWitnessEval (f.map Nat.cast) (β : ZMod q) =
        logUpTableEval (t.map Nat.cast)
          (fun j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length => m.getD j.val 0)
          (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  have hwf : (logUpWitnessEvalWord q β f : ZMod q).val = logUpWitnessEvalWord q β f :=
    ZMod.val_natCast_of_lt (logUpWitnessEvalWord_lt hp.pos f)
  have htf : (logUpTableEvalWord q β t m : ZMod q).val = logUpTableEvalWord q β t m :=
    ZMod.val_natCast_of_lt (logUpTableEvalWord_lt hp.pos t m)
  simp only [logUpFracCheckWord, Bool.and_eq_true, decide_eq_true_eq,
    logUpPoleFreeWord_iff hp.pos, and_assoc]
  constructor
  · rintro ⟨hf, ht, heq⟩
    refine ⟨hf, ht, ?_⟩
    rw [← natCast_logUpWitnessEvalWord hp hf, ← natCast_logUpTableEvalWord hp hlen ht, heq]
  · rintro ⟨hf, ht, heq⟩
    refine ⟨hf, ht, ?_⟩
    rw [← hwf, ← htf, natCast_logUpWitnessEvalWord hp hf, natCast_logUpTableEvalWord hp hlen ht,
      heq]

/-! ### Polynomial-time certificates for word algorithms -/

private theorem computableInPolyTime_grandProdStep :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => grandProdStep u.1.1 u.1.2 u.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat := by
  unfold grandProdStep
  polytime

/-- Binary encoding of `(modulus, challenge, scalars)` as `((encNat, encNat), encList encNat)`;
the modulus and the pair `(modulus, challenge)` are framed. -/
private abbrev encScalarListInput : ((ℕ × ℕ) × List ℕ) ↪ List Bool :=
  encProd (encProd encNat encNat) encNatList

/-- The modular grand-product fold is computable in binary polynomial time. -/
@[fun_prop] private theorem computableInPolyTime_grandProdEvalWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => grandProdEvalWord p.1.1 p.1.2 p.2)
      encScalarListInput encNat := by
  change ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (grandProdStep p.1) (if p.1.1 = 0 then 0 else 1 % p.1.1))
    encScalarListInput encNat
  refine ComputableInPolyTime.foldlWith_nat_le (bound := fun p => p.1.1)
    (by polytime) (by polytime) (by polytime) (by polytime) computableInPolyTime_grandProdStep
    (fun p => by
      split_ifs with h
      · simp
      · exact (Nat.mod_lt 1 (Nat.pos_of_ne_zero h)).le)
    fun p _ _ _ _ => by
      simp only [grandProdStep]
      split_ifs with h
      · simp
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

/-- `grandProdCheckWord` is computable in binary polynomial time. -/
@[fun_prop] theorem computableInPolyTime_grandProdCheckWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => grandProdCheckWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encBool := by
  unfold grandProdCheckWord
  have hgt : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => decide (1 < p.1.1))
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encBool := by polytime
  have hevl := computableInPolyTime_grandProdEvalWord.comp
    (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => (p.1, p.2.1))
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encScalarListInput)
  have hevr := computableInPolyTime_grandProdEvalWord.comp
    (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => (p.1, p.2.2))
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encScalarListInput)
  polytime

/-- Checking pairwise distinctness modulo `q` (`logUpNodupCheckWord`) is polynomial-time. -/
@[fun_prop] private theorem computableInPolyTime_logUpNodupCheckWord :
    ComputableInPolyTime (fun p : ℕ × List ℕ => logUpNodupCheckWord p.1 p.2)
      (encProd encNat encNatList) encBool := by
  unfold logUpNodupCheckWord
  have hmods : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.map (· % p.1))
      (encProd encNat encNatList) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  have hall : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (p.2.map (· % p.1)).all fun x => decide ((p.2.map (· % p.1)).count x = 1))
      (encProd encNat encNatList) encBool := by
    refine ComputableInPolyTime.allWith
      (test := fun p : List ℕ × ℕ => decide (p.1.count p.2 = 1)) ?_ hmods hmods
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.countWithInput (by polytime) (by polytime))
      (ComputableInPolyTime.const 1)
  have htest : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (p.1 = 0))
      (encProd encNat encNatList) encBool := by polytime
  simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const false) hall

/-- `logUpWellFormedWord` is computable in polynomial time on `LogUpInstance`. -/
@[fun_prop] theorem computableInPolyTime_logUpWellFormedWord :
    ComputableInPolyTime logUpWellFormedWord encLogUpInstance encBool := by
  unfold logUpWellFormedWord
  polytime

/-- Computing honest multiplicities `logUpMultsWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_logUpMultsWord :
    ComputableInPolyTime
      (fun inst : LogUpInstance => logUpMultsWord inst.modulus inst.witness inst.table)
      encLogUpInstance encNatList := by
  unfold logUpMultsWord
  have hfm : ComputableInPolyTime (fun inst : LogUpInstance => inst.witness.map (· % inst.modulus))
      encLogUpInstance (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  have hmap : ComputableInPolyTime
      (fun inst : LogUpInstance =>
        inst.table.map fun y => (inst.witness.map (· % inst.modulus)).count (y % inst.modulus))
      encLogUpInstance (encList encNat) := by
    have hq : ComputableInPolyTime LogUpInstance.modulus encLogUpInstance encNat := by polytime
    have ht : ComputableInPolyTime LogUpInstance.table encLogUpInstance (encList encNat) := by
      polytime
    refine ComputableInPolyTime.mapWith
      (f := fun p : (ℕ × List ℕ) × ℕ => p.1.2.count (p.2 % p.1.1))
      ?_ (hq.prod hfm) ht
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.countWithInput (by polytime) (by polytime))
  have htest : ComputableInPolyTime (fun inst : LogUpInstance => decide (inst.modulus = 0))
      encLogUpInstance encBool := by polytime
  simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const []) hmap

/-- `multListLimit` in unary is polynomial-time computable. -/
@[fun_prop] private theorem computableInPolyTime_multListLimit :
    ComputableInPolyTime (fun p : ℕ × List ℕ => multListLimit p.1 p.2)
      (encProd encNat encNatList) encUnary := by
  unfold multListLimit
  polytime

/-- Total multiplicity decoder `decodeMultsWord` is computable in polynomial time. -/
@[fun_prop] private theorem computableInPolyTime_decodeMultsWord :
    ComputableInPolyTime decodeMultsWord encBits encNatList := by
  obtain ⟨_, _, h⟩ := (Decoder.list Decoder.nat).computable
  exact h.computableInPolyTime

/-- Admissibility check `logUpMultsAdmissibleWord` is polynomial-time computable. -/
@[fun_prop] private theorem computableInPolyTime_logUpMultsAdmissibleWord :
    ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => logUpMultsAdmissibleWord p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNatList encNatList)) encBool := by
  unfold logUpMultsAdmissibleWord
  polytime

/-- Pole-avoidance check `logUpPoleFreeWord` is polynomial-time computable. -/
@[fun_prop] private theorem computableInPolyTime_logUpPoleFreeWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => logUpPoleFreeWord p.1.1 p.1.2 p.2)
      encScalarListInput encBool := by
  unfold logUpPoleFreeWord
  polytime

private theorem computableInPolyTime_logUpWitnessStep :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => logUpWitnessStep u.1.1 u.1.2 u.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat := by
  unfold logUpWitnessStep
  polytime

/-- Word-level LogUp witness rational sum `logUpWitnessEvalWord` is polynomial-time computable. -/
@[fun_prop] private theorem computableInPolyTime_logUpWitnessEvalWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => logUpWitnessEvalWord p.1.1 p.1.2 p.2)
      encScalarListInput encNat := by
  change ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (logUpWitnessStep p.1) 0)
    encScalarListInput encNat
  refine ComputableInPolyTime.foldlWith_nat_le (bound := fun p => p.1.1)
    (by polytime) (by polytime) (ComputableInPolyTime.const 0) (by polytime)
    computableInPolyTime_logUpWitnessStep
    (fun _ => Nat.zero_le _) fun p _ _ _ _ => by
      simp only [logUpWitnessStep]
      split_ifs with h
      · simp
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

private theorem computableInPolyTime_logUpTableStep :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => logUpTableStep u.1.1 u.1.2 u.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)) encNat := by
  unfold logUpTableStep
  polytime

/-- Word-level LogUp table rational sum `logUpTableEvalWord` is polynomial-time computable. -/
@[fun_prop] private theorem computableInPolyTime_logUpTableEvalWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => logUpTableEvalWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encNat := by
  change ComputableInPolyTime
    (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => (p.2.1.zip p.2.2).foldl (logUpTableStep p.1) 0)
    (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encNat
  have hzip : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.2.1.zip p.2.2)
      (encProd (encProd encNat encNat) (encProd encNatList encNatList))
      (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (by polytime)
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1)
      (encProd (encProd encNat encNat) (encProd encNatList encNatList))
      (encProd encNat encNat) := by polytime
  have hbound : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1.1)
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encNat := by polytime
  refine ComputableInPolyTime.foldlWith_nat_le hpar hzip
    (ComputableInPolyTime.const 0) hbound computableInPolyTime_logUpTableStep
    (fun _ => Nat.zero_le _) fun p _ _ _ _ => by
      simp only [logUpTableStep]
      split_ifs with h
      · simp
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

/-- `logUpFracCheckWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_logUpFracCheckWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) =>
        logUpFracCheckWord p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd encNat encNat) (encProd encNatList (encProd encNatList encNatList)))
      encBool := by
  let encP := encProd (encProd encNat encNat) (encProd encNatList (encProd encNatList encNatList))
  unfold logUpFracCheckWord
  have hpf := computableInPolyTime_logUpPoleFreeWord.comp
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) => (p.1, p.2.1)) encP encScalarListInput)
  have hpt := computableInPolyTime_logUpPoleFreeWord.comp
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) => (p.1, p.2.2.1)) encP encScalarListInput)
  have hwe := computableInPolyTime_logUpWitnessEvalWord.comp
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) => (p.1, p.2.1)) encP encScalarListInput)
  have hte := computableInPolyTime_logUpTableEvalWord.comp
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) => (p.1, p.2.2))
      encP (encProd (encProd encNat encNat) (encProd encNatList encNatList)))
  polytime

/-- `defaultCoinWidth` in unary is polynomial-time computable from binary `q`. -/
@[fun_prop] private theorem computableInPolyTime_defaultCoinWidth :
    ComputableInPolyTime defaultCoinWidth encNat encUnary := by
  unfold defaultCoinWidth
  polytime

/-! ### Explicit-input interactive check reductions and compiled word-level verifiers -/

/-- Single verifier-challenge round specification (zero prover messages) for the explicit-input
multiset-product identity-check step after Bayer-Groth. -/
abbrev grandProdExplicitCheckSpec (F : Type) : Spec :=
  [.verifier F]

/-- **Explicit-input multiset-product identity-check step (after Bayer-Groth)**: falls short of
Bayer and Groth's committed grand-product argument (both lists are public explicit inputs with
`OracleSpec.empty`, `witness := Unit`, zero prover messages, no commitments/PIOP oracles, no
succinctness, and no zero-knowledge blinding). Verifier draws a uniform challenge `γ : F` and
directly compares `∏ (γ + x)`. -/
@[expose] noncomputable def grandProdExplicitCheckReduction (F : Type) [CommRing F] [Fintype F]
    [DecidableEq F] :
    Reduction OracleSpec.empty OracleSpec.empty (grandProdExplicitCheckSpec F) (List F × List F)
      Unit Unit Unit where
  prover _ _ := pure (fun _ => pure ((), ()))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun ab r =>
        let γ : F := r.1
        pure (if (ab.1.map (fun x : F => γ + x)).prod =
            (ab.2.map (fun x : F => γ + x)).prod then some () else none) }

/-- Interactive protocol specification for the explicit-input single-column prime-field
logarithmic-derivative check step: prover sends explicit multiplicities `m : List ℕ`, then verifier
samples a scalar challenge `β : ZMod q` (no post-`β` helper polynomials or sumcheck rounds). -/
abbrev logUpExplicitCheckSpec (q : ℕ) : Spec :=
  [.prover (List ℕ) (OracleInterface.full _), .verifier (ZMod q)]

/-- Explicit-input verification predicate for the single-column prime-field logarithmic-derivative
check step (after Haböck): checks deduplicated table `t`, `f.length < q`, matching multiplicity
length with entries `< q`, pole avoidance for both `f` and `t`, and direct equality of the
logarithmic-derivative sums in `ZMod q` (falls short of Haböck's committed LogUp PIOP). -/
abbrev logUpExplicitCheckCond (q : ℕ) [Fact (Nat.Prime q)]
    (f t : List (ZMod q)) (m : List ℕ) (β : ZMod q) : Prop :=
  t.Nodup ∧ f.length < q ∧ m.length = t.length ∧ (∀ j : Fin t.length, m.getD j.val 0 < q) ∧
    (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
    logUpWitnessEval f β = logUpTableEval t (fun j => m.getD j.val 0) β

/-- **Explicit-input logarithmic-derivative identity-check step (after Haböck)**: falls short of
Haböck's LogUp polynomial IOP ([Habock2022]; both `f` and `t` are public explicit lists with
`OracleSpec.empty` and `witness := Unit`, omitting polynomial commitments/PIOP oracles, post-`β`
reciprocal/helper polynomials, multivariate sumcheck, succinctness, zero-knowledge blinding,
multi-column batching, and extension fields). Honest prover sends `t.map (fun y => f.count y)`,
and verifier validates `logUpExplicitCheckCond` directly in prime field `ZMod q`. -/
@[expose] noncomputable def logUpExplicitCheckReduction (q : ℕ) [Fact (Nat.Prime q)] :
    Reduction OracleSpec.empty OracleSpec.empty (logUpExplicitCheckSpec q)
      (List (ZMod q) × List (ZMod q)) Unit Unit Unit where
  prover ft _ :=
    pure (show ProbOracleComp OracleSpec.empty
        (List ℕ × (ZMod q → ProbOracleComp OracleSpec.empty _)) from
      pure (ft.2.map (fun y => ft.1.count y), fun _ => pure ((), ())))
  verifier :=
    { samplers := (ProbComp.uniform (ZMod q), ())
      decide := fun ft r => do
        let m : List ℕ ← OracleComp.query
          (spec := OracleSpec.empty ⊕ₒ msgSpec (logUpExplicitCheckSpec q)) (.inr (.inl ()))
        return open Classical in
          if decide (logUpExplicitCheckCond q ft.1 ft.2 m r.1) then some () else none }

/-- **Explicit-input word-level multiset-product check verifier (after Bayer-Groth)**: falls short
of a committed or succinct Bayer-Groth grand-product argument (reads both columns in the clear,
makes zero prover queries, and evaluates both full products directly). Samples
`γ ← sampleModNat coinWidth q` and checks `grandProdCheckWord`. -/
@[expose] noncomputable def grandProdExplicitWordVerifier (coinWidth : ℕ)
    (inst : GrandProdInstance) : FunctionOracleComp Unit Bool := do
  if decide (1 < inst.modulus) then
    let γ ← ProbOracleComp.sample (sampleModNat coinWidth inst.modulus)
    return grandProdCheckWord inst.modulus γ inst.left inst.right
  else
    return false

/-- **Explicit-input word-level logarithmic-derivative check verifier (after Haböck)**: falls short
of Haböck's committed LogUp PIOP (reads both `witness` and `table` in the clear, runs the quadratic
distinctness check `logUpNodupCheckWord`, reads only an explicit pre-challenge multiplicity list `m`
with no post-`β` helper polynomials or sumcheck, and evaluates both full rational sums directly via
`BinaryGcd.modInv`). -/
@[expose] noncomputable def logUpExplicitWordVerifier (coinWidth : ℕ) (inst : LogUpInstance) :
    FunctionOracleComp Unit Bool :=
  if logUpWellFormedWord inst then do
    let rawM ← List.take (multListLimit inst.modulus inst.table) <$> ProbOracleComp.query ((), [])
    let m := decodeMultsWord rawM
    if logUpMultsAdmissibleWord inst.modulus inst.table m then do
      let β ← ProbOracleComp.sample (sampleModNat coinWidth inst.modulus)
      return logUpFracCheckWord inst.modulus β inst.witness inst.table m
    else
      return false
  else
    return false

/-- Compiled deterministic polynomial-time honest word prover for `logUpExplicitWordVerifier`,
computing `encNatList (logUpMultsWord inst.modulus inst.witness inst.table)` directly from the
verifier's own public input `inst`. -/
@[expose] noncomputable def logUpExplicitHonestWordProver (inst : LogUpInstance) :
    Complexity.Prover Unit :=
  Complexity.Prover.const (encNatList (logUpMultsWord inst.modulus inst.witness inst.table))

/-! ### Oracle-PPT verifier certificates -/

/-- `grandProdExplicitWordVerifier` runs in strict oracle polynomial time in `(coinWidth, inst)`
with `coinWidth` encoded in unary and `inst` in binary (`encGrandProdInstance`). -/
theorem isOraclePPTOn_grandProdExplicitWordVerifier :
    IsOraclePPTOn (encProd encUnary encGrandProdInstance) encBool
      (fun p => grandProdExplicitWordVerifier p.1 p.2) := by
  have _ : IsPPTOn (encProd encUnary encGrandProdInstance) encNat
      (fun p => sampleModNat p.1 p.2.modulus) :=
    isPPTOn_sampleModNat (by polytime) (by polytime)
  realize_ppt [grandProdExplicitWordVerifier]

/-- Fixed-margin `grandProdExplicitWordVerifier (defaultCoinWidth inst.modulus) inst` is strict
oracle polynomial time in `encGrandProdInstance` alone. -/
theorem isOraclePPTOn_grandProdExplicitWordVerifier_default :
    IsOraclePPTOn encGrandProdInstance encBool
      (fun inst => grandProdExplicitWordVerifier (defaultCoinWidth inst.modulus) inst) :=
  isOraclePPTOn_grandProdExplicitWordVerifier.preprocess
    (prepare := fun inst : GrandProdInstance => (defaultCoinWidth inst.modulus, inst)) (by polytime)

/-- `logUpExplicitWordVerifier` runs in strict oracle polynomial time in `(coinWidth, inst)` with
`coinWidth` encoded in unary and `inst` in binary (`encLogUpInstance`). -/
theorem isOraclePPTOn_logUpExplicitWordVerifier :
    IsOraclePPTOn (encProd encUnary encLogUpInstance) encBool
      (fun p => logUpExplicitWordVerifier p.1 p.2) := by
  have _ : IsPPTOn (encProd (encProd encUnary encLogUpInstance) encBits) encNat
      (fun u => sampleModNat u.1.1 u.1.2.modulus) :=
    isPPTOn_sampleModNat (by polytime) (by polytime)
  realize_ppt [logUpExplicitWordVerifier]

/-- Fixed-margin `logUpExplicitWordVerifier (defaultCoinWidth inst.modulus) inst` is strict oracle
polynomial time in `encLogUpInstance` alone. -/
theorem isOraclePPTOn_logUpExplicitWordVerifier_default :
    IsOraclePPTOn encLogUpInstance encBool
      (fun inst => logUpExplicitWordVerifier (defaultCoinWidth inst.modulus) inst) :=
  isOraclePPTOn_logUpExplicitWordVerifier.preprocess
    (prepare := fun inst : LogUpInstance => (defaultCoinWidth inst.modulus, inst)) (by polytime)

end Cslib.Crypto.LogUp
