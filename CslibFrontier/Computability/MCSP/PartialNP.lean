/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.MCSP.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Foundations.Data.Option
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Partial MCSP (`MCSP*`) is in NP

We define standard string encodings for instances of the Partial Minimum Circuit Size Problem
(`Cslib.PartialMCSP.Instance`) and prove that `PartialMCSP` belongs to `NP` under both encodings:
* `Cslib.PartialMCSP.enc`: encodes the $2^n$-entry truth table over `Option Bool` using
  `encTable` (`encList (encSilentOption encBool)`) followed by the threshold in unary (`encUnary`),
  matching [Hirahara2022, ECCC TR22-119, Definition 8.4, p. 30].
* `Cslib.PartialMCSP.encBinary`: encodes the $2^n$-entry truth table over `Option Bool` using
  `encTable` followed by the threshold in binary (`encNat`), matching
  `Cslib.MCSP.encInstance` and [Ilango2020FOCS, Section II.B; ECCC TR20-183, Section 2.2].

A certificate for `PartialMCSP` is a circuit with at most `MCSP.budget n s` gates, in the format
of `Cslib.Circuits.Boolean.readCertificate`, since any partial truth table on `n` variables can be
extended to a total Boolean function `x.completion` of complexity at most $2^n (2 n + 3) + 1$
(`complexity_le_two_pow_mul_add_one`). The verifier evaluates the decoded circuit on every input
$y \in \{0, 1\}^n$ and checks that whenever the partial truth table specifies `some b` at `y`, the
circuit outputs `b`.

We also prove that the embedding `PartialMCSP.Instance.ofTotal : MCSP.Instance →
PartialMCSP.Instance` is computable in polynomial time (`computableInPolyTime_ofTotal_encBinary`),
giving a polynomial-time many-one reduction from `MCSP` to `PartialMCSP`
(`polyTimeReducible_MCSP_PartialMCSP_encBinary`).

## Main definitions

* `Cslib.PartialMCSP.toRaw`: raw data of an instance as a truth table list and a threshold.
* `Cslib.PartialMCSP.encTable`: encoding of a partial truth table as a list of `Option Bool`.
* `Cslib.PartialMCSP.enc`: encoding of `PartialMCSP.Instance` with unary threshold.
* `Cslib.PartialMCSP.encBinary`: encoding of `PartialMCSP.Instance` with binary threshold.
* `Cslib.PartialMCSP.tableEntry`: lookup of an input bitstring in a partial truth-table list.
* `Cslib.PartialMCSP.verifier`, `Cslib.PartialMCSP.tableVerifier`: the NP verifiers.

## Main results

* `Cslib.PartialMCSP.mem_of_verifier_eq_true`, `Cslib.PartialMCSP.exists_verifier_append`:
  soundness and padded completeness of `PartialMCSP.verifier`.
* `Cslib.PartialMCSP.isVerifier`, `Cslib.PartialMCSP.isVerifier_encBinary`: verifier correctness.
* `Cslib.PartialMCSP.computableInPolyTime_tableEntry`: table entry lookup is polynomial-time.
* `Cslib.PartialMCSP.computableInPolyTime_id_enc_encBinary`: re-encoding from unary (`enc`) to
  binary (`encBinary`) threshold is polynomial-time.
* `Cslib.PartialMCSP.computableInPolyTime_verifier`,
  `Cslib.PartialMCSP.computableInPolyTime_verifier_encBinary`: plain polynomial-time certificates
  for the verifiers.
* `Cslib.PartialMCSP.mem_NP`, `Cslib.PartialMCSP.mem_NP_encBinary`: `PartialMCSP ∈ NP`.
* `Cslib.PartialMCSP.computableInPolyTime_ofTotal_encBinary`,
  `Cslib.PartialMCSP.polyTimeReducible_MCSP_PartialMCSP_encBinary`: polynomial-time reduction from
  `MCSP` to `PartialMCSP`.

## References

* [R. Ilango, *Constant Depth Formula and Partial Function Versions of MCSP are
  Hard*][Ilango2020FOCS]
* [S. Hirahara, *NP-Hardness of Learning Programs and Partial MCSP*][Hirahara2022]
-/

@[expose] public section

namespace Cslib.PartialMCSP

open Circuits Circuits.Boolean Turing.MultiTapeTM Complexity

/-- The raw data of a partial MCSP instance as a truth table list and a threshold. -/
def toRaw : Instance ↪ List (Option Bool) × ℕ :=
  ⟨fun x => (List.ofFn x.table, x.threshold), by
    rintro ⟨n, T, s⟩ ⟨n', T', s'⟩ h
    obtain ⟨hT, hs⟩ := Prod.ext_iff.1 h
    obtain rfl : n = n' := Nat.pow_right_injective le_rfl (by simpa using congrArg List.length hT)
    obtain rfl := List.ofFn_injective hT
    obtain rfl : s = s' := hs
    rfl⟩

theorem toRaw_apply (x : Instance) : toRaw x = (List.ofFn x.table, x.threshold) := rfl

/-- Encoding of a partial truth table as the framed list (`encList`) of its entries, each encoded
by `encSilentOption encBool`: `*` (`none`) as the empty word and a specified bit `b` as `[true, b]`.
-/
abbrev encTable : List (Option Bool) ↪ List Bool :=
  encList (encSilentOption encBool)

/-- Instances of `PartialMCSP` encoded by the framed list of `Option Bool` truth-table entries
followed by the threshold in unary [Hirahara2022, ECCC TR22-119, Definition 8.4, p. 30]. -/
def enc : Instance ↪ List Bool :=
  toRaw.trans (encProd encTable encUnary)

theorem enc_apply (x : Instance) :
    enc x = encProd encTable encUnary (List.ofFn x.table, x.threshold) :=
  rfl

/-- Instances of `PartialMCSP` encoded by the framed list of `Option Bool` truth-table entries
followed by the threshold in binary [Ilango2020FOCS, Section II.B; ECCC TR20-183, Section 2.2]. -/
def encBinary : Instance ↪ List Bool :=
  toRaw.trans (encProd encTable encNat)

theorem encBinary_apply (x : Instance) :
    encBinary x = encProd encTable encNat (List.ofFn x.table, x.threshold) :=
  rfl

/-- The entry of a partial truth-table list at the input with bits `y` (`none` if out of bounds). -/
def tableEntry (table : List (Option Bool)) (y : List Bool) : Option Bool :=
  table.getD (BitString.boundedBinaryValue table.length y.reverse) none

/-- The verifier reads the partial function of an instance from its truth table. -/
theorem tableEntry_ofFn (x : Instance) (y : BitString x.arity) :
    tableEntry (List.ofFn x.table) (List.ofFn y) = x.partialFunction y :=
  MCSP.getD_boundedBinaryValue_reverse_ofFn x.table y none

/-- The verifier for `PartialMCSP`: the certificate must describe a circuit on `n` inputs with at
most `MCSP.budget n s` gates (`readCertificate`) whose output agrees with the partial truth table on
all defined entries among the `2 ^ n` inputs. -/
def verifier (p : Instance × List Bool) : Bool :=
  MCSP.checkCertificate
    (fun y out => (tableEntry (List.ofFn p.1.table) y).getD out == out)
    p.1.arity (MCSP.budget p.1.arity p.1.threshold) p.2

/-! ### Correctness -/

/-- **Soundness of the verifier.** An instance with an accepted certificate, of any length, is in
`PartialMCSP`. -/
theorem mem_of_verifier_eq_true {x : Instance} {w : List Bool} (hw : verifier (x, w) = true) :
    x ∈ PartialMCSP := by
  obtain ⟨c, hcS, hall⟩ := MCSP.exists_circuit_of_checkCertificate hw
  exact mem_iff_exists_circuit.2 ⟨c, hcS.trans (Nat.min_le_left _ _), fun y b hy =>
    Option.getD_beq_self_eq_true_iff.mp (tableEntry_ofFn x y ▸ hall y) b hy⟩

/-- **Completeness of the verifier.** Every instance in `PartialMCSP` has a certificate of length
`certLength x.arity (MCSP.budget x.arity x.threshold)` that is accepted whatever bits follow it. -/
theorem exists_verifier_append {x : Instance} (hx : x ∈ PartialMCSP) :
    ∃ u : List Bool, u.length = certLength x.arity (MCSP.budget x.arity x.threshold) ∧
      ∀ extra, verifier (x, u ++ extra) = true := by
  obtain ⟨c, hc, hsize⟩ := complexityOn_le_iff.mp
    (le_min hx (complexityOn_le_complexity.trans (complexity_le_two_pow_mul_add_one _)))
  exact MCSP.exists_checkCertificate_append
    (accept := fun y out => (tableEntry (List.ofFn x.table) y).getD out == out)
    hsize fun y => by
      rw [tableEntry_ofFn, Option.getD_beq_self_eq_true_iff]
      exact Instance.computesOn_definedInputs_iff.mp hc y

private theorem isVerifier_of_encT (encT : ℕ ↪ List Bool) :
    ∀ a, a ∈ PartialMCSP ↔
      ∃ w : List Bool, w.length = MCSP.certPolynomial.eval
        ((toRaw.trans (encProd encTable encT)) a).length ∧ verifier (a, w) = true := by
  refine mem_iff_exists_certificate_of_padding (fun _ _ _ hw => mem_of_verifier_eq_true hw)
    fun x hx => ?_
  have hT : 2 ^ x.arity ≤ ((toRaw.trans (encProd encTable encT)) x).length := by
    simp only [Function.Embedding.trans_apply, toRaw_apply, length_encProd]
    exact (by simp : 2 ^ x.arity ≤ (encTable (List.ofFn x.table)).length).trans
      (((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _))
  obtain ⟨u, hu, hV⟩ := exists_verifier_append hx
  exact ⟨u, hu ▸ MCSP.certLength_sampleBudget_le (Nat.lt_two_pow_self.le.trans hT) hT,
    fun _ => hV _⟩

/-- `PartialMCSP.verifier` verifies `PartialMCSP` under `enc` (unary threshold). -/
theorem isVerifier : ∀ a, a ∈ PartialMCSP ↔
    ∃ w : List Bool, w.length = MCSP.certPolynomial.eval (enc a).length ∧ verifier (a, w) = true :=
  isVerifier_of_encT encUnary

/-- `PartialMCSP.verifier` verifies `PartialMCSP` under `encBinary` (binary threshold). -/
theorem isVerifier_encBinary : ∀ a, a ∈ PartialMCSP ↔
    ∃ w : List Bool, w.length = MCSP.certPolynomial.eval (encBinary a).length ∧
    verifier (a, w) = true :=
  isVerifier_of_encT encNat

/-! ### Polynomial time -/

open ComputableInPolyTime

/-- The verifier on a raw partial truth-table list, a threshold, and a certificate, with the number
of inputs `n = Nat.log 2 T.length` read from the length of the table; truth-table lists whose
length is not `2 ^ n` (including `[]`) are rejected. -/
def tableVerifier : (List (Option Bool) × ℕ) × List Bool → Bool
  | ((T, s), w) =>
    let n := Nat.log 2 T.length
    decide (T.length = 2 ^ n) &&
      MCSP.checkCertificate (fun y out => (tableEntry T y).getD out == out) n
        (MCSP.sampleBudget n T.length s) w

theorem verifier_eq_tableVerifier (p : Instance × List Bool) :
    verifier p = tableVerifier ((List.ofFn p.1.table, p.1.threshold), p.2) := by
  simp only [tableVerifier, verifier, List.length_ofFn, Nat.log_pow Nat.one_lt_two, decide_true,
    Bool.true_and]
  rfl

/-- Looking up an entry in a partial truth table is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tableEntry :
    ComputableInPolyTime
      (fun p : List (Option Bool) × List Bool => tableEntry p.1 p.2)
      (encProd encTable encBits) (encSilentOption encBool) := by
  polytime [tableEntry]

/-- The verifier on raw data is computable in polynomial time. -/
theorem computableInPolyTime_tableVerifier :
    ComputableInPolyTime tableVerifier
      (encProd (encProd encTable encNat) encBits) encBool :=
  bool_and'
    (decide_eq' (by polytime) (binary_two_pow.comp (by polytime)))
    (MCSP.computableInPolyTime_checkCertificate_table
      (accept := fun T y out => (tableEntry T y).getD out == out)
      (length_list (encSilentOption encBool))
      (fun T => SizedListEncoding.length_le (encA := encSilentOption encBool) T)
      (by polytime))

/-- The `PartialMCSP` verifier is computable in polynomial time under `encBinary`. -/
theorem computableInPolyTime_verifier_encBinary :
    ComputableInPolyTime verifier (encProd encBinary encBits) encBool :=
  funext verifier_eq_tableVerifier ▸ computableInPolyTime_tableVerifier.comp
    (.of_eq (f := fun p : Instance × List Bool => ((List.ofFn p.1.table, p.1.threshold), p.2))
      fun _ => rfl)

/-- Re-encoding a `PartialMCSP.Instance` from unary threshold encoding (`enc`) to binary threshold
encoding (`encBinary`) is computable in polynomial time. -/
theorem computableInPolyTime_id_enc_encBinary :
    ComputableInPolyTime id enc encBinary := by
  have hconv : ComputableInPolyTime (fun r : List (Option Bool) × ℕ => (r.1, r.2))
      (encProd encTable encUnary) (encProd encTable encNat) := by polytime
  exact (hconv.comp (.of_eq (f := fun x : Instance => (List.ofFn x.table, x.threshold))
    fun _ => rfl)).of_enc_eq fun _ => rfl

/-- The `PartialMCSP` verifier is computable in polynomial time under `enc` (unary threshold). -/
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encProd enc encBits) encBool := by
  have _ : ComputableInPolyTime (fun x => x) enc encBinary := computableInPolyTime_id_enc_encBinary
  exact computableInPolyTime_verifier_encBinary.comp
    (ComputableInPolyTime.prod (by polytime) (by polytime))

/-- **`PartialMCSP` is in `NP`** under `PartialMCSP.enc` (framed `Option Bool` truth table and
unary threshold) [Hirahara2022, ECCC TR22-119, Definition 8.4, p. 30]. -/
theorem mem_NP : PartialMCSP ∈ NP enc :=
  Complexity.mem_NP.2 ⟨MCSP.certPolynomial, verifier, computableInPolyTime_verifier, isVerifier⟩

/-- **`PartialMCSP` is in `NP`** under `PartialMCSP.encBinary` (framed `Option Bool` truth table
and binary threshold) [Ilango2020FOCS, Section II.B; ECCC TR20-183, Section 2.2]. -/
theorem mem_NP_encBinary : PartialMCSP ∈ NP encBinary :=
  Complexity.mem_NP.2
    ⟨MCSP.certPolynomial, verifier, computableInPolyTime_verifier_encBinary, isVerifier_encBinary⟩

/-! ### Polynomial-time reduction from `MCSP` to `PartialMCSP` -/

/-- Embedding a total `MCSP.Instance` as a `PartialMCSP.Instance` with no `*` entries is computable
in polynomial time. -/
theorem computableInPolyTime_ofTotal_encBinary :
    ComputableInPolyTime Instance.ofTotal MCSP.encInstance encBinary := by
  have hmap : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1.map some, p.2))
      (encProd encBits encNat) (encProd encTable encNat) := by polytime
  refine (hmap.comp (.of_eq (f := fun x : MCSP.Instance => (List.ofFn x.table, x.threshold))
    fun _ => rfl)).of_enc_eq fun x => ?_
  simp [encBinary_apply, List.map_ofFn, Instance.ofTotal, Function.comp_def]

/-- `MCSP` reduces to `PartialMCSP` in polynomial time via `Instance.ofTotal`. -/
theorem polyTimeReducible_MCSP_PartialMCSP_encBinary :
    PolyTimeReducible MCSP.encInstance encBinary MCSP PartialMCSP :=
  ⟨Instance.ofTotal, computableInPolyTime_ofTotal_encBinary, fun x => (ofTotal_mem_iff x).symm⟩

end Cslib.PartialMCSP
