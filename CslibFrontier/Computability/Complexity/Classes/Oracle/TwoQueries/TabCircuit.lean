/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.TableauQ
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The circuit that decodes the tableau of the checking program

[Fortnow2026, Section 5.3] certifies that the checking program accepts some data by a circuit that
decodes the tableau of the run. The run is that of `Cslib.Complexity.TwoQueries.exists_qMachine`,
the machine that runs the program `e` on `delimit s ++ v` for `2 ^ |s|` steps, with `v` the fixed
part of the data followed by a free part of `m` bits, and the tableau has `T = 2 ^ t` steps. The
decoder of the clauses of the tableau is a circuit `Dec a` that is computed from the argument `a`
in polynomial time, and its formula is satisfiable exactly when some free part makes the program
accept (`Cslib.Complexity.TwoQueries.exists_tabCircuit`).

## Main definitions

* `Cslib.Complexity.TwoQueries.TabArg`: the argument of the decoder.
* `Cslib.Complexity.TwoQueries.TabSat`: some free part makes the program accept.

## Main results

* `Cslib.Complexity.TwoQueries.exists_tabCircuit`: the decoder of the clauses of the tableau, its
  polynomial-time construction, and the equivalence of its satisfiability with `TabSat`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Complexity.Diagonal Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau

/-- The argument of the decoder: the program, the clock marker, the fixed part of the data, the
length of the free part, and the number `t` with `T = 2 ^ t` steps of the tableau. -/
structure TabArg where
  /-- The program. -/
  prog : Str
  /-- The clock marker. -/
  clock : Str
  /-- The fixed part of the data. -/
  fixed : Str
  /-- The length of the free part. -/
  freeLen : ℕ
  /-- The number of steps of the tableau is `2 ^ t`. -/
  t : ℕ

/-- The encoding of the arguments. The length of the free part is in binary, so that the length of
a polynomial-time function of an argument is bounded in terms of its logarithm, and the number `t`
is in unary, as the circuit has `t` bits of addresses. -/
enc_structure tabEnc : TabArg where
  prog : encBits, clock : encBits, fixed : encBits, freeLen : encNat, t : encUnary

/-- The number of steps of the tableau. -/
def tabT (a : TabArg) : ℕ := 2 ^ a.t

/-- The fixed prefix of the input of the machine: the program, the clock marker and the fixed
part of the data. -/
def tabPref (a : TabArg) : Str := delimit a.prog ++ (delimit a.clock ++ a.fixed)

/-- The number of inputs of the machine: the prefix and the free part. -/
def tabN (a : TabArg) : ℕ := (tabPref a).length + a.freeLen

/-- Some free part of the data of length `m` makes the program `e`, on the clock marker `s` and
the fixed part `v`, accept within its clock. -/
def TabSat (a : TabArg) : Prop :=
  ∃ π : Str, π.length = a.freeLen ∧ lazyAccepts qClock a.prog a.clock (a.fixed ++ π) = true

/-- The prefix that is given to the decoder: the prefix of the input when it fits in the `n`
inputs of a tableau of `T` steps, and the empty prefix otherwise. -/
private def tabPrefEff (a : TabArg) : Str := if tabN a < 2 * tabT a then tabPref a else []

/-- The number of inputs that is given to the decoder. -/
private def tabNEff (a : TabArg) : ℕ := if tabN a < 2 * tabT a then tabN a else 0

private theorem tabT_pos (a : TabArg) : 0 < tabT a := Nat.two_pow_pos _

private theorem length_tabPrefEff_le (a : TabArg) : (tabPrefEff a).length ≤ tabNEff a := by
  unfold tabPrefEff tabNEff tabN
  split_ifs <;> simp

private theorem tabNEff_lt (a : TabArg) : tabNEff a < 2 * tabT a := by
  have := tabT_pos a
  unfold tabNEff
  split_ifs with h <;> omega

/-- **The decoder of the tableau of the checking program** [Fortnow2026, Section 5.3]. The
clauses of the tableau of the machine of `Cslib.Complexity.TwoQueries.exists_qMachine`, for
`T = 2 ^ t` steps on the `n` inputs, with the fixed prefix of the input given, are decoded by a
circuit `Dec a` with `q a` inputs and `r a` bits for the labels. The circuit is computed in
polynomial time from the argument, and its formula is satisfiable exactly when some free part of
the data makes the program accept, provided that the number of steps is large enough. -/
theorem exists_tabCircuit :
    ∃ (D C S : ℕ) (q r : TabArg → ℕ) (Dec : ∀ a, Circuit signature (q a) (3 * (r a + 1))),
      ComputableInPolyTime q tabEnc encUnary ∧ ComputableInPolyTime r tabEnc encUnary ∧
      ComputableInPolyTime (fun a => (Dec a).code) tabEnc encCode ∧
      (∀ a : TabArg, q a = S + 2 * a.t + 7 ∧ r a = S + 2 * a.t + 5) ∧
      ∀ a : TabArg, tabN a < 2 * tabT a →
        C * (((a.prog.length + 1) ^ D + a.clock.length + (a.fixed.length + a.freeLen) + 1) ^ 4 *
          (2 ^ a.clock.length) ^ 2 + 1) ≤ tabT a →
        ((SuccinctVerifier.toCNF (Dec a)).Satisfiable ↔ TabSat a) := by
  obtain ⟨k, State, hF, hDec, tm, D, C, hspec⟩ := exists_qTableau
  have hT_pt : ComputableInPolyTime tabT tabEnc encNat := by
    unfold tabT
    exact binary_two_pow.comp (by polytime)
  have hpref0 : ComputableInPolyTime tabPref tabEnc encBits := by
    unfold tabPref
    polytime
  have hn0 : ComputableInPolyTime tabN tabEnc encNat := by
    unfold tabN
    polytime
  have hcond : ComputableInPolyTime (fun a => decide (tabN a < 2 * tabT a)) tabEnc encBool := by
    polytime
  have hpref_pt : ComputableInPolyTime tabPrefEff tabEnc encBits := by
    unfold tabPrefEff
    polytime
  have hn_pt : ComputableInPolyTime tabNEff tabEnc encNat := by
    unfold tabNEff
    polytime
  have hex (a : TabArg) :=
    Tableau.Decoder.exists_decoder tm (tabPrefEff a) (tabNEff_lt a) (length_tabPrefEff_le a)
  refine ⟨D, C, slotBits k State, fun a => clauseBits k State (tabT a),
    fun a => labelBits k State (tabT a), fun a => Classical.choose (hex a),
    by polytime [Tableau.clauseBits, Tableau.colBits, Tableau.timeBits],
    by polytime [Tableau.labelBits, Tableau.colBits, Tableau.timeBits],
    ((MIP.computableInPolyTime_decoderCode tm).comp
      (hpref_pt.prod (hn_pt.prod hT_pt))).of_enc_eq fun a =>
        congrArg encCode (Classical.choose_spec (hex a)).1,
    fun a => ?_, fun a hn ht => ?_⟩
  · have h2 : 2 * 2 ^ a.t = 2 ^ (a.t + 1) := by ring
    simp only [Tableau.clauseBits, Tableau.labelBits, Tableau.colBits, Tableau.timeBits, h2,
      tabT, Nat.size_pow]
    omega
  · have hpl : (tabPref a).length = (delimit a.prog).length + ((delimit a.clock).length +
        a.fixed.length) := by simp [tabPref]
    have hvalid : tabNEff a = tabN a ∧ tabPrefEff a = tabPref a := by
      simp [tabNEff, tabPrefEff, hn]
    have hsat := MIP.satisfiable_toCNF_iff_succinctCNF tm (tabNEff_lt a)
      (length_tabPrefEff_le a) (Classical.choose (hex a)) (Classical.choose_spec (hex a)).2.2
    have hpr : tabPref a = delimit a.prog ++ (delimit a.clock ++ a.fixed) := rfl
    rw [hsat, hvalid.1, hvalid.2, hpr]
    have hx : (delimit a.prog ++ (delimit a.clock ++ a.fixed)).length ≤ tabN a := by
      simp only [tabN, tabPref]
      omega
    rw [hspec a.prog a.clock a.fixed (tabN a) (tabT a) hx hn ?_]
    · constructor
      · rintro ⟨π, hπ, hacc⟩
        exact ⟨π, by enc_len [tabN, hpl, length_delimit] at hπ ⊢, hacc⟩
      · rintro ⟨π, hπ, hacc⟩
        exact ⟨π, by simp only [tabN, hpl, length_delimit]; omega, hacc⟩
    · have hsub : tabN a - (delimit a.prog).length - (delimit a.clock).length =
          a.fixed.length + a.freeLen := by
        simp only [tabN, hpl, length_delimit]
        omega
      rw [hsub]
      exact ht

/-- The decoder of the tableau of the checking program, with its numbers and facts, as the data
that the analysis of the checking program uses. -/
structure TabData where
  /-- The exponent of the time bound of the machine of the tableau. -/
  D : ℕ
  /-- The constant of the time bound of the machine of the tableau. -/
  C : ℕ
  /-- The width of the slot field of the labels. -/
  S : ℕ
  /-- The number of the inputs of the decoder. -/
  q : TabArg → ℕ
  /-- The number of bits of a label. -/
  r : TabArg → ℕ
  /-- The decoder of the clauses of the tableau. -/
  Dec : ∀ a, Circuit signature (q a) (3 * (r a + 1))
  q_pt : ComputableInPolyTime q tabEnc encUnary
  r_pt : ComputableInPolyTime r tabEnc encUnary
  code_pt : ComputableInPolyTime (fun a => (Dec a).code) tabEnc encCode
  q_eq : ∀ a : TabArg, q a = S + 2 * a.t + 7
  r_eq : ∀ a : TabArg, r a = S + 2 * a.t + 5
  /-- The formula of the decoder is satisfiable exactly when some free part makes the program
  accept, when the number of steps of the tableau is large enough. -/
  sat_iff : ∀ a : TabArg, tabN a < 2 * tabT a →
    C * (((a.prog.length + 1) ^ D + a.clock.length + (a.fixed.length + a.freeLen) + 1) ^ 4 *
      (2 ^ a.clock.length) ^ 2 + 1) ≤ tabT a →
    ((SuccinctVerifier.toCNF (Dec a)).Satisfiable ↔ TabSat a)

/-- The decoder of the tableau of the checking program exists. -/
theorem nonempty_tabData : Nonempty TabData := by
  obtain ⟨D, C, S, q, r, Dec, hq, hr, hc, hqr, hsat⟩ := exists_tabCircuit
  exact ⟨⟨D, C, S, q, r, Dec, hq, hr, hc, fun a => (hqr a).1, fun a => (hqr a).2, hsat⟩⟩

end Cslib.Complexity.TwoQueries
