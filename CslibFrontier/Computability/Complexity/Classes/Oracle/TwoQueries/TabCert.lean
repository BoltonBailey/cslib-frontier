/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.TabCircuit
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Pad
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.PaddedTable
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Certificates and requests of the checking program

Section 5 of [Fortnow2026] checks one step of the computation by a circuit that decodes the
tableau of the program (`Cslib.Complexity.TwoQueries.exists_tabCircuit`): a request to the proof
system is the satisfiability test of the circuit that finds a clause of the tableau that a small
circuit violates (`Cslib.Circuits.Boolean.SuccinctVerifier.certificateCircuit`), turned into a
formula and padded. This file gathers what the checking program and its analysis need of this.

The first part is the check, of a table of `2 ^ ℓ` bits, that its function, restricted to the `r`
inputs of the labels, satisfies the clauses of a decoded formula. It uses the check of
`Cslib.Circuits.Boolean.SuccinctVerifier.clauseSatPad`, which the proof of [Williams2016] also uses.

## Main results

* `Cslib.Complexity.TwoQueries.exists_tabReq`: the requests, as polynomial-time strings of at
  least a given length that are in `encCNF '' SAT` exactly when the circuit of a certificate is
  satisfiable. The paper pads a request to exactly the given length; the encodings of formulas
  cannot be padded exactly, so the request is at least that long.
* `Cslib.Complexity.TwoQueries.tabCertOk_iff`, `Cslib.Complexity.TwoQueries.tabZOk_iff`: the
  polynomial-time checks of a certificate and of a table.
* `Cslib.Complexity.TwoQueries.tabSat_of_not_mem`, `Cslib.Complexity.TwoQueries.exists_table`,
  `Cslib.Complexity.TwoQueries.exists_cert_of_table`: a certificate with an unsatisfiable circuit
  shows that the program accepts some data, which gives a table, and a small circuit for the table
  gives a certificate.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
open SuccinctVerifier (padSubst restrictPad clauseSatPad clauseSatPad_ofFn_iff)

/-- **A test of all clause numbers below a logarithmic cap is polynomial-time**: the test of the
numbers below `2 ^ min (q a) (c₁ * log₂ (|a| + 1) + c₂)`. -/
private theorem computableInPolyTime_allIdx {α : Type} {enc : α ↪ List Bool} {q : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (c₁ c₂ : ℕ) {body : α → List Bool → Bool}
    (hbody : ComputableInPolyTime (fun p : α × List Bool => body p.1 p.2)
      (encProd enc encBits) encBool) :
    ComputableInPolyTime
      (fun a => (BitString.enumList
        (min (q a) (c₁ * Nat.log 2 ((enc a).length + 1) + c₂))).all (body a)) enc encBool := by
  refine allWithInput (bitsEnumList_of_polyBounded (by polytime)
    ⟨fun L => 2 ^ c₂ * (L + 1) ^ c₁, by fun_prop, fun a => ?_⟩) hbody
  dsimp only
  have hlog : 2 ^ Nat.log 2 ((enc a).length + 1) ≤ (enc a).length + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  calc 2 ^ min (q a) (c₁ * Nat.log 2 ((enc a).length + 1) + c₂)
      ≤ 2 ^ (c₁ * Nat.log 2 ((enc a).length + 1) + c₂) :=
        Nat.pow_le_pow_right two_pos (min_le_right _ _)
    _ = (2 ^ Nat.log 2 ((enc a).length + 1)) ^ c₁ * 2 ^ c₂ := by
        rw [pow_add, pow_mul']
    _ ≤ ((enc a).length + 1) ^ c₁ * 2 ^ c₂ := by gcongr
    _ = 2 ^ c₂ * ((enc a).length + 1) ^ c₁ := mul_comm _ _

/-- **A string for the satisfiability of a circuit**: a polynomial-time map from circuits to the
encodings of formulas, with a satisfiable formula exactly for a satisfiable circuit. -/
private theorem exists_circReq :
    ∃ rq : (Σ n, Circuit signature n 1) → Str, ComputableInPolyTime rq (encCircuit 1) encBits ∧
      ∀ c, rq c ∈ encCNF '' SAT ↔ c ∈ CircuitSAT := by
  obtain ⟨f, hf, hfiff⟩ := CookLevin.SAT_npHard (encCircuit 1) CircuitSAT CircuitSAT.mem_NP
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    .of_eq fun _ => rfl
  exact ⟨fun c => encCNF (f c), henc.comp hf, fun c =>
    (encCNF.injective.mem_set_image).trans (hfiff c).symm⟩

/-- The argument of a request: the argument of the decoder, the certificate, the gate budget and
the length that the request has to reach. -/
structure ReqArg where
  /-- The argument of the decoder. -/
  arg : TabArg
  /-- The certificate. -/
  cert : Str
  /-- The gate budget. -/
  budget : ℕ
  /-- The length that the request has to reach. -/
  len : ℕ

/-- The encoding of the arguments of a request. -/
enc_structure reqEnc : ReqArg where
  arg : tabEnc, cert : encBits, budget : encUnary, len : encUnary

/-- **The requests of the checking program** [Fortnow2026, Section 5.3]: the circuit that
finds a clause of the tableau violated by the circuit of a certificate, turned into a formula, and
padded to at least a given length; it is in `encCNF '' SAT` exactly when the circuit is
satisfiable. -/
theorem exists_tabReq (K : TabData) :
    ∃ req : ReqArg → Str, ComputableInPolyTime req reqEnc encBits ∧
      (∀ a cert s h, h ≤ (req ⟨a, cert, s, h⟩).length) ∧
      ∀ a cert s h, req ⟨a, cert, s, h⟩ ∈ encCNF '' SAT ↔
        (⟨K.q a, SuccinctVerifier.certificateCircuit (K.Dec a) s cert⟩ :
          Σ n, Circuit signature n 1) ∈ CircuitSAT := by
  obtain ⟨rq, hrq, hrqiff⟩ := exists_circReq
  obtain ⟨pd, hpd, hpdiff, hpdlen⟩ :=
    exists_pad (α := ℕ) (enc := encUnary) (m := fun h => h) (by polytime)
  have hB : ComputableInPolyTime (fun x : ReqArg =>
      (⟨K.q x.arg, SuccinctVerifier.certificateCircuit (K.Dec x.arg) x.budget x.cert⟩ :
        Σ n, Circuit signature n 1)) reqEnc (encCircuit 1) :=
    SuccinctVerifier.computableInPolyTime_certificateCircuit (q := fun x : ReqArg => K.q x.arg)
      (r := fun x : ReqArg => K.r x.arg) (s := fun x : ReqArg => x.budget)
      (D := fun x : ReqArg => K.Dec x.arg) (w := fun x : ReqArg => x.cert)
      (by polytime) (by polytime)
      (by polytime) (by polytime)
      (by polytime)
  refine ⟨fun x => pd (x.len, rq ⟨K.q x.arg, SuccinctVerifier.certificateCircuit (K.Dec x.arg)
      x.budget x.cert⟩), ?_, fun a cert s h => hpdlen h _, fun a cert s h => ?_⟩
  · have := hrq.comp hB
    polytime
  · rw [hpdiff, hrqiff]

/-! ### The checks of a certificate and of a table -/

/-- The check that the circuit of a certificate has no satisfying clause number: the circuit that
finds a violated clause is false at every number below the cap `c₁ * log₂ |x| + c₂`. -/
def tabCertOk (K : TabData) (c₁ c₂ : ℕ) (x : ReqArg) : Bool :=
  (BitString.enumList (min (K.q x.arg) (c₁ * Nat.log 2 ((reqEnc x).length + 1) + c₂))).all
    fun idx => !((evalCircuitOutputs (SuccinctVerifier.certificateCircuitCode (K.q x.arg)
      (K.r x.arg) x.budget (K.Dec x.arg).code x.cert) idx).getD 0 false)

theorem computableInPolyTime_tabCertOk (K : TabData) (c₁ c₂ : ℕ) :
    ComputableInPolyTime (tabCertOk K c₁ c₂) reqEnc encBool := by
  have hcode : ComputableInPolyTime (fun x : ReqArg => SuccinctVerifier.certificateCircuitCode
      (K.q x.arg) (K.r x.arg) x.budget (K.Dec x.arg).code x.cert) reqEnc encCode :=
    SuccinctVerifier.computableInPolyTime_certificateCircuitCode
      (q := fun x : ReqArg => K.q x.arg) (r := fun x : ReqArg => K.r x.arg)
      (s := fun x : ReqArg => x.budget) (decoder := fun x : ReqArg => (K.Dec x.arg).code)
      (w := fun x : ReqArg => x.cert)
      (by exact unary_to_binary.comp (by polytime))
      (by polytime) (by polytime)
      (by polytime) (by polytime)
  refine computableInPolyTime_allIdx (by polytime) c₁ c₂ ?_
  have hev : ComputableInPolyTime (fun p : ReqArg × List Bool => evalCircuitOutputs
      (SuccinctVerifier.certificateCircuitCode (K.q p.1.arg) (K.r p.1.arg) p.1.budget
        (K.Dec p.1.arg).code p.1.cert) p.2) (encProd reqEnc encBits) encBits :=
    computableInPolyTime_evalCircuitOutputs (hcode.comp (fst reqEnc encBits))
      (snd reqEnc encBits)
  polytime

/-- The certificate check agrees with the unsatisfiability of the circuit of the certificate, when
the cap covers all the clause numbers. -/
theorem tabCertOk_iff (K : TabData) (c₁ c₂ : ℕ) (x : ReqArg)
    (hcap : K.q x.arg ≤ c₁ * Nat.log 2 ((reqEnc x).length + 1) + c₂) :
    tabCertOk K c₁ c₂ x = true ↔
      (⟨K.q x.arg, SuccinctVerifier.certificateCircuit (K.Dec x.arg) x.budget x.cert⟩ :
        Σ n, Circuit signature n 1) ∉ CircuitSAT := by
  obtain ⟨a, cert, s, h⟩ := x
  have hev (y : BitString (K.q a)) :
      (evalCircuitOutputs (SuccinctVerifier.certificateCircuitCode (K.q a) (K.r a) s
        (K.Dec a).code cert) (List.ofFn y)).getD 0 false =
      (SuccinctVerifier.certificateCircuit (K.Dec a) s cert).eval interpretation y 0 := by
    rw [SuccinctVerifier.certificateCircuitCode_code, evalCircuitOutputs_code,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  simp only [tabCertOk, min_eq_left hcap, List.all_eq_true, BitString.mem_enumList,
    Bool.not_eq_true']
  constructor
  · rintro hall ⟨y, hy⟩
    have := hall (List.ofFn y) (by simp)
    rw [hev, hy] at this
    exact Bool.noConfusion this
  · intro hnot idx hidx
    have hidx' : idx = List.ofFn fun i : Fin (K.q a) => idx[i.val]'(by omega) :=
      List.ext_getElem (by simp [hidx]) (by simp)
    rw [hidx', hev]
    by_contra hne
    exact hnot ⟨_, Bool.eq_true_of_ne_false hne⟩

/-- A certificate whose circuit has no satisfying clause number shows that the program accepts
some data, when the number of steps of the tableau is large enough. -/
theorem tabSat_of_not_mem (K : TabData) {a : TabArg} (hn : tabN a < 2 * tabT a)
    (ht : K.C * (((a.prog.length + 1) ^ K.D + a.clock.length + (a.fixed.length + a.freeLen) + 1) ^
      4 * (2 ^ a.clock.length) ^ 2 + 1) ≤ tabT a) {s : ℕ} {cert : Str}
    (h : (⟨K.q a, SuccinctVerifier.certificateCircuit (K.Dec a) s cert⟩ :
      Σ n, Circuit signature n 1) ∉ CircuitSAT) : TabSat a := by
  obtain ⟨W, -, hW⟩ := (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff _ _ _).1 h
  exact (K.sat_iff a hn ht).1 ⟨_, hW⟩

/-- **A table of a satisfying assignment**: when some data makes the program accept, there is a
table of `2 ^ ℓ` bits whose function, restricted to the labels, satisfies the clauses. -/
theorem exists_table (K : TabData) {a : TabArg} {ℓ : ℕ} (hr : K.r a ≤ ℓ)
    (hsat : (SuccinctVerifier.toCNF (K.Dec a)).Satisfiable) :
    ∃ z : Str, z.length = 2 ^ ℓ ∧
      (SuccinctVerifier.toCNF (K.Dec a)).eval (restrictPad (K.r a) (tableFunction ℓ z)) = true := by
  obtain ⟨σ, hσ⟩ := hsat
  let f : BooleanFunction ℓ := fun y => σ fun i => y ⟨i.val, by omega⟩
  have hf : restrictPad (K.r a) f = σ := by
    funext y
    simp only [restrictPad, f, substitute, padSubst]
    congr 1
    funext i
    simp [i.isLt]
  refine ⟨List.ofFn (truthTable ℓ f), by simp, ?_⟩
  rw [tableFunction_ofFn_truthTable, hf]
  exact hσ

/-- **A small circuit for a table gives a certificate**: if a table satisfies the clauses and is the
truth table of a function of circuit complexity at most `g`, some certificate of the budget `g + 2`
has a circuit with no satisfying clause number. -/
theorem exists_cert_of_table (K : TabData) {a : TabArg} {ℓ g : ℕ} {z : Str}
    (hz : (SuccinctVerifier.toCNF (K.Dec a)).eval
      (restrictPad (K.r a) (tableFunction ℓ z)) = true)
    (f : BooleanFunction ℓ) (hf : List.ofFn (truthTable ℓ f) = z)
    (hc : complexity interpretation (single f) ≤ g) :
    ∃ cert : Str, cert.length = certLength (K.r a) (g + 2) ∧
      (⟨K.q a, SuccinctVerifier.certificateCircuit (K.Dec a) (g + 2) cert⟩ :
        Σ n, Circuit signature n 1) ∉ CircuitSAT := by
  have hcomp := (complexity_substitute_le (padSubst (K.r a) ℓ) f).trans
    (Nat.add_le_add_right hc 2)
  obtain ⟨W, hWc, hWs⟩ := complexity_le_iff.1 hcomp
  have hz' : (SuccinctVerifier.toCNF (K.Dec a)).eval (restrictPad (K.r a) f) = true := by
    rw [← hf, tableFunction_ofFn_truthTable] at hz
    exact hz
  have hW : (SuccinctVerifier.toCNF (K.Dec a)).eval (fun y => W.eval interpretation y 0) =
      true := by
    rw [show (fun y => W.eval interpretation y 0) = restrictPad (K.r a) f from
      funext (Circuit.computes_single_iff.1 hWc)]
    exact hz'
  obtain ⟨w, hwl, hw⟩ := (SuccinctVerifier.exists_not_mem_CircuitSAT_certificateCircuit_iff
    (K.Dec a) (g + 2)).2 ⟨W, hWs, hW⟩
  exact ⟨w, hwl, hw⟩

/-- The argument of the check of a table: the argument of the decoder, the number `ℓ` of inputs
of the function of the table, and the table. -/
structure ZArg where
  /-- The argument of the decoder. -/
  arg : TabArg
  /-- The number of inputs of the function of the table. -/
  ℓ : ℕ
  /-- The table. -/
  table : Str

/-- The encoding of the arguments of the check of a table. -/
enc_structure zEnc : ZArg where
  arg : tabEnc, ℓ : encUnary, table : encBits

/-- The check that a table satisfies all clause numbers below the cap `log₂ |x| + 2`. -/
def tabZOk (K : TabData) (x : ZArg) : Bool :=
  (BitString.enumList (min (K.q x.arg) (1 * Nat.log 2 ((zEnc x).length + 1) + 2))).all
    (clauseSatPad (K.Dec x.arg).code (K.r x.arg) x.ℓ x.table)

theorem computableInPolyTime_tabZOk (K : TabData) :
    ComputableInPolyTime (tabZOk K) zEnc encBool := by
  refine computableInPolyTime_allIdx (by polytime) 1 2 ?_
  have hD' : ComputableInPolyTime (fun p : ZArg × List Bool => (K.Dec p.1.arg).code)
      (encProd zEnc encBits) encCode := by polytime
  have hr' : ComputableInPolyTime (fun p : ZArg × List Bool => K.r p.1.arg)
      (encProd zEnc encBits) encUnary := by polytime
  polytime [clauseSatPad]

/-- The table check agrees with the satisfaction of the clauses by the function of the table, for a
table of `2 ^ ℓ` bits and `r ≤ ℓ`. -/
theorem tabZOk_iff (K : TabData) (a : TabArg) (ℓ : ℕ) (z : Str) (hr : K.r a ≤ ℓ)
    (hz : z.length = 2 ^ ℓ) :
    tabZOk K ⟨a, ℓ, z⟩ = true ↔ (SuccinctVerifier.toCNF (K.Dec a)).eval
      (restrictPad (K.r a) (tableFunction ℓ z)) = true := by
  have hlen : z.length ≤ (zEnc ⟨a, ℓ, z⟩).length := by
    rw [zEnc_apply]
    enc_len
  have hcap : K.q a ≤ 1 * Nat.log 2 ((zEnc ⟨a, ℓ, z⟩).length + 1) + 2 := by
    have h1 : ℓ ≤ Nat.log 2 ((zEnc ⟨a, ℓ, z⟩).length + 1) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h2 := K.q_eq a
    have h3 := K.r_eq a
    omega
  simp only [tabZOk, min_eq_left hcap, List.all_eq_true, BitString.mem_enumList,
    SuccinctVerifier.eval_toCNF_eq_true_iff]
  constructor
  · intro hall y
    exact (clauseSatPad_ofFn_iff hr (K.Dec a) z y).1 (hall (List.ofFn y) (by simp))
  · intro hall idx hidx
    have hidx' : idx = List.ofFn fun i : Fin (K.q a) => idx[i.val]'(by omega) :=
      List.ext_getElem (by simp [hidx]) (by simp)
    rw [hidx']
    exact (clauseSatPad_ofFn_iff hr (K.Dec a) z _).2 (hall _)

end Cslib.Complexity.TwoQueries
