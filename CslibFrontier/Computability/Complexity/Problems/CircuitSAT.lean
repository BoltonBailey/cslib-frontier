/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Computability.Circuit.Boolean.WordGatePorts
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
public import Mathlib.Data.ZMod.Defs

/-!
# Circuit satisfiability

`CircuitSAT` is the set of De Morgan circuits with one output that output true on some input
[Arora and Barak, Section 6.1][AroraBarak09]. Circuits are encoded by
`Cslib.Circuits.Boolean.encCircuit`: the number `n` of inputs in unary, then the gates in program
order with wire numbers in binary, then the output wire. Since `n` is written in unary, the
encoding is at least `n` bits long, and an assignment to the inputs fits in a certificate as long
as the encoding.

`CircuitSAT` is `NP`-complete (`Cslib.Complexity.CircuitSAT_npComplete`). It is in `NP`: the
verifier evaluates the circuit on the first `n` bits of the certificate. It is `NP`-hard because
`SAT` reduces to it (`Cslib.Complexity.SAT.polyTimeReducible_CircuitSAT`) and `SAT` is
`NP`-complete by the Cook–Levin theorem. The circuit of a formula (`Cslib.Complexity.SAT.toCircuit`)
has one input for each literal occurrence; a variable is read at the input of its first
occurrence, as for the certificates of `SAT.verifier`. Its gates come in blocks of three, one block
for each literal and one for the end of each clause, which keep the disjunction of the current
clause and the conjunction of the finished clauses at fixed offsets from the end.

## Main definitions

* `Cslib.Complexity.SignatureCircuitSAT`: the satisfiable single-output circuits over an arbitrary
  Boolean signature and interpretation.
* `Cslib.Complexity.CircuitSAT`: the satisfiable De Morgan circuits with one output.
* `Cslib.Complexity.CircuitSAT.verifier`: evaluation on the first bits of a certificate.
* `Cslib.Complexity.SAT.toCircuit`: the circuit of a formula in conjunctive normal form.

## Main results

* `Cslib.Complexity.signatureCircuitSAT_boolean`: specializing `SignatureCircuitSAT` to the De
  Morgan basis recovers `CircuitSAT`.
* `Cslib.Complexity.CircuitSAT.mem_NP`: circuit satisfiability is in `NP`.
* `Cslib.Complexity.SAT.toCircuit_mem_CircuitSAT_iff`: the circuit of a formula is satisfiable
  exactly when the formula is.
* `Cslib.Complexity.SAT.size_toCircuit`: the circuit uses three gates per literal occurrence,
  three per clause, and three constant gates.
* `Cslib.Complexity.SAT.exists_wordGatePorts`: `SAT.toCircuit` yields an injective word-indexed
  system of binary gate equations whose solutions extending each input assignment characterize
  evaluation of the formula.
* `Cslib.Complexity.SAT.computableInPolyTime_toCircuit`,
  `Cslib.Complexity.SAT.polyTimeReducible_CircuitSAT`: `SAT` reduces to `CircuitSAT` in
  polynomial time.
* `Cslib.Complexity.CircuitSAT_npHard`, `Cslib.Complexity.CircuitSAT_npComplete`: circuit
  satisfiability is `NP`-hard and `NP`-complete.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM Cslib.Logic.PL

/-- **Circuit satisfiability over an arbitrary Boolean signature**: the single-output circuits
over `σ` that output `true` under `I` on some input. -/
def SignatureCircuitSAT {σ : Signature} (I : Interpretation σ Bool) :
    Set (Σ n, Circuit σ n 1) :=
  {c | ∃ x : BitString c.1, c.2.eval I x 0 = true}

/-- Membership in `SignatureCircuitSAT I`. -/
theorem mem_SignatureCircuitSAT {σ : Signature} {I : Interpretation σ Bool}
    {c : Σ n, Circuit σ n 1} :
    c ∈ SignatureCircuitSAT I ↔ ∃ x : BitString c.1, c.2.eval I x 0 = true :=
  Iff.rfl

/-- **Circuit satisfiability**: the De Morgan circuits with one output that output true on some
input [Arora and Barak, Section 6.1][AroraBarak09]. -/
def CircuitSAT : Set (Σ n, Circuit signature n 1) :=
  {c | ∃ x : BitString c.1, c.2.eval interpretation x 0 = true}

/-- Specializing `SignatureCircuitSAT` to the De Morgan basis recovers `CircuitSAT`. -/
@[simp]
theorem signatureCircuitSAT_boolean :
    SignatureCircuitSAT interpretation = CircuitSAT := rfl

theorem mem_CircuitSAT {c : Σ n, Circuit signature n 1} :
    c ∈ CircuitSAT ↔ ∃ x : BitString c.1, c.2.eval interpretation x 0 = true :=
  Iff.rfl

namespace CircuitSAT

/-! ### Membership in `NP` -/

/-- The verifier for `CircuitSAT`: evaluate the circuit on the first bits of the certificate,
reading missing bits as `false`. -/
def verifier : (Σ n, Circuit signature n 1) × List Bool → Bool
  | (c, w) => c.2.eval interpretation (fun i => w.getD i false) 0

/-- `CircuitSAT.verifier` verifies `CircuitSAT` with certificates as long as the encoded
circuit. -/
theorem isVerifier : ∀ a, a ∈ CircuitSAT ↔
    ∃ w : List Bool, w.length = Polynomial.X.eval ((encCircuit 1) a).length ∧
    verifier (a, w) = true := by
  refine mem_iff_exists_certificate_of_padding (fun c w _ hw => ⟨_, hw⟩) fun c ⟨x, hx⟩ => ?_
  refine ⟨List.ofFn x, by simpa using le_length_encCircuit c, fun k => ?_⟩
  rw [verifier]
  convert hx using 3 with i
  rw [List.getD_append _ _ _ _ (by simp), List.getD_ofFn]

/-- The `CircuitSAT` verifier is polynomial-time, on certificates of arbitrary length. -/
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encProd (encCircuit 1) encBits) encBool := by
  fun_prop [verifier]

/-- **Circuit satisfiability is in `NP`**, with certificates as long as the encoded circuit. -/
theorem mem_NP : CircuitSAT ∈ NP (encCircuit 1) :=
  Cslib.Complexity.mem_NP.2 ⟨Polynomial.X, verifier, computableInPolyTime_verifier, isVerifier⟩

end CircuitSAT

/-! ### The circuit of a formula -/

namespace SAT

/-- The instructions building the circuit of a formula: each literal of each clause, flagged
`false`, and after each clause an end marker flagged `true` (with a placeholder literal). -/
def circuitSteps (φ : CNF ℕ) : List (Literal ℕ × Bool) :=
  φ.flatMap fun c => c.map (·, false) ++ [((0, false), true)]

/-- The three gates of one instruction, when the three gates before it are the wires `p`, `p + 1`
and `p + 2`, the last two holding the disjunction of the current clause so far and the
conjunction of the finished clauses. For the literal `(v, b)` read at input `i`, the gates compute
the literal, add it to the clause and copy the conjunction. At the end of a clause they compute
the conjunction with the clause, restart the clause at `false` and copy the conjunction. -/
def circuitBlock (p i : ℕ) (b e : Bool) : List (Op × List ℕ) :=
  if e then [(.and, [p + 2, p + 1]), (.const false, []), (.or, [p + 3, p + 3])]
  else [if b then (.or, [i, i]) else (.not, [i]), (.or, [p + 1, p + 3]), (.and, [p + 2, p + 2])]

/-- The gates of the circuit of a formula with `n` literal occurrences: three constant gates
starting the clause at `false` and the conjunction at `true`, then the block of each instruction.
The block of instruction `t` follows the gates `3 t`, `3 t + 1`, `3 t + 2`, which are the wires
`n + 3 t`, `n + 3 t + 1` and `n + 3 t + 2`. -/
def circuitGates (φ : CNF ℕ) : List (Op × List ℕ) :=
  [(.const false, []), (.const false, []), (.const true, [])] ++
    (circuitSteps φ).zipIdx.flatMap fun (((v, b), e), idx) =>
      circuitBlock (φ.vars.length + 3 * idx) (φ.vars.idxOf v) b e

/-- The code of the circuit of a formula: its gates and, as output, the last conjunction. -/
def circuitCode (φ : CNF ℕ) : List (Op × List ℕ) × List ℕ :=
  (circuitGates φ, [φ.vars.length + 3 * (circuitSteps φ).length + 2])

private theorem length_circuitBlock (p i : ℕ) (b e : Bool) : (circuitBlock p i b e).length = 3 := by
  cases e <;> cases b <;> rfl

/-- The circuit of a formula has three gates for each instruction, and three more. -/
private theorem length_circuitGates (φ : CNF ℕ) :
    (circuitGates φ).length = 3 * (circuitSteps φ).length + 3 := by
  rw [circuitGates, List.length_append, List.length_flatMap_of_forall_length_eq
    (fun _ _ => length_circuitBlock ..), List.length_zipIdx]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem isCodeFrom_circuitBlock {n k i : ℕ} (b e : Bool) (hi : e = false → i < n) :
    Program.IsCodeFrom signature n (3 * k + 3) (circuitBlock (n + 3 * k) i b e) := by
  cases e
  · have hi := hi rfl
    cases b <;> refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] <;> omega
  · refine ⟨⟨rfl, ?_⟩, ⟨rfl, nofun⟩, ⟨rfl, ?_⟩, trivial⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;> omega

private theorem isCodeFrom_circuitBlocks (φ : CNF ℕ) (steps : List (Literal ℕ × Bool)) (k : ℕ)
    (h : ∀ s ∈ steps, s.2 = false → s.1.1 ∈ φ.vars) :
    Program.IsCodeFrom signature φ.vars.length (3 * k + 3) ((steps.zipIdx k).flatMap fun s =>
      circuitBlock (φ.vars.length + 3 * s.2) (φ.vars.idxOf s.1.1.1) s.1.1.2 s.1.2) := by
  induction steps generalizing k with
  | nil => simp [Program.IsCodeFrom]
  | cons s steps ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, Program.isCodeFrom_append, length_circuitBlock]
    exact ⟨isCodeFrom_circuitBlock _ _ fun he =>
      List.idxOf_lt_length_iff.2 (h s (List.mem_cons_self ..) he),
      by simpa only [Nat.mul_add, Nat.add_assoc] using
        ih (k + 1) fun s' hs' => h s' (List.mem_cons_of_mem _ hs')⟩

/-- Every literal instruction reads a variable of the formula. -/
private theorem mem_vars_of_mem_circuitSteps {φ : CNF ℕ} {s : Literal ℕ × Bool}
    (hs : s ∈ circuitSteps φ) (he : s.2 = false) : s.1.1 ∈ φ.vars := by
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.1 hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hs
    exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl⟩, rfl⟩
  · simp [List.mem_singleton.1 hs] at he

/-- The circuit code of a formula is the code of a circuit with one output. -/
theorem isSome_ofCode_circuitCode (φ : CNF ℕ) :
    (Circuit.ofCode φ.vars.length 1 (circuitCode φ) : Option (Circuit signature _ 1)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨(Program.isCodeFrom_append _ _ _).2 ⟨by simp [Program.IsCodeFrom],
    by simpa using isCodeFrom_circuitBlocks φ (circuitSteps φ) 0 fun s hs =>
      mem_vars_of_mem_circuitSteps hs⟩, rfl, ?_⟩
  simp only [circuitCode, length_circuitGates, List.mem_singleton, forall_eq]; omega

/-- **The circuit of a formula**: one input for each literal occurrence, and the gates of
`circuitCode`. -/
def toCircuit (φ : CNF ℕ) : Σ n, Circuit signature n 1 :=
  ⟨φ.vars.length, (Circuit.ofCode _ 1 (circuitCode φ)).get (isSome_ofCode_circuitCode φ)⟩

private theorem code_toCircuit (φ : CNF ℕ) : (toCircuit φ).2.code = circuitCode φ :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-! ### Correctness of the circuit of a formula -/

/-- The values of the last two gates after an instruction: the disjunction of the current clause
so far and the conjunction of the finished clauses. -/
private def circuitState (τ : ℕ → Bool) (s : Bool × Bool) (t : Literal ℕ × Bool) : Bool × Bool :=
  if t.2 then (false, s.2 && s.1) else (s.1 || t.1.eval τ, s.2)

private theorem evalCode_circuitBlock (V : List Bool) (p i : ℕ) (b e : Bool)
    (hV : V.length = p + 3) (hi : e = false → i < p) :
    evalCode interpretation false V (circuitBlock p i b e) = V ++ (if e then
      [V.getD (p + 2) false && V.getD (p + 1) false, false,
        V.getD (p + 2) false && V.getD (p + 1) false]
      else [V.getD i false == b, V.getD (p + 1) false || (V.getD i false == b),
        V.getD (p + 2) false]) := by
  cases e
  · have hi := hi rfl
    cases b <;>
    simp [circuitBlock, evalCode, evalCodeStep, interpretation, hV, show i < p + 3 by omega,
      show p + 1 < p + 3 by omega, show p + 2 < p + 3 by omega]
  · simp [circuitBlock, evalCode, evalCodeStep, interpretation, hV]

/-- The blocks of instructions `k, k + 1, …` keep the state of `circuitState`: after them, the
last gate holds the conjunction computed from the state before them. -/
private theorem evalCode_flatMap (φ : CNF ℕ) (x : List Bool) (hx : x.length = φ.vars.length)
    (steps : List (Literal ℕ × Bool)) (hsteps : ∀ t ∈ steps, t.2 = false → t.1.1 ∈ φ.vars)
    (k : ℕ) (V : List Bool) (s : Bool × Bool) (hV : V.length = φ.vars.length + 3 * k + 3)
    (hx' : x <+: V) (h₁ : V.getD (φ.vars.length + 3 * k + 1) false = s.1)
    (h₂ : V.getD (φ.vars.length + 3 * k + 2) false = s.2) :
    (evalCode interpretation false V ((steps.zipIdx k).flatMap fun s =>
      circuitBlock (φ.vars.length + 3 * s.2) (φ.vars.idxOf s.1.1.1) s.1.1.2 s.1.2)).getD
      (φ.vars.length + 3 * (k + steps.length) + 2) false =
      (steps.foldl (circuitState (assignment φ x)) s).2 := by
  induction steps generalizing k V s with
  | nil => rwa [List.zipIdx_nil, List.flatMap_nil, evalCode_nil]
  | cons t steps ih =>
    obtain ⟨⟨v, b⟩, e⟩ := t
    have hv : e = false → φ.vars.idxOf v < φ.vars.length := fun he =>
      List.idxOf_lt_length_iff.2 (hsteps _ (List.mem_cons_self ..) he)
    rw [List.zipIdx_cons, List.flatMap_cons, evalCode_append, List.foldl_cons, List.length_cons,
      evalCode_circuitBlock V (φ.vars.length + 3 * k) (φ.vars.idxOf v) b e hV
        fun he => by have := hv he; omega,
      show k + (steps.length + 1) = k + 1 + steps.length by ring]
    have hread (he : e = false) : V[φ.vars.idxOf v]?.getD false = assignment φ x v := by
      have := hv he
      rw [assignment, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem _ _ (by omega), hx'.getElem]
    refine ih (fun t ht => hsteps t (List.mem_cons_of_mem _ ht)) (k + 1) _ _ ?_
      (hx'.trans (List.prefix_append _ _)) ?_ ?_
    · cases e <;> exact (List.length_append ..).trans (congrArg (· + 3) hV)
    · rw [show φ.vars.length + 3 * (k + 1) + 1 = V.length + 1 by omega,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, h₁]
      cases e
      · simp [circuitState, hread rfl]
      · simp [circuitState]
    · rw [show φ.vars.length + 3 * (k + 1) + 2 = V.length + 2 by omega,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, h₁, h₂]
      cases e <;> simp [circuitState]

private theorem foldl_circuitState_clause (τ : ℕ → Bool) (c : Clause ℕ) (a g : Bool) :
    (c.map (·, false)).foldl (circuitState τ) (a, g) = (a || c.eval τ, g) := by
  induction c generalizing a with
  | nil => simp
  | cons l c ih => simp [circuitState, ih, Bool.or_assoc]

private theorem foldl_circuitState (τ : ℕ → Bool) (φ : CNF ℕ) (g : Bool) :
    (circuitSteps φ).foldl (circuitState τ) (false, g) = (false, g && φ.eval τ) := by
  induction φ generalizing g with
  | nil => simp [circuitSteps]
  | cons c φ ih =>
    simp only [circuitSteps, List.flatMap_cons, List.foldl_append, foldl_circuitState_clause,
      Bool.false_or] at ih ⊢
    simp [circuitState, ih, Bool.and_assoc]

/-- **The circuit of a formula evaluates it**: on input `x`, it outputs the value of the formula
under the assignment giving each variable the input bit at its first occurrence
(`SAT.assignment`). -/
theorem eval_toCircuit (φ : CNF ℕ) (x : BitString (toCircuit φ).1) :
    (toCircuit φ).2.eval interpretation x 0 = φ.eval (assignment φ (List.ofFn x)) := by
  rw [Circuit.eval_eq_evalOutput]
  have hcode := code_toCircuit φ
  have hout : ((toCircuit φ).2.outputs 0).toNat =
      φ.vars.length + 3 * (circuitSteps φ).length + 2 := by
    simpa [Circuit.code, circuitCode] using congrArg (fun c => c.2.headD 0) hcode
  rw [hout, show (toCircuit φ).2.code.1 = circuitGates φ by rw [hcode]; rfl, evalOutput,
    circuitGates, evalCode_append, show evalCode interpretation false (List.ofFn x)
      [(Op.const false, []), (Op.const false, []), (Op.const true, [])] =
      List.ofFn x ++ [false, false, true] by simp [evalCode, evalCodeStep, interpretation]]
  have hn : (List.ofFn x).length = φ.vars.length := List.length_ofFn
  simpa [foldl_circuitState] using evalCode_flatMap φ (List.ofFn x) hn (circuitSteps φ)
    (fun t ht => mem_vars_of_mem_circuitSteps ht) 0 (List.ofFn x ++ [false, false, true])
    (false, true) (by simp only [List.length_append, hn]; rfl) (List.prefix_append _ _)
    (by rw [← hn, List.getD_append_right _ _ _ _ (by omega)]; simp)
    (by rw [← hn, List.getD_append_right _ _ _ _ (by omega)]; simp)

/-- The circuit of a formula is satisfiable exactly when the formula is. -/
theorem toCircuit_mem_CircuitSAT_iff (φ : CNF ℕ) : toCircuit φ ∈ CircuitSAT ↔ φ ∈ SAT := by
  rw [mem_CircuitSAT, mem_SAT]
  refine ⟨fun ⟨x, hx⟩ => ⟨_, (eval_toCircuit φ x).symm.trans hx⟩, fun ⟨τ, hτ⟩ =>
    ⟨fun i => τ (φ.vars[i.val]'i.isLt), ?_⟩⟩
  rw [eval_toCircuit]
  refine (CNF.eval_congr fun v hv => ?_).trans hτ
  have hlt := List.idxOf_lt_length_iff.2 hv
  exact (List.getD_ofFn_of_lt _ hlt _).trans (congrArg τ (List.getElem_idxOf hlt))

/-- The circuit uses three gates per literal occurrence, three per clause, and three constants. -/
theorem size_toCircuit (φ : CNF ℕ) :
    (toCircuit φ).2.size = 3 * (φ.vars.length + φ.length) + 3 := by
  have hsteps : (circuitSteps φ).length = φ.vars.length + φ.length := by
    simp [circuitSteps, List.length_flatMap, CNF.length_vars, List.sum_map_add, List.map_const']
  rw [← Circuit.length_code_fst, code_toCircuit]
  exact (length_circuitGates φ).trans (by rw [hsteps])

/-- Every CNF formula has an injective word-indexed system of binary gate equations using
logarithmically many label bits (chosen from the wire count of `SAT.toCircuit`). For every input
assignment `x`, a valuation extending `x` on the input words satisfies the gate equations and sets
the designated output word to `true` exactly when the formula evaluates to `true` under
`SAT.assignment`. (The supply embedding is not claimed acyclic; unused pins of unary or constant
gates may loop back to the gate itself.) -/
theorem exists_wordGatePorts (φ : CNF ℕ) :
    let w := Nat.clog 2 (5 * (φ.vars.length + (3 * (φ.vars.length + φ.length) + 3)))
    ∃ (input : Fin φ.vars.length ↪ (Fin w → ZMod 2))
      (output : Fin w → ZMod 2)
      (gate : (Fin w → ZMod 2) → Option (Bool → Bool → Bool))
      (supply : ({g // (gate g).isSome} × ZMod 2) ↪ ((Fin w → ZMod 2) × ZMod 2)),
      ∀ x : BitString φ.vars.length,
        (∃ val : (Fin w → ZMod 2) → Bool, (∀ i, val (input i) = x i) ∧ val output = true ∧
          ∀ g f (hf : gate g = some f), val g =
            f (val (supply (⟨g, by simp [hf]⟩, 0)).1) (val (supply (⟨g, by simp [hf]⟩, 1)).1)) ↔
        φ.eval (assignment φ (List.ofFn x)) = true := by
  dsimp only
  have hn : (toCircuit φ).1 = φ.vars.length := rfl
  have hroom := Nat.le_pow_clog Nat.one_lt_two
    (5 * (φ.vars.length + (3 * (φ.vars.length + φ.length) + 3)))
  obtain ⟨input, output, gate, supply, h⟩ := (toCircuit φ).2.exists_wordGatePorts interpretation
    (toCircuit φ).2.fanInAtMost_two (by simpa only [hn, size_toCircuit] using hroom)
  exact ⟨input, output, gate, supply, fun x => (h x).trans (eval_toCircuit φ x ▸ Iff.rfl)⟩

/-- On the 1-literal CNF `[[(0, true)]]`, the same returned word-indexed system of gate equations
simultaneously admits the all-`true` input and rejects the all-`false` input. -/
private example :
    let φ : CNF ℕ := [[(0, true)]]
    let w := Nat.clog 2 (5 * (φ.vars.length + (3 * (φ.vars.length + φ.length) + 3)))
    ∃ (input : Fin φ.vars.length ↪ (Fin w → ZMod 2))
      (output : Fin w → ZMod 2)
      (gate : (Fin w → ZMod 2) → Option (Bool → Bool → Bool))
      (supply : ({g // (gate g).isSome} × ZMod 2) ↪ ((Fin w → ZMod 2) × ZMod 2)),
      let admits (x : BitString φ.vars.length) :=
        ∃ val : (Fin w → ZMod 2) → Bool, (∀ i, val (input i) = x i) ∧ val output = true ∧
          ∀ g f (hf : gate g = some f), val g =
            f (val (supply (⟨g, by simp [hf]⟩, 0)).1) (val (supply (⟨g, by simp [hf]⟩, 1)).1)
      admits (fun _ => true) ∧ ¬ admits (fun _ => false) := by
  let φ : CNF ℕ := [[(0, true)]]
  obtain ⟨input, output, gate, supply, h⟩ := exists_wordGatePorts φ
  exact ⟨input, output, gate, supply, (h (fun _ => true)).mpr (by decide),
    fun hx => absurd ((h (fun _ => false)).mp hx) (by decide)⟩

/-! ### The reduction is polynomial-time -/

open ComputableInPolyTime

/-- Listing the instructions of the circuit of a formula is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_circuitSteps
    : ComputableInPolyTime circuitSteps encCNF
    (encList (encProd (encProd encNat encBool) encBool)) := by
  unfold circuitSteps encCNF
  fun_prop

/-- Writing the block of an instruction is polynomial-time, from the position `p` and the input
`i` in unary; the gates use their binary numbers. -/
private theorem computableInPolyTime_circuitBlock :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × Bool => circuitBlock q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) encBool) encBool) (encList encGate) := by
  polytime [circuitBlock]

/-- Writing the gates of the circuit of a formula is polynomial-time. -/
private theorem computableInPolyTime_circuitGates :
    ComputableInPolyTime circuitGates encCNF (encList encGate) := by
  have _ := computableInPolyTime_circuitBlock.comp (by polytime : ComputableInPolyTime
    (fun p : CNF ℕ × ((Literal ℕ × Bool) × ℕ) =>
      (((p.1.vars.length + 3 * p.2.2, p.1.vars.idxOf p.2.1.1.1), p.2.1.1.2), p.2.1.2))
    (encProd encCNF (encProd (encProd (encProd encNat encBool) encBool) encUnary))
    (encProd (encProd (encProd encUnary encUnary) encBool) encBool))
  polytime [circuitGates]

/-- Building the circuit of a formula is polynomial-time, from the encoding `encCNF` of formulas
to the binary encoding `encCircuit 1` of circuits. -/
theorem computableInPolyTime_toCircuit :
    ComputableInPolyTime toCircuit encCNF (encCircuit 1) := by
  refine ((by polytime : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary).prod
    (computableInPolyTime_circuitGates.prod
      (cons' (by polytime : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.vars.length + 3 * (circuitSteps φ).length + 2) encCNF encNat)
        (const [])))).of_enc_eq
    fun φ => by rw [encCircuit_apply, code_toCircuit]; rfl

/-- **`SAT` reduces to `CircuitSAT`** in polynomial time. -/
theorem polyTimeReducible_CircuitSAT : PolyTimeReducible encCNF (encCircuit 1) SAT CircuitSAT :=
  ⟨toCircuit, computableInPolyTime_toCircuit,
    fun φ => (toCircuit_mem_CircuitSAT_iff φ).symm⟩

end SAT

/-- Circuit satisfiability is `NP`-hard. -/
theorem CircuitSAT_npHard : NPHard (encCircuit 1) CircuitSAT :=
  CookLevin.SAT_npHard.trans SAT.polyTimeReducible_CircuitSAT

/-- **Circuit satisfiability is `NP`-complete**, for the binary encoding of circuits
`encCircuit 1` [Arora and Barak, Section 6.1][AroraBarak09]. -/
theorem CircuitSAT_npComplete : NPComplete (encCircuit 1) CircuitSAT :=
  ⟨CircuitSAT.mem_NP, CircuitSAT_npHard⟩

end Cslib.Complexity
