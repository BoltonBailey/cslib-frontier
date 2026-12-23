/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.HornSAT
public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.Layout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Logspace `P`-completeness of `HornSAT` and `DualHornSAT`

This module establishes the logspace `P`-completeness of Horn satisfiability (`HornSAT`)
[Papadimitriou, Chapter 8][Papadimitriou94] and dual Horn satisfiability (`DualHornSAT`), via a
direct reduction from `MonotoneCircuitValueᶜ`:

* **Direct logspace reduction from `MonotoneCircuitValueᶜ` to `HornSAT`**
  (`Cslib.Complexity.HornSAT.mcvToHornCNF`): each wire `w` of a monotone circuit becomes a
  propositional variable, inputs and constants become unit clauses, each `and` gate `w = a ∧ b`
  becomes `¬a ∨ ¬b ∨ w`, each `or` gate `w = a ∨ b` becomes `¬a ∨ w` and `¬b ∨ w`, and the output
  wire is denied by `¬out`. Every clause has at most one positive literal (`IsHorn`), and the
  formula is satisfiable iff the circuit outputs `false`
  (`Cslib.Complexity.HornSAT.mcvToHornCNF_mem_HornSAT_iff`). Single-pass streaming folds
  (`streamFold_pair_sum` with `frameValueReader` for gate clauses and a single-bit `InputReader`
  for input clauses) realize the reduction in logarithmic space
  (`Cslib.Complexity.HornSAT.computableInLogSpace_mcvToHornCNF`).
* **Logspace `P`-completeness and `DualHornSAT` transfer**: composing with the logspace
  `P`-completeness of `MonotoneCircuitValue` (`MonotoneCircuitValue.logSpaceHard`, via
  [Goldschlager1977]) and closure of `P` under complement yields logspace `P`-completeness of
  `HornSAT` (`Cslib.Complexity.HornSAT.logSpaceComplete`). Polarity flipping (`CNF.flip`) is
  realized by a 14-state zero-workspace finite-state transducer
  (`Cslib.Complexity.DualHornSAT.computableInLogSpace_flip`), transferring logspace `P`-completeness
  to `DualHornSAT` (`Cslib.Complexity.DualHornSAT.logSpaceComplete`).
* **Logspace collapse consequences**: `HornSAT ∈ L ↔ P = L` and `DualHornSAT ∈ L ↔ P = L`.

## Main definitions

* `Cslib.Complexity.HornSAT.mcvToHornCNF`: Horn CNF encoding of a monotone circuit instance with
  denied output.

## Main results

* `Cslib.Complexity.HornSAT.isHorn_mcvToHornCNF`,
  `Cslib.Complexity.HornSAT.mcvToHornCNF_mem_HornSAT_iff`,
  `Cslib.Complexity.HornSAT.computableInLogSpace_mcvToHornCNF`,
  `Cslib.Complexity.HornSAT.logSpaceReducible_compl_monotoneCircuitValue`: correctness and logspace
  computability of the reduction.
* `Cslib.Complexity.HornSAT.logSpaceHard`, `Cslib.Complexity.HornSAT.logSpaceComplete`,
  `Cslib.Complexity.HornSAT.mem_L_iff_forall_P_eq_L`: logspace `P`-completeness of `HornSAT`.
* `Cslib.Complexity.DualHornSAT.computableInLogSpace_flip`,
  `Cslib.Complexity.DualHornSAT.logSpaceReducible_from_hornSAT`,
  `Cslib.Complexity.DualHornSAT.logSpaceReducible_hornSAT`,
  `Cslib.Complexity.DualHornSAT.logSpaceHard`, `Cslib.Complexity.DualHornSAT.logSpaceComplete`,
  `Cslib.Complexity.DualHornSAT.mem_L_iff_forall_P_eq_L`: logspace `P`-completeness of
  `DualHornSAT`.

## References

* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Direct reduction from `MonotoneCircuitValueᶜ` to `HornSAT` -/

namespace HornSAT

open MonotoneCircuitValueInstance

/-- Clauses encoding one monotone gate (read in the De Morgan basis) at output wire `w`. -/
private def gateClausesOf (w : ℕ) (g : Boolean.Op × List ℕ) : CNF ℕ :=
  if decide (g.1 = .const false) then [[(w, false)]]
  else if decide (g.1 = .const true) then [[(w, true)]]
  else if decide (g.1 = .and) then [[(g.2.getD 0 0, false), (g.2.getD 1 0, false), (w, true)]]
  else if decide (g.1 = .or) then
    [[(g.2.getD 0 0, false), (w, true)], [(g.2.getD 1 0, false), (w, true)]]
  else []

/-- Gate clauses for a gate list starting at wire `n` (`gate j` has wire number `n + j`). -/
private def gateClauses (n : ℕ) (gates : List (Boolean.Op × List ℕ)) : CNF ℕ :=
  (gates.zipIdx n).flatMap fun p => gateClausesOf p.2 p.1

/-- Input unit clauses `[(i, bits[i])]` for `i < bits.length`. -/
private def inputClauses (bits : List Bool) : CNF ℕ :=
  bits.zipIdx.map fun p => [(p.2, p.1)]

/-- Deterministic logspace transformation mapping a `MonotoneCircuitValueInstance` to a Horn CNF
formula `mcvToHornCNF x` that is satisfiable **iff** `x ∉ MonotoneCircuitValue`.

Wire `i < x.arity` carries input `x.input i` via the unit clause `[(i, x.input i)]`, gate `j`
at wire `w = x.arity + j` is encoded by `[(w, b)]` for `.const b`, `[(a, false), (b, false),
(w, true)]` for `.and a b`, and `[(a, false), (w, true)]`, `[(b, false), (w, true)]` for `.or a b`,
and the output wire is denied by `[(out, false)]`. -/
@[expose] def mcvToHornCNF (x : MonotoneCircuitValueInstance) : CNF ℕ :=
  ((x.gateList.zipIdx x.arity).flatMap fun
      | ((.const b, _), w) => [[(w, b)]]
      | ((.and, args), w) => [[(args.getD 0 0, false), (args.getD 1 0, false), (w, true)]]
      | ((.or, args), w) =>
          [[(args.getD 0 0, false), (w, true)], [(args.getD 1 0, false), (w, true)]]
      | ((.not, _), _) => []) ++
    [[((x.circuit.outputs 0).toNat, false)]] ++
    ((List.ofFn x.input).zipIdx.map fun (b, i) => [(i, b)])

private theorem mcvToHornCNF_eq_parts (x : MonotoneCircuitValueInstance) :
    mcvToHornCNF x =
      gateClauses x.arity x.gateList ++
        [[((x.circuit.outputs 0).toNat, false)]] ++
        inputClauses (List.ofFn x.input) := by
  unfold mcvToHornCNF gateClauses inputClauses
  congr 2
  refine List.flatMap_congr fun p _ => ?_
  rcases p with ⟨⟨op, args⟩, w⟩
  cases op with
  | const b => cases b <;> rfl
  | _ => rfl

/-- Every formula produced by `mcvToHornCNF` is syntactically Horn. -/
theorem isHorn_mcvToHornCNF (x : MonotoneCircuitValueInstance) :
    (mcvToHornCNF x).IsHorn := by
  rw [mcvToHornCNF_eq_parts]
  intro cl hcl
  simp only [List.mem_append, List.mem_singleton, gateClauses, inputClauses, List.mem_flatMap,
    List.mem_map] at hcl
  rcases hcl with (⟨⟨⟨op, args⟩, w⟩, -, hc⟩ | rfl) | ⟨⟨b, i⟩, -, rfl⟩
  · cases op with
    | const b =>
      cases b
      · rw [show gateClausesOf w (.const false, args) = [[(w, false)]] from rfl,
          List.mem_singleton] at hc
        subst hc
        simp [Clause.IsHorn]
      · rw [show gateClausesOf w (.const true, args) = [[(w, true)]] from rfl,
          List.mem_singleton] at hc
        subst hc
        simp [Clause.IsHorn]
    | not =>
      rw [show gateClausesOf w (.not, args) = [] from rfl] at hc
      simp at hc
    | and =>
      rw [show gateClausesOf w (.and, args) =
          [[(args.getD 0 0, false), (args.getD 1 0, false), (w, true)]] from rfl,
        List.mem_singleton] at hc
      subst hc
      simp [Clause.IsHorn]
    | or =>
      rw [show gateClausesOf w (.or, args) =
          [[(args.getD 0 0, false), (w, true)], [(args.getD 1 0, false), (w, true)]] from rfl,
        List.mem_cons, List.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [Clause.IsHorn]
  · simp [Clause.IsHorn]
  · cases b <;> simp [Clause.IsHorn]

/-- **Correctness of `mcvToHornCNF`**: the Horn CNF formula is satisfiable iff the monotone circuit
instance evaluates to `false`. -/
theorem mcvToHornCNF_mem_HornSAT_iff (x : MonotoneCircuitValueInstance) :
    mcvToHornCNF x ∈ HornSAT ↔ x ∉ MonotoneCircuitValue := by
  change (mcvToHornCNF x).IsHorn ∧ (mcvToHornCNF x).Satisfiable ↔ _
  rw [and_iff_right (isHorn_mcvToHornCNF x), mcvToHornCNF_eq_parts]
  set p := x.circuit.program
  set tr := p.trace Monotone.interpretation x.input
  have hgate_ok (op : Monotone.Op) (args : Fin (Monotone.signature.Arity op) → ℕ)
      (w : ℕ) (σ : ℕ → Bool) :
      (∀ cl ∈ gateClausesOf w (Monotone.toDeMorgan op, List.ofFn args), cl.eval σ = true) ↔
        match op with
        | .const b => σ w = b
        | .and => σ (args 0) = true → σ (args 1) = true → σ w = true
        | .or => (σ (args 0) = true ∨ σ (args 1) = true) → σ w = true := by
    cases op with
    | const b =>
      rw [show gateClausesOf w (Monotone.toDeMorgan (.const b), List.ofFn args) = [[(w, b)]] by
        cases b <;> rfl]
      simp [Clause.eval, Literal.eval]
    | and =>
      change (∀ cl ∈ [[((List.ofFn args).getD 0 0, false),
          ((List.ofFn args).getD 1 0, false), (w, true)]], _) ↔ _
      simp [Clause.eval, Literal.eval]
      grind
    | or =>
      change (∀ cl ∈ [[((List.ofFn args).getD 0 0, false), (w, true)],
          [((List.ofFn args).getD 1 0, false), (w, true)]], _) ↔ _
      simp [Clause.eval, Literal.eval]
      grind
  change (gateClauses x.arity x.gateList ++ [[((x.circuit.outputs 0).toNat, false)]] ++
      inputClauses (List.ofFn x.input)).Satisfiable ↔ tr (x.circuit.outputs 0) ≠ true
  constructor
  · rintro ⟨σ, hσ⟩ htrue
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff] at hσ
    obtain ⟨⟨hgates, hout_cl⟩, hinp⟩ := hσ
    have hmono : ∀ w : Wire x.arity x.circuit.size, tr w = true → σ w.toNat = true :=
      p.wire_induction
        (fun i hti =>
          (by simpa [Clause.eval, Literal.eval] using (hinp [(i.val, x.input i)]
            (List.mem_map.mpr ⟨(x.input i, i.val),
              List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩, rfl⟩)) :
                σ i.val = x.input i).trans hti)
        fun k ih htk => by
          have hcl := (hgate_ok (p.lines k).op (fun a => ((p.lines k).wires a).toNat)
            (x.arity + k.val) σ).mp fun cl hcl =>
              hgates cl (List.mem_flatMap.mpr ⟨(_, x.arity + k.val),
                List.mem_iff_getElem.mpr ⟨k.val, by simp [x.gateList_length],
                  by simp [x.getElem_gateList k, p]⟩,
                hcl⟩)
          rw [show tr (.gate k) = _ from p.trace_gate _ _ k] at htk
          rcases hline : p.lines k with ⟨op, ws⟩
          rw [hline] at htk hcl ih
          cases op with
          | const b => exact htk ▸ hcl
          | and =>
            exact hcl (ih 0 (Bool.and_eq_true_iff.mp htk).1) (ih 1 (Bool.and_eq_true_iff.mp htk).2)
          | or => exact hcl ((Bool.or_eq_true_iff.mp htk).imp (ih 0) (ih 1))
    simpa [Clause.eval, Literal.eval, hmono _ htrue] using hout_cl _ (List.mem_singleton_self _)
  · intro hfalse
    have hval (w : Wire x.arity x.circuit.size) : x.trace w.toNat = tr w := x.trace_toNat w
    refine ⟨x.trace, ?_⟩
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff]
    refine ⟨⟨fun cl hcl => ?_, fun cl hcl => ?_⟩, fun cl hcl => ?_⟩
    · obtain ⟨⟨g, w⟩, hgw, hclg⟩ := List.mem_flatMap.mp hcl
      simp only [List.mem_iff_getElem, List.length_zipIdx, x.gateList_length,
        List.getElem_zipIdx] at hgw
      obtain ⟨j, hj, hget⟩ := hgw
      set k : Fin x.circuit.size := ⟨j, hj⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hget
      have hvk : x.trace (x.arity + k.val) =
          Monotone.interpretation (p.lines k).op fun a => tr ((p.lines k).wires a) :=
        (hval (.gate k)).trans (p.trace_gate Monotone.interpretation x.input k)
      rcases hline : p.lines k with ⟨op, ws⟩
      rw [hline] at hvk
      rw [x.getElem_gateList k, hline] at hclg
      refine (hgate_ok op (fun a => (ws a).toNat) (x.arity + k.val) x.trace).mpr ?_ cl hclg
      cases op with
      | const b => exact hvk
      | and =>
        exact fun h0 h1 =>
          hvk.trans (Bool.and_eq_true_iff.mpr ⟨(hval _).symm.trans h0, (hval _).symm.trans h1⟩)
      | or =>
        exact fun h01 => hvk.trans
          (Bool.or_eq_true_iff.mpr (h01.imp (hval _).symm.trans (hval _).symm.trans))
    · rw [List.mem_singleton.mp hcl]
      simp [Clause.eval, Literal.eval, hval, Bool.eq_false_iff.mpr hfalse]
    · obtain ⟨⟨b, i⟩, hbi, rfl⟩ := List.mem_map.mp hcl
      simp only [List.mem_iff_getElem, List.length_zipIdx, List.length_ofFn,
        List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add] at hbi
      obtain ⟨j, hj, hget⟩ := hbi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hget
      simpa [Clause.eval, Literal.eval, tr] using hval (.input ⟨j, hj⟩)

/-! ### Logspace computability of `mcvToHornCNF` via single-pass streaming folds -/

private theorem streamState_add_one {α : Type*} (k : ℕ) (l : List α) {j : ℕ} (hj : j ≤ l.length) :
    streamState k (fun p : ℕ × α => p.1 + 1) l j = k + j := by
  induction j with
  | zero => simp [streamState]
  | succ j ih =>
    have hlt : j < l.length := by omega
    rw [streamState, List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hih := ih (by omega)
    simp only [streamState] at hih
    rw [hih]
    omega

private theorem streamEmit_zipIdx {α β : Type} {encB : β ↪ List Bool}
    (emit : ℕ × α → List β) (k : ℕ) (xs : List α) :
    streamEmit (fun p : ℕ × α => p.1 + 1) (fun p => encList encB (emit p)) k xs =
      encList encB ((xs.zipIdx k).flatMap fun q => emit (q.2, q.1)) := by
  induction xs generalizing k with
  | nil => simp [streamEmit]
  | cons a as ih =>
    rw [streamEmit, List.zipIdx_cons, List.flatMap_cons, ih (k + 1), encList_append]

private theorem exists_stream_zipIdx {α β : Type} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    {encB : β ↪ List Bool} {Q : Type} [Finite Q]
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (hL : ∀ l, encL l = l.flatMap tok)
    {emit : ℕ × α → List β}
    (hemit : ComputableInSpaceWithOutput emit (encProd encNat encA) (encList encB)
      (fun p => (encProd encNat encA p).length))
    {aMax : List α → ℕ}
    (haMax : ∀ l j (hj : j < l.length), (encA l[j]).length ≤ aMax l) :
    ∃ t C, ComputableInTimeAndSpace
      (fun p : ℕ × List α => (p.2.zipIdx p.1).flatMap fun q => emit (q.2, q.1))
      (encProd encNat encL) (encList encB) t
      (fun p => C * ((encNat (p.1 + p.2.length)).length + aMax p.2 + 1)) := by
  obtain ⟨tN, cN, hN, -⟩ : ComputableInSpaceWithOutput (fun p : ℕ × α => p.1 + 1)
      (encProd encNat encA) encNat (fun p => (encProd encNat encA p).length) := by space
  obtain ⟨tE, cE, hE, -⟩ := hemit
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (encIn := encNat) (encOut := encUnit) ()
  let lMax (p : ℕ × List α) : ℕ := (encNat (p.1 + p.2.length)).length + aMax p.2
  obtain ⟨c, hsf⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := fun p : ℕ × List α => (p.2.zipIdx p.1).flatMap fun q => emit (q.2, q.1))
    (encIn := encProd encNat encL) (encOut := encList encB) (encF := encUnit)
    r tok htok hread Prod.fst Prod.snd (fun p => by rw [encProd_apply, hL]) hN hE hF
    (fun p => by simpa [encUnit_apply] using (streamEmit_zipIdx (encB := encB) emit p.1 p.2).symm)
    (roundCost := fun p j =>
      if hj : j < p.2.length then tN (p.1 + j, p.2[j]) + tE (p.1 + j, p.2[j]) + 3 * lMax p + 1
      else 0)
    (sMax := fun p => (cN + cE) * (3 * lMax p + 2))
    (lMax := lMax)
    (fun p j hj => by
      simp only [hj, ↓reduceDIte]
      rw [streamState_add_one p.1 p.2 hj.le, streamState_add_one p.1 p.2 hj]
      have h1 : (encNat (p.1 + j)).length ≤ (encNat (p.1 + p.2.length)).length :=
        length_encNat_mono (by omega)
      have h2 : (encNat (p.1 + (j + 1))).length ≤ (encNat (p.1 + p.2.length)).length :=
        length_encNat_mono (by omega)
      have h3 := haMax p.2 j hj
      simp only [Nat.succ_eq_add_one, lMax]
      omega)
    (fun p j hj => by
      rw [streamState_add_one p.1 p.2 hj.le]
      have h1 : (encNat (p.1 + j)).length ≤ (encNat (p.1 + p.2.length)).length :=
        length_encNat_mono (by omega)
      have h3 := haMax p.2 j hj
      have hp : (encProd encNat encA (p.1 + j, p.2[j])).length + 1 ≤ 3 * lMax p + 2 := by
        rw [length_encProd]
        dsimp only [lMax]
        omega
      have := Nat.mul_le_mul_left cN hp
      have := Nat.mul_le_mul_left cE hp
      nlinarith)
    (fun p j hj => by
      rw [streamState_add_one p.1 p.2 hj]
      exact (length_encNat_mono (by omega)).trans (Nat.le_add_right _ _))
    (fun p j hj => (haMax p.2 j hj).trans (Nat.le_add_left _ _))
  refine ⟨_, c * (3 * (cN + cE) + 1), hsf.mono (fun _ => le_rfl) fun p => ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left c
  dsimp only [lMax]
  nlinarith

private theorem gateClausesOf_inSpace :
    ComputableInSpaceWithOutput (fun p : ℕ × (Boolean.Op × List ℕ) => gateClausesOf p.1 p.2)
      (encProd encNat encGate) encCNF (fun p => (encProd encNat encGate p).length) := by
  have h₀ (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
  have h₁ (l : List ℕ) : l.getD 1 0 = l.tail.headD 0 := by rcases l with _ | ⟨_, _ | _⟩ <;> rfl
  simp only [gateClausesOf, encCNF, h₀, h₁]
  space

private theorem length_encMonotoneCircuitValue_ge (x : MonotoneCircuitValueInstance) :
    2 * x.arity + 1 +
        (encList encGate x.gateList).length + (List.ofFn x.input).length ≤
      (encMonotoneCircuitValue x).length := by
  have h1 : encMonotoneCircuitValue x =
      encProd (encProd encUnary (encProd (encList encGate) (encList encNat))) encBits
        ((x.arity, (x.circuit.mapOp Monotone.toDeMorgan).code), List.ofFn x.input) := rfl
  rw [h1, gateList]
  enc_len

private theorem listMax_encGate_le (x : MonotoneCircuitValueInstance) :
    listMax (fun g => (encGate g).length) x.gateList ≤
      15 + 4 * Nat.log2 (encMonotoneCircuitValue x).length := by
  set cm := x.circuit.mapOp Monotone.toDeMorgan
  have hlen_x : 2 * x.arity + 1 + (encList encGate cm.code.1).length + (List.ofFn x.input).length ≤
      (encMonotoneCircuitValue x).length := length_encMonotoneCircuitValue_ge x
  have hs_le : cm.size ≤ (encList encGate cm.code.1).length := by
    rw [← Circuit.length_code_fst cm]
    exact SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) cm.code.1
  refine listMax_le fun g hg => ?_
  change g ∈ cm.code.1 at hg
  rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
  set line := cm.program.lines j
  have hop : (encOp line.op).length ≤ 4 := by
    cases line.op with | const b => cases b <;> decide | _ => decide
  have hargs : (encList encNat line.code.2).length ≤
      2 * (2 * (Nat.log2 (encMonotoneCircuitValue x).length + 1) + 1) := by
    have h := length_encList_le encNat line.code.2
      (b := Nat.log2 (encMonotoneCircuitValue x).length + 1) fun i hi => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
        have := Wire.toNat_lt (line.wires k)
        exact length_encNat_le_log2 (by omega)
    have ha : line.code.2.length ≤ 2 := by rw [Line.length_code_snd]; cases line.op <;> simp
    exact h.trans (Nat.mul_le_mul_right _ ha)
  have hlen : (encGate line.code).length =
      2 * (encOp line.op).length + 1 + (encList encNat line.code.2).length := by
    simp [encGate, Line.code_fst]
  omega

/-- **`mcvToHornCNF` is computable in deterministic logarithmic space** from
`encMonotoneCircuitValue` to `encCNF`. -/
theorem computableInLogSpace_mcvToHornCNF :
    ComputableInLogSpace mcvToHornCNF encMonotoneCircuitValue encCNF := by
  obtain ⟨_, Cg, hgateStream⟩ := exists_stream_zipIdx
    (encA := encGate) (encL := encList encGate) (encB := encList (encProd encNat encBool))
    frameValueReader (fun g => delimit (encGate g)) (fun g => delimit_ne_nil (encGate g))
    (fun g rest => read_frameValueReader (encGate g) rest) (fun _ => rfl)
    gateClausesOf_inSpace (aMax := listMax fun g => (encGate g).length)
    (fun _ _ hj => le_listMax (f := fun g => (encGate g).length) (List.getElem_mem hj))
  have hgc : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => gateClauses x.arity x.gateList)
      encMonotoneCircuitValue encCNF :=
    (ComputableInLogSpace.pair (arity_logSpace .id).unaryToBinary
      (gateList_logSpace .id)).comp_of_workSpace hgateStream ⟨Cg * 20, fun x => by
      have hlen_x := length_encMonotoneCircuitValue_ge x
      have hg_le := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate)
        x.gateList
      have hsum_len :
          (encNat (x.arity + x.gateList.length)).length ≤
          Nat.log2 (encMonotoneCircuitValue x).length + 1 := length_encNat_le_log2 (by omega)
      have hmax := listMax_encGate_le x
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left Cg (by dsimp only [Function.comp_apply]; omega)⟩
  let bitReader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  obtain ⟨_, Ci, hinpStream⟩ := exists_stream_zipIdx
    (encA := encBool) (encL := encBits) (encB := encList (encProd encNat encBool))
    bitReader (fun b => [b]) (fun _ => List.cons_ne_nil _ _)
    (fun a rest => by simp [bitReader, InputReader.read]) (fun _ => by simp)
    (emit := fun p : ℕ × Bool => [[(p.1, p.2)]]) (by space)
    (aMax := fun _ => 1) (fun _ _ _ => by simp)
  have hin : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => inputClauses (List.ofFn x.input))
      encMonotoneCircuitValue encCNF :=
    ((ComputableInLogSpace.pair (ComputableInLogSpace.const 0)
      (input_logSpace .id)).comp_of_workSpace hinpStream ⟨Ci * 3, fun x => by
        have hlen_x := length_encMonotoneCircuitValue_ge x
        have hlen_in : (encNat (0 + (List.ofFn x.input).length)).length ≤
            Nat.log2 (encMonotoneCircuitValue x).length + 1 := length_encNat_le_log2 (by omega)
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left Ci (by dsimp only [Function.comp_apply]; omega)⟩).congr_fun
      fun x => by simp only [inputClauses, Function.comp_apply, List.map_eq_flatMap]
  refine ComputableInLogSpace.congr_fun ?_ fun x => mcvToHornCNF_eq_parts x
  logspace

/-- **The complement of `MonotoneCircuitValue` reduces to `HornSAT` in logarithmic space.** -/
theorem logSpaceReducible_compl_monotoneCircuitValue :
    LogSpaceReducible encMonotoneCircuitValue encCNF MonotoneCircuitValueᶜ HornSAT :=
  ⟨mcvToHornCNF, computableInLogSpace_mcvToHornCNF,
    fun x => (mcvToHornCNF_mem_HornSAT_iff x).symm⟩

/-- **`HornSAT` is `P`-hard under logspace many-one reductions**
[Papadimitriou, Chapter 8][Papadimitriou94]. -/
theorem logSpaceHard : LogSpaceHard @P encCNF HornSAT := fun _ enc A hA => by
  have hAc : LogSpaceReducible enc encMonotoneCircuitValue Aᶜ MonotoneCircuitValue :=
    MonotoneCircuitValue.logSpaceHard enc Aᶜ (compl_mem_P hA)
  have hA_compl : LogSpaceReducible enc encMonotoneCircuitValue A MonotoneCircuitValueᶜ := by
    simpa only [compl_compl] using hAc.compl
  exact hA_compl.trans logSpaceReducible_compl_monotoneCircuitValue

/-- **`HornSAT` is `P`-complete under logspace many-one reductions**
[Papadimitriou, Chapter 8][Papadimitriou94]. -/
theorem logSpaceComplete : LogSpaceComplete @P encCNF HornSAT :=
  ⟨mem_P, logSpaceHard⟩

/-- **`HornSAT ∈ L ↔ P = L`** across all types and encodings. -/
theorem mem_L_iff_forall_P_eq_L :
    HornSAT ∈ @L _ encCNF ↔ ∀ {β : Type} (encB : β ↪ List Bool), @P _ encB = @L _ encB :=
  logSpaceComplete.mem_L_iff fun _ => L_subset_P

end HornSAT

/-! ### Zero-workspace polarity-flipping transducer and `DualHornSAT` completeness -/

namespace DualHornSAT

/-- States of the 14-state zero-workspace transducer implementing `CNF.flip` on `encCNF`. -/
private inductive FlipState where
  | start | h1 | h2 | h3 | d4 | d5 | d6 | d7 | e4 | e5 | e6 | e7 | e8 | e9
  deriving DecidableEq

private instance : Fintype FlipState where
  elems := {.start, .h1, .h2, .h3, .d4, .d5, .d6, .d7, .e4, .e5, .e6, .e7, .e8, .e9}
  complete q := by cases q <;> simp

private def flipTransducer : Transducer Bool FlipState where
  q₀ := .start
  step
    | .start, false => (.start, [false])
    | .start, true => (.h1, [true])
    | .h1, b => (.h2, [b])
    | .h2, b => (.h3, [b])
    | .h3, true => (.d4, [true])
    | .h3, false => (.e4, [false])
    | .d4, b => (.d5, [b])
    | .d5, b => (.d6, [b])
    | .d6, b => (.d7, [b])
    | .d7, b => (.start, [b])
    | .e4, b => (.e5, [b])
    | .e5, b => (.e6, [b])
    | .e6, b => (.e7, [b])
    | .e7, b => (.e8, [!b])
    | .e8, b => (.e9, [b])
    | .e9, b => (.start, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> decide
  length_final_le _ := by decide

private theorem flipTransducer_run_digits (ds rest : List Bool) :
    flipTransducer.run .start ((ds.flatMap fun y => List.replicate 7 true ++ [y]) ++ rest) =
      (ds.flatMap fun y => List.replicate 7 true ++ [y]) ++ flipTransducer.run .start rest := by
  induction ds with
  | nil => rfl
  | cons y ds ih =>
    simp only [List.flatMap_cons, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append]
    change true :: true :: true :: true :: true :: true :: true :: y ::
      flipTransducer.run .start ((ds.flatMap fun y => List.replicate 7 true ++ [y]) ++ rest) = _
    rw [ih]
    rfl

private theorem flipTransducer_run_literalBits (v : ℕ) (b : Bool) (rest : List Bool) :
    flipTransducer.run .start (TwoSAT.literalBits v b ++ rest) =
      TwoSAT.literalBits v (!b) ++ flipTransducer.run .start rest := by
  simp only [TwoSAT.literalBits, List.append_assoc, flipTransducer_run_digits]
  rfl

private theorem flipTransducer_run_clauseBits (c : Clause ℕ) (rest : List Bool) :
    flipTransducer.run .start (TwoSAT.clauseBits c ++ rest) =
      TwoSAT.clauseBits c.flip ++ flipTransducer.run .start rest := by
  unfold TwoSAT.clauseBits Clause.flip
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨v, b⟩
    simp only [List.flatMap_cons, List.map_cons, Std.Internal.Sat.Literal.negate, List.append_assoc,
      flipTransducer_run_literalBits] at ih ⊢
    rw [ih]

/-- **Polarity flipping `CNF.flip` is computable in logarithmic space** (indeed by a 14-state
finite-state transducer with zero work tapes). -/
theorem computableInLogSpace_flip :
    ComputableInLogSpace (CNF.flip (V := ℕ)) encCNF encCNF := by
  refine flipTransducer.computableInLogSpace fun φ => ?_
  change encCNF φ.flip = flipTransducer.run .start (encCNF φ)
  rw [TwoSAT.encCNF_eq_flatMap, TwoSAT.encCNF_eq_flatMap]
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [CNF.flip, List.map_cons, List.flatMap_cons, flipTransducer_run_clauseBits] at ih ⊢
    rw [ih]

/-- **`HornSAT` reduces to `DualHornSAT` in logarithmic space** via `CNF.flip`. -/
theorem logSpaceReducible_from_hornSAT :
    LogSpaceReducible encCNF encCNF HornSAT DualHornSAT :=
  ⟨CNF.flip, computableInLogSpace_flip, fun φ => by
    simp only [HornSAT, DualHornSAT, CNF.IsDualHorn, CNF.flip_flip, CNF.satisfiable_flip,
      Set.mem_ofPred_eq]⟩

/-- **`DualHornSAT` reduces to `HornSAT` in logarithmic space** via `CNF.flip`. -/
theorem logSpaceReducible_hornSAT :
    LogSpaceReducible encCNF encCNF DualHornSAT HornSAT :=
  ⟨CNF.flip, computableInLogSpace_flip, fun φ => by
    simp only [HornSAT, DualHornSAT, CNF.IsDualHorn, CNF.satisfiable_flip, Set.mem_ofPred_eq]⟩

/-- **`DualHornSAT` is `P`-hard under logspace many-one reductions.** -/
theorem logSpaceHard : LogSpaceHard @P encCNF DualHornSAT :=
  HornSAT.logSpaceHard.trans logSpaceReducible_from_hornSAT

/-- **`DualHornSAT` is `P`-complete under logspace many-one reductions.** -/
theorem logSpaceComplete : LogSpaceComplete @P encCNF DualHornSAT :=
  ⟨mem_P, logSpaceHard⟩

/-- **`DualHornSAT ∈ L ↔ P = L`** across all types and encodings. -/
theorem mem_L_iff_forall_P_eq_L :
    DualHornSAT ∈ @L _ encCNF ↔ ∀ {β : Type} (encB : β ↪ List Bool), @P _ encB = @L _ encB :=
  logSpaceComplete.mem_L_iff fun _ => L_subset_P

end DualHornSAT

end Cslib.Complexity
