/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Real simulation and Feynman path sums for quantum oracle circuits

1. **Real simulation of oracle circuits (`Cslib.Quantum.OracleCircuit.toRealOracleCodes`).**
   Replacing each phase gate by Aharonov's four-gate real block on an extra encoding qubit `m`
   (`Cslib.Quantum.PhaseGateCode.realCodes`, [Aharonov][Aharonov2003], Definition 1 and Theorem 2)
   while keeping every `.query` instruction unchanged simulates the oracle circuit through
   `Cslib.Quantum.realEncode`, instantiating
   `Cslib.Quantum.Circuit.realSimulates_filterMap_flatMap`.
2. **Oracle path sum (`Cslib.Quantum.oracleAcceptGap`).** Along a branching path `π` of one bit per
   Hadamard gate, Hadamard and classical gates step via `Cslib.Quantum.pathStep` while each `.query`
   flips response qubit `a` by the membership answer of `A` on the `10*`-decoded query prefix.
   Instantiating `Cslib.Quantum.measureProb_onesAt_inst_eq_pairGap` at `Inst = Option GateCode`
   and `asGate = id` expresses the acceptance probability as `oracleAcceptGap / 2^h` (the
   uniform-circuit counterpart of [Fortnow and Rogers][FortnowRogers1999], Lemma 3.2).

## Main definitions

* `Cslib.Quantum.OracleCircuit.toRealOracleCodes`: realified oracle-circuit instructions represented
  as `Option GateCode` (`some g` for an elementary real gate, `none` for `.query`).
* `Cslib.Quantum.oraclePathStep`, `Cslib.Quantum.oraclePathRun`, `Cslib.Quantum.oracleAcceptGap`:
  signed path-sum simulation of a realified oracle circuit against a language oracle.

## Main results

* `Cslib.Quantum.OracleCircuit.realSimulates_toRealOracleCodes`: realification simulates any
  well-formed oracle circuit on `m + 1` qubits.
* `Cslib.Quantum.acceptProb_toRealOracleCodes_eq_gap`: acceptance probability equals
  `oracleAcceptGap / 2^h`.

## References

* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003],
  arXiv:quant-ph/0301040v1, Definition 1, Theorems 1 and 2
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999],
  Theorem 3.1, Lemma 3.2
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Real simulation of oracle circuits -/

/-- Interpret `Option GateCode` as an `OracleGateCode`: `some g` is the real elementary gate
`⟨false, g⟩` and `none` is `.query`. -/
@[expose] def realInstToOracleGate : Option GateCode → OracleGateCode
  | some g => .gate ⟨false, g⟩
  | none => .query

/-- Realify an `OracleCircuit` on `m` qubits using encoding qubit `r = m`: each phase gate becomes
up to four real `GateCode`s (`PhaseGateCode.realCodes`) and each `.query` stays `none`. -/
@[expose] def OracleCircuit.toRealOracleCodes (r : ℕ) (codes : OracleCircuit) :
    List (Option GateCode) :=
  codes.flatMap fun
    | .gate c => (PhaseGateCode.realCodes r c).map some
    | .query => [none]

/-- Well-formedness of a realified instruction list on `m` qubits with `(a, b)`-query width. -/
@[expose] def RealOracleWellFormed (a b m : ℕ) : Option GateCode → Prop
  | some g => g.WellFormed m
  | none => a + b ≤ m

theorem OracleCircuit.wellFormed_toRealOracleCodes {a b m : ℕ} {codes : OracleCircuit}
    (hcodes : ∀ inst ∈ codes, inst.WellFormed a b m) :
    ∀ inst ∈ OracleCircuit.toRealOracleCodes m codes, RealOracleWellFormed a b (m + 1) inst := by
  intro inst hinst
  obtain ⟨c, hc, hmem⟩ := List.mem_flatMap.mp hinst
  cases c with
  | gate pc =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
    exact PhaseGateCode.wellFormed_toRealCodes (gs := [pc])
      (fun _ h => List.mem_singleton.mp h ▸ hcodes _ hc)
      g (by simpa [PhaseGateCode.toRealCodes] using hg)
  | query => exact List.mem_singleton.mp hmem ▸ Nat.le_succ_of_le (hcodes _ hc)

/-- **Realification simulates any well-formed oracle circuit on one extra qubit.** -/
theorem OracleCircuit.realSimulates_toRealOracleCodes {a b m : ℕ}
    (H : (Fin a → Bool) → Fin b → Bool) {codes : OracleCircuit}
    (hcodes : ∀ inst ∈ codes, inst.WellFormed a b m) :
    (OracleCircuit.toCircuit (m + 1) H
      ((OracleCircuit.toRealOracleCodes m codes).map realInstToOracleGate)).RealSimulates
      (OracleCircuit.toCircuit m H codes) := by
  rw [OracleCircuit.toCircuit, List.filterMap_map, OracleCircuit.toRealOracleCodes,
    OracleCircuit.toCircuit]
  refine Circuit.realSimulates_filterMap_flatMap fun inst hinst => ?_
  cases inst with
  | gate c =>
    simpa only [List.filterMap_map, Circuit.ofCodes, Circuit.ofPhaseCodes,
      PhaseGateCode.toRealCodes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, Function.comp_def, realInstToOracleGate,
      OracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?] using
      PhaseGateCode.realSimulates_toRealCodes (m := m) (gs := [c])
        fun _ h => List.mem_singleton.mp h ▸ hcodes _ hinst
  | query =>
    have hq : a + b ≤ m := hcodes _ hinst
    simp only [List.filterMap_cons, List.filterMap_nil, Function.comp_apply,
      realInstToOracleGate, OracleGateCode.toPlacedGate?, dite_eq_left hq,
      dite_eq_left (Nat.le_succ_of_le hq)]
    refine Circuit.realSimulates_of_matrix fun z z' => ?_
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, xorQuery_matrix, place_apply]
    have hreal : (if ∀ j : Fin m, (¬∃ i, Fin.castLEEmb hq i = j) → Fin.init z j = Fin.init z' j
        then (xorGate H : Matrix _ _ ℂ) (Fin.init z ∘ Fin.castLEEmb hq)
          (Fin.init z' ∘ Fin.castLEEmb hq) else 0).im = 0 := by
      split_ifs
      · rw [xorGate_apply]
        split_ifs <;> simp
      · rfl
    have hiff : (∀ j : Fin (m + 1),
          (¬∃ i, Fin.castLEEmb (Nat.le_succ_of_le hq) i = j) → z j = z' j) ↔
        (∀ j : Fin m, (¬∃ i, Fin.castLEEmb hq i = j) → Fin.init z j = Fin.init z' j) ∧
          z (Fin.last m) = z' (Fin.last m) := by
      rw [Fin.forall_fin_succ']
      refine and_congr (forall_congr' fun j => ?_)
        ⟨fun h => h fun ⟨i, hi⟩ =>
            Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt hq) (congrArg Fin.val hi),
          fun h _ => h⟩
      simp only [Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE, Fin.val_castSucc, Fin.init_def]
    rw [realEntry_of_im_eq_zero hreal]
    by_cases hl : z (Fin.last m) = z' (Fin.last m)
    · simp only [hiff, hl, and_true, ↓reduceIte]
      rfl
    · simp only [hiff, hl, and_false, ↓reduceIte]

theorem OracleCircuit.computableInPolyTime_toRealOracleCodes {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → ℕ} {codes : γ → OracleCircuit}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcodes : ComputableInPolyTime codes encIn (encList encOracleGateCode)) :
    ComputableInPolyTime (fun c => OracleCircuit.toRealOracleCodes (r c) (codes c))
      encIn (encList (encOption encGateCode)) := by
  have hopt : ComputableInPolyTime
      (fun g : OracleGateCode => match g with | .gate c => some c | .query => none)
      encOracleGateCode (encOption encPhaseGateCode) :=
    ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
  unfold OracleCircuit.toRealOracleCodes
  refine ComputableInPolyTime.flatMapWith
    (f := fun p : γ × OracleGateCode => match p.2 with
      | .gate c => (PhaseGateCode.realCodes (r p.1) c).map some
      | .query => [none]) ?_ ComputableInPolyTime.id' hcodes
  refine (?_ : ComputableInPolyTime
    (fun p : γ × OracleGateCode =>
      (match p.2 with | .gate c => some c | .query => none).elim
        ([none] : List (Option GateCode)) fun c => (PhaseGateCode.realCodes (r p.1) c).map some)
    _ _).of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl
  refine ComputableInPolyTime.optionElimWithInput
    (hopt.comp (ComputableInPolyTime.snd _ _)) (.const [none]) ?_
  unfold PhaseGateCode.realCodes PhaseGateCode.phaseCodes
  fun_prop

/-! ### Path-sum simulation of realified oracle circuits -/

/-- Number of Hadamard gates in a realified oracle-circuit instruction list. -/
@[expose] def oracleHadamardCount : List (Option GateCode) → ℕ
  | [] => 0
  | some ⟨true, _, _⟩ :: gs => oracleHadamardCount gs + 1
  | some ⟨false, _, _⟩ :: gs => oracleHadamardCount gs
  | none :: gs => oracleHadamardCount gs

theorem oracleHadamardCount_eq_countP (gs : List (Option GateCode)) :
    oracleHadamardCount gs =
      gs.countP fun inst => inst.elim false fun g => g.isHadamard := by
  induction gs with
  | nil => rfl
  | cons inst gs ih =>
    rcases inst with _ | ⟨_ | _, _, _⟩ <;> simp [oracleHadamardCount, List.countP_cons, ih]

/-- One step of the signed path simulation against language oracle `A` with `(a, b)` query/response
widths: elementary gates follow `pathStep`, and `.query` (`none`) flips qubit `a` by the membership
bit of `decodeQueryWord (s.take a)` when `0 < b` and `a < s.length`. -/
@[expose] noncomputable def oraclePathStep (A : Set (List Bool)) (a b : ℕ) :
    (List Bool × List Bool × Bool) → Option GateCode → List Bool × List Bool × Bool
  | st, some g => pathStep st g
  | (s, π, σ), none =>
    open Classical in
    if 0 < b ∧ a < s.length then
      let ans := (decodeQueryWord (s.take a)).elim false fun w => decide (w ∈ A)
      (s.set a (s.getD a false ^^ ans), π, σ)
    else (s, π, σ)

/-- Full path run from initial register `x` along Hadamard-branching bits `π`. -/
@[expose] noncomputable def oraclePathRun (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x π : List Bool) : List Bool × Bool :=
  match gs.foldl (oraclePathStep A a b) (x, π, false) with
  | (s, _, σ) => (s, σ)

/-- Signed pair-path acceptance gap for qubit `0`. -/
@[expose] noncomputable def oracleAcceptGap (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x : List Bool) : ℤ :=
  ∑ π : Fin (oracleHadamardCount gs) → Bool,
    ∑ π' : Fin (oracleHadamardCount gs) → Bool,
      let r₁ := oraclePathRun A a b gs x (List.ofFn π)
      let r₂ := oraclePathRun A a b gs x (List.ofFn π')
      if r₁.1 = r₂.1 ∧ r₁.1.headD false = true then
        (if r₁.2 ^^ r₂.2 then -1 else 1) else 0

/-- Express `oracleAcceptGap` as `instOnesPairGap id _ [0]` so `BQP^A` counting shares
`Cslib.Complexity.instOnesPairGap_mem_GapPWithOracle`. -/
theorem oracleAcceptGap_eq_instOnesPairGap (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x : List Bool) :
    oracleAcceptGap A a b gs x =
      instOnesPairGap id (fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false))
        [0] gs x x := by
  have hstep : oraclePathStep A a b =
      instPathStep id (fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false)) := by
    funext ⟨s, π', σ⟩ inst
    cases inst with
    | some _ => rfl
    | none =>
      simp only [oraclePathStep, instPathStep, id_eq, Bool.xor_false]
      split_ifs <;> rfl
  have hrun (π : List Bool) : oraclePathRun A a b gs x π =
      instPathRun id (fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false)) gs x π := by
    unfold oraclePathRun instPathRun
    conv_lhs => rw [hstep]
  have hcnt : oracleHadamardCount gs = instHadamardCount id gs := oracleHadamardCount_eq_countP gs
  unfold oracleAcceptGap instOnesPairGap
  simp only [hrun, List.all_cons, List.all_nil, Bool.and_true]
  generalize oracleHadamardCount gs = n at *
  subst hcnt
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => ?_
  rcases instPathRun _ _ gs x (List.ofFn π) with ⟨_ | _, _⟩ <;> rfl

private theorem xorQuery_languageOracleTable_ket {a b m : ℕ} (A : Set (List Bool))
    (h : a + b ≤ m) (x : Fin m → Bool) :
    (xorQuery (languageOracleTable A a b) (Fin.castLEEmb h)).eval (ket x) =
      ket (if hb : 0 < b then
        Function.update x ⟨a, by omega⟩
          (x ⟨a, by omega⟩ ^^
            open Classical in
            (decodeQueryWord ((List.ofFn x).take a)).elim false fun w => decide (w ∈ A))
        else x) := by
  set emb := Fin.castLEEmb h
  obtain ⟨⟨q, y, w⟩, rfl⟩ := (queryRegisters emb).symm.surjective x
  rw [xorQuery_eval_ket]
  congr 1
  have htake : (List.ofFn ((queryRegisters emb).symm (q, y, w))).take a = List.ofFn q :=
    List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => by
      simp only [List.getElem_take, List.getElem_ofFn]
      exact (congrArg _ (Fin.ext rfl)).trans
        (queryRegisters_symm_query emb q y w ⟨i, by simpa using hi₂⟩)
  apply (queryRegisters emb).injective
  simp only [Equiv.apply_symm_apply, queryRegisters_apply]
  split_ifs with hb
  · simp only [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun j => ?_⟩
    · rw [Function.update_of_ne (by simp [emb, Fin.ext_iff]; omega), queryRegisters_symm_query]
    · rcases eq_or_ne i.val 0 with hi | hi
      · have h0 : emb (Fin.natAdd a i) = ⟨a, by omega⟩ := Fin.ext (by simp [emb, hi])
        rw [h0, Function.update_self, ← h0, queryRegisters_symm_response]
        simp [Pi.add_apply, Bool.add_eq_xor, languageOracleTable, languageOracleBit, hi, htake]
      · rw [Function.update_of_ne (by simp [emb, Fin.ext_iff]; omega),
          queryRegisters_symm_response]
        simp [Pi.add_apply, Bool.add_eq_xor, languageOracleTable, hi]
    · have hne : j.val ≠ ⟨a, by omega⟩ := fun h' =>
        j.property ⟨Fin.natAdd a ⟨0, hb⟩, by ext; simpa [emb] using congrArg Fin.val h'.symm⟩
      rw [Function.update_of_ne hne, queryRegisters_symm_workspace emb q y w j.val j.property]
  · simp only [Prod.mk.injEq]
    exact ⟨funext fun i => by simp, funext fun i => absurd i.pos hb,
      funext fun j => (queryRegisters_symm_workspace _ _ _ _ _ j.property).symm⟩

/-- **Acceptance probability of a realified oracle circuit equals `oracleAcceptGap / 2^h`.** -/
theorem acceptProb_toRealOracleCodes_eq_gap {a b m : ℕ} (A : Set (List Bool))
    (gs : List (Option GateCode)) (hgs : ∀ inst ∈ gs, RealOracleWellFormed a b m inst)
    (x : Fin m → Bool) :
    measureProb
      (Circuit.run
        (OracleCircuit.toCircuit m (languageOracleTable A a b)
          (gs.map realInstToOracleGate)) x)
      (accepting m) =
      (oracleAcceptGap A a b gs (List.ofFn x) : ℝ) / 2 ^ oracleHadamardCount gs := by
  rw [OracleCircuit.toCircuit, List.filterMap_map, oracleAcceptGap_eq_instOnesPairGap,
    oracleHadamardCount_eq_countP]
  refine measureProb_onesAt_inst_eq_pairGap (asGate := id)
    (toPlaced := OracleGateCode.toPlacedGate? m (languageOracleTable A a b) ∘ realInstToOracleGate)
    (instWf := RealOracleWellFormed a b m) _
    (fun _ _ h hwf => by subst h; exact ⟨hwf, rfl⟩) (fun _ h hwf => ?_) [0] gs hgs x
  subst h
  have hle : a + b ≤ m := hwf
  refine ⟨xorQuery (languageOracleTable A a b) (Fin.castLEEmb hle),
    by simp [realInstToOracleGate, OracleGateCode.toPlacedGate?, hle], fun z =>
    ⟨_, ?_, by simpa using xorQuery_languageOracleTable_ket A hle z⟩⟩
  by_cases hb : 0 < b
  · have ha : a < m := by omega
    simp [hb, oraclePathStep, ha, List.set_ofFn z ⟨a, ha⟩]
  · simp [hb, oraclePathStep]

end Cslib.Quantum
