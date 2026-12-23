/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared `GapP^A` path-sum engine for quantum oracle circuits

This module factors the relativized `FP^A` / `GapP^A` Feynman path-sum simulation shared by
classical-oracle `BQP^A`
(`CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/Counting.lean`, with
`Inst = Option GateCode`, `asGate = id`) and unitary-oracle `QMA^U`
(`CslibFrontier/Computability/Complexity/Classes/Oracle/QMA/RealifiedTrace.lean`, with
`Inst = GateCode ⊕ UnitaryOracleQueryCode`, `asGate = Sum.getLeft?`), building on the pure
classified-instruction path-sum core in `CslibFrontier/Computability/Circuit/Quantum/PathSum.lean`.

## Main results

* `Cslib.Quantum.computableInPolyTime_instHadamardCount`: `instHadamardCount` runs in polynomial
  time in unary.
* `Cslib.Complexity.instOnesPairGap_mem_GapPWithOracle`: `instOnesPairGap` on qubit `0` belongs to
  `GapPWithOracle A` whenever the query action is realized by a length-nonincreasing
  `IsOraclePPTOn` program.
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM

/-- Computing `instHadamardCount` in unary runs in polynomial time. -/
theorem computableInPolyTime_instHadamardCount {γ Inst : Type}
    {encIn : γ ↪ List Bool} {encInst : Inst ↪ List Bool}
    {asGate : Inst → Option GateCode} {gs : γ → List Inst}
    (hasGate : ComputableInPolyTime asGate encInst (encOption encGateCode))
    (hgs : ComputableInPolyTime gs encIn (encList encInst)) :
    ComputableInPolyTime (fun c => instHadamardCount asGate (gs c)) encIn encUnary := by
  have hpred : ComputableInPolyTime
      (fun inst : Inst => (asGate inst).elim false fun g => g.isHadamard) encInst encBool :=
    ComputableInPolyTime.optionElimWithInput hasGate (.const false) (by fun_prop)
  exact ComputableInPolyTime.countPWithInput hgs (hpred.comp (ComputableInPolyTime.snd _ _))

end Cslib.Quantum

namespace Cslib.Complexity

open Probability Quantum _root_.Turing.MultiTapeTM

/-! ### Shared `FP^A` path-loop simulator and `GapP^A` pair-gap membership -/

/-- Loop state `(gates, state, path, sign)` for stepping through a realified quantum-oracle
circuit with instructions of type `Inst`. -/
private structure InstPathLoopState (Inst : Type) where
  /-- Remaining real elementary gates and oracle queries to execute. -/
  gates : List Inst
  /-- Current computational-basis register bitstring. -/
  state : List Bool
  /-- Remaining unread Hadamard branch path bits. -/
  path : List Bool
  /-- Accumulated real phase sign (`false` = `+1`, `true` = `−1`). -/
  sign : Bool

/-- Private right-nested `encProd` framing for `InstPathLoopState Inst`: `gates`
(`encList encInst`), `state` (`encBits`), `path` (`encBits`), and `sign` (`encBool`) in field
order. -/
private enc_structure encInstPathLoopState (Inst : Type) (encInst : Inst ↪ List Bool) :
    InstPathLoopState Inst where
  gates : (encList encInst), state : encBits, path : encBits, sign : encBool

section OracleLoop

variable {γ Inst : Type} {encIn : γ ↪ List Bool} {encInst : Inst ↪ List Bool}
  (A : Set (List Bool)) (asGate : Inst → Option GateCode)
  (qAction : γ → Inst → List Bool → List Bool × Bool)
  (qProg : γ × Inst × List Bool → WordQueryComp Unit (List Bool × Bool))

private def instPathLoopPopStep (c : γ) (st : InstPathLoopState Inst) :
    WordQueryComp Unit (InstPathLoopState Inst) :=
  match st.gates with
  | [] => pure st
  | inst :: rest =>
    match asGate inst with
    | some g =>
      let res := pathStep (st.state, st.path, st.sign) g
      pure ⟨rest, res.1, res.2.1, res.2.2⟩
    | none =>
      (fun (s', b) => ⟨rest, s', st.path, st.sign ^^ b⟩) <$> qProg (c, inst, st.state)

private theorem interpret_instPathLoopPopStep
    (hqProg_interp : ∀ c inst s, asGate inst = none →
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (c, inst, s)) = qAction c inst s)
    (c : γ) (st : InstPathLoopState Inst) :
    OracleComp.interpret (m := Id) (languageOracle A) (instPathLoopPopStep asGate qProg c st) =
      match st.gates with
      | [] => st
      | inst :: rest =>
        let res := instPathStep asGate (qAction c) (st.state, st.path, st.sign) inst
        ⟨rest, res.1, res.2.1, res.2.2⟩ := by
  rcases st with ⟨_ | ⟨inst, rest⟩, s, π, σ⟩
  · rfl
  · simp only [instPathLoopPopStep, instPathStep]
    cases hg : asGate inst with
    | some g => rfl
    | none =>
      rw [OracleComp.interpret_map]
      change (⟨rest,
        (OracleComp.interpret (m := Id) (languageOracle A) (qProg (c, inst, s))).1,
        π,
        σ ^^ (OracleComp.interpret (m := Id) (languageOracle A) (qProg (c, inst, s))).2⟩ :
        InstPathLoopState Inst) = _
      rw [hqProg_interp c inst s hg]

private theorem iterate_interpret_instPathLoopPopStep
    (hqProg_interp : ∀ c inst s, asGate inst = none →
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (c, inst, s)) = qAction c inst s)
    (c : γ) (gs : List Inst) (s π : List Bool) (σ : Bool) :
    OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate gs.length (instPathLoopPopStep asGate qProg c) ⟨gs, s, π, σ⟩) =
      let res := gs.foldl (instPathStep asGate (qAction c)) (s, π, σ)
      ⟨[], res.1, res.2.1, res.2.2⟩ := by
  induction gs generalizing s π σ with
  | nil => rfl
  | cons inst rest ih =>
    rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.interpret_bind]
    change OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate rest.length (instPathLoopPopStep asGate qProg c)
        (OracleComp.interpret (m := Id) (languageOracle A)
          (instPathLoopPopStep asGate qProg c ⟨inst :: rest, s, π, σ⟩))) = _
    rw [interpret_instPathLoopPopStep A asGate qAction qProg hqProg_interp, List.foldl_cons]
    dsimp only
    rcases instPathStep asGate (qAction c) (s, π, σ) inst with ⟨s₁, π₁, σ₁⟩
    exact ih s₁ π₁ σ₁

private theorem length_encInstPathLoopState_step_le
    (hqProg_len : ∀ c inst s res, asGate inst = none →
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (c, inst, s))) →
        res.1.length ≤ s.length)
    (c : γ) (st next : InstPathLoopState Inst)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (instPathLoopPopStep asGate qProg c st))) :
    (encInstPathLoopState Inst encInst next).length ≤
      (encInstPathLoopState Inst encInst st).length + 0 := by
  rcases st with ⟨_ | ⟨inst, rest⟩, s, π, σ⟩
  · dsimp only [instPathLoopPopStep] at hnext
    rw [OracleComp.interpret_pure] at hnext
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    omega
  · dsimp only [instPathLoopPopStep] at hnext
    cases hg : asGate inst with
    | some g =>
      rw [hg, OracleComp.interpret_pure] at hnext
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
      have hp : (encProd encBits (encProd encBits encBool) (pathStep (s, π, σ) g)).length ≤
          (encProd encBits (encProd encBits encBool) (s, π, σ)).length := by
        obtain ⟨_ | _, t, cs⟩ := g <;> simp [pathStep]
      rcases hps : pathStep (s, π, σ) g with ⟨s', π', σ'⟩
      rw [hps] at hp
      enc_len [encInstPathLoopState_apply] at hp ⊢
    | none =>
      rw [hg, OracleComp.interpret_map] at hnext
      obtain ⟨res, hres, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      have hlen := hqProg_len c inst s res hg hres
      enc_len [encInstPathLoopState_apply]

private theorem computableInPolyTimeWithOracle_instPathRun
    (hasGate : ComputableInPolyTime asGate encInst (encOption encGateCode))
    (hqProg_ppt : IsOraclePPTOn (encProd encIn (encProd encInst encBits))
      (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)))
    (hqProg_len : ∀ c inst s res, asGate inst = none →
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (c, inst, s))) →
        res.1.length ≤ s.length)
    (hqProg_interp : ∀ c inst s, asGate inst = none →
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (c, inst, s)) = qAction c inst s)
    {gs : γ → List Inst} {x π : γ → List Bool}
    (hgs : ComputableInPolyTime gs encIn (encList encInst))
    (hx : ComputableInPolyTime x encIn encBits)
    (hπ : ComputableInPolyTime π encIn encBits) :
    ComputableInPolyTimeWithOracle A (fun c => instPathRun asGate (qAction c) (gs c) (x c) (π c))
      encIn (encProd encBits encBool) := by
  by_cases hInst : Nonempty Inst
  · obtain ⟨defaultInst⟩ := hInst
    have hstep_eq (c : γ) (st : InstPathLoopState Inst) :
        OracleComp.interpret ProbOracleComp.query (instPathLoopPopStep asGate qProg c st) =
        if st.gates.isEmpty then pure st
        else if (asGate (st.gates.headD defaultInst)).isSome then
          let res := pathStep (st.state, st.path, st.sign)
            ((asGate (st.gates.headD defaultInst)).getD ⟨false, 0, []⟩)
          pure ⟨st.gates.tail, res.1, res.2.1, res.2.2⟩
        else
          (fun (s', b) => ⟨st.gates.tail, s', st.path, st.sign ^^ b⟩) <$>
            OracleComp.interpret ProbOracleComp.query
              (qProg (c, st.gates.headD defaultInst, st.state)) := by
      rcases st with ⟨_ | ⟨inst, rest⟩, s, π', σ⟩
      · rfl
      · simp only [instPathLoopPopStep, List.isEmpty_cons, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte]
        split <;> simp_all [OracleComp.interpret_map]
    have hstep_ppt : IsOraclePPTOn (encProd encIn (encInstPathLoopState Inst encInst))
        (encInstPathLoopState Inst encInst)
        (fun p => OracleComp.interpret ProbOracleComp.query
          (instPathLoopPopStep asGate qProg p.1 p.2)) := by
      have _ := computableInPolyTime_pathStep
      have hqCall := hqProg_ppt.preprocess (by realize_ppt : ComputableInPolyTime
        (fun p : γ × InstPathLoopState Inst => (p.1, p.2.gates.headD defaultInst, p.2.state))
        (encProd encIn (encInstPathLoopState Inst encInst))
        (encProd encIn (encProd encInst encBits)))
      have hupd : ComputableInPolyTime
          (fun p : (γ × InstPathLoopState Inst) × (List Bool × Bool) =>
            (⟨p.1.2.gates.tail, p.2.1, p.1.2.path, p.1.2.sign ^^ p.2.2⟩ : InstPathLoopState Inst))
          (encProd (encProd encIn (encInstPathLoopState Inst encInst)) (encProd encBits encBool))
          (encInstPathLoopState Inst encInst) := by realize_ppt
      simp only [hstep_eq]
      refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
      refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
      exact hqCall.map_with hupd
    have hraw : ComputableInPolyTimeWithOracle A
        (fun c =>
          let res := (gs c).foldl (instPathStep asGate (qAction c)) (x c, π c, false)
          (⟨[], res.1, res.2.1, res.2.2⟩ : InstPathLoopState Inst))
        encIn (encInstPathLoopState Inst encInst) :=
      .of_program
        (by
          refine IsOraclePPTOn.isOraclePolyTimeOn ?_
          simpa only [OracleComp.interpret_iterate] using
            IsOraclePPTOn.iterateWith_of_bounded_growth
              (by realize_ppt : ComputableInPolyTime (fun c => (gs c).length) encIn encUnary)
              (by realize_ppt : ComputableInPolyTime
                (fun c => (⟨gs c, x c, π c, false⟩ : InstPathLoopState Inst))
                encIn (encInstPathLoopState Inst encInst))
              hstep_ppt (.const 0)
              fun c st next hnext =>
                length_encInstPathLoopState_step_le asGate qProg hqProg_len c st next hnext)
        fun c => iterate_interpret_instPathLoopPopStep A asGate qAction qProg hqProg_interp
          c (gs c) (x c) (π c) false
    convert hraw.map (g := fun st : InstPathLoopState Inst => (st.state, st.sign))
      (output := encProd encBits encBool) (by realize_ppt) using 1
    funext c
    unfold instPathRun
    rcases (gs c).foldl (instPathStep asGate (qAction c)) (x c, π c, false) with ⟨s, _, σ⟩
    rfl
  · have hnil (c : γ) : gs c = [] := by
      cases h : gs c with
      | nil => rfl
      | cons inst _ => exact absurd ⟨inst⟩ hInst
    convert (hx.prod (.const false)).computableInPolyTimeWithOracle A using 1
    funext c
    simp [instPathRun, hnil c]

/-- **Accepting pair-path overlap gaps of `FP^A`-simulable classified quantum-oracle circuits lie
in `GapPWithOracle A`**: given polynomial-time instruction lists `gs`, initial registers `X` and
`X'`, a polynomial-time gate classifier `asGate`, and a length-nonincreasing `IsOraclePPTOn`
program `qProg` realizing `qAction` on queries (`asGate inst = none`),
`instOnesPairGap asGate (qAction c) [0] (gs c) (X c) (X' c)` belongs to `GapPWithOracle A`. -/
theorem instOnesPairGap_mem_GapPWithOracle
    (hasGate : ComputableInPolyTime asGate encInst (encOption encGateCode))
    (hqProg_ppt : IsOraclePPTOn (encProd encIn (encProd encInst encBits))
      (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)))
    (hqProg_len : ∀ c inst s res, asGate inst = none →
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (c, inst, s))) →
        res.1.length ≤ s.length)
    (hqProg_interp : ∀ c inst s, asGate inst = none →
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (c, inst, s)) = qAction c inst s)
    {gs : γ → List Inst} {X X' : γ → List Bool}
    (hgs : ComputableInPolyTime gs encIn (encList encInst))
    (hX : ComputableInPolyTime X encIn encBits)
    (hX' : ComputableInPolyTime X' encIn encBits) :
    (fun c => instOnesPairGap asGate (qAction c) [0] (gs c) (X c) (X' c)) ∈
      GapPWithOracle A encIn := by
  let encPair2 := encProd (encProd encIn encBits) encBits
  have hc2 : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool => p.1.1) encPair2 encIn :=
    by realize_ppt
  have hqProg2_ppt : IsOraclePPTOn (encProd encPair2 (encProd encInst encBits))
      (encProd encBits encBool)
      (fun p : ((γ × List Bool) × List Bool) × Inst × List Bool =>
        OracleComp.interpret ProbOracleComp.query (qProg (p.1.1.1, p.2))) :=
    hqProg_ppt.preprocess (by realize_ppt)
  have hrun {x π : (γ × List Bool) × List Bool → List Bool}
      (hx : ComputableInPolyTime x encPair2 encBits)
      (hπ : ComputableInPolyTime π encPair2 encBits) :=
    computableInPolyTimeWithOracle_instPathRun A asGate
      (fun p : (γ × List Bool) × List Bool => qAction p.1.1)
      (fun p => qProg (p.1.1.1, p.2)) hasGate
      hqProg2_ppt (fun p => hqProg_len p.1.1) (fun p => hqProg_interp p.1.1)
      (hgs.comp hc2) hx hπ
  have hrun₁ := hrun (hX.comp hc2) (π := fun p => p.1.2) (by realize_ppt)
  have hrun₂ := hrun (hX'.comp hc2) (π := fun p => p.2) (by realize_ppt)
  let pairTerm : (List Bool × Bool) × (List Bool × Bool) → ℤ := fun rr =>
    if rr.1.1 = rr.2.1 ∧ ([0].all fun j => rr.1.1.getD j false) = true then
      (if rr.1.2 ^^ rr.2.2 then -1 else 1) else 0
  have hpairTerm_pt : ComputableInPolyTime pairTerm
      (encProd (encProd encBits encBool) (encProd encBits encBool)) encIntBin := by
    realize_ppt [pairTerm]
  have hT_gap : (fun p : (γ × List Bool) × List Bool =>
      pairTerm (instPathRun asGate (qAction p.1.1) (gs p.1.1) (X p.1.1) p.1.2,
                instPathRun asGate (qAction p.1.1) (gs p.1.1) (X' p.1.1) p.2)) ∈
      GapPWithOracle A encPair2 :=
    mem_GapPWithOracle_of_polyTime ((hrun₁.prod hrun₂).map hpairTerm_pt)
  have hh : ComputableInPolyTime (fun c => instHadamardCount asGate (gs c)) encIn encUnary :=
    computableInPolyTime_instHadamardCount hasGate hgs
  exact GapPWithOracle.sum_bits_mem
    (GapPWithOracle.sum_bits_mem hT_gap
      (r := fun p : γ × List Bool => instHadamardCount asGate (gs p.1))
      (hh.comp (ComputableInPolyTime.fst _ _)))
    hh

end OracleLoop

end Cslib.Complexity
