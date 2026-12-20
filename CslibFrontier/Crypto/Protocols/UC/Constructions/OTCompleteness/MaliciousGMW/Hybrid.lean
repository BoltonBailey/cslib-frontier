/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulator
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Hybrid Protocol, Command-List Laws, and Real-Machine Step Equations for Malicious GMW

Defines `maliciousGMWAuthHybridHandle`, `maliciousGMWAuthHybrid`, `maliciousGMWAuthProtocol`,
`gmwHybridBudget`, `gmwRealMachine`, `gmwRealState`, and `gmwDecodedOpenOut`, and proves the
call-budget bounds, command-list folding invariants, and deterministic `gmwRealMachine` transition
laws used by `Simulation.lean` and `Completeness.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybridHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthProtocol`,
  `Cslib.Crypto.Protocols.UC.gmwHybridBudget`: `fAuthGMW`-hybrid protocol and call budget.
* `Cslib.Crypto.Protocols.UC.gmwRealMachine`, `Cslib.Crypto.Protocols.UC.gmwRealState`,
  `Cslib.Crypto.Protocols.UC.gmwDecodedOpenOut`: routed real-world machine and decoded output.

## Main results

* `Cslib.Crypto.Protocols.UC.queriesSatisfy_maliciousGMWAuthHybridHandle`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_maliciousGMWAuthHybridHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthProtocol_polyBounded`: query and budget bounds.
* `Cslib.Crypto.Protocols.UC.gmwRealMachine_init`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inl_mem`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inl_notMem_input`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inl_notMem_query`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inr_inl`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inr_inr_inl`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inr_inr_inr_inl`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inr_inr_inr_inr`: real-machine step equations.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Polynomial
open scoped MaliciousGMW

/-! ### Hybrid protocol `maliciousGMWAuthHybrid` and `maliciousGMWAuthProtocol` -/

private def gmwOpenSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : List (ℕ × Fin n) :=
  (List.finRange n).flatMap fun r => (gmwPartyOpenWires n wIn wOut C r).map (·, r)

private theorem mem_gmwOpenSpec_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {r : Fin n} :
    (w, r) ∈ gmwOpenSpec n wIn wOut C ↔ w ∈ gmwPartyOpenWires n wIn wOut C r := by
  simp [gmwOpenSpec]

private theorem gmwOpenSpec_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {w : ℕ} {r : Fin n} (h : (w, r) ∈ gmwOpenSpec n wIn wOut C) :
    w < gmwCapVal n wIn wOut C :=
  gmwPartyOpenWires_lt_cap (mem_gmwOpenSpec_iff.mp h)

private def gmwInputBit {n wIn : ℕ} (i : Fin n) (x : BitString wIn) (w : ℕ) : Bool :=
  if h : w < n * wIn then
    if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then x (finProdFinEquiv.symm ⟨w, h⟩).2 else false
  else false

private def gmwWireCmd {n wIn : ℕ} (i : Fin n) (x : BitString wIn) :
    ℕ × AuthGMWWireOp n → AuthGMWInput n
  | (w, .input owner) => .commitInput w owner (gmwInputBit i x w)
  | (w, .gate g) => .gate w g

private def gmwPartyCmds (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) (x : BitString wIn) :
    List (AuthGMWInput n) :=
  (gmwWireSpec n wIn wOut C).map (gmwWireCmd i x) ++
    (gmwOpenSpec n wIn wOut C).map fun p => .openTo p.1 p.2

private def sendAuthCmds {n : ℕ} (i : Fin n) :
    List (AuthGMWInput n) → ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) Unit
  | [] => pure ()
  | cmd :: rest => do
    let _ ← ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, cmd)
    sendAuthCmds i rest

private def applyAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n))
    (s : AuthGMWState n) : AuthGMWState n :=
  cmds.foldl (fun st cmd => (st.onInput i cmd).2) s

private def pollOpenList {n : ℕ} (i : Fin n) :
    List ℕ → ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput)
      (Option (SFEOutput (List Bool)))
  | [] => pure (some (.output []))
  | w :: ws => do
    let r ← ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput)
      (i, .queryOpen w)
    let rest ← pollOpenList i ws
    match r, rest with
    | some (.opened b), some (.output bs) => pure (some (.output (b :: bs)))
    | some .aborted, _ => pure (some .aborted)
    | _, some .aborted => pure (some .aborted)
    | _, _ => pure none

/-- Single-activation handler step of `maliciousGMWAuthHybrid`. -/
def maliciousGMWAuthHybridHandle (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) :
    StateT (Fin n → Bool) (ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput))
      (protocolSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Unit Unit q) :=
  match q with
  | .inl (i, .input x) => fun st =>
    if st i then
      pure (none, st)
    else do
      sendAuthCmds i (gmwPartyCmds n wIn wOut C i x)
      return (none, Function.update st i true)
  | .inl (i, .query) => fun st => do
    let res ← pollOpenList i (gmwPartyOpenWires n wIn wOut C i)
    let out := match res with
      | some (.output (_ :: bs)) => some (.output fun j : Fin wOut => bs.getD j.val false)
      | some .aborted => some .aborted
      | _ => none
    return (out, st)
  | .inr () => fun st => pure ((), st)

/-- Malicious `n`-party Boolean-circuit GMW hybrid protocol in the `fAuthGMW`-hybrid model.
Each honest party `i` maintains only its own `Bool` submission flag (strict honest-party
isolation) and uses no extra network channel (`Unit`). -/
@[expose] def maliciousGMWAuthHybrid (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    HybridProtocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      Unit Unit (AuthGMWInput n) AuthGMWOutput := fun _ _ => {
  State := Fin n → Bool
  init := pure (fun _ => false)
  handle := maliciousGMWAuthHybridHandle n wIn wOut C
}

/-- Composed malicious `n`-party GMW protocol in the `fAuthGMW`-hybrid model. -/
@[expose] def maliciousGMWAuthProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C) (fAuthGMW n (gmwCap n wIn wOut C)).toProtocol

private theorem queriesSatisfy_sendAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n)) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (sendAuthCmds i cmds) := by
  induction cmds with
  | nil => exact .pure _
  | cons _ _ ih => exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => ih

private theorem queriesSatisfy_pollOpenList {n : ℕ} (i : Fin n) (ws : List ℕ) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (pollOpenList i ws) := by
  induction ws with
  | nil => exact .pure _
  | cons _ _ ih =>
    exact (OracleComp.QueriesSatisfy.query trivial).bind fun r => ih.bind fun res => by
      rcases r with _ | (_ | _ | _) <;> rcases res with _ | (_ | _) <;> exact .pure _

/-- Every activation of `maliciousGMWAuthHybridHandle` queries only `fAuthGMW` party ports and
samples no private coins. -/
theorem queriesSatisfy_maliciousGMWAuthHybridHandle (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) (st : Fin n → Bool) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st) := by
  rcases q with ⟨i, _ | _⟩ | ⟨⟩ <;> dsimp only [maliciousGMWAuthHybridHandle, StateT.run]
  · split_ifs
    · exact .pure _
    · exact (queriesSatisfy_sendAuthCmds i _).bind fun _ => .pure _
  · exact (queriesSatisfy_pollOpenList i _).bind fun res => by cases res <;> exact .pure _
  · exact .pure _

private theorem isQueryBounded_sendAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n)) :
    OracleComp.IsQueryBounded (sendAuthCmds i cmds) cmds.length := by
  induction cmds with
  | nil => exact .pure _ 0
  | cons _ _ ih =>
    exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (by simp [Nat.add_comm])

private theorem isQueryBounded_pollOpenList {n : ℕ} (i : Fin n) (ws : List ℕ) :
    OracleComp.IsQueryBounded (pollOpenList i ws) ws.length := by
  induction ws with
  | nil => exact .pure _ 0
  | cons _ _ ih =>
    refine ((OracleComp.IsCostBounded.query _).bind fun r => ih.bind fun res => (by
      rcases r with _ | (_ | _ | _) <;> rcases res with _ | (_ | _) <;> exact .pure _ 0 :
      OracleComp.IsQueryBounded _ 0)).mono (by simp [Nat.add_comm])

/-- Constant per-activation oracle-call budget for `maliciousGMWAuthHybrid`. -/
def gmwHybridBudget (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ :=
  max ((gmwWireSpec n wIn wOut C).length + (gmwOpenSpec n wIn wOut C).length) (wOut + 1)

/-- Every activation of `maliciousGMWAuthHybridHandle` issues at most `gmwHybridBudget n wIn wOut C`
oracle queries. -/
theorem isQueryBounded_maliciousGMWAuthHybridHandle (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) (st : Fin n → Bool) :
    OracleComp.IsQueryBounded ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st)
      (gmwHybridBudget n wIn wOut C) := by
  rcases q with ⟨i, _ | _⟩ | ⟨⟩ <;> dsimp only [maliciousGMWAuthHybridHandle, StateT.run]
  · split_ifs
    · exact .pure _ _
    · exact ((isQueryBounded_sendAuthCmds i _).bind fun _ => .pure _ 0).mono (by
        simp [gmwPartyCmds, gmwHybridBudget])
  · exact ((isQueryBounded_pollOpenList i _).bind fun _ => .pure _ 0).mono (by
      simp [gmwPartyOpenWires_eq, gmwHybridBudget])
  · exact .pure _ _

/-- `maliciousGMWAuthHybrid` has constant call budget `gmwHybridBudget n wIn wOut C`. -/
theorem maliciousGMWAuthHybrid_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthHybrid n wIn wOut C).PolyBounded
      (Polynomial.C (gmwHybridBudget n wIn wOut C)) := fun _ _ => by
  rw [Polynomial.eval_C]
  exact ⟨.pure _ _, fun q st => isQueryBounded_maliciousGMWAuthHybridHandle n wIn wOut C q st⟩

/-- `maliciousGMWAuthProtocol` is polynomially call-bounded. -/
theorem maliciousGMWAuthProtocol_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthProtocol n wIn wOut C).PolyBounded
      (Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) := by
  have h := compose_polyBounded (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (fAuthGMW_polyBounded n (gmwCap n wIn wOut C))
  simpa [maliciousGMWAuthProtocol, mul_zero, add_zero] using h

/-! ### Command-list laws -/

private theorem applyAuthCmds_inBounds {n M : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n))
    (s : AuthGMWState n) (hs : s.InBounds M) : (applyAuthCmds i cmds s).InBounds M := by
  induction cmds generalizing s with
  | nil => exact hs
  | cons cmd rest ih => exact ih _ (hs.onInput i cmd)

private def gmwWireInputVal {n wIn : ℕ} (i : Fin n) (x : BitString wIn) (w₀ : ℕ)
    (op₀ : AuthGMWWireOp n) (s : AuthGMWState n) (w : ℕ) (j : Fin n) : Option Bool :=
  match op₀ with
  | .input owner =>
    if i = owner ∧ w = w₀ ∧ j = owner then some (gmwInputBit i x w₀) else s.inputVal w j
  | .gate _ => s.inputVal w j

private theorem onInput_gmwWireCmd {n wIn : ℕ} (i : Fin n) (x : BitString wIn)
    (s : AuthGMWState n) {w₀ : ℕ} {op₀ : AuthGMWWireOp n}
    (hbnd : w₀ < s.cap ∧ op₀.inBounds s.cap = true) (hfree : s.wireCmd w₀ i = none) :
    let s₁ := (s.onInput i (gmwWireCmd i x (w₀, op₀))).2
    s₁.cap = s.cap ∧ s₁.wires = s.wires ∧ s₁.openVote = s.openVote ∧
    s₁.opened = s.opened ∧ s₁.aborted = s.aborted ∧
    (∀ w j, s₁.wireCmd w j = if w = w₀ ∧ j = i then some op₀ else s.wireCmd w j) ∧
    (∀ w j, s₁.inputVal w j = gmwWireInputVal i x w₀ op₀ s w j) := by
  cases op₀ with
  | input owner =>
    dsimp only [gmwWireCmd, AuthGMWState.onInput, gmwWireInputVal]
    rw [ite_eq_left ⟨hbnd.1, by simp [hfree]⟩]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun w j => by by_cases hio : i = owner <;> simp [hio]⟩
  | gate g =>
    dsimp only [gmwWireCmd, AuthGMWState.onInput, gmwWireInputVal]
    rw [ite_eq_left ⟨hbnd.1, hbnd.2, by simp [hfree]⟩]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private abbrev wireListCmd {n : ℕ} (i : Fin n) (L : List (ℕ × AuthGMWWireOp n))
    (s : AuthGMWState n) (w : ℕ) (j : Fin n) : Option (AuthGMWWireOp n) :=
  if j = i then match L.find? (·.1 == w) with | some p => some p.2 | none => s.wireCmd w i
  else s.wireCmd w j

private abbrev wireListInVal {n wIn : ℕ} (i : Fin n) (x : BitString wIn)
    (L : List (ℕ × AuthGMWWireOp n)) (s : AuthGMWState n) (w : ℕ) (j : Fin n) : Option Bool :=
  if j = i then
    match L.find? (·.1 == w) with
    | some (_, .input owner) => if i = owner then some (gmwInputBit i x w) else s.inputVal w i
    | _ => s.inputVal w i
  else s.inputVal w j

private theorem applyAuthCmds_wireList_step {n wIn : ℕ} (i : Fin n) (x : BitString wIn)
    {w₀ : ℕ} {op₀ : AuthGMWWireOp n} {rest : List (ℕ × AuthGMWWireOp n)} {s s₁ : AuthGMWState n}
    (hs1cmd : ∀ w j, s₁.wireCmd w j = if w = w₀ ∧ j = i then some op₀ else s.wireCmd w j)
    (hs1in : ∀ w j, s₁.inputVal w j = gmwWireInputVal i x w₀ op₀ s w j)
    (hnone₀ : rest.find? (·.1 == w₀) = none) (w : ℕ) (j : Fin n) :
    wireListCmd i rest s₁ w j = wireListCmd i ((w₀, op₀) :: rest) s w j ∧
    wireListInVal i x rest s₁ w j = wireListInVal i x ((w₀, op₀) :: rest) s w j := by
  by_cases hji : j = i
  · subst hji
    simp only [wireListCmd, wireListInVal, ↓reduceIte, List.find?_cons]
    by_cases hww : w₀ = w
    · subst hww
      refine ⟨by simp [hnone₀, hs1cmd], ?_⟩
      simp only [beq_self_eq_true, hnone₀, hs1in, gmwWireInputVal]
      cases op₀ with
      | input owner => by_cases hio : j = owner <;> simp [hio]
      | gate _ => rfl
    · have hne_in : s₁.inputVal w j = s.inputVal w j := by
        rw [hs1in]
        cases op₀ <;> simp [gmwWireInputVal, Ne.symm hww]
      exact ⟨by simp [beq_eq_false_iff_ne.mpr hww, hs1cmd, Ne.symm hww],
        by simp only [beq_eq_false_iff_ne.mpr hww, hne_in]⟩
  · refine ⟨by simp [wireListCmd, hji, hs1cmd], ?_⟩
    cases op₀ <;> simp [wireListInVal, hji, hs1in, gmwWireInputVal]
    grind

private theorem applyAuthCmds_wireList {n wIn : ℕ} (i : Fin n) (x : BitString wIn)
    (L : List (ℕ × AuthGMWWireOp n)) (s : AuthGMWState n)
    (hbnd : ∀ p ∈ L, p.1 < s.cap ∧ p.2.inBounds s.cap = true)
    (hnodup : (L.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ L, s.wireCmd p.1 i = none) :
    let s' := applyAuthCmds i (L.map (gmwWireCmd i x)) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.openVote = s.openVote ∧
    s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w j, s'.wireCmd w j = wireListCmd i L s w j) ∧
    (∀ w j, s'.inputVal w j = wireListInVal i x L s w j) := by
  induction L generalizing s with
  | nil => simp [applyAuthCmds, wireListCmd, wireListInVal]
  | cons hd rest ih =>
    obtain ⟨w₀, op₀⟩ := hd
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    obtain ⟨hs1c, hs1w, hs1ov, hs1o, hs1ab, hs1cmd, hs1in⟩ :=
      onInput_gmwWireCmd i x s (hbnd (w₀, op₀) List.mem_cons_self)
        (hfree (w₀, op₀) List.mem_cons_self)
    set s₁ := (s.onInput i (gmwWireCmd i x (w₀, op₀))).2
    obtain ⟨hc, hw, hov, ho, ha, hcmd, hin⟩ :=
      ih s₁ (fun p hp => hs1c.symm ▸ hbnd p (List.mem_cons_of_mem _ hp)) hnodup'
        (fun p hp => by
          have hne : p.1 ≠ w₀ := fun heq => hnotmem ⟨p, hp, heq⟩
          simp [hs1cmd, hne, hfree p (List.mem_cons_of_mem _ hp)])
    have hnone₀ : rest.find? (·.1 == w₀) = none := List.find?_eq_none.mpr fun p hp h =>
      hnotmem ⟨p, hp, beq_iff_eq.mp h⟩
    exact ⟨hc.trans hs1c, hw.trans hs1w, hov.trans hs1ov, ho.trans hs1o, ha.trans hs1ab,
      fun w j => (hcmd w j).trans (applyAuthCmds_wireList_step i x hs1cmd hs1in hnone₀ w j).1,
      fun w j => (hin w j).trans (applyAuthCmds_wireList_step i x hs1cmd hs1in hnone₀ w j).2⟩

private theorem applyAuthCmds_openList {n : ℕ} (i : Fin n) (L : List (ℕ × Fin n))
    (s : AuthGMWState n) (hbnd : ∀ p ∈ L, p.1 < s.cap) :
    let s' := applyAuthCmds i (L.map fun p => AuthGMWInput.openTo p.1 p.2) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.inputVal = s.inputVal ∧ s'.wireCmd = s.wireCmd ∧
    s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w r j, s'.openVote w r j = if j = i ∧ (w, r) ∈ L then true else s.openVote w r j) := by
  induction L generalizing s with
  | nil => simp [applyAuthCmds]
  | cons hd rest ih =>
    obtain ⟨w₀, r₀⟩ := hd
    have hs₁ : (s.onInput i (.openTo w₀ r₀)).2 = { s with openVote := fun w r j =>
        if w = w₀ ∧ r = r₀ ∧ j = i then true else s.openVote w r j } := by
      simp [AuthGMWState.onInput, hbnd (w₀, r₀) List.mem_cons_self]
    obtain ⟨hc, hw, hi, hcmd, ho, ha, hov⟩ :=
      ih (s.onInput i (.openTo w₀ r₀)).2
        (fun p hp => (congrArg AuthGMWState.cap hs₁).symm ▸ hbnd p (List.mem_cons_of_mem _ hp))
    refine ⟨hc.trans (by rw [hs₁]), hw.trans (by rw [hs₁]), hi.trans (by rw [hs₁]),
      hcmd.trans (by rw [hs₁]), ho.trans (by rw [hs₁]), ha.trans (by rw [hs₁]), fun w r j => ?_⟩
    refine (hov w r j).trans ?_
    rw [hs₁]
    by_cases hji : j = i <;> by_cases hwr : w = w₀ ∧ r = r₀ <;> simp [hji, hwr]

private theorem gmwWireSpec_find?_inputVal {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (i : Fin n) (x : BitString wIn)
    {s : AuthGMWState n} (hin0 : ∀ w, s.inputVal w i = none) (w : ℕ) :
    (match (gmwWireSpec n wIn wOut C).find? (·.1 == w) with
      | some (_, .input owner) => if i = owner then some (gmwInputBit i x w) else s.inputVal w i
      | _ => s.inputVal w i) =
    if h : w < n * wIn then
      if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then some (x (finProdFinEquiv.symm ⟨w, h⟩).2)
      else none
    else none := by
  by_cases hw : w < n * wIn
  · have hspec : ((gmwWireSpec n wIn wOut C).find? (·.1 == w)).map Prod.snd =
        some (.input (finProdFinEquiv.symm ⟨w, hw⟩).1) :=
      (gmwSpecOp_eq n wIn wOut C w).symm.trans
        (gmwSpecOp_eq_some_iff.mpr (mem_gmwWireSpec_input_iff (C := C).mpr ⟨hw, rfl⟩))
    obtain ⟨⟨pw, pop⟩, hfind, hp2⟩ := Option.map_eq_some_iff.mp hspec
    have hp1 : pw = w := beq_iff_eq.mp
      (List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind)
    dsimp only at hp2
    subst hp1 hp2
    simp only [hfind, hw, ↓reduceDIte, gmwInputBit]
    by_cases ho : (finProdFinEquiv.symm ⟨pw, hw⟩).1 = i
    · simp only [ho, ↓reduceIte]
    · simp only [ho, Ne.symm ho, ↓reduceIte, hin0]
  · simp only [hw, ↓reduceDIte]
    cases hfind : (gmwWireSpec n wIn wOut C).find? (·.1 == w) with
    | none => exact hin0 w
    | some p =>
      rcases p with ⟨pw, _ | owner⟩
      · have hp1 : pw = w := beq_iff_eq.mp
          (List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind)
        exact absurd (mem_gmwWireSpec_input_iff.mp
          (hp1 ▸ List.mem_of_find?_eq_some hfind)).1 hw
      · exact hin0 w

private theorem applyAuthCmds_gmwPartyCmds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (i : Fin n) (x : BitString wIn)
    {s : AuthGMWState n} (hcap : s.cap = gmwCapVal n wIn wOut C)
    (hfree : ∀ w, s.wireCmd w i = none) (hin0 : ∀ w, s.inputVal w i = none)
    (hov0 : ∀ w r, s.openVote w r i = false) :
    let s' := applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w j, s'.wireCmd w j = if j = i then gmwSpecOp n wIn wOut C w else s.wireCmd w j) ∧
    (∀ w j, s'.inputVal w j =
      if j = i then
        if h : w < n * wIn then
          if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then some (x (finProdFinEquiv.symm ⟨w, h⟩).2)
          else none
        else none
      else s.inputVal w j) ∧
    (∀ w r j, s'.openVote w r j =
      if j = i then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else s.openVote w r j) := by
  obtain ⟨h1c, h1w, h1ov, h1o, h1ab, h1cmd, h1in⟩ := applyAuthCmds_wireList i x
    (gmwWireSpec n wIn wOut C) s (fun p hp => hcap ▸ gmwWireSpec_inBounds hp)
    ((gmwWireSpec_sorted n wIn wOut C).imp Nat.ne_of_lt) (fun p _ => hfree p.1)
  set s₁ := applyAuthCmds i ((gmwWireSpec n wIn wOut C).map (gmwWireCmd i x)) s
  obtain ⟨h2c, h2w, h2in, h2cmd, h2o, h2ab, h2ov⟩ := applyAuthCmds_openList i
    (gmwOpenSpec n wIn wOut C) s₁ (fun p hp => (h1c.trans hcap).symm ▸ gmwOpenSpec_lt_cap hp)
  have hfold : applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) s =
      applyAuthCmds i ((gmwOpenSpec n wIn wOut C).map fun p => AuthGMWInput.openTo p.1 p.2) s₁ := by
    simp [gmwPartyCmds, applyAuthCmds, s₁, List.foldl_append]
  rw [hfold]
  refine ⟨h2c.trans h1c, h2w.trans h1w, h2o.trans h1o, h2ab.trans h1ab,
    fun w j => ?_, fun w j => ?_, fun w r j => ?_⟩
  · rw [h2cmd, h1cmd]
    by_cases hji : j = i
    · subst hji
      simp only [wireListCmd, ↓reduceIte, gmwSpecOp_eq]
      cases (gmwWireSpec n wIn wOut C).find? (·.1 == w) <;> simp [hfree]
    · simp [wireListCmd, hji]
  · rw [h2in, h1in]
    by_cases hji : j = i
    · subst hji
      simpa only [wireListInVal, ↓reduceIte] using gmwWireSpec_find?_inputVal (C := C) j x hin0 w
    · simp [wireListInVal, hji]
  · rw [h2ov, h1ov]
    by_cases hji : j = i <;> simp [hji, mem_gmwOpenSpec_iff, hov0]

/-! ### Real-machine transition laws and `gmwDecodedOpenOut` -/

/-- Routed real-world interactive machine of `maliciousGMWAuthProtocol`. -/
abbrev gmwRealMachine (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :=
  corruptRouter Cset (maliciousGMWAuthProtocol n wIn wOut C κ Cset)

/-- Output value returned by an honest party `i` when polling `queryOpen` on its open wires. -/
def gmwDecodedOpenOut (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n)
    (a : AuthGMWState n) : Option (SFEOutput (BitString wOut)) :=
  if ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true then
    some (.output fun j : Fin wOut => (a.wires (gmwOutWire n wIn wOut C i j)).getD false)
  else if a.aborted then
    some .aborted
  else
    none

/-- If every wire in `gmwPartyOpenWires n wIn wOut C i` is opened and every output wire holds
`y j`, then `gmwDecodedOpenOut` returns `some (.output y)`. -/
theorem gmwDecodedOpenOut_eq_output {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {i : Fin n} {a : AuthGMWState n}
    {y : BitString wOut}
    (hall : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true)
    (hvals : ∀ j : Fin wOut, a.wires (gmwOutWire n wIn wOut C i j) = some (y j)) :
    gmwDecodedOpenOut n wIn wOut C i a = some (.output y) := by
  simp only [gmwDecodedOpenOut, ite_eq_left hall]
  congr 2
  funext j
  simp [hvals j]

/-- If some wire in `gmwPartyOpenWires n wIn wOut C i` is not yet opened, `gmwDecodedOpenOut`
returns `some .aborted` when aborted and `none` otherwise. -/
theorem gmwDecodedOpenOut_of_not_all {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {i : Fin n} {a : AuthGMWState n}
    (hnot : ¬ ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true) :
    gmwDecodedOpenOut n wIn wOut C i a = if a.aborted then some .aborted else none := by
  simp only [gmwDecodedOpenOut, hnot, ↓reduceIte]

private theorem runFrom_sendAuthCmds {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (cmds : List (AuthGMWInput n)) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (sendAuthCmds i cmds)) a = pure ((), applyAuthCmds i cmds a) := by
  induction cmds generalizing a with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [sendAuthCmds, applyAuthCmds, List.foldl_cons]
    uc_norm [corruptRouter_handle_inl_of_notMem _ _ hi]
    exact ih (a.onInput i cmd).2

private theorem runFrom_sendAuthCmds_mem {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (cmds : List (AuthGMWInput n)) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (sendAuthCmds i cmds)) a = pure ((), a) := by
  induction cmds with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [sendAuthCmds]
    uc_norm [corruptRouter_handle_inl_of_mem _ _ hi]
    exact ih

private theorem runFrom_pollOpenList {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (ws : List ℕ) (a : AuthGMWState n)
    (hbnd : ∀ w ∈ ws, w < a.cap) (hdef : ∀ w ∈ ws, a.opened w i = true → (a.wires w).isSome) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (pollOpenList i ws)) a =
      pure (
        if ∀ w ∈ ws, a.opened w i = true then
          some (.output (ws.map fun w => (a.wires w).getD false))
        else if a.aborted then some .aborted
        else none,
        a) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw_lt : w < a.cap := hbnd w List.mem_cons_self
    have ih' := ih (fun u hu => hbnd u (List.mem_cons_of_mem _ hu))
      (fun u hu => hdef u (List.mem_cons_of_mem _ hu))
    have hq : ((corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).handle
        (.inl (i, .queryOpen w))).run a = pure (a.onInput i (.queryOpen w)) := by
      rw [corruptRouter_handle_inl_of_notMem _ _ hi]
      uc_norm [IdealFunctionality.toProtocol, fAuthGMW, StateT.run]
    have hsnd : (a.onInput i (.queryOpen w)).2 = a := a.onInput_queryOpen_snd i w
    simp only [pollOpenList]
    uc_norm [hq, hsnd, ih']
    refine (congrArg (fun p => (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
        (liftParty p) a)
      (a₂ := pure (if ∀ w_1 ∈ w :: rest, a.opened w_1 i = true then
          some (.output ((w :: rest).map fun u => (a.wires u).getD false))
        else if a.aborted then some .aborted else none)) ?_).trans (by uc_norm)
    dsimp only [AuthGMWState.onInput]
    by_cases hop : a.opened w i = true
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdef w List.mem_cons_self hop)
      by_cases hrest : ∀ u ∈ rest, a.opened u i = true
      · simp [hw_lt, hop, hb, ite_eq_left hrest]
      · cases a.aborted <;> simp [hw_lt, hop, hb, ite_eq_right hrest]
    · cases a.aborted <;> by_cases hrest : ∀ u ∈ rest, a.opened u i = true <;>
        simp [hw_lt, hop, hrest]

private theorem runFrom_pollOpenList_mem {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (ws : List ℕ) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (pollOpenList i ws)) a =
      pure (if ws = [] then some (.output []) else none, a) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [pollOpenList]
    uc_norm [corruptRouter_handle_inl_of_mem _ _ hi, ih]
    by_cases hnil : rest = [] <;> simp only [hnil, List.cons_ne_nil, ↓reduceIte] <;> uc_norm

/-- Constructs a `gmwRealMachine` state from party submission flags and an `fAuthGMW` state. -/
noncomputable def gmwRealState {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    (gmwRealMachine n wIn wOut C κ Cset).State :=
  (st, a)

/-- Initial state of `gmwRealMachine`. -/
theorem gmwRealMachine_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (gmwRealMachine n wIn wOut C κ Cset).init =
      pure (gmwRealState C κ Cset (fun _ : Fin n => false) { cap := gmwCapVal n wIn wOut C }) := by
  dsimp only [gmwRealMachine, gmwRealState, corruptRouter, maliciousGMWAuthProtocol, compose,
    Machine.comp, hybridWrap, hybridWrapWith, maliciousGMWAuthHybrid, IdealFunctionality.toProtocol,
    fAuthGMW, gmwCap]
  simp only [pure_bind]

/-- Party-port query to a corrupted party on `gmwRealMachine` is a no-op returning `none`. -/
theorem gmwRealMachine_handle_inl_mem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run
        (gmwRealState C κ Cset st a) =
      pure (none, gmwRealState C κ Cset st a) := by
  dsimp only [gmwRealMachine, gmwRealState]
  rw [corruptRouter_handle_inl_of_mem _ _ hi]
  rfl

private theorem gmwRealMachine_handle_inl_notMem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run
        (gmwRealState C κ Cset st a) =
      (fun (((r, st'), a') :
          (Option (SFEOutput (BitString wOut)) × (Fin n → Bool)) × AuthGMWState n) =>
        (r, gmwRealState C κ Cset st' a')) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (((maliciousGMWAuthHybrid n wIn wOut C κ Cset).handle (.inl (i, x))).run st))
          a := by
  dsimp only [gmwRealMachine, gmwRealState]
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  rfl

/-- Honest party `i ∉ Cset` submitting `.input x` on `gmwRealMachine`: ignored if `st i = true`,
otherwise marks `st i := true` and records all wire commands, input bits, and open votes in
`fAuthGMW`. -/
theorem gmwRealMachine_handle_inl_notMem_input {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : BitString wIn) (st : Fin n → Bool) (a : AuthGMWState n)
    (hcap : a.cap = gmwCapVal n wIn wOut C)
    (hfree : st i = false → ∀ w, a.wireCmd w i = none)
    (hin0 : st i = false → ∀ w, a.inputVal w i = none)
    (hov0 : st i = false → ∀ w r, a.openVote w r i = false) :
    ∃ a', ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, .input x))).run
          (gmwRealState C κ Cset st a) =
        pure (none, gmwRealState C κ Cset (if st i then st else Function.update st i true) a') ∧
      (st i = true → a' = a) ∧
      (st i = false →
        a'.cap = a.cap ∧ a'.wires = a.wires ∧ a'.opened = a.opened ∧ a'.aborted = a.aborted ∧
        (a.InBounds (gmwCapVal n wIn wOut C) → a'.InBounds (gmwCapVal n wIn wOut C)) ∧
        (∀ w j, a'.wireCmd w j = if j = i then gmwSpecOp n wIn wOut C w else a.wireCmd w j) ∧
        (∀ w j, a'.inputVal w j =
          if j = i then
            if h : w < n * wIn then
              if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then some (x (finProdFinEquiv.symm ⟨w, h⟩).2)
              else none
            else none
          else a.inputVal w j) ∧
        (∀ w r j, a'.openVote w r j =
          if j = i then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else a.openVote w r j)) := by
  by_cases hst : st i = true
  · refine ⟨a, ?_, fun _ => rfl, fun hf => by simp [hst] at hf⟩
    rw [gmwRealMachine_handle_inl_notMem C κ Cset hi (.input x) st a]
    dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
    simp only [hst, ↓reduceIte]
    uc_norm
  · have hstf : st i = false := Bool.eq_false_iff.mpr hst
    refine ⟨applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) a, ?_, fun ht => by simp [hstf] at ht,
      fun _ => ?_⟩
    · rw [gmwRealMachine_handle_inl_notMem C κ Cset hi (.input x) st a]
      dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
      simp only [hstf, Bool.false_eq_true, ↓reduceIte]
      uc_norm [runFrom_sendAuthCmds κ Cset hi]
    · obtain ⟨hc, hw, ho, hab, hcmd, hin, hov⟩ :=
        applyAuthCmds_gmwPartyCmds i x hcap (hfree hstf) (hin0 hstf) (hov0 hstf)
      exact ⟨hc, hw, ho, hab, applyAuthCmds_inBounds i _ a, hcmd, hin, hov⟩

/-- Honest party `i ∉ Cset` polling `.query` on `gmwRealMachine` returns `gmwDecodedOpenOut`
without mutating state. -/
theorem gmwRealMachine_handle_inl_notMem_query {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (st : Fin n → Bool) (a : AuthGMWState n)
    (hcap : a.cap = gmwCapVal n wIn wOut C)
    (hdef : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true → (a.wires w).isSome) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, .query))).run
        (gmwRealState C κ Cset st a) =
      pure (gmwDecodedOpenOut n wIn wOut C i a, gmwRealState C κ Cset st a) := by
  rw [gmwRealMachine_handle_inl_notMem C κ Cset hi .query st a]
  dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
  uc_norm [runFrom_pollOpenList κ Cset hi (gmwPartyOpenWires n wIn wOut C i) a
    (fun w hw => by grind) hdef]
  congr 2
  dsimp only [gmwDecodedOpenOut]
  by_cases hall : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true
  · rw [ite_eq_left hall, ite_eq_left hall]
    simp only [gmwPartyOpenWires_eq, List.map_cons, List.map_map]
    congr 2
    funext j
    simp [List.getD_eq_getElem?_getD, j.isLt]
  · rw [ite_eq_right hall, ite_eq_right hall]
    cases a.aborted <;> rfl

private theorem gmwRealMachine_handle_inr_inl_mem_eq {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run
        (gmwRealState C κ Cset st a) =
      (fun (((r, st'), a') :
          (Option (SFEOutput (BitString wOut)) × (Fin n → Bool)) × AuthGMWState n) =>
        ((.inl r : GMWAuthRealR n wOut), gmwRealState C κ Cset st' a')) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (((maliciousGMWAuthHybrid n wIn wOut C κ Cset).handle (.inl (i, x))).run st))
          a := by
  dsimp only [gmwRealMachine, gmwRealState]
  rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
  refine (StateT.run_map _ _ _).trans ?_
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    maliciousGMWAuthHybrid, StateT.run]
  uc_norm

/-- Corrupted-party outer SFE input on `gmwRealMachine` returns `.inl none` and preserves `a` and
all honest parties' submission flags. -/
theorem gmwRealMachine_handle_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (i : Fin n) (x : SFEInput (BitString wIn)) (st : Fin n → Bool) (a : AuthGMWState n) :
    ∃ st', (∀ h ∉ Cset, st' h = st h) ∧
      ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run
          (gmwRealState C κ Cset st a) =
        pure (.inl none, gmwRealState C κ Cset st' a) := by
  by_cases hi : i ∈ Cset
  · cases x with
    | input v =>
      refine ⟨if st i then st else Function.update st i true, fun h hh => ?_, ?_⟩
      · split_ifs
        · rfl
        · exact Function.update_of_ne (fun (heq : h = i) => hh (heq ▸ hi)) _ _
      · rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi (.input v) st a]
        dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
        split_ifs <;> uc_norm [runFrom_sendAuthCmds_mem κ Cset hi]
    | query =>
      refine ⟨st, fun _ _ => rfl, ?_⟩
      rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi .query st a]
      dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
      uc_norm [runFrom_pollOpenList_mem κ Cset hi, gmwPartyOpenWires_eq]
  · refine ⟨st, fun _ _ => rfl, ?_⟩
    dsimp only [gmwRealMachine, gmwRealState]
    rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    rfl

/-- Trivial outer hybrid-network query on `gmwRealMachine` returns `.inr (.inl ())`. -/
theorem gmwRealMachine_handle_inr_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inl ())))).run
        (gmwRealState C κ Cset st a) =
      pure (.inr (.inl ()), gmwRealState C κ Cset st a) := by
  dsimp only [gmwRealMachine, gmwRealState]
  rw [corruptRouter_handle_inr_inr]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
  uc_norm

private theorem gmwRealMachine_handle_inr_inr_inr {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (subQ : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr subQ)))).run
        (gmwRealState C κ Cset st a) =
      (fun p => (.inr (.inr p.1), gmwRealState C κ Cset st p.2)) <$>
        ((corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).handle
          (.inr subQ)).run a := by
  dsimp only [gmwRealMachine, gmwRealState]
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    StateT.run, StateT.lift]
  uc_norm [Equiv.prodAssoc, map_eq_bind_pure_comp]

/-- Corrupted party-port input to `fAuthGMW` on `gmwRealMachine`. -/
theorem gmwRealMachine_handle_inr_inr_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inl (i, x)))))).run
        (gmwRealState C κ Cset st a) =
      if i ∈ Cset then
        pure (.inr (.inr (.inl (a.onInput i x).1)), gmwRealState C κ Cset st (a.onInput i x).2)
      else pure (.inr (.inr (.inl none)), gmwRealState C κ Cset st a) := by
  rw [gmwRealMachine_handle_inr_inr_inr]
  by_cases hi : i ∈ Cset
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_mem _ _ hi]
    uc_norm [IdealFunctionality.toProtocol, fAuthGMW]
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    uc_norm

/-- Backdoor query to `fAuthGMW` on `gmwRealMachine`. -/
theorem gmwRealMachine_handle_inr_inr_inr_inr {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (bq : AuthGMWBackQ n) (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run
        (gmwRealState C κ Cset st a) =
      pure (.inr (.inr (.inr (a.onBackdoor bq).1)),
        gmwRealState C κ Cset st (a.onBackdoor bq).2) := by
  rw [gmwRealMachine_handle_inr_inr_inr, corruptRouter_handle_inr_inr]
  uc_norm [IdealFunctionality.toProtocol, fAuthGMW]

end Cslib.Crypto.Protocols.UC

end
