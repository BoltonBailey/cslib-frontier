/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Honest-Run Completeness and Concrete Circuit Witnesses for `fAuthGMW`-Hybrid GMW

Proves honest-run completeness (`eval_exec_maliciousGMWAuthHonestEnv`) for the original
`fAuthGMW`-hybrid construction `maliciousGMWAuthProtocol n wIn wOut C` and records three concrete
circuit boundary witnesses (2-party AND honest delivery with explicit Boolean output check,
corrupt party `0` abort, and 3-party De Morgan circuit `(x₀ || x₁) && !x₂` with explicit Boolean
output check). The OT-hybrid realization of `fAuthGMW` remains open under `#1212`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHonestEnv`: honest-execution environment (`C = ∅`)
  driving all `n` parties' inputs, topological wire delivery, and `target`'s openings.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWAuthHonestEnv`: with `C = ∅`, all parties
  submitting `x`, and full wire/opening delivery, party `target` outputs
  `MPC.circuitFunctionality n wIn wOut C x target` with probability `1`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHonestEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fsfe_maliciousGMWAuthHonestEnv_ne`: concrete query budget
  of `maliciousGMWAuthHonestEnv`, and zero-probability separation against any `fsfe g` whose honest
  output disagrees with `MPC.circuitFunctionality n wIn wOut C` at `(x, target)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability
open scoped MaliciousGMW

private def sendPartyInputs {n wIn wOut : ℕ} {AdvQ AdvR : Type} (x : Fin n → BitString wIn) :
    List (Fin n) →
      ProbOracleComp (execSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
        Unit
  | [] => pure ()
  | i :: rest => do
    let _ ← queryParty i (.input (x i))
    sendPartyInputs x rest

private def sendAdvQueries {n wIn wOut : ℕ} {AdvQ AdvR : Type} :
    List AdvQ →
      ProbOracleComp (execSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
        Unit
  | [] => pure ()
  | q :: rest => do
    let _ ← queryAdv q
    sendAdvQueries rest

/-- Honest-execution environment (`C = ∅`) for `maliciousGMWAuthProtocol`: all `n` parties submit
`x`, the backdoor delivers every wire in topological order and opens party `target`'s output wires,
and `target` checks that its output equals `MPC.circuitFunctionality n wIn wOut C x target`. -/
def maliciousGMWAuthHonestEnv (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (target : Fin n) :
    Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) := fun _ _ => do
  sendPartyInputs x (List.finRange n)
  sendAdvQueries ((gmwWireSpec n wIn wOut C).map fun p =>
    Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverWire p.1 p.2))))
  sendAdvQueries ((gmwPartyOpenWires n wIn wOut C target).map fun w =>
    Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverOpen w target))))
  let out ← queryParty target .query
  return decide (out = some (.output (MPC.circuitFunctionality n wIn wOut C x target)))

private theorem runFrom_sendPartyInputs_real {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (x : Fin n → BitString wIn)
    (L : List (Fin n)) (hnodup : L.Nodup) (st : Fin n → Bool) (a : AuthGMWState n)
    (hcap : a.cap = gmwCapVal n wIn wOut C)
    (hfresh : ∀ i ∈ L, st i = false ∧ (∀ w, a.wireCmd w i = none) ∧
      (∀ w, a.inputVal w i = none) ∧ (∀ w r, a.openVote w r i = false)) :
    ∃ st' a', (gmwRealMachine n wIn wOut C κ ∅).runFrom (sendPartyInputs x L)
          (gmwRealState C κ ∅ st a) =
        pure ((), gmwRealState C κ ∅ st' a') ∧
      a'.cap = a.cap ∧ a'.wires = a.wires ∧ a'.opened = a.opened ∧ a'.aborted = a.aborted ∧
      (∀ w j, a'.wireCmd w j = if j ∈ L then gmwSpecOp n wIn wOut C w else a.wireCmd w j) ∧
      (∀ w j, a'.inputVal w j =
        if j ∈ L then
          if h : w < n * wIn then
            if (finProdFinEquiv.symm ⟨w, h⟩).1 = j then some (x j (finProdFinEquiv.symm ⟨w, h⟩).2)
            else none
          else none
        else a.inputVal w j) ∧
      (∀ w r j, a'.openVote w r j =
        if j ∈ L then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else a.openVote w r j) := by
  induction L generalizing st a with
  | nil => exact ⟨st, a, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨hni, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hst0, hfree0, hin0, hov0⟩ := hfresh i List.mem_cons_self
    obtain ⟨a₁, hstep, _, haF⟩ := gmwRealMachine_handle_inl_notMem_input C κ ∅
      (Finset.notMem_empty i) (x i) st a hcap (fun _ => hfree0) (fun _ => hin0) (fun _ => hov0)
    obtain ⟨h1c, h1w, h1o, h1ab, _, h1cmd, h1in, h1ov⟩ := haF hst0
    obtain ⟨st₂, a₂, hrun, hc2, hw2, ho2, hab2, hcmd2, hin2, hov2⟩ :=
      ih hnodup' (Function.update st i true) a₁ (h1c.trans hcap) (fun j hj => by
        have hji : j ≠ i := fun heq => hni (heq ▸ hj)
        obtain ⟨hs, hfc, hfi, hfo⟩ := hfresh j (List.mem_cons_of_mem _ hj)
        exact ⟨by simp [Function.update_of_ne hji, hs], fun w => by simp [h1cmd, hji, hfc],
          fun w => by simp [h1in, hji, hfi], fun w r => by simp [h1ov, hji, hfo]⟩)
    refine ⟨st₂, a₂, ?_, hc2.trans h1c, hw2.trans h1w, ho2.trans h1o, hab2.trans h1ab,
      fun w j => by by_cases hjr : j ∈ rest <;> by_cases hji : j = i <;>
        simp [hcmd2, h1cmd, hjr, hji],
      fun w j => by by_cases hjr : j ∈ rest <;> by_cases hji : j = i <;>
        simp [hin2, h1in, hjr, hji],
      fun w r j => by by_cases hjr : j ∈ rest <;> by_cases hji : j = i <;>
        simp [hov2, h1ov, hjr, hji]⟩
    dsimp only [sendPartyInputs, queryParty]
    simp only [hst0, Bool.false_eq_true, ↓reduceIte] at hstep
    uc_norm [hstep, hrun]

private theorem runFrom_sendBackdoor_map {n wIn wOut : ℕ} {α : Type}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ)
    (f : α → AuthGMWBackQ n) (xs : List α) (st : Fin n → Bool) (a : AuthGMWState n) :
    (gmwRealMachine n wIn wOut C κ ∅).runFrom
        (sendAdvQueries (xs.map fun y => Sum.inr (Sum.inr (Sum.inr (f y)))))
        (gmwRealState C κ ∅ st a) =
      pure ((), gmwRealState C κ ∅ st (xs.foldl (fun s y => (s.onBackdoor (f y)).2) a)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons, sendAdvQueries, queryAdv, List.foldl_cons]
    uc_norm
    rw [gmwRealMachine_handle_inr_inr_inr_inr]
    uc_norm [ih (a.onBackdoor (f y)).2]

private theorem deliverWire_step {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {x : Fin n → BitString wIn}
    {a : AuthGMWState n} {w₀ : ℕ} {op₀ : AuthGMWWireOp n}
    (hmem₀ : (w₀, op₀) ∈ gmwWireSpec n wIn wOut C)
    (hcap : a.cap = gmwCapVal n wIn wOut C) (hab : a.aborted = false)
    (hcmd₀ : ∀ i : Fin n, a.wireCmd w₀ i = some op₀)
    (hin : ∀ i k, a.inputVal (gmwInputWire n wIn i k) i = some (x i k))
    (hval : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    (hdeps₀ : ∀ u ∈ op₀.deps, (a.wires u).isSome = true) :
    let a₁ := (a.onBackdoor (.deliverWire w₀ op₀)).2
    a₁.cap = a.cap ∧ a₁.aborted = false ∧ a₁.openVote = a.openVote ∧
    a₁.opened = a.opened ∧ a₁.wireCmd = a.wireCmd ∧ a₁.inputVal = a.inputVal ∧
    (a₁.wires w₀).isSome = true ∧
    (∀ u, (a.wires u).isSome = true → (a₁.wires u).isSome = true) ∧
    (∀ w b, a₁.wires w = some b → b = gmwExpectedVal n wIn wOut C x w) := by
  have hbnd₀ := gmwWireSpec_inBounds hmem₀
  have heval_some : (a.evalWireOp w₀ op₀).isSome = true := by
    rw [a.evalWireOp_isSome_iff_deps]
    cases op₀ with
    | input owner =>
      obtain ⟨hw, rfl⟩ := mem_gmwWireSpec_input_iff.mp hmem₀
      have hpos : gmwInputWire n wIn (finProdFinEquiv.symm ⟨w₀, hw⟩).1
          (finProdFinEquiv.symm ⟨w₀, hw⟩).2 = w₀ := by
        simp only [gmwInputWire_eq, Prod.mk.eta, Equiv.apply_symm_apply]
      have h' := hin (finProdFinEquiv.symm ⟨w₀, hw⟩).1 (finProdFinEquiv.symm ⟨w₀, hw⟩).2
      rw [hpos] at h'
      simp only [h', Option.isSome_some]
    | gate _ => exact hdeps₀
  obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp heval_some
  dsimp only [AuthGMWState.onBackdoor]
  by_cases hnone : (a.wires w₀).isNone = true
  · rw [ite_eq_left ⟨hcap ▸ hbnd₀.1, hcap ▸ hbnd₀.2, by simp [hab], hnone, hcmd₀⟩, hv₀]
    refine ⟨rfl, hab, rfl, rfl, rfl, rfl, by simp,
      fun u hu => by by_cases h : u = w₀ <;> simp [h, hu],
      fun w b hwb => ?_⟩
    dsimp only at hwb
    by_cases hww : w = w₀
    · subst hww
      simp only [↓reduceIte, Option.some.injEq] at hwb
      exact hwb ▸ evalWireOp_eq_gmwExpectedVal
        (fun i k b' hb' => Option.some.inj ((hin i k).symm.trans hb')) hval hmem₀ hv₀
    · exact hval w b (by simpa [hww] using hwb)
  · rw [ite_eq_right (fun hc => hnone hc.2.2.2.1)]
    exact ⟨rfl, hab, rfl, rfl, rfl, rfl,
      by cases hw : a.wires w₀ <;> simp [hw] at hnone ⊢, fun _ h => h, hval⟩

private theorem foldl_deliverWire_sorted {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {x : Fin n → BitString wIn}
    (L : List (ℕ × AuthGMWWireOp n)) (a : AuthGMWState n)
    (hsub : ∀ p ∈ L, p ∈ gmwWireSpec n wIn wOut C)
    (hsorted : (L.map Prod.fst).Pairwise (· < ·))
    (hcap : a.cap = gmwCapVal n wIn wOut C) (hab : a.aborted = false)
    (hcmd : ∀ p ∈ L, ∀ i : Fin n, a.wireCmd p.1 i = some p.2)
    (hin : ∀ i k, a.inputVal (gmwInputWire n wIn i k) i = some (x i k))
    (hval : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    (hdeps : ∀ p ∈ L, ∀ u ∈ p.2.deps, (a.wires u).isSome = true ∨ ∃ op', (u, op') ∈ L ∧ u < p.1) :
    let a' := L.foldl (fun s p => (s.onBackdoor (.deliverWire p.1 p.2)).2) a
    a'.cap = a.cap ∧ a'.aborted = false ∧ a'.openVote = a.openVote ∧ a'.opened = a.opened ∧
    (∀ u, (a.wires u).isSome = true → (a'.wires u).isSome = true) ∧
    (∀ p ∈ L, (a'.wires p.1).isSome = true) ∧
    (∀ w b, a'.wires w = some b → b = gmwExpectedVal n wIn wOut C x w) := by
  induction L generalizing a with
  | nil => exact ⟨rfl, hab, rfl, rfl, fun _ h => h, (fun _ h => nomatch h), hval⟩
  | cons hd rest ih =>
    obtain ⟨w₀, op₀⟩ := hd
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hsorted
    obtain ⟨hlt_rest, hsorted'⟩ := hsorted
    have hdeps₀ : ∀ u ∈ op₀.deps, (a.wires u).isSome = true := fun u hu => by
      rcases hdeps (w₀, op₀) List.mem_cons_self u hu with h | ⟨op', hmem, hlt⟩
      · exact h
      · rcases List.mem_cons.mp hmem with heq | hmem'
        · exact absurd ((Prod.mk.inj heq).1 ▸ hlt) (Nat.lt_irrefl _)
        · exact absurd (hlt_rest u ⟨(u, op'), hmem', rfl⟩) (Nat.not_lt_of_gt hlt)
    obtain ⟨ha1c, ha1ab, ha1ov, ha1o, ha1cmd, ha1in, ha1w0, ha1mono, ha1val⟩ :=
      deliverWire_step (hsub (w₀, op₀) List.mem_cons_self) hcap hab
        (hcmd (w₀, op₀) List.mem_cons_self) hin hval hdeps₀
    set a₁ := (a.onBackdoor (.deliverWire w₀ op₀)).2
    obtain ⟨hc, hab', hov, ho, hmono, hrest, hval'⟩ :=
      ih a₁ (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hsorted'
        (ha1c.trans hcap) ha1ab
        (fun p hp i => ha1cmd ▸ hcmd p (List.mem_cons_of_mem _ hp) i)
        (fun i k => ha1in ▸ hin i k) ha1val
        (fun p hp u hu => by
          rcases hdeps p (List.mem_cons_of_mem _ hp) u hu with h | ⟨op', hmem, hlt⟩
          · exact Or.inl (ha1mono u h)
          · rcases List.mem_cons.mp hmem with heq | hmem'
            · exact Or.inl ((Prod.mk.inj heq).1 ▸ ha1w0)
            · exact Or.inr ⟨op', hmem', hlt⟩)
    refine ⟨hc.trans ha1c, hab', hov.trans ha1ov, ho.trans ha1o,
      fun u hu => hmono u (ha1mono u hu), fun p hp => ?_, hval'⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hmono w₀ ha1w0
    · exact hrest p hp'

private theorem foldl_deliverOpen_list {n : ℕ} (r : Fin n) (ws : List ℕ) (a : AuthGMWState n)
    (hbnd : ∀ w ∈ ws, w < a.cap) (hab : a.aborted = false)
    (hdef : ∀ w ∈ ws, (a.wires w).isSome = true)
    (hov : ∀ w ∈ ws, ∀ i : Fin n, a.openVote w r i = true) :
    let a' := ws.foldl (fun s w => (s.onBackdoor (.deliverOpen w r)).2) a
    a'.cap = a.cap ∧ a'.wires = a.wires ∧ a'.aborted = false ∧
    (∀ w, a.opened w r = true → a'.opened w r = true) ∧
    (∀ w ∈ ws, a'.opened w r = true) := by
  induction ws generalizing a with
  | nil => exact ⟨rfl, rfl, hab, fun _ h => h, (fun _ h => nomatch h)⟩
  | cons w₀ rest ih =>
    have hcond : w₀ < a.cap ∧ !a.aborted ∧ (a.wires w₀).isSome ∧
        ∀ i : Fin n, a.openVote w₀ r i = true :=
      ⟨hbnd w₀ List.mem_cons_self, by simp [hab], hdef w₀ List.mem_cons_self,
        hov w₀ List.mem_cons_self⟩
    set a₁ := (a.onBackdoor (.deliverOpen w₀ r)).2
    have ha₁ : a₁ = { a with
        opened := fun w' r' => if w' = w₀ ∧ r' = r then true else a.opened w' r' } := by
      simp [a₁, AuthGMWState.onBackdoor, hcond]
    obtain ⟨hc, hw, hab', hmono, hrest⟩ :=
      ih a₁ (fun u hu => ha₁.symm ▸ hbnd u (List.mem_cons_of_mem _ hu))
        (ha₁.symm ▸ hab) (fun u hu => ha₁.symm ▸ hdef u (List.mem_cons_of_mem _ hu))
        (fun u hu i => ha₁.symm ▸ hov u (List.mem_cons_of_mem _ hu) i)
    refine ⟨hc.trans (by rw [ha₁]), hw.trans (by rw [ha₁]), hab',
      fun u hu => hmono u (by simp [ha₁, hu]), fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hmono u (by simp [ha₁])
    · exact hrest u hu'

/-- **Honest-run completeness of `maliciousGMWAuthProtocol`:** with `C = ∅`, all parties submitting
`x`, and the backdoor delivering all circuit wires and party `target`'s openings, party `target`
outputs `MPC.circuitFunctionality n wIn wOut C x target` with probability `1`. -/
theorem eval_exec_maliciousGMWAuthHonestEnv (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (target : Fin n) (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) ∅
      (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link, maliciousGMWAuthHonestEnv]
  uc_norm [gmwRealMachine_init]
  obtain ⟨st₁, a₁, hrun₁, hcap₁, hw₁, _, hab₁, hcmd₁, hin₁, hov₁⟩ :=
    runFrom_sendPartyInputs_real C κ x (List.finRange n) (List.nodup_finRange n)
      (fun _ => false) { cap := gmwCapVal n wIn wOut C } rfl
      (fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩)
  have hrun₂ := runFrom_sendBackdoor_map C κ
    (fun p : ℕ × AuthGMWWireOp n => AuthGMWBackQ.deliverWire p.1 p.2) (gmwWireSpec n wIn wOut C)
    st₁ a₁
  set a₂ := (gmwWireSpec n wIn wOut C).foldl (fun s p => (s.onBackdoor (.deliverWire p.1 p.2)).2) a₁
  obtain ⟨hw2c, hw2ab, hw2ov, _, _, hw2all, hw2val⟩ :=
    foldl_deliverWire_sorted (C := C) (x := x) (gmwWireSpec n wIn wOut C) a₁
      (fun _ h => h) (gmwWireSpec_sorted n wIn wOut C) hcap₁ hab₁
      (fun p hp i => by simp [hcmd₁, gmwSpecOp_eq_some_iff, hp])
      (fun i k => by
        simp only [hin₁, List.mem_finRange, ↓reduceIte, gmwInputWire_eq,
          (finProdFinEquiv (i, k)).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply])
      (fun w b hw => nomatch hw₁ ▸ hw)
      (fun p hp u hu => Or.inr (let ⟨op', h'⟩ := gmwWireSpec_deps_mem hp hu
        ⟨op', h', (gmwWireSpec_mem_lt_cap hp).2 u hu⟩))
  have hrun₃ := runFrom_sendBackdoor_map C κ (fun w => AuthGMWBackQ.deliverOpen w target)
    (gmwPartyOpenWires n wIn wOut C target) st₁ a₂
  set a₃ := (gmwPartyOpenWires n wIn wOut C target).foldl
    (fun s w => (s.onBackdoor (.deliverOpen w target)).2) a₂
  have hop_def : ∀ w ∈ gmwPartyOpenWires n wIn wOut C target, (a₂.wires w).isSome = true := by
    intro w hw
    rcases mem_gmwPartyOpenWires_iff.mp hw with rfl | ⟨j, rfl⟩
    · exact hw2all _ (mem_gmwWireSpec_zeroBarrier n wIn wOut C).choose_spec
    · exact hw2all _ (mem_gmwWireSpec_outWire n wIn wOut C target j).choose_spec
  obtain ⟨ho3c, ho3w, _, _, ho3all⟩ :=
    foldl_deliverOpen_list target (gmwPartyOpenWires n wIn wOut C target) a₂
      (fun w hw => by grind) hw2ab hop_def
      (fun w hw i => (congrFun (congrFun (congrFun hw2ov w) target) i).trans
        ((hov₁ w target i).trans (by simp [hw])))
  have hquery : ((gmwRealMachine n wIn wOut C κ ∅).handle (.inl (target, .query))).run
        (gmwRealState C κ ∅ st₁ a₃) =
      pure (some (.output (MPC.circuitFunctionality n wIn wOut C x target)),
        gmwRealState C κ ∅ st₁ a₃) := by
    rw [gmwRealMachine_handle_inl_notMem_query C κ ∅ (Finset.notMem_empty target) st₁ a₃
        (by grind) (fun w hw _ => ho3w ▸ hop_def w hw),
      gmwDecodedOpenOut_eq_output ho3all fun j => ?_]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      (hop_def (gmwOutWire n wIn wOut C target j) (by grind))
    rw [ho3w, hb, hw2val _ b hb, gmwExpectedVal_outWire]
  uc_norm [hrun₁, hrun₂, hrun₃, hquery]

private theorem isQueryBounded_sendPartyInputs {n wIn wOut : ℕ} {AdvQ AdvR : Type}
    (x : Fin n → BitString wIn) (L : List (Fin n)) :
    OracleComp.IsQueryBounded
      (sendPartyInputs (AdvQ := AdvQ) (AdvR := AdvR) (wOut := wOut) x L) L.length := by
  induction L with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons _ _ ih =>
    exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ih).mono
      (by simp [Nat.add_comm])

private theorem isQueryBounded_sendAdvQueries {n wIn wOut : ℕ} {AdvQ AdvR : Type}
    (qs : List AdvQ) :
    OracleComp.IsQueryBounded
      (sendAdvQueries (n := n) (wIn := wIn) (wOut := wOut) (AdvR := AdvR) qs) qs.length := by
  induction qs with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons _ _ ih =>
    exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ih).mono
      (by simp [Nat.add_comm])

/-- Total-call budget (`IsQueryBounded`) of `maliciousGMWAuthHonestEnv n wIn wOut C x target`: `n`
input calls, one backdoor call per entry of `gmwWireSpec` and `gmwPartyOpenWires`, and `1` final
output poll (`0` private coin flips). -/
theorem maliciousGMWAuthHonestEnv_isQueryBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (target : Fin n) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (maliciousGMWAuthHonestEnv n wIn wOut C x target κ z)
      (n + (gmwWireSpec n wIn wOut C).length +
        (gmwPartyOpenWires n wIn wOut C target).length + 1) := by
  dsimp only [maliciousGMWAuthHonestEnv, queryParty]
  refine ((isQueryBounded_sendPartyInputs x (List.finRange n)).bind fun _ =>
    (isQueryBounded_sendAdvQueries _).bind fun _ =>
    (isQueryBounded_sendAdvQueries _).bind fun _ =>
    OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp only [List.length_map, List.length_finRange]
  omega

private theorem runFrom_sendPartyInputs_fsfe {n wIn wOut : ℕ} {AdvQ AdvR : Type}
    (g : (Fin n → BitString wIn) → (Fin n → BitString wOut))
    (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (κ : ℕ) (x : Fin n → BitString wIn) (L : List (Fin n)) (hnodup : L.Nodup)
    (sA : (liftAdversary (S κ ∅)).State) (sP : SFEState n (BitString wIn))
    (hfree : ∀ i ∈ L, sP.inputs i = none) :
    ∃ sP' : SFEState n (BitString wIn), (execMachine (fsfe g).toProtocol S κ ∅).runFrom
        (sendPartyInputs (AdvQ := AdvQ) (AdvR := AdvR) x L) (sA, sP) =
        pure ((), (sA, sP')) ∧
      (∀ i ∈ L, sP'.inputs i = some (x i)) ∧
      (∀ i ∉ L, sP'.inputs i = sP.inputs i) := by
  induction L generalizing sP with
  | nil => exact ⟨sP, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨hni, hnodup'⟩ := List.nodup_cons.mp hnodup
    let sP₁ : SFEState n (BitString wIn) :=
      { sP with inputs := Function.update sP.inputs i (some (x i)) }
    obtain ⟨sP', hrun, hin', hout'⟩ := ih hnodup' sP₁ fun j hj =>
      (Function.update_of_ne (fun (h : j = i) => hni (h ▸ hj)) (some (x i)) sP.inputs).trans
        (hfree j (.tail i hj))
    refine ⟨sP', ?_, fun j hj => ?_, fun j hj => ?_⟩
    · refine (Machine.runFrom_bind (execMachine (fsfe g).toProtocol S κ ∅) _ _ (sA, sP)).trans ?_
      refine (congrArg (· >>= _) (Machine.runFrom_query
        (execMachine (fsfe g).toProtocol S κ ∅) _ (sA, sP))).trans ?_
      refine (congrArg (· >>= _) (execMachine_handle_inl_of_notMem (fsfe g).toProtocol S κ ∅
        (Finset.notMem_empty i) (.input (x i)) (sA, sP))).trans ?_
      have hstep : (((fsfe g).toProtocol κ ∅).handle (.inl (i, SFEInput.input (x i)))).run sP =
          pure (none, sP₁) := by
        simp [IdealFunctionality.toProtocol, fsfe, StateT.run, SFEState.input, sP₁,
          hfree i List.mem_cons_self]
      uc_norm [hstep, hrun]
    · rcases List.mem_cons.mp hj with rfl | hj'
      · simp [sP₁, hout' j hni]
      · exact hin' j hj'
    · rw [hout' j fun h => hj (.tail _ h)]
      exact Function.update_of_ne (fun (h : j = i) => hj (List.mem_cons.mpr (.inl h))) _ _

private theorem decide_partyOutput_eq_false_of_ne {n wIn wOut : ℕ}
    {g : (Fin n → BitString wIn) → (Fin n → BitString wOut)}
    {x : Fin n → BitString wIn} {target : Fin n} {y : BitString wOut}
    (hne : g x target ≠ y) {sP : SFEState n (BitString wIn)}
    (hin : ∀ j : Fin n, sP.inputs j = some (x j)) :
    decide (sP.partyOutput g target = some (.output y)) = false := by
  dsimp only [SFEState.partyOutput]
  by_cases hd : sP.delivered target = true
  · simp only [hd, ↓reduceIte, SFEState.eval?]
    split_ifs with hsome
    · simpa [show (fun j => (sP.inputs j).get (hsome j)) = x from
        funext fun j => by simp [hin j], SFEOutput.output.injEq] using hne
    · exact False.elim (hsome fun j => by simp [hin j])
  · by_cases hab : sP.aborted = true <;> simp [hd, hab]

/-- If `g x target ≠ MPC.circuitFunctionality n wIn wOut C x target`, then against `fsfe g`
with empty corruption set `∅`, NO adversary/simulator `S` can make
`maliciousGMWAuthHonestEnv n wIn wOut C x target` output `true` with any nonzero probability
(`eval = PMF.pure false`). -/
theorem eval_exec_fsfe_maliciousGMWAuthHonestEnv_ne {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (g : (Fin n → BitString wIn) → (Fin n → BitString wOut))
    (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (x : Fin n → BitString wIn) (target : Fin n)
    (hne : g x target ≠ MPC.circuitFunctionality n wIn wOut C x target)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe g).toProtocol S ∅ (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ z).eval =
      PMF.pure false := by
  let M := execMachine (fsfe g).toProtocol S κ ∅
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨sA₀, sP₀⟩ hinit => ?_
  obtain rfl : sP₀ = ({} : SFEState n (BitString wIn)) :=
    (PMF.mem_support_pure_iff _ _).mp (mem_support_execMachine_init hinit).2
  refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨b', st'⟩ hclose => ?_
  obtain ⟨sP₁, hrun₁, hin₁, _⟩ := runFrom_sendPartyInputs_fsfe g S κ x
    (List.finRange n) (List.nodup_finRange n) sA₀ {} fun _ _ => rfl
  dsimp only [Machine.link, maliciousGMWAuthHonestEnv, queryParty] at hclose
  let kq : Unit → ProbOracleComp (execSpec n (SFEInput (BitString wIn))
      (SFEOutput (BitString wOut)) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut)) Bool := fun _ =>
    ProbOracleComp.query (.inl (target, .query)) >>= fun out =>
      pure (decide (out = some (.output (MPC.circuitFunctionality n wIn wOut C x target))))
  have h2 : (b', st') ∈ (Machine.closeEval (M.runFrom
      (sendAdvQueries (n := n) (wIn := wIn) (wOut := wOut) (AdvR := GMWAuthRealR n wOut) _ >>=
        fun _ => sendAdvQueries _ >>= kq) (sA₀, sP₁))).support :=
    pure_bind (m := ProbOracleComp OracleSpec.empty) ((), (sA₀, sP₁)) _ ▸ (hrun₁ ▸
      (Machine.runFrom_bind M (sendPartyInputs x (List.finRange n)) _ (sA₀, {}) ▸ hclose))
  have h3 := congrArg (fun p => (Machine.closeEval (M.runFrom p (sA₀, sP₁))).support)
    (bind_assoc _ _ kq).symm ▸ h2
  obtain ⟨⟨_, ⟨sA₃, sP₃⟩⟩, hadv, hq⟩ := (PMF.mem_support_bind_iff _ _ _).mp
    (Machine.closeEval_bind _ _ ▸ (Machine.runFrom_bind M _ kq (sA₀, sP₁) ▸ h3))
  have hin₃ : ∀ j : Fin n, sP₃.inputs j = some (x j) := fun j =>
    (SFEState.monotone_of_mem_support_execMachine g S κ ∅ _ hadv).inputs_lock
      j (x j) (hin₁ j (List.mem_finRange j))
  have hstep : Machine.closeEval (M.runFrom (kq ()) (sA₃, sP₃)) =
      PMF.pure (decide (sP₃.partyOutput g target =
        some (.output (MPC.circuitFunctionality n wIn wOut C x target))), (sA₃, sP₃)) :=
    (closeEval_execMachine_ideal_queryParty (fsfe g) S κ (Finset.notMem_empty target)
      .query _ sA₃ sP₃).trans (by uc_norm [fsfe, SFEState.input, StateT.run])
  obtain ⟨rfl, _⟩ := (PMF.mem_support_pure_iff _ _).mp (hstep ▸ hq)
  exact decide_partyOutput_eq_false_of_ne hne hin₃

/-! ### Concrete circuit witnesses (2-party AND and 3-party De Morgan circuit) -/

/-- Concrete 2-party Boolean AND circuit (`(x₀, x₁) ↦ (x₀ && x₁, x₀ && x₁)`). -/
private def gmwExampleAnd2 : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun s => if s = 0 then .input 0 else .input 1⟩
  outputs := fun _ => .gate 0

/-- Concrete 3-party De Morgan circuit (`(x₀, x₁, x₂) ↦ (x₀ || x₁) && !x₂` for all 3 parties). -/
private def gmwExampleCircuit3 : Circuit Boolean.signature (3 * 1) (3 * 1) where
  size := 3
  program :=
    ((Program.empty.gate ⟨Boolean.Op.or, fun s => if s = 0 then .input 0 else .input 1⟩).gate
      ⟨Boolean.Op.not, fun _ => .input 2⟩).gate
      ⟨Boolean.Op.and, fun s => if s = 0 then .gate 0 else .gate 1⟩
  outputs := fun _ => .gate 2

/-- Witness 1: 2-party AND honest delivery computes `x₀ && x₁` with probability `1`. -/
private example (x : Fin 2 → BitString 1) (target : Fin 2) (κ : ℕ) (z : List Bool) :
    MPC.circuitFunctionality 2 1 1 gmwExampleAnd2 x target 0 = (x 0 0 && x 1 0) ∧
    (exec (maliciousGMWAuthProtocol 2 1 1 gmwExampleAnd2) (dummyAdversary 2 _ _) ∅
      (maliciousGMWAuthHonestEnv 2 1 1 gmwExampleAnd2 x target) κ z).eval = PMF.pure true :=
  ⟨rfl, eval_exec_maliciousGMWAuthHonestEnv 2 1 1 gmwExampleAnd2 x target κ z⟩

/-- Witness 2: 2-party AND with corrupt party `0` aborting causes honest party `1` to observe
`some .aborted` with probability `1` in both real and simulated executions. -/
private example (κ : ℕ) (z : List Bool) :
    let Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1) := fun _ _ => do
      let _ ← queryParty (1 : Fin 2) (.input (fun _ => true))
      let _ ← queryAdv (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort)))
      let out ← queryParty (1 : Fin 2) .query
      return decide (out = some .aborted)
    (exec (maliciousGMWAuthProtocol 2 1 1 gmwExampleAnd2) (dummyAdversary 2 _ _) {0} Z κ z).eval =
      PMF.pure true := by
  intro Z
  rw [exec_maliciousGMWAuth_eq gmwExampleAnd2 {0} Z κ z]
  have h1not : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  dsimp only [exec, Machine.run, Machine.link, Z, queryParty, queryAdv]
  uc_norm [gmwIdealMachine_init]
  refine (congrArg (fun p => (Machine.closeProgram p).eval.bind _)
    (gmwIdealMachine_handle_inl_notMem gmwExampleAnd2 κ {0} h1not _ _ _)).trans ?_
  uc_norm [SFEState.input, Option.isNone_none, ↓reduceIte]
  refine (congrArg (fun p => (Machine.closeProgram p).eval.bind _)
    (gmwIdealMachine_handle_abort gmwExampleAnd2 κ hne _ _)).trans ?_
  uc_norm
  refine (congrArg (fun p => (Machine.closeProgram p).eval.bind _)
    (gmwIdealMachine_handle_inl_notMem gmwExampleAnd2 κ {0} h1not _ _ _)).trans ?_
  uc_norm [SFEState.input, SFEState.partyOutput, Bool.false_eq_true, ↓reduceIte]

/-- Witness 3: 3-party De Morgan circuit `(x₀ || x₁) && !x₂` computes the intended Boolean formula
and satisfies UC realization and honest completeness. -/
private example (x : Fin 3 → BitString 1) (target : Fin 3) (κ : ℕ) (z : List Bool) :
    MPC.circuitFunctionality 3 1 1 gmwExampleCircuit3 x target 0 = ((x 0 0 || x 1 0) && !x 2 0) ∧
    Realizes (maliciousGMWAuthProtocol 3 1 1 gmwExampleCircuit3)
      (fsfe (MPC.circuitFunctionality 3 1 1 gmwExampleCircuit3)) ∧
    (exec (maliciousGMWAuthProtocol 3 1 1 gmwExampleCircuit3) (dummyAdversary 3 _ _) ∅
      (maliciousGMWAuthHonestEnv 3 1 1 gmwExampleCircuit3 x target) κ z).eval = PMF.pure true :=
  ⟨rfl, realizes_maliciousGMW_in_authGMW 3 1 1 gmwExampleCircuit3,
    eval_exec_maliciousGMWAuthHonestEnv 3 1 1 gmwExampleCircuit3 x target κ z⟩

end Cslib.Crypto.Protocols.UC

end
