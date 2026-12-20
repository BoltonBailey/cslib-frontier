/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.ChannelCode
public import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel

/-!
# Exact deferred measurement principle over `PhaseGateCode`

This module proves the **exact deferred measurement principle** for general quantum circuits
(`Cslib.Quantum.ChannelOpCode`) over `Cslib.Quantum.PhaseGateCode` (`{H, NOT, CNOT, Toffoli, S, S†,
Λ(S), Λ(S†)}`). Every list `ops` of `T` well-formed general channel operations on `w` qubits—mixing
unitary gates, mid-circuit computational-basis measurements, mid-circuit resets to `|0⟩`, and
classically controlled unitary gates—compiles into a purely unitary `PhaseGateCode` circuit
`Cslib.Quantum.DeferredMeasurement.deferOps w ops` on `w + deferAncillas ops` qubits with:

* at most `4 * T` fresh ancilla qubits initialized in `|0⟩`
  (`Cslib.Quantum.DeferredMeasurement.deferAncillas_le`),
* at most `20 * T` unitary `PhaseGateCode` gates
  (`Cslib.Quantum.DeferredMeasurement.length_deferOps_le`),
* preservation of well-formedness (`Cslib.Quantum.DeferredMeasurement.wellFormed_deferOps`), and
* exact preservation of all final measurement and acceptance probabilities on the original `w`
  qubits (`Cslib.Quantum.DeferredMeasurement.onesProb_deferOps`,
  `Cslib.Quantum.DeferredMeasurement.acceptProb_deferOps`).

## Main definitions

* `Cslib.Quantum.DeferredMeasurement.deferOpAncillas`,
  `Cslib.Quantum.DeferredMeasurement.deferOpGates`: per-operation ancilla count and emitted
  `PhaseGateCode` gates.
* `Cslib.Quantum.DeferredMeasurement.deferAncillas`, `Cslib.Quantum.DeferredMeasurement.deferOps`:
  deferred-measurement compiler and ancilla count.

## Main results

* `Cslib.Quantum.DeferredMeasurement.deferAncillas_le`,
  `Cslib.Quantum.DeferredMeasurement.length_deferOps_le`: linear ancilla (`≤ 4 T`) and gate
  (`≤ 20 T`) overhead bounds.
* `Cslib.Quantum.DeferredMeasurement.deferOps_map_unitary`,
  `Cslib.Quantum.DeferredMeasurement.deferAncillas_map_unitary`: purely unitary circuits are
  unchanged.
* `Cslib.Quantum.DeferredMeasurement.wellFormed_deferOps`: well-formedness on
  `w + deferAncillas ops` qubits.
* `Cslib.Quantum.DeferredMeasurement.onesProb_deferOps_input`,
  `Cslib.Quantum.DeferredMeasurement.acceptProb_deferOps_input`,
  `Cslib.Quantum.DeferredMeasurement.onesProb_deferOps`,
  `Cslib.Quantum.DeferredMeasurement.acceptProb_deferOps`: exact measurement and acceptance
  probability equivalence on arbitrary computational-basis inputs and on `|0^w⟩`.
-/

public section

namespace Cslib.Quantum.DeferredMeasurement

open Cslib.Quantum Matrix Finset

/-! ### Reversible routing gadgets and deferred-measurement compiler -/

/-- A CNOT gate in `PhaseGateCode`: flips target `t` controlled on `c`. -/
private def cnotCode (t c : ℕ) : PhaseGateCode :=
  ⟨false, ⟨false, t, [c]⟩⟩

/-- A 3-CNOT SWAP gadget exchanging wires `a` and `b`, reusing `GateCode.swapWireCodes`. -/
private def swapCodes (a b : ℕ) : List PhaseGateCode :=
  (GateCode.swapWireCodes b a).map (⟨false, ·⟩)

/-- Number of fresh ancilla qubits consumed by a single `ChannelOpCode` during deferral. -/
@[expose] def deferOpAncillas : ChannelOpCode → ℕ
  | .unitary _ => 0
  | .measure _ => 1
  | .reset _ => 1
  | .condGate _ g =>
    if g.gate.controls.length == 0 then 2
    else if g.gate.controls.length == 1 then 3
    else if g.gate.controls.length == 2 then 4
    else 0

/-- Unitary `PhaseGateCode` gates emitted for a single `ChannelOpCode` using fresh ancillas
starting at `nextAnc`. -/
@[expose] def deferOpGates (nextAnc : ℕ) : ChannelOpCode → List PhaseGateCode
  | .unitary g => [g]
  | .measure t => [⟨false, ⟨false, nextAnc, [t]⟩⟩]
  | .reset t => (GateCode.swapWireCodes nextAnc t).map (⟨false, ·⟩)
  | .condGate c g =>
    let a0 := nextAnc + 1
    let a1 := nextAnc + 2
    let a2 := nextAnc + 3
    let t := g.gate.target
    let cs := g.gate.controls
    let c0 := cs.getD 0 0
    let c1 := cs.getD 1 0
    let csw (a b : ℕ) : List PhaseGateCode := (GateCode.fredkinCodes c a b).map (⟨false, ·⟩)
    if cs.length == 0 then
      [⟨false, ⟨false, nextAnc, [c]⟩⟩] ++ csw t a0 ++
        [⟨g.isPhase, ⟨g.gate.isHadamard, a0, []⟩⟩] ++ csw t a0
    else if cs.length == 1 then
      [⟨false, ⟨false, nextAnc, [c]⟩⟩] ++ csw t a0 ++ csw c0 a1 ++
        [⟨g.isPhase, ⟨g.gate.isHadamard, a0, [a1]⟩⟩] ++ csw c0 a1 ++ csw t a0
    else if cs.length == 2 then
      [⟨false, ⟨false, nextAnc, [c]⟩⟩] ++ csw t a0 ++ csw c0 a1 ++ csw c1 a2 ++
        [⟨g.isPhase, ⟨g.gate.isHadamard, a0, [a1, a2]⟩⟩] ++
        csw c1 a2 ++ csw c0 a1 ++ csw t a0
    else
      []

/-- Total number of fresh ancilla qubits allocated when deferring `ops`. -/
def deferAncillas : List ChannelOpCode → ℕ
  | [] => 0
  | op :: ops => deferOpAncillas op + deferAncillas ops

/-- Purely unitary `PhaseGateCode` circuit on `w + deferAncillas ops` qubits obtained by deferring
all mid-circuit measurements, resets, and classically controlled gates in `ops`. -/
def deferOps (w : ℕ) : List ChannelOpCode → List PhaseGateCode
  | [] => []
  | op :: ops => deferOpGates w op ++ deferOps (w + deferOpAncillas op) ops

/-! ### Structural size bounds and unitary identity -/

/-- Each operation consumes at most `4` fresh ancillas during deferral. -/
theorem deferOpAncillas_le (op : ChannelOpCode) : deferOpAncillas op ≤ 4 := by
  cases op with
  | unitary _ | measure _ | reset _ => simp [deferOpAncillas]
  | condGate _ g =>
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp [deferOpAncillas]

private theorem length_deferOpGates_le (a : ℕ) (op : ChannelOpCode) :
    (deferOpGates a op).length ≤ 20 := by
  cases op with
  | unitary _ | measure _ | reset _ => simp [deferOpGates]
  | condGate _ g =>
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp [deferOpGates]

@[simp] theorem deferAncillas_nil : deferAncillas [] = 0 := by rfl

theorem deferAncillas_cons (op : ChannelOpCode) (ops : List ChannelOpCode) :
    deferAncillas (op :: ops) = deferOpAncillas op + deferAncillas ops := by rfl

@[simp] theorem deferOps_nil (w : ℕ) : deferOps w [] = [] := by rfl

theorem deferOps_cons (w : ℕ) (op : ChannelOpCode) (ops : List ChannelOpCode) :
    deferOps w (op :: ops) = deferOpGates w op ++ deferOps (w + deferOpAncillas op) ops := by rfl

/-- Deferring `ops` allocates at most `4` ancillas per operation. -/
theorem deferAncillas_le (ops : List ChannelOpCode) : deferAncillas ops ≤ 4 * ops.length := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    simp only [deferAncillas_cons, List.length_cons]
    have h1 := deferOpAncillas_le op
    omega

/-- Deferring `ops` emits at most `20` `PhaseGateCode` gates per operation. -/
theorem length_deferOps_le (w : ℕ) (ops : List ChannelOpCode) :
    (deferOps w ops).length ≤ 20 * ops.length := by
  induction ops generalizing w with
  | nil => simp
  | cons op ops ih =>
    simp only [deferOps_cons, List.length_append, List.length_cons]
    have h1 := length_deferOpGates_le w op
    have h2 := ih (w + deferOpAncillas op)
    omega

/-- Deferring a purely unitary list of `PhaseGateCode`s returns it unchanged. -/
theorem deferOps_map_unitary (w : ℕ) (gs : List PhaseGateCode) :
    deferOps w (gs.map ChannelOpCode.unitary) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, deferOps_cons, deferOpGates, deferOpAncillas, Nat.add_zero, ih,
      List.singleton_append]

/-- Deferring a purely unitary list of `PhaseGateCode`s allocates zero ancillas. -/
theorem deferAncillas_map_unitary (gs : List PhaseGateCode) :
    deferAncillas (gs.map ChannelOpCode.unitary) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, deferAncillas_cons, deferOpAncillas, Nat.zero_add, ih]

/-! ### Well-formedness of deferred circuits -/

private def cswapRawList {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n)) : List GateCode :=
  ps.flatMap fun p => GateCode.fredkinCodes c.val p.1.val p.2.val

private def pairElems {n : ℕ} (ps : List (Fin n × Fin n)) : List (Fin n) :=
  ps.flatMap fun p => [p.1, p.2]

private theorem perm_pairElems {n : ℕ} (l : List (Fin n × Fin n)) :
    List.Perm (pairElems l) (l.map Prod.fst ++ l.map Prod.snd) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons p l ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
    exact (ih.cons p.2 |>.cons p.1).trans (List.perm_middle.symm.cons p.1)

private theorem nodup_pairElems_reverse {n : ℕ} {c : Fin n} {ps : List (Fin n × Fin n)}
    (hnd : (c :: pairElems ps).Nodup) : (c :: pairElems ps.reverse).Nodup := by
  have hperm : List.Perm (pairElems ps.reverse) (pairElems ps) :=
    (perm_pairElems ps.reverse).trans <|
      ((List.map_reverse ▸ List.reverse_perm _).append
        (List.map_reverse ▸ List.reverse_perm _)).trans (perm_pairElems ps).symm
  exact (hperm.cons c).nodup_iff.mpr hnd

private theorem isClassical_cswapRawList {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n))
    (hnd : (c :: pairElems ps).Nodup) : GateCode.IsClassical n (cswapRawList c ps) := by
  induction ps with
  | nil =>
    intro g hg
    simp [cswapRawList] at hg
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    exact List.forall_mem_append.mpr
      ⟨GateCode.isClassical_fredkinCodes c.isLt p.1.isLt p.2.isLt
          (Fin.val_ne_of_ne hnd.1.1) (Fin.val_ne_of_ne hnd.1.2.1) (Fin.val_ne_of_ne hnd.2.1.1),
        ih (List.nodup_cons.mpr ⟨hnd.1.2.2, hnd.2.2.2⟩)⟩

private theorem phaseGateCode_wellFormed_relabel {m n : ℕ} {g : PhaseGateCode} {ρ : ℕ → ℕ}
    (hg : g.WellFormed m) (hlt : ∀ q ∈ g.qubits, ρ q < n)
    (hinj : ∀ q₁ ∈ g.qubits, ∀ q₂ ∈ g.qubits, ρ q₁ = ρ q₂ → q₁ = q₂) :
    (g.relabel ρ).WellFormed n := by
  rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
  have hmem : ∀ q ∈ ρ t :: cs.map ρ, q < n := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hlt t List.mem_cons_self
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact hlt q' (List.mem_cons_of_mem _ hq')
  have hinj' : ∀ q₁ ∈ t :: cs, ∀ q₂ ∈ t :: cs, ρ q₁ = ρ q₂ → q₁ = q₂ := hinj
  cases isP with
  | false =>
    cases inv with
    | true => exact ⟨hlt t List.mem_cons_self, by simp [hg.2]⟩
    | false =>
      exact ⟨by simpa [PhaseGateCode.relabel, GateCode.relabel] using hg.1,
        by simpa [PhaseGateCode.relabel, GateCode.relabel, ← List.map_cons] using
          hg.2.1.map_on hinj',
        hmem⟩
  | true =>
    exact ⟨by simpa [PhaseGateCode.relabel, GateCode.relabel] using hg.1,
      by simpa [PhaseGateCode.relabel, GateCode.relabel, ← List.map_cons] using hg.2.1.map_on hinj',
      hmem⟩

private theorem wellFormed_cnotCode {n t c : ℕ} (ht : t < n) (hc : c < n) (hne : t ≠ c) :
    (cnotCode t c).WellFormed n :=
  GateCode.wellFormed_cnot ht hc hne

private theorem deferCondGate_decomp {w a n c : ℕ} {g : PhaseGateCode}
    (hc : c < w) (hg : g.WellFormed w) (hnot : c ∉ g.qubits)
    (hwa : w ≤ a) (han : a + deferOpAncillas (.condGate c g) ≤ n) :
    ∃ (ps : List (Fin n × Fin n)) (g' : PhaseGateCode),
      a + 1 ≤ n ∧
      (⟨c, by omega⟩ :: pairElems ps).Nodup ∧
      g'.WellFormed n ∧
      (∀ q ∈ g'.qubits, a + 1 ≤ q ∧ q < n) ∧
      (∀ (ρ : ℕ → ℕ), (∀ p ∈ ps, ρ p.2.val = p.1.val) → g'.relabel ρ = g) ∧
      deferOpGates a (.condGate c g) =
        [cnotCode a c] ++ ((cswapRawList ⟨c, by omega⟩ ps).map (fun q => ⟨false, q⟩) ++ [g'] ++
          (cswapRawList ⟨c, by omega⟩ ps.reverse).map (fun q => ⟨false, q⟩)) := by
  rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
  let qs : List ℕ := t :: cs
  have hmeta : qs.Nodup ∧ cs.length ≤ 2 := by
    cases isP with
    | false =>
      cases inv with
      | true => exact ⟨by simp [qs, hg.2], by simp [hg.2]⟩
      | false => exact ⟨hg.2.1, hg.1⟩
    | true => exact ⟨hg.2.1, Nat.le_trans hg.1 (by decide)⟩
  have hlen : a + 1 + qs.length ≤ n := by
    rcases cs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp_all [deferOpAncillas, qs]
  let mk (i : Fin qs.length) : Fin n × Fin n :=
    (⟨qs[i], lt_trans (hg.qubits_lt _ (List.getElem_mem i.isLt)) (by omega)⟩,
     ⟨a + 1 + i.val, by omega⟩)
  let ps : List (Fin n × Fin n) := (List.finRange qs.length).map mk
  let g' : PhaseGateCode := ⟨isP, ⟨inv, a + 1, (List.range cs.length).map (a + 2 + ·)⟩⟩
  have hps_fst : (ps.map Prod.fst).map Fin.val = qs :=
    List.ext_getElem (by simp [ps]) fun i _ _ => by simp [ps, mk]
  have hps_snd : (ps.map Prod.snd).map Fin.val = (List.range qs.length).map (a + 1 + ·) :=
    List.ext_getElem (by simp [ps]) fun i _ _ => by simp [ps, mk]
  have hg'_qubits : (a + 1) :: (List.range cs.length).map (a + 2 + ·) =
      (List.range qs.length).map (a + 1 + ·) := by
    simp only [qs, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.add_zero]
    exact congrArg (_ :: ·)
      (List.map_congr_left fun k _ => by dsimp only [Function.comp_apply]; omega)
  have hnd_anc : ((List.range qs.length).map (a + 1 + ·)).Nodup :=
    List.nodup_range.map fun _ _ h => by omega
  have hnd : (⟨c, by omega⟩ :: pairElems ps).Nodup := by
    have hmem_snd {x : Fin n} (hx : x ∈ ps.map Prod.snd) : a + 1 ≤ x.val := by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      exact Nat.le_add_right _ _
    refine ((perm_pairElems ps).cons _).nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, ?_⟩)
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hnot (show c ∈ qs from hps_fst ▸ List.mem_map.mpr ⟨⟨c, by omega⟩, hm, rfl⟩)
      · have hcm := hmem_snd hm
        dsimp only at hcm
        omega
    · refine List.nodup_append.mpr ⟨List.Nodup.of_map Fin.val (hps_fst.symm ▸ hmeta.1),
        List.Nodup.of_map Fin.val (hps_snd.symm ▸ hnd_anc), fun x hx y hy hxy => ?_⟩
      have hx' := hg.qubits_lt x.val (show x.val ∈ qs from hps_fst ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hy' := hmem_snd hy
      have := congrArg Fin.val hxy
      omega
  have hq' : ∀ q ∈ g'.qubits, a + 1 ≤ q ∧ q < n := fun q hq => by
    change q ∈ (a + 1) :: (List.range cs.length).map (a + 2 + ·) at hq
    rw [hg'_qubits] at hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hk
    omega
  have hg' : g'.WellFormed n := by
    cases isP with
    | false =>
      cases inv with
      | true =>
        exact ⟨lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (List.cons_ne_nil t cs))) hlen,
          by simp [hg.2]⟩
      | false =>
        exact ⟨by simpa [g'] using hg.1, hg'_qubits.symm ▸ hnd_anc, fun q hq => (hq' q hq).2⟩
    | true => exact ⟨by simpa [g'] using hg.1, hg'_qubits.symm ▸ hnd_anc, fun q hq => (hq' q hq).2⟩
  refine ⟨ps, g', by omega, hnd, hg', hq', fun ρ hρ => ?_, ?_⟩
  · have hstep (i : Fin qs.length) : ρ (a + 1 + i.val) = qs[i] :=
      hρ (mk i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    simp only [g', PhaseGateCode.relabel, GateCode.relabel, List.map_map, PhaseGateCode.mk.injEq,
      GateCode.mk.injEq, true_and]
    exact ⟨by simpa [qs] using hstep ⟨0, by simp [qs]⟩,
      List.ext_getElem (by simp) fun i _ hi => by
        simpa [qs, show a + 2 + i = a + 1 + (i + 1) by omega] using
          hstep ⟨i + 1, Nat.succ_lt_succ hi⟩⟩
  · rcases cs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
      simp_all [deferOpGates, cnotCode, cswapRawList, ps, g', mk, qs, List.finRange,
        List.range_succ, List.range_zero]

private theorem wellFormed_deferOp {w a n : ℕ} {op : ChannelOpCode}
    (hwf : op.WellFormed w) (hwa : w ≤ a) (han : a + deferOpAncillas op ≤ n) :
    ∀ g ∈ deferOpGates a op, g.WellFormed n := by
  cases op with
  | unitary g =>
    simp only [deferOpAncillas, Nat.add_zero] at han
    intro g' hg'
    rw [List.mem_singleton.mp hg']
    simpa only [PhaseGateCode.relabel_id] using phaseGateCode_wellFormed_relabel (ρ := id) hwf
      (fun q hq => lt_of_lt_of_le (hwf.qubits_lt q hq) (le_trans hwa han)) (fun _ _ _ _ h => h)
  | measure t =>
    dsimp only [ChannelOpCode.WellFormed] at hwf
    intro g' hg'
    simp only [deferOpAncillas, deferOpGates, List.mem_singleton] at han hg'
    subst hg'
    exact wellFormed_cnotCode (by omega) (by omega) (by omega)
  | reset t =>
    dsimp only [ChannelOpCode.WellFormed] at hwf
    intro g' hg'
    simp only [deferOpAncillas, deferOpGates, List.mem_map] at han hg'
    obtain ⟨gc, hgc, rfl⟩ := hg'
    exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) gc hgc).2
  | condGate c g =>
    obtain ⟨hc, hg, hnot⟩ := hwf
    obtain ⟨ps, g', _, hnd, hg', _, _, hrew⟩ := deferCondGate_decomp hc hg hnot hwa han
    rw [hrew]
    intro g₀ hg₀
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hg₀
    rcases hg₀ with rfl | ((⟨gc, hgc, rfl⟩ | rfl) | ⟨gc, hgc, rfl⟩)
    · exact wellFormed_cnotCode (by omega) (by omega) (by omega)
    · exact (isClassical_cswapRawList ⟨c, by omega⟩ ps hnd gc hgc).2
    · exact hg'
    · exact (isClassical_cswapRawList ⟨c, by omega⟩ ps.reverse
        (nodup_pairElems_reverse hnd) gc hgc).2

private theorem wellFormed_deferOpsAux {w a n : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hwa : w ≤ a) (han : a + deferAncillas ops ≤ n) :
    ∀ g ∈ deferOps a ops, g.WellFormed n := by
  induction ops generalizing a with
  | nil => intro g hg; simp at hg
  | cons op ops ih =>
    intro g hg
    simp only [deferAncillas_cons] at han
    simp only [deferOps_cons, List.mem_append] at hg
    rcases hg with hg | hg
    · exact wellFormed_deferOp (hwf op List.mem_cons_self) hwa (by omega) g hg
    · exact ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)) (by omega) (by omega) g hg

/-- Every gate in `deferOps w ops` is well formed on `w + deferAncillas ops` qubits. -/
theorem wellFormed_deferOps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) :
    ∀ g ∈ deferOps w ops, g.WellFormed (w + deferAncillas ops) :=
  wellFormed_deferOpsAux hwf (le_refl w) (le_refl _)

/-! ### Register splitting, partial trace over ancillas, and clean-ancilla invariant -/

private def combine {w m : ℕ} (x : Fin w → Bool) (anc : Fin m → Bool) : Fin (w + m) → Bool :=
  fun i => if h : i.val < w then x ⟨i.val, h⟩ else anc ⟨i.val - w, by omega⟩

private theorem combine_lt {w m : ℕ} (x : Fin w → Bool) (anc : Fin m → Bool) {j : ℕ}
    (hj : j < w) : combine x anc ⟨j, by omega⟩ = x ⟨j, hj⟩ := by
  simp only [combine, hj, ↓reduceDIte]

private theorem combine_ge {w m : ℕ} (x : Fin w → Bool) (anc : Fin m → Bool) {j : ℕ}
    (hj₁ : w ≤ j) (hj₂ : j < w + m) :
    combine x anc ⟨j, hj₂⟩ = anc ⟨j - w, by omega⟩ := by
  have hnot : ¬ j < w := by omega
  simp only [combine, hnot, ↓reduceDIte]

private theorem combine_eq_iff {w m : ℕ} (x₁ x₂ : Fin w → Bool) (a₁ a₂ : Fin m → Bool) :
    combine x₁ a₁ = combine x₂ a₂ ↔ x₁ = x₂ ∧ a₁ = a₂ := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun k => ?_⟩
    · have hi := congrFun h ⟨i.val, by omega⟩
      rwa [combine_lt x₁ a₁ i.isLt, combine_lt x₂ a₂ i.isLt] at hi
    · have hk := congrFun h ⟨w + k.val, by omega⟩
      rw [combine_ge x₁ a₁ (by omega) (by omega), combine_ge x₂ a₂ (by omega) (by omega)] at hk
      have heq : (⟨w + k.val - w, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
      rwa [heq] at hk
  · rintro ⟨rfl, rfl⟩; rfl

private def splitCombineEquiv (w m : ℕ) :
    (Fin (w + m) → Bool) ≃ (Fin w → Bool) × (Fin m → Bool) where
  toFun z := (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨w + j.val, by omega⟩)
  invFun p := combine p.1 p.2
  left_inv z := by
    funext i
    by_cases h : i.val < w
    · simp only [combine, h, ↓reduceDIte]
    · simp only [combine, h, ↓reduceDIte]
      have heq : (⟨w + (i.val - w), by omega⟩ : Fin (w + m)) = i := Fin.ext (by dsimp only; omega)
      rw [heq]
  right_inv p := by
    rcases p with ⟨x, anc⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · exact combine_lt x anc i.isLt
    · dsimp only
      rw [combine_ge x anc (by omega) (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)

private theorem sum_combine {w m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (w + m) → Bool) → M) :
    ∑ z : Fin (w + m) → Bool, f z =
      ∑ x : Fin w → Bool, ∑ anc : Fin m → Bool, f (combine x anc) := by
  rw [← (splitCombineEquiv w m).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private def traceAnc (w m : ℕ)
    (σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ) :
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  fun x₁ x₂ => ∑ anc : Fin m → Bool, σ (combine x₁ anc) (combine x₂ anc)

private def ZeroAbove (a : ℕ) {n : ℕ} (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∀ z₁ z₂ : Fin n → Bool,
    (∃ j : Fin n, a ≤ j.val ∧ (z₁ j = true ∨ z₂ j = true)) → σ z₁ z₂ = 0

private noncomputable def phaseMat (n : ℕ) (gs : List PhaseGateCode) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Circuit.matrix (Circuit.ofPhaseCodes n gs)).val

private theorem phaseMat_append (n : ℕ) (gs₁ gs₂ : List PhaseGateCode) :
    phaseMat n (gs₁ ++ gs₂) = phaseMat n gs₂ * phaseMat n gs₁ := by
  have hof : Circuit.ofPhaseCodes n (gs₁ ++ gs₂) =
      Circuit.ofPhaseCodes n gs₁ ++ Circuit.ofPhaseCodes n gs₂ := List.filterMap_append
  simp only [phaseMat, hof, Circuit.matrix_append, Submonoid.coe_mul]

private noncomputable def conjCircuit (n : ℕ) (gs : List PhaseGateCode)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  phaseMat n gs * σ * (phaseMat n gs)ᴴ

private theorem conjCircuit_append (n : ℕ) (gs₁ gs₂ : List PhaseGateCode)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    conjCircuit n (gs₁ ++ gs₂) σ = conjCircuit n gs₂ (conjCircuit n gs₁ σ) := by
  simp only [conjCircuit, phaseMat_append, conjTranspose_mul, Matrix.mul_assoc]

private theorem runDM_map_unitary_eq_conjCircuit (n : ℕ) (gs : List PhaseGateCode)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ChannelOpCode.runDM n (gs.map ChannelOpCode.unitary) σ = conjCircuit n gs σ := by
  induction gs generalizing σ with
  | nil => simp [conjCircuit, phaseMat, Circuit.ofPhaseCodes]
  | cons g gs ih =>
    rw [List.map_cons, ChannelOpCode.runDM_cons, ih, show g :: gs = [g] ++ gs from rfl,
      conjCircuit_append]
    rfl

/-! ### Untouched wires, `ZeroAbove` preservation, and classical permutations -/

private theorem phaseMat_singleton_eq_zero_of_ne {n : ℕ} {g : PhaseGateCode} {j : Fin n}
    (hj : j.val ∉ g.qubits) {y x : Fin n → Bool} (hne : y j ≠ x j) :
    phaseMat n [g] y x = 0 := by
  rcases g with ⟨isP, gc⟩
  cases isP with
  | false =>
    refine Circuit.matrix_eq_zero_of_ne (j := j) (fun pg hpg i hi => ?_) hne
    obtain ⟨q, hq, hpg⟩ := List.mem_filterMap.mp hpg
    rw [List.mem_singleton.mp hq] at hpg
    exact hj (hi ▸ GateCode.mem_qubits_toPlacedGate? hpg i)
  | true =>
    have hyx : y ≠ x := fun h => hne (congrFun h j)
    rcases hpg : PhaseGateCode.toPlacedGate? n ⟨true, gc⟩ with _ | pg
    · simp [phaseMat, Circuit.ofPhaseCodes, hpg, hyx]
    · obtain ⟨k, e, hpe, _⟩ := PhaseGateCode.exists_toPlacedGate?_eq_ctrlPhase
        (PhaseGateCode.isSome_toPlacedGate?_iff.mp (hpg ▸ Option.isSome_some))
      rw [hpg, Option.some.injEq] at hpe
      subst hpe
      simp [phaseMat, Circuit.ofPhaseCodes, hpg, PlacedGate.ctrlPhase_matrix_apply, hyx]

private theorem phaseMat_eq_zero_of_ne {n : ℕ} {gs : List PhaseGateCode} {j : Fin n}
    (hgs : ∀ g ∈ gs, j.val ∉ g.qubits) {y x : Fin n → Bool} (hne : y j ≠ x j) :
    phaseMat n gs y x = 0 := by
  induction gs generalizing y x with
  | nil =>
    have hyx : y ≠ x := fun h => hne (congrFun h j)
    simp [phaseMat, Circuit.ofPhaseCodes, hyx]
  | cons g gs ih =>
    rw [show g :: gs = [g] ++ gs from rfl, phaseMat_append, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : y j = z j
    · rw [phaseMat_singleton_eq_zero_of_ne (hgs g List.mem_cons_self) (hz ▸ hne), mul_zero]
    · rw [ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) hz, zero_mul]

private theorem zeroAbove_conjCircuit {n a b : ℕ} {gs : List PhaseGateCode}
    (hab : a ≤ b) (hgs : ∀ g ∈ gs, g.WellFormed b)
    {σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hσ : ZeroAbove a σ) :
    ZeroAbove b (conjCircuit n gs σ) := by
  intro z₁ z₂ ⟨j, hj, hbit⟩
  have hnot : ∀ g ∈ gs, j.val ∉ g.qubits := fun g hg hm =>
    absurd ((hgs g hg).qubits_lt _ hm) (not_lt.mpr hj)
  simp only [conjCircuit, Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_eq_zero fun u₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun u₁ _ => ?_
  rcases hbit with h1 | h2
  · by_cases hu : z₁ j = u₁ j
    · rw [hσ u₁ u₂ ⟨j, le_trans hab hj, Or.inl (hu.symm.trans h1)⟩, mul_zero, zero_mul]
    · rw [phaseMat_eq_zero_of_ne hnot hu, zero_mul, zero_mul]
  · by_cases hu : z₂ j = u₂ j
    · rw [hσ u₁ u₂ ⟨j, le_trans hab hj, Or.inr (hu.symm.trans h2)⟩, mul_zero, zero_mul]
    · rw [phaseMat_eq_zero_of_ne hnot hu, star_zero, mul_zero]

private theorem phaseMat_classical {n : ℕ} {gs : List GateCode}
    (hcl : GateCode.IsClassical n gs) (y x : Fin n → Bool) :
    phaseMat n (gs.map (fun g => ⟨false, g⟩)) y x =
      if y = GateCode.classicalRun gs x then 1 else 0 := by
  simp only [phaseMat, Circuit.ofPhaseCodes_map]
  rw [← Circuit.eval_ket_apply]
  change (Circuit.run (Circuit.ofCodes n gs) x).ofLp y = _
  rw [Circuit.run_ofCodes hcl, ket_apply]

private theorem conjCircuit_classical_apply {n : ℕ} {gs : List GateCode}
    (hcl : GateCode.IsClassical n gs)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y₁ y₂ : Fin n → Bool) :
    conjCircuit n (gs.map (fun g => ⟨false, g⟩)) σ y₁ y₂ =
      σ (GateCode.classicalUnrun gs y₁) (GateCode.classicalUnrun gs y₂) := by
  have hiff (y z : Fin n → Bool) : y = GateCode.classicalRun gs z ↔
      z = GateCode.classicalUnrun gs y :=
    ⟨fun h => by rw [h, GateCode.classicalUnrun_classicalRun hcl],
     fun h => by rw [h, GateCode.classicalRun_classicalUnrun hcl]⟩
  simp only [conjCircuit, Matrix.mul_apply, conjTranspose_apply, phaseMat_classical hcl, hiff,
    ite_mul, one_mul, zero_mul, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem conjCircuit_cnot_apply {n a c : ℕ} (ha : a < n) (hc : c < n) (hne : a ≠ c)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (u₁ u₂ : Fin n → Bool) :
    conjCircuit n [cnotCode a c] σ u₁ u₂ =
      σ (Function.update u₁ ⟨a, ha⟩ (u₁ ⟨a, ha⟩ ^^ u₁ ⟨c, hc⟩))
        (Function.update u₂ ⟨a, ha⟩ (u₂ ⟨a, ha⟩ ^^ u₂ ⟨c, hc⟩)) := by
  have hcl : GateCode.IsClassical n [⟨false, a, [c]⟩] := fun g hg => by
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, wellFormed_cnotCode ha hc hne⟩
  have hunrun (u : Fin n → Bool) :
      GateCode.classicalUnrun [⟨false, a, [c]⟩] u =
        Function.update u ⟨a, ha⟩ (u ⟨a, ha⟩ ^^ u ⟨c, hc⟩) := by
    simp only [GateCode.classicalUnrun_cons, GateCode.classicalUnrun_nil, GateCode.classicalStep,
      ha, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt u hc]
  change conjCircuit n ([⟨false, a, [c]⟩].map (fun g => ⟨false, g⟩)) σ u₁ u₂ = _
  rw [conjCircuit_classical_apply hcl, hunrun, hunrun]

/-! ### Local unitaries on system wires or ancilla wires -/

private theorem phaseMat_sysUnitary_combine {w m : ℕ} {g : PhaseGateCode} (hg : g.WellFormed w)
    (y x : Fin w → Bool) (anc_y anc_x : Fin m → Bool) :
    phaseMat (w + m) [g] (combine y anc_y) (combine x anc_x) =
      if anc_y = anc_x then phaseMat w [g] y x else 0 := by
  have hrel := Circuit.ofPhaseCodes_map_relabel (Fin.castAddEmb m) id (fun _ => rfl)
    (codes := [g]) (by simpa using hg)
  simp only [List.map_cons, List.map_nil, PhaseGateCode.relabel_id] at hrel
  have hcomp (u : Fin w → Bool) (a : Fin m → Bool) : combine u a ∘ Fin.castAddEmb m = u :=
    funext fun i => combine_lt u a i.isLt
  have hagree :
      AgreeOff (Fin.castAddEmb m) (combine y anc_y) (combine x anc_x) ↔ anc_y = anc_x := by
    refine ⟨fun h => funext fun k => ?_, fun h j hj => by
      subst h
      have hge : ¬ j.val < w := fun hlt => hj ⟨j.val, hlt⟩ (Fin.ext rfl)
      simp only [combine, hge, ↓reduceDIte]⟩
    have hk := h (Fin.natAdd w k) fun i hi => by have := congrArg Fin.val hi; simp at this; omega
    simpa only [Fin.natAdd, Nat.add_sub_cancel_left] using
      (combine_ge y anc_y (Nat.le_add_right w k.val) (by omega)).symm.trans
        (hk.trans (combine_ge x anc_x (Nat.le_add_right w k.val) (by omega)))
  simp only [phaseMat, hrel, Circuit.matrix_mapWires, hagree, hcomp]

private theorem traceAnc_conj_sysUnitary {w m : ℕ} {g : PhaseGateCode} (hg : g.WellFormed w)
    (σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ) :
    traceAnc w m (conjCircuit (w + m) [g] σ) =
      phaseMat w [g] * traceAnc w m σ * (phaseMat w [g])ᴴ := by
  ext x₁ x₂
  simp only [traceAnc, conjCircuit, Matrix.mul_apply, conjTranspose_apply, sum_combine,
    phaseMat_sysUnitary_combine hg, ite_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [← Finset.sum_mul, Finset.sum_comm]
  exact congrArg (· * _) (Finset.sum_congr rfl fun y₁ _ => (Finset.mul_sum ..).symm)

private theorem traceAnc_conj_ancUnitary {w m : ℕ} {g : PhaseGateCode}
    (hge : ∀ q ∈ g.qubits, w ≤ q)
    (σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ) :
    traceAnc w m (conjCircuit (w + m) [g] σ) = traceAnc w m σ := by
  have hex : ∃ U₀ : unitaryGroup (Fin m → Bool) ℂ, ∀ y x a₁ a₂,
      phaseMat (w + m) [g] (combine y a₁) (combine x a₂) =
        if y = x then (U₀ : Matrix _ _ ℂ) a₁ a₂ else 0 := by
    by_cases hwf : g.WellFormed (w + m)
    · let g₀ := g.relabel (· - w)
      have hg₀ : g₀.WellFormed m := phaseGateCode_wellFormed_relabel hwf
        (fun q hq => by have := hwf.qubits_lt q hq; have := hge q hq; omega)
        (fun q₁ h₁ q₂ h₂ h => by have := hge q₁ h₁; have := hge q₂ h₂; omega)
      have hrelabel : g₀.relabel (w + ·) = g := by
        rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
        simp only [g₀, PhaseGateCode.relabel, GateCode.relabel, List.map_map,
          PhaseGateCode.mk.injEq, GateCode.mk.injEq, true_and]
        exact ⟨by have := hge t List.mem_cons_self; omega,
          (List.map_congr_left fun c hc => by
            dsimp only [Function.comp_apply, id_eq]
            have := hge c (List.mem_cons_of_mem _ hc)
            omega).trans (List.map_id cs)⟩
      have hrel := Circuit.ofPhaseCodes_map_relabel (Fin.natAddEmb w) (w + ·) (fun _ => rfl)
        (codes := [g₀]) (by simpa using hg₀)
      simp only [List.map_cons, List.map_nil, hrelabel] at hrel
      refine ⟨Circuit.matrix (Circuit.ofPhaseCodes m [g₀]), fun y x a₁ a₂ => ?_⟩
      have hcomp (u : Fin w → Bool) (a : Fin m → Bool) : combine u a ∘ Fin.natAddEmb w = a :=
        funext fun j => by
          simpa only [Function.comp_apply, Fin.natAddEmb_apply, Fin.natAdd,
            Nat.add_sub_cancel_left] using combine_ge u a (Nat.le_add_right w j.val) (by omega)
      have hagree : AgreeOff (Fin.natAddEmb w) (combine y a₁) (combine x a₂) ↔ y = x := by
        refine ⟨fun h => funext fun i => ?_, fun h j hj => by
          subst h
          have hlt : j.val < w := by
            by_contra hlt
            exact hj ⟨j.val - w, by omega⟩ (Fin.ext (by simp; omega))
          simp only [combine, hlt, ↓reduceDIte]⟩
        have hi := h ⟨i.val, by omega⟩ fun k hk => by
          have := congrArg Fin.val hk
          simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at this
          omega
        rwa [combine_lt y a₁ i.isLt, combine_lt x a₂ i.isLt] at hi
      simp only [phaseMat, hrel, Circuit.matrix_mapWires, hagree, hcomp]
    · refine ⟨1, fun y x a₁ a₂ => ?_⟩
      have hnone : PhaseGateCode.toPlacedGate? (w + m) g = none :=
        Option.not_isSome_iff_eq_none.mp fun hs =>
          hwf (PhaseGateCode.isSome_toPlacedGate?_iff.mp hs)
      simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
        hnone, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply, combine_eq_iff]
      by_cases hyx : y = x <;> simp [hyx]
  obtain ⟨U₀, hU⟩ := hex
  have hunit : U₀.valᴴ * U₀.val = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U₀.property
  ext x₁ x₂
  let B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
    Matrix.of fun a₁ a₂ => σ (combine x₁ a₁) (combine x₂ a₂)
  have hentry (anc : Fin m → Bool) :
      conjCircuit (w + m) [g] σ (combine x₁ anc) (combine x₂ anc) =
        (U₀.val * B * U₀.valᴴ) anc anc := by
    simp only [conjCircuit, Matrix.mul_apply, conjTranspose_apply, sum_combine, hU,
      ite_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero, B, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change ∑ anc : Fin m → Bool, conjCircuit (w + m) [g] σ (combine x₁ anc) (combine x₂ anc) =
    Matrix.trace B
  simp_rw [hentry]
  change Matrix.trace (U₀.val * B * U₀.valᴴ) = Matrix.trace B
  rw [trace_mul_cycle, hunit, Matrix.one_mul]

/-! ### Single-operation exactness: measure and reset -/

private theorem measure_step {w m a t : ℕ} (ht : t < w) (hwa : w ≤ a) (ha : a + 1 ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) [cnotCode a t] σ) =
      (ChannelOpCode.measure t).applyDM w (traceAnc w m σ) := by
  set k : Fin m := ⟨a - w, by omega⟩
  have hupd (x : Fin w → Bool) (anc : Fin m → Bool) :
      Function.update (combine x anc) ⟨a, by omega⟩
        (combine x anc ⟨a, by omega⟩ ^^ combine x anc ⟨t, by omega⟩) =
      combine x (Function.update anc k (anc k ^^ x ⟨t, ht⟩)) := by
    funext i
    by_cases hia : i = ⟨a, by omega⟩
    · subst hia
      simp [combine_ge x anc hwa (by omega), combine_ge x _ hwa (by omega : a < w + m),
        combine_lt x anc ht, k]
    · by_cases hiw : i.val < w
      · simp [Function.update_of_ne hia, combine, hiw]
      · have hne : (⟨i.val - w, by omega⟩ : Fin m) ≠ k :=
          Fin.ne_of_val_ne (by
            have hia' : i.val ≠ a := fun h => hia (Fin.ext h)
            dsimp only [k]
            omega)
        simp [Function.update_of_ne hia, Function.update_of_ne hne, combine, hiw]
  ext x₁ x₂
  simp only [traceAnc, conjCircuit_cnot_apply (by omega : a < w + m) (by omega : t < w + m)
    (by omega : a ≠ t), hupd, ChannelOpCode.applyDM, Matrix.add_apply, projBitMat_conjTranspose]
  simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte]
  by_cases hbit : x₁ ⟨t, ht⟩ = x₂ ⟨t, ht⟩
  · rw [← hbit]
    let f : (Fin m → Bool) → (Fin m → Bool) :=
      fun anc => Function.update anc k (anc k ^^ x₁ ⟨t, ht⟩)
    have hf_inv : Function.Involutive f := fun anc => funext fun j => by
      by_cases hj : j = k <;> simp [f, hj]
    have hbij : ∑ anc, σ (combine x₁ (f anc)) (combine x₂ (f anc)) =
        ∑ anc, σ (combine x₁ anc) (combine x₂ anc) :=
      Fintype.sum_equiv (hf_inv.toPerm f) _ _ fun _ => rfl
    rw [hbij]
    cases x₁ ⟨t, ht⟩ <;> simp [traceAnc]
  · have hzero : ∑ anc : Fin m → Bool,
        σ (combine x₁ (Function.update anc k (anc k ^^ x₁ ⟨t, ht⟩)))
          (combine x₂ (Function.update anc k (anc k ^^ x₂ ⟨t, ht⟩))) = 0 := by
      refine Finset.sum_eq_zero fun anc _ => hσ _ _ ⟨⟨a, by omega⟩, le_refl a, ?_⟩
      rw [combine_ge x₁ _ hwa (by omega), combine_ge x₂ _ hwa (by omega)]
      simp only [k, Function.update_self]
      cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;> cases anc k <;> simp_all
    rw [hzero]
    cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;> simp_all

private theorem reset_step {w m a t : ℕ} (ht : t < w) (hwa : w ≤ a) (ha : a + 1 ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) (swapCodes t a) σ) =
      (ChannelOpCode.reset t).applyDM w (traceAnc w m σ) := by
  have hcl : GateCode.IsClassical (w + m) (GateCode.swapWireCodes a t) :=
    GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)
  set k : Fin m := ⟨a - w, by omega⟩
  have hread (x : Fin w → Bool) (anc : Fin m → Bool) (c : ℕ) :
      readBit (combine x anc) c = if c < w then readBit x c else readBit anc (c - w) := by
    by_cases hcw : c < w
    · rw [ite_eq_left hcw, readBit_of_lt _ (by omega), readBit_of_lt _ hcw, combine_lt x anc hcw]
    · rw [ite_eq_right hcw]
      by_cases hcm : c < w + m
      · rw [readBit_of_lt _ hcm, readBit_of_lt _ (by omega), combine_ge x anc (by omega) hcm]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  have hunrun (x : Fin w → Bool) (anc : Fin m → Bool) :
      GateCode.classicalUnrun (GateCode.swapWireCodes a t) (combine x anc) =
        combine (Function.update x ⟨t, ht⟩ (anc k)) (Function.update anc k (x ⟨t, ht⟩)) := by
    refine funext_readBit fun c => ?_
    rw [GateCode.classicalUnrun_eq_classicalRun_reverse]
    change readBit (GateCode.classicalRun (GateCode.swapWireCodes a t) (combine x anc)) c = _
    by_cases hca : c = a
    · rw [hca, GateCode.readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega),
        hread, hread, readBit_update, readBit_update]
      simp [ht, show ¬ a < w by omega, k, readBit_of_lt _ ht]
    · by_cases hct : c = t
      · rw [hct, GateCode.readBit_classicalRun_swapWireCodes_right (by omega) (by omega) (by omega),
          hread, hread, readBit_update]
        simp [ht, show ¬ a < w by omega, k, readBit_of_lt _ (by omega : a - w < m)]
      · rw [GateCode.readBit_classicalRun_swapWireCodes_of_ne hca hct, hread, hread,
          readBit_update, readBit_update]
        by_cases hcw : c < w
        · simp [hcw, hct]
        · simp [hcw, k, show c - w ≠ a - w by omega]
  ext x₁ x₂
  have hK1 : ((flipBitMat w t * projBitMat w t true) * traceAnc w m σ *
        (flipBitMat w t * projBitMat w t true)ᴴ) x₁ x₂ =
      if x₁ ⟨t, ht⟩ = false ∧ x₂ ⟨t, ht⟩ = false then
        traceAnc w m σ (Function.update x₁ ⟨t, ht⟩ true) (Function.update x₂ ⟨t, ht⟩ true)
      else 0 := by
    have hflip_iff (z : Fin w → Bool) :
        x₁ = Function.update z ⟨t, ht⟩ (!(z ⟨t, ht⟩)) ↔
          z = Function.update x₁ ⟨t, ht⟩ (!(x₁ ⟨t, ht⟩)) := by
      constructor <;> rintro rfl <;> funext j <;> by_cases hj : j = ⟨t, ht⟩ <;> simp [hj]
    set M := projBitMat w t true * traceAnc w m σ * (projBitMat w t true)ᴴ
    rw [conjTranspose_mul, flipBitMat_conjTranspose,
      show flipBitMat w t * projBitMat w t true * traceAnc w m σ *
          ((projBitMat w t true)ᴴ * flipBitMat w t) =
        flipBitMat w t * (M * flipBitMat w t) by simp only [M, Matrix.mul_assoc]]
    simp only [Matrix.mul_apply, flipBitMat, ht, ↓reduceDIte, of_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hflip_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, M, projBitMat_conjTranspose]
    simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte, Function.update_self]
    cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;> simp
  change (∑ anc : Fin m → Bool,
      conjCircuit (w + m) ((GateCode.swapWireCodes a t).map (fun g => ⟨false, g⟩)) σ
        (combine x₁ anc) (combine x₂ anc)) = _
  simp only [conjCircuit_classical_apply hcl, hunrun, ChannelOpCode.applyDM, Matrix.add_apply,
    projBitMat_conjTranspose, hK1]
  simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte]
  by_cases h12 : x₁ ⟨t, ht⟩ = false ∧ x₂ ⟨t, ht⟩ = false
  · rcases h12 with ⟨h1, h2⟩
    simp only [h1, h2, ↓reduceIte, one_mul, mul_one, traceAnc]
    have hzero_true (y₁ y₂ : Fin w → Bool) :
        ∑ anc ∈ Finset.univ.filter (fun anc : Fin m → Bool => anc k = false),
          σ (combine y₁ anc) (combine y₂ anc) =
        ∑ anc : Fin m → Bool, σ (combine y₁ anc) (combine y₂ anc) := by
      have h0 : ∑ anc ∈ Finset.univ.filter (fun anc : Fin m → Bool => ¬anc k = false),
          σ (combine y₁ anc) (combine y₂ anc) = 0 :=
        Finset.sum_eq_zero fun anc hanc => hσ _ _ ⟨⟨a, by omega⟩, le_refl a, Or.inl <| by
          rw [combine_ge y₁ anc hwa (by omega)]
          simpa [k] using (Finset.mem_filter.mp hanc).2⟩
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun anc : Fin m → Bool => anc k = false),
        h0, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun anc : Fin m → Bool => anc k = false)]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← hzero_true x₁ x₂]
      refine Finset.sum_congr rfl fun anc hanc => ?_
      have hk0 : anc k = false := (Finset.mem_filter.mp hanc).2
      congr 1 <;> congr 1 <;> simp [hk0, Function.update_eq_self_iff, h1, h2]
    · rw [← hzero_true]
      refine Finset.sum_nbij' (fun anc => Function.update anc k false)
        (fun anc => Function.update anc k true) (fun _ _ => by simp) (fun _ _ => by simp)
        (fun anc hanc => by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr
            (by simpa using (Finset.mem_filter.mp hanc).2 : true = anc k)])
        (fun anc hanc => by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr
            (Finset.mem_filter.mp hanc).2.symm])
        (fun anc hanc => by rw [show anc k = true by simpa using (Finset.mem_filter.mp hanc).2])
  · rw [ite_eq_right h12, add_zero]
    rw [show (if x₁ ⟨t, ht⟩ = false then (1 : ℂ) else 0) * traceAnc w m σ x₁ x₂ *
        (if x₂ ⟨t, ht⟩ = false then 1 else 0) = 0 by
      cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;> simp_all]
    refine Finset.sum_eq_zero fun anc _ => hσ _ _ ⟨⟨a, by omega⟩, le_refl a, ?_⟩
    rw [combine_ge _ _ hwa (by omega : a < w + m), combine_ge _ _ hwa (by omega : a < w + m)]
    simp only [k, Function.update_self]
    cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;> simp_all

/-! ### Disjoint Fredkin (CSWAP) layers and `condGate` step -/

private def permOfPairs {n : ℕ} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | p :: ps => Equiv.swap p.1 p.2 * permOfPairs ps

private theorem permOfPairs_apply_of_not_mem {n : ℕ} {ps : List (Fin n × Fin n)} {q : Fin n}
    (hq : q ∉ pairElems ps) : permOfPairs ps q = q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hq
    simp only [permOfPairs, Equiv.Perm.mul_apply, ih hq.2]
    exact Equiv.swap_apply_of_ne_of_ne hq.1.1 hq.1.2

private theorem permOfPairs_comm_swap {n : ℕ} {ps : List (Fin n × Fin n)} {a b : Fin n}
    (ha : a ∉ pairElems ps) (hb : b ∉ pairElems ps) :
    Equiv.swap a b * permOfPairs ps = permOfPairs ps * Equiv.swap a b := by
  apply Equiv.Perm.Disjoint.commute
  intro q
  by_cases h1 : q = a
  · subst h1
    exact Or.inr (permOfPairs_apply_of_not_mem ha)
  · by_cases h2 : q = b
    · subst h2
      exact Or.inr (permOfPairs_apply_of_not_mem hb)
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne h1 h2)

private theorem permOfPairs_mul_self {n : ℕ} {ps : List (Fin n × Fin n)}
    (hnd : (pairElems ps).Nodup) : permOfPairs ps * permOfPairs ps = 1 := by
  induction ps with
  | nil => simp [permOfPairs]
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    simp only [permOfPairs]
    rw [mul_assoc, ← mul_assoc (permOfPairs ps), ← permOfPairs_comm_swap hnd.1.2 hnd.2.1,
      ← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul, ih hnd.2.2]

private theorem permOfPairs_append {n : ℕ} (ps₁ ps₂ : List (Fin n × Fin n)) :
    permOfPairs (ps₁ ++ ps₂) = permOfPairs ps₁ * permOfPairs ps₂ := by
  induction ps₁ with
  | nil => simp [permOfPairs]
  | cons p ps₁ ih => simp [permOfPairs, ih, mul_assoc]

private theorem permOfPairs_reverse {n : ℕ} {ps : List (Fin n × Fin n)}
    (hnd : (pairElems ps).Nodup) : permOfPairs ps.reverse = permOfPairs ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    rw [List.reverse_cons, permOfPairs_append, ih hnd.2.2]
    simp only [permOfPairs, mul_one]
    exact (permOfPairs_comm_swap hnd.1.2 hnd.2.1).symm

private theorem permOfPairs_apply_snd {n : ℕ} {ps : List (Fin n × Fin n)}
    (hnd : (pairElems ps).Nodup) {p : Fin n × Fin n} (hp : p ∈ ps) :
    permOfPairs ps p.2 = p.1 := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [permOfPairs, Equiv.Perm.mul_apply, permOfPairs_apply_of_not_mem hnd.2.1,
        Equiv.swap_apply_right]
    · have hmem : p.1 ∈ pairElems ps := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      have hne1 : p.1 ≠ q.1 := fun h => hnd.1.2 (h ▸ hmem)
      have hne2 : p.1 ≠ q.2 := fun h => hnd.2.1 (h ▸ hmem)
      simp only [permOfPairs, Equiv.Perm.mul_apply, ih hnd.2.2 hp,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private theorem classicalRun_cswapRawList {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n))
    (hnd : (c :: pairElems ps).Nodup) (z : Fin n → Bool) :
    GateCode.classicalRun (cswapRawList c ps) z = if z c then z ∘ permOfPairs ps else z := by
  induction ps generalizing z with
  | nil => simp [cswapRawList, permOfPairs]
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    rw [show cswapRawList c (p :: ps) =
        GateCode.fredkinCodes c.val p.1.val p.2.val ++ cswapRawList c ps from rfl,
      GateCode.classicalRun_append, GateCode.classicalRun_fredkinCodes hnd.1.2.1 hnd.2.1.1,
      ih (List.nodup_cons.mpr ⟨hnd.1.2.2, hnd.2.2.2⟩)]
    cases hzc : z c with
    | true =>
      simp only [hzc, ↓reduceIte, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hnd.1.1 hnd.1.2.1]
      funext i
      simp only [permOfPairs, Equiv.Perm.mul_apply, Function.comp_apply]
    | false => simp only [hzc, Bool.false_eq_true, ↓reduceIte]

private theorem phaseMat_singleton_comp_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    {g g' : PhaseGateCode} (hg' : g'.WellFormed n)
    (hrelabel : g'.relabel (fun k => if h : k < n then (π ⟨k, h⟩ : ℕ) else k) = g)
    (y x : Fin n → Bool) :
    phaseMat n [g'] (y ∘ π) (x ∘ π) = phaseMat n [g] y x := by
  have hrel := Circuit.ofPhaseCodes_map_relabel π.toEmbedding
    (fun k => if h : k < n then (π ⟨k, h⟩ : ℕ) else k) (fun i => by simp)
    (codes := [g']) (by simpa using hg')
  simp only [List.map_cons, List.map_nil, hrelabel] at hrel
  have hagree : AgreeOff π.toEmbedding y x := fun j hj =>
    absurd (π.apply_symm_apply j) (hj (π.symm j))
  simp only [phaseMat, hrel, Circuit.matrix_mapWires, hagree, ↓reduceIte]
  rfl

private theorem phaseMat_cswap_conj {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n))
    (hnd : (c :: pairElems ps).Nodup) {g g' : PhaseGateCode}
    (hc_g : c.val ∉ g.qubits) (hc_g' : c.val ∉ g'.qubits)
    (hconj : ∀ y x, phaseMat n [g'] (y ∘ permOfPairs ps) (x ∘ permOfPairs ps) =
      phaseMat n [g] y x) :
    phaseMat n ((cswapRawList c ps).map (fun q => ⟨false, q⟩) ++ [g'] ++
        (cswapRawList c ps.reverse).map (fun q => ⟨false, q⟩)) =
      projBitMat n c.val false * phaseMat n [g'] + projBitMat n c.val true * phaseMat n [g] := by
  have hndp : (pairElems ps).Nodup := (List.nodup_cons.mp hnd).2
  set π := permOfPairs ps
  have hπ_inv : ∀ i, π (π i) = i := fun i => by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
      congrArg (fun p : Equiv.Perm (Fin n) => p i) (permOfPairs_mul_self hndp)
  have hπc : π c = c := permOfPairs_apply_of_not_mem (List.nodup_cons.mp hnd).1
  set f : (Fin n → Bool) → (Fin n → Bool) := fun z => if z c then z ∘ π else z
  have hf_inv : Function.Involutive f := fun z => by
    cases hzc : z c with
    | true =>
      simp only [f, hzc, ↓reduceIte, Function.comp_apply, hπc]
      exact funext fun i => congrArg z (hπ_inv i)
    | false => simp only [f, hzc, Bool.false_eq_true, ↓reduceIte]
  let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun u v => if u = f v then 1 else 0
  have hS1 : phaseMat n ((cswapRawList c ps).map (fun q => ⟨false, q⟩)) = P := by
    ext y x
    rw [phaseMat_classical (isClassical_cswapRawList c ps hnd), classicalRun_cswapRawList c ps hnd]
    rfl
  have hS2 : phaseMat n ((cswapRawList c ps.reverse).map (fun q => ⟨false, q⟩)) = P := by
    ext y x
    rw [phaseMat_classical (isClassical_cswapRawList c ps.reverse (nodup_pairElems_reverse hnd)),
      classicalRun_cswapRawList c ps.reverse (nodup_pairElems_reverse hnd),
      permOfPairs_reverse hndp]
    rfl
  rw [phaseMat_append, phaseMat_append, hS1, hS2]
  ext y x
  have hV : (P * (phaseMat n [g'] * P)) y x = phaseMat n [g'] (f y) (f x) := by
    simp only [P, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [eq_comm (a := y), hf_inv.eq_iff, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hV]
  simp only [Matrix.add_apply, projBitMat, diagonal_mul, c.isLt, ↓reduceDIte]
  cases hyc : y c <;> cases hxc : x c
  · simp only [f, hyc, hxc, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
  · simp only [f, hyc, hxc, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
    rw [phaseMat_singleton_eq_zero_of_ne hc_g' (by simp [hyc, hxc, hπc]),
      phaseMat_singleton_eq_zero_of_ne hc_g' (by simp [hyc, hxc])]
  · simp only [f, hyc, hxc, Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, zero_add]
    rw [phaseMat_singleton_eq_zero_of_ne hc_g' (by simp [hyc, hxc, hπc]),
      phaseMat_singleton_eq_zero_of_ne hc_g (by simp [hyc, hxc])]
  · simp only [f, hyc, hxc, Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, zero_add, hconj]

private theorem condGate_traceAnc_of_matrix {w m a c : ℕ} (hc : c < w) (hwa : w ≤ a)
    (ha : a + 1 ≤ w + m) {g g' : PhaseGateCode} (hg : g.WellFormed w) (hnot : c ∉ g.qubits)
    (hg'_anc : ∀ q ∈ g'.qubits, w ≤ q) (hga : a ∉ g'.qubits)
    {Sgs : List PhaseGateCode}
    (hV : phaseMat (w + m) Sgs =
      projBitMat (w + m) c false * phaseMat (w + m) [g'] +
      projBitMat (w + m) c true * phaseMat (w + m) [g])
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) ([cnotCode a c] ++ Sgs) σ) =
      (ChannelOpCode.condGate c g).applyDM w (traceAnc w m σ) := by
  rw [conjCircuit_append]
  set σ₁ := conjCircuit (w + m) [cnotCode a c] σ
  have htr1 : traceAnc w m σ₁ = (ChannelOpCode.measure c).applyDM w (traceAnc w m σ) :=
    measure_step hc hwa ha hσ
  have hσ₁_zero (u₁ u₂ : Fin (w + m) → Bool)
      (hne : u₁ ⟨a, by omega⟩ ≠ u₁ ⟨c, by omega⟩ ∨ u₂ ⟨a, by omega⟩ ≠ u₂ ⟨c, by omega⟩) :
      σ₁ u₁ u₂ = 0 := by
    change conjCircuit (w + m) [cnotCode a c] σ u₁ u₂ = 0
    rw [conjCircuit_cnot_apply (by omega : a < w + m) (by omega : c < w + m) (by omega : a ≠ c)]
    refine hσ _ _ ⟨⟨a, by omega⟩, le_refl a, ?_⟩
    simp only [Function.update_self, bne_iff_ne]
    exact hne
  have hV_row (y x : Fin (w + m) → Bool) :
      phaseMat (w + m) Sgs y x =
        if y ⟨c, by omega⟩ then phaseMat (w + m) [g] y x else phaseMat (w + m) [g'] y x := by
    rw [congrFun (congrFun hV y) x]
    simp only [Matrix.add_apply, projBitMat, diagonal_mul, show c < w + m by omega, ↓reduceDIte]
    cases y ⟨c, by omega⟩ <;> simp
  have hV_zero {j : Fin (w + m)} (hj1 : j.val ∉ g.qubits) (hj2 : j.val ∉ g'.qubits)
      {y x : Fin (w + m) → Bool} (h : y j ≠ x j) : phaseMat (w + m) Sgs y x = 0 := by
    rw [hV_row]
    split_ifs
    · exact phaseMat_singleton_eq_zero_of_ne hj1 h
    · exact phaseMat_singleton_eq_zero_of_ne hj2 h
  ext x₁ x₂
  have hcond_eq : (ChannelOpCode.condGate c g).applyDM w (traceAnc w m σ) x₁ x₂ =
      (projBitMat w c false * traceAnc w m σ * (projBitMat w c false)ᴴ) x₁ x₂ +
      (projBitMat w c true * (phaseMat w [g] * traceAnc w m σ * (phaseMat w [g])ᴴ) *
        (projBitMat w c true)ᴴ) x₁ x₂ := by
    simp only [ChannelOpCode.applyDM, phaseMat, Matrix.add_apply, conjTranspose_mul,
      Matrix.mul_assoc]
  by_cases hneq : x₁ ⟨c, hc⟩ ≠ x₂ ⟨c, hc⟩
  · have hL : traceAnc w m (conjCircuit (w + m) Sgs σ₁) x₁ x₂ = 0 := by
      simp only [traceAnc, conjCircuit, Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_eq_zero fun anc _ => Finset.sum_eq_zero fun u₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun u₁ _ => ?_
      have hc' : c ∉ g'.qubits := fun hm => absurd (hg'_anc c hm) (not_le.mpr hc)
      have ha' : a ∉ g.qubits := fun hm => absurd (hg.qubits_lt a hm) (not_lt.mpr hwa)
      by_cases h1c : (combine x₁ anc) ⟨c, by omega⟩ ≠ u₁ ⟨c, by omega⟩
      · rw [hV_zero hnot hc' h1c, zero_mul, zero_mul]
      by_cases h2c : (combine x₂ anc) ⟨c, by omega⟩ ≠ u₂ ⟨c, by omega⟩
      · rw [hV_zero hnot hc' h2c, star_zero, mul_zero]
      by_cases h1a : (combine x₁ anc) ⟨a, by omega⟩ ≠ u₁ ⟨a, by omega⟩
      · rw [hV_zero ha' hga h1a, zero_mul, zero_mul]
      by_cases h2a : (combine x₂ anc) ⟨a, by omega⟩ ≠ u₂ ⟨a, by omega⟩
      · rw [hV_zero ha' hga h2a, star_zero, mul_zero]
      rw [hσ₁_zero u₁ u₂ (by
        simp only [ne_eq, not_not, combine_lt x₁ anc hc, combine_lt x₂ anc hc,
          combine_ge x₁ anc hwa (by omega), combine_ge x₂ anc hwa (by omega)] at h1c h2c h1a h2a
        rw [← h1c, ← h2c, ← h1a, ← h2a]
        by_cases h : anc ⟨a - w, by omega⟩ = x₁ ⟨c, hc⟩
        · exact Or.inr (h.symm ▸ hneq)
        · exact Or.inl h), mul_zero, zero_mul]
    rw [hL, hcond_eq]
    simp only [projBitMat_conjTranspose]
    simp only [projBitMat, diagonal_mul, mul_diagonal, hc, ↓reduceDIte]
    cases hx1 : x₁ ⟨c, hc⟩ <;> cases hx2 : x₂ ⟨c, hc⟩ <;> simp_all
  · have hsame : x₁ ⟨c, hc⟩ = x₂ ⟨c, hc⟩ := not_ne_iff.mp hneq
    have hL (b : Bool) (hx1 : x₁ ⟨c, hc⟩ = b) (hx2 : x₂ ⟨c, hc⟩ = b) :
        traceAnc w m (conjCircuit (w + m) Sgs σ₁) x₁ x₂ =
          traceAnc w m (conjCircuit (w + m) [if b then g else g'] σ₁) x₁ x₂ := by
      simp only [traceAnc, conjCircuit, Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl fun anc _ => Finset.sum_congr rfl fun u₂ _ => ?_
      cases b <;>
        (rw [hV_row, combine_lt x₂ anc hc, hx2]
         simp only [Bool.false_eq_true, ↓reduceIte]
         refine congrArg (· * _) (Finset.sum_congr rfl fun u₁ _ => ?_)
         rw [hV_row, combine_lt x₁ anc hc, hx1]; rfl)
    cases hx1 : x₁ ⟨c, hc⟩ with
    | false =>
      have hx2 : x₂ ⟨c, hc⟩ = false := hsame.symm.trans hx1
      rw [hL false hx1 hx2, ite_eq_right Bool.false_ne_true, traceAnc_conj_ancUnitary hg'_anc,
        htr1, hcond_eq]
      simp only [ChannelOpCode.applyDM, Matrix.add_apply, projBitMat_conjTranspose]
      simp only [projBitMat, diagonal_mul, mul_diagonal, hc, ↓reduceDIte, hx1, hx2,
        Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, zero_mul, add_zero]
    | true =>
      have hx2 : x₂ ⟨c, hc⟩ = true := hsame.symm.trans hx1
      rw [hL true hx1 hx2, ite_eq_left rfl, traceAnc_conj_sysUnitary hg, htr1, hcond_eq]
      have hcomm (b : Bool) :
          phaseMat w [g] * (projBitMat w c b * traceAnc w m σ * (projBitMat w c b)ᴴ) *
            (phaseMat w [g])ᴴ =
          projBitMat w c b * (phaseMat w [g] * traceAnc w m σ * (phaseMat w [g])ᴴ) *
            (projBitMat w c b)ᴴ := by
        have hc' : projBitMat w c b * phaseMat w [g] = phaseMat w [g] * projBitMat w c b :=
          commute_projBitMat_ofPhaseCodes_singleton hc hnot b
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (phaseMat w [g]), ← hc', Matrix.mul_assoc,
          ← conjTranspose_mul, ← hc', conjTranspose_mul]
      simp only [ChannelOpCode.applyDM, Matrix.mul_add, Matrix.add_mul, hcomm, Matrix.add_apply]
      simp only [projBitMat_conjTranspose]
      simp only [projBitMat, diagonal_mul, mul_diagonal, hc, ↓reduceDIte, hx1, hx2,
        Bool.true_eq_false, ↓reduceIte, one_mul, mul_one, zero_mul, zero_add]

private theorem condGate_step {w m a c : ℕ} {g : PhaseGateCode}
    (hc : c < w) (hg : g.WellFormed w) (hnot : c ∉ g.qubits)
    (hwa : w ≤ a) (ha : a + deferOpAncillas (.condGate c g) ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) (deferOpGates a (.condGate c g)) σ) =
      (ChannelOpCode.condGate c g).applyDM w (traceAnc w m σ) := by
  obtain ⟨ps, g', ha1, hnd, hg', hq', hrelabel, hrew⟩ := deferCondGate_decomp hc hg hnot hwa ha
  have hndp := (List.nodup_cons.mp hnd).2
  have hmap : ∀ y x, phaseMat (w + m) [g'] (y ∘ permOfPairs ps) (x ∘ permOfPairs ps) =
      phaseMat (w + m) [g] y x :=
    phaseMat_singleton_comp_perm (permOfPairs ps) hg'
      (hrelabel _ fun p hp => by simp [permOfPairs_apply_snd hndp hp])
  rw [hrew]
  exact condGate_traceAnc_of_matrix hc hwa ha1 hg hnot
    (fun q hq => hwa.trans ((Nat.le_succ a).trans (hq' q hq).1))
    (fun h => by have := (hq' a h).1; omega)
    (phaseMat_cswap_conj ⟨c, by omega⟩ ps hnd hnot (fun h => by have := (hq' c h).1; omega) hmap) hσ

/-! ### Main invariant induction and exact probability theorems -/

private theorem conjCircuit_deferOp {w m a : ℕ} {op : ChannelOpCode}
    (hwf : op.WellFormed w) (hwa : w ≤ a) (ha : a + deferOpAncillas op ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    ZeroAbove (a + deferOpAncillas op) (conjCircuit (w + m) (deferOpGates a op) σ) ∧
      traceAnc w m (conjCircuit (w + m) (deferOpGates a op) σ) =
        op.applyDM w (traceAnc w m σ) := by
  refine ⟨zeroAbove_conjCircuit (Nat.le_add_right a _)
    (wellFormed_deferOp hwf hwa (le_refl _)) hσ, ?_⟩
  cases op with
  | unitary g => exact traceAnc_conj_sysUnitary hwf σ
  | measure t => exact measure_step hwf hwa ha hσ
  | reset t => exact reset_step hwf hwa ha hσ
  | condGate c g => exact condGate_step hwf.1 hwf.2.1 hwf.2.2 hwa ha hσ

private theorem conjCircuit_deferOpsAux {w m a : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hwa : w ≤ a) (ha : a + deferAncillas ops ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    ZeroAbove (a + deferAncillas ops) (conjCircuit (w + m) (deferOps a ops) σ) ∧
      traceAnc w m (conjCircuit (w + m) (deferOps a ops) σ) =
        ChannelOpCode.runDM w ops (traceAnc w m σ) := by
  induction ops generalizing a σ with
  | nil =>
    refine ⟨by simpa [deferAncillas_nil, deferOps_nil, conjCircuit, phaseMat, Circuit.ofPhaseCodes]
      using hσ, ?_⟩
    simp [deferOps_nil, conjCircuit, phaseMat, Circuit.ofPhaseCodes]
  | cons op ops ih =>
    simp only [deferAncillas_cons] at ha ⊢
    have hstep := conjCircuit_deferOp (hwf op List.mem_cons_self) hwa (by omega) hσ
    have hrest := ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)) (by omega) (by omega) hstep.1
    rw [← Nat.add_assoc]
    simp only [deferOps_cons, conjCircuit_append, ChannelOpCode.runDM_cons]
    exact ⟨hrest.1, by rw [hrest.2, hstep.2]⟩

private theorem zeroAbove_initial (w m : ℕ) {x : List Bool} (hx : x.length ≤ w) :
    ZeroAbove w (pureState (ket (inputState (w + m) x))) := by
  intro z₁ z₂ ⟨j, hj, hbit⟩
  simp only [pureState_apply, ket_apply]
  have h0 (z : Fin (w + m) → Bool) (hz : z j = true) : z ≠ inputState (w + m) x := fun h => by
    have := congrFun h j
    simp only [inputState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : x.length ≤ j.val), Option.getD_none] at this
    rw [hz] at this
    cases this
  rcases hbit with h1 | h2
  · simp [h0 z₁ h1]
  · simp [h0 z₂ h2]

private theorem traceAnc_initial (w m : ℕ) {x : List Bool} (hx : x.length ≤ w) :
    traceAnc w m (pureState (ket (inputState (w + m) x))) =
      pureState (ket (inputState w x)) := by
  have hinput : inputState (w + m) x = combine (inputState w x) (fun _ => false) := by
    funext i
    by_cases h : i.val < w
    · simp [combine, h, inputState]
    · simp only [combine, h, ↓reduceDIte, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : x.length ≤ i.val), Option.getD_none]
  ext x₁ x₂
  by_cases h1 : x₁ = inputState w x <;> by_cases h2 : x₂ = inputState w x <;>
    simp [traceAnc, pureState_apply, ket_apply, hinput, combine_eq_iff, h1, h2]

/-- **Exact deferred measurement principle on arbitrary computational-basis inputs**: for any input
word `x` fitting into `w` qubits, deferring all mid-circuit measurements, resets, and classically
controlled gates in a well-formed `ChannelOpCode` circuit preserves all measurement probabilities
on the original `w` qubits identically. -/
theorem onesProb_deferOps_input {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) {S : List ℕ} (hS : ∀ j ∈ S, j < w)
    {x : List Bool} (hx : x.length ≤ w) :
    PhaseGateCode.onesProb (w + deferAncillas ops) (deferOps w ops) S x =
      ChannelOpCode.onesProbOn w ops S x := by
  set m := deferAncillas ops
  set gs := deferOps w ops
  set σ := conjCircuit (w + m) gs (pureState (ket (inputState (w + m) x)))
  have hinv : traceAnc w m σ = ChannelOpCode.evalDMOn w ops x := by
    have h := (conjCircuit_deferOpsAux (w := w) (m := m) (a := w) hwf (le_refl w) (le_refl _)
      (zeroAbove_initial w m hx)).2
    rwa [traceAnc_initial w m hx] at h
  rw [← ChannelOpCode.onesProbOn_map_unitary, ChannelOpCode.onesProbOn, ChannelOpCode.onesProbOn,
    show ChannelOpCode.evalDMOn (w + m) (gs.map ChannelOpCode.unitary) x = σ from
      runDM_map_unitary_eq_conjCircuit (w + m) gs _, ← hinv]
  have hones_iff (u : Fin w → Bool) (anc : Fin m → Bool) :
      combine u anc ∈ onesAt (w + m) S ↔ u ∈ onesAt w S := by
    simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun j hj => ?_
    have hjw : j < w := hS j hj
    exact ⟨fun ⟨_, h⟩ => ⟨hjw, by simpa only [combine_lt u anc hjw] using h⟩,
      fun ⟨_, h⟩ => ⟨by omega, by simpa only [combine_lt u anc hjw] using h⟩⟩
  congr 1
  rw [← Finset.univ_inter (onesAt (w + m) S), ← Finset.filter_mem_eq_inter, Finset.sum_filter,
    sum_combine, ← Finset.univ_inter (onesAt w S), ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hones_iff]
  split_ifs <;> simp [traceAnc, σ]

/-- **Exact deferred measurement principle**: deferring all mid-circuit measurements, resets, and
classically controlled gates in a well-formed `ChannelOpCode` circuit preserves all measurement
probabilities on the original `w` qubits identically. -/
theorem onesProb_deferOps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) {S : List ℕ} (hS : ∀ j ∈ S, j < w) :
    PhaseGateCode.onesProb (w + deferAncillas ops) (deferOps w ops) S [] =
      ChannelOpCode.onesProb w ops S :=
  onesProb_deferOps_input hwf hS (Nat.zero_le w)

/-- **Exact deferred measurement for acceptance probability on arbitrary inputs**: deferring all
mid-circuit operations preserves the acceptance probability on qubit `0` identically. -/
theorem acceptProb_deferOps_input {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hw : 0 < w) {x : List Bool} (hx : x.length ≤ w) :
    PhaseGateCode.acceptProb (w + deferAncillas ops) (deferOps w ops) x =
      ChannelOpCode.acceptProbOn w ops x := by
  rw [PhaseGateCode.acceptProb_eq_onesProb]
  exact onesProb_deferOps_input hwf (by simpa using hw) hx

/-- **Exact deferred measurement for acceptance probability**: deferring all mid-circuit operations
preserves the acceptance probability on qubit `0` identically. -/
theorem acceptProb_deferOps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hw : 0 < w) :
    PhaseGateCode.acceptProb (w + deferAncillas ops) (deferOps w ops) [] =
      ChannelOpCode.acceptProb w ops :=
  acceptProb_deferOps_input hwf hw (Nat.zero_le w)

end Cslib.Quantum.DeferredMeasurement
