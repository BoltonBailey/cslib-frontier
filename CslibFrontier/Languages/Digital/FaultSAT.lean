/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Languages.Digital.Fault
public import CslibFrontier.Logics.Propositional.CNF.LRATKernel
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Fault detection by a SAT certificate

`Cslib.Digital.Netlist.checkSingle` decides the detection of single faults by running the netlist
once per fault, which does not scale to pairs of faults or to large circuits. This module encodes
the search for a silent witness (`Cslib.Digital.Netlist.Silent`) as a formula in conjunctive
normal form, `Cslib.Digital.Netlist.faultCNF N P us x k`: every silent list of at most `k`
allowed faults gives a satisfying assignment (`Cslib.Digital.Netlist.satisfiable_faultCNF`). So a
certificate that the formula is unsatisfiable, an LRAT certificate checked by
`Cslib.Logic.PL.CNF.checkLRATKernel`, proves that `k` faults are detected
(`Cslib.Digital.Netlist.faultDetected_of_checkLRATKernel`). Only this direction is proved: the
formula may be unsatisfiable or not when the faults are detected, and a satisfying assignment found
by a solver is not read back as a witness.

**The variables.** With `S` signals, the horizon `T` and `A` allowed faults:

* `0` is false (a unit clause);
* `1 + t`, for `t < T`, chooses the cycle `t` at which the corruption is observed;
* `1 + T + i`, for `i < A`, *selects* the allowed fault number `i`;
* `1 + T + A + (j + t S)` (`Cslib.Digital.Netlist.sigVar`) is the faulty value of signal `j < S` at
  cycle `t < T`;
* the variables after these count the selected faults, as the sequential counter of
  [Sinz][Sinz2005] does: `Cslib.Digital.Netlist.cntVar P k i c` says that at least `c + 1` of the
  first `i` allowed faults are selected, for `c < k`.

**The clauses.** Each signal `j` at cycle `t` is a *node* (`Cslib.Digital.Netlist.node`): a list
of operand variables and a Boolean function of their values, which give its value before the
faults. An input or the state at cycle `0` has no operands and a constant value; a flip-flop at
cycle `t + 1` reads its input `D` at cycle `t`; a gate reads its operands at cycle `t`, an operand
numbered at or above the gate's own number, or missing, being the false variable `0`, as in the
netlist's semantics. For each row `α` of the operands' values (`Cslib.BitString.enumList`), the
clauses say: if the operands have the values `α`, then either a fault at `(j, t)` is selected and
the faulty value is its effect applied to the value at `α`, or none is and the faulty value is the
value at `α`. The silence clauses say that the corruption is observed at some cycle `t` and that
no alert is raised at the cycles `s ≤ t`. The counter clauses say that at most `k` faults are
selected.

**Soundness.** A list of faults `F` takes, at each signal and cycle, the effect of its first fault
there (`Cslib.Digital.Fault.tamper`). The assignment selects the allowed index `i` exactly when its
fault is that first fault at its signal and cycle and `i` is the fault's first index in the
allowed list: at most one fault is selected per signal and cycle, and at most the length of `F`
in all.

## Main definitions

* `Cslib.Digital.Netlist.node`, `Cslib.Digital.Netlist.faultCNF`.

## Main results

* `Cslib.Digital.Netlist.faultyValue_eq_node`: the node of a signal gives its faulty value.
* `Cslib.Digital.Netlist.counterClauses_eval`: the sequential counter is sound.
* `Cslib.Digital.Netlist.satisfiable_faultCNF`: a silent witness satisfies the formula.
* `Cslib.Digital.Netlist.faultDetected_of_not_satisfiable`: an unsatisfiable formula proves that
  `k` faults are detected.
* `Cslib.Digital.Netlist.faultDetected_of_checkLRATKernel`: an accepted LRAT certificate proves
  that `k` faults are detected.

## References

* [C. Sinz, *Towards an Optimal CNF Encoding of Boolean Cardinality Constraints*][Sinz2005]
-/

@[expose] public section

namespace Cslib.Digital

open Cslib.Logic.PL

/-- The first fault of `F` at signal `j` and cycle `t`, whose effect `Cslib.Digital.Fault.tamper`
applies. -/
private def Fault.first (F : List Fault) (t j : ℕ) : Option Fault :=
  F.find? fun f => f.loc == j && f.cycle == t

/-- The faults change a value by the effect of their first fault there. -/
private theorem Fault.tamper_eq_first (F : List Fault) (t j : ℕ) (v : Bool) :
    Fault.tamper F t j v = match Fault.first F t j with
      | some f => f.effect.apply v
      | none => v := rfl

namespace Netlist

/-- The clause that the variables `ops` do not have the values `α`. -/
def mismatch (ops : List ℕ) (α : List Bool) : Clause ℕ := List.zipWith (fun v b => (v, !b)) ops α

variable (N : Netlist) (P : FaultSpec) (us : ℕ → BitString N.inputs) (x : BitString N.regs)
  (k : ℕ)

/-- The variable of the faulty value of signal `j` at cycle `t`. -/
def sigVar (t j : ℕ) : ℕ := 1 + P.horizon + P.allowed.length + (j + t * N.signalCount)

/-- The variable of the faulty value of signal `j` at cycle `t`, or the false variable `0` when
there is no signal `j`. -/
def lit (t j : ℕ) : ℕ := if j < N.signalCount then N.sigVar P t j else 0

/-- The counter variable: at least `c + 1` of the first `i` allowed faults are selected. -/
def cntVar (i c : ℕ) : ℕ :=
  1 + P.horizon + P.allowed.length + P.horizon * N.signalCount + (c + i * k)

/-- The node of signal `j` at cycle `t`, with the input bits at cycle `t`, the initial state, the
flip-flop inputs and the gates read at their positions by `inp`, `init`, `nxt` and `gate`. -/
def nodeWith (t j : ℕ) (inp init : ℕ → Bool) (nxt : ℕ → ℕ) (gate : ℕ → Op × List ℕ) :
    List ℕ × (List Bool → Bool) :=
  if j < N.inputs then ([], fun _ => inp j)
  else if j < N.inputs + N.regs then
    if t = 0 then ([], fun _ => init (j - N.inputs))
    else ([N.lit P (t - 1) (nxt (j - N.inputs))], fun bs => bs.getD 0 false)
  else
    let g := gate (j - (N.inputs + N.regs))
    ((List.finRange (signature.Arity g.1)).map fun a =>
        g.2[a.val]?.elim 0 fun w => if w < j then N.sigVar P t w else 0,
      fun bs => interpretation g.1 fun a => bs.getD a false)

/-- **The node of signal `j` at cycle `t`**: its operand variables, and its value before the
faults as a function of their values. -/
def node (t j : ℕ) : List ℕ × (List Bool → Bool) :=
  N.nodeWith P t j (fun i => (List.ofFn (us t)).getD i false) (fun i => (List.ofFn x).getD i false)
    (fun i => N.next.getD i 0) (fun i => N.gates.getD i (.not, []))

/-- The clauses of signal `j` at cycle `t` with the node `n` and the allowed faults `G` there,
with their indices: for each row of the operands' values, the faulty value is the value at the row,
changed by the selected fault of `G`, if any. -/
def nodeClausesWith (t j : ℕ) (n : List ℕ × (List Bool → Bool)) (G : List (Fault × ℕ)) :
    CNF ℕ :=
  (BitString.enumList n.1.length).flatMap fun α =>
    (mismatch n.1 α ++ G.map (fun p => (1 + P.horizon + p.2, true)) ++
        [(N.sigVar P t j, n.2 α)]) ::
      G.map fun p => mismatch n.1 α ++
        [(1 + P.horizon + p.2, false), (N.sigVar P t j, p.1.effect.apply (n.2 α))]

/-- The clauses of signal `j` at cycle `t`: for each row of its operands' values, its faulty value
is its value at the row, changed by the selected fault at `(j, t)`, if any. -/
def nodeClauses (t j : ℕ) : CNF ℕ :=
  N.nodeClausesWith P t j (N.node P us x t j)
    (P.allowed.zipIdx.filter fun p => p.1.loc == j && p.1.cycle == t)

/-- The silence clauses with the fault-free value of signal `j` at cycle `t` read as `val t j`. -/
def silenceClausesWith (val : ℕ → ℕ → Bool) : CNF ℕ :=
  (List.range P.horizon).map (fun t => (1 + t, true)) ::
    (List.range P.horizon).flatMap fun t =>
      ((1 + t, false) :: P.obs.map fun j => (N.lit P t j, !val t j)) ::
        (List.range (t + 1)).map fun s => [(1 + t, false), (N.lit P s P.alert, false)]

/-- The silence clauses: an observed signal differs from its fault-free value at the chosen cycle,
and the alert is not raised at that cycle or before. -/
def silenceClauses : CNF ℕ := N.silenceClausesWith P (N.value us x)

/-- The sequential counter over the first `m` allowed faults: at most `k` of them are selected. -/
def counterClausesUpTo (m : ℕ) : CNF ℕ :=
  (List.range k).map (fun c => [(N.cntVar P k 0 c, false)]) ++
    (List.range m).flatMap fun i =>
      ((1 + P.horizon + i, false) ::
          (match k with | 0 => [] | k' + 1 => [(N.cntVar P k i k', false)])) ::
        (List.range k).flatMap fun c =>
          [[(N.cntVar P k i c, false), (N.cntVar P k (i + 1) c, true)],
            (1 + P.horizon + i, false) ::
              ((match c with | 0 => [] | c' + 1 => [(N.cntVar P k i c', false)]) ++
                [(N.cntVar P k (i + 1) c, true)])]

/-- The sequential counter: at most `k` allowed faults are selected. -/
def counterClauses : CNF ℕ := N.counterClausesUpTo P k P.allowed.length

/-- **The formula of a silent witness of at most `k` faults.** -/
def faultCNF : CNF ℕ :=
  [(0, false)] ::
    (((List.range P.horizon).flatMap fun t =>
        (List.range N.signalCount).flatMap fun j => N.nodeClauses P us x t j) ++
      N.silenceClauses P us x ++ N.counterClauses P k)

/-! ### The faulty signals -/

variable {N}

private theorem length_foldl_faultyGate (m : ℕ → Bool → Bool) (gs : List (Op × List ℕ))
    (vs : List Bool) : (gs.foldl (faultyGate m) vs).length = vs.length + gs.length := by
  induction gs generalizing vs with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, faultyGate]; simp; omega

private theorem getD_foldl_faultyGate_of_lt (m : ℕ → Bool → Bool) (gs : List (Op × List ℕ))
    (vs : List Bool) {w : ℕ} (hw : w < vs.length) :
    (gs.foldl (faultyGate m) vs).getD w false = vs.getD w false := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [faultyGate]; omega), faultyGate,
      List.getD_append _ _ _ _ hw]

/-- The value of gate `i` among the gates `gs` evaluated after the values `vs`. -/
private theorem getD_foldl_faultyGate (m : ℕ → Bool → Bool) (gs : List (Op × List ℕ))
    (vs : List Bool) (i : ℕ) (g : Op × List ℕ) (hg : gs[i]? = some g) :
    (gs.foldl (faultyGate m) vs).getD (vs.length + i) false =
      m (vs.length + i) (interpretation g.1 fun a => g.2[a.val]?.elim false fun w =>
        if w < vs.length + i then (gs.foldl (faultyGate m) vs).getD w false else false) := by
  induction gs generalizing vs i with
  | nil => simp at hg
  | cons g' gs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      rw [List.foldl_cons, getD_foldl_faultyGate_of_lt _ _ _ (by simp [faultyGate])]
      simp only [faultyGate, Nat.add_zero, List.getD_append_singleton, lt_irrefl, ite_false,
        ite_true]
      congr 2
      funext a
      cases g'.2[a.val]? with
      | none => rfl
      | some w =>
        simp only [Option.elim_some]
        split_ifs with hw
        · rw [getD_foldl_faultyGate_of_lt _ _ _ (by simp; omega),
            List.getD_append _ _ _ _ hw]
        · exact List.getD_eq_default _ _ (by omega)
    | succ i =>
      have hl : vs.length + (i + 1) = (faultyGate m vs g').length + i := by
        simp [faultyGate]; omega
      rw [List.foldl_cons, hl]
      exact ih _ i (by simpa using hg)

variable {us x}

private theorem length_faultySignals (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (v : BitString N.regs) : (N.faultySignals m u v).length = N.signalCount := by
  simp [faultySignals, length_foldl_faultyGate, signalCount]

/-- Beyond the last signal, the faulty value is `0`. -/
private theorem faultyValue_of_le (F : List Fault) {t j : ℕ} (hj : N.signalCount ≤ j) :
    N.faultyValue F us x t j = false :=
  List.getD_eq_default _ _ (by rw [length_faultySignals]; exact hj)

/-- **The node gives the faulty value**: under an assignment that is false at `0` and holds the
faulty values of the signals at cycle `t` and of the flip-flop inputs at cycle `t - 1`. -/
theorem faultyValue_eq_node (F : List Fault) (σ : ℕ → Bool) (h0 : σ 0 = false)
    {t j : ℕ} (hj : j < N.signalCount)
    (hsig : ∀ w < N.signalCount, σ (N.sigVar P t w) = N.faultyValue F us x t w)
    (hlit : ∀ w, 0 < t → σ (N.lit P (t - 1) w) = N.faultyValue F us x (t - 1) w) :
    N.faultyValue F us x t j =
      Fault.tamper F t j ((N.node P us x t j).2 ((N.node P us x t j).1.map σ)) := by
  have hlen : (List.ofFn (fun i => Fault.tamper F t i (us t i)) ++
      List.ofFn fun i => Fault.tamper F t (N.inputs + i) (N.faultyRun F us x t i)).length =
        N.inputs + N.regs := by simp
  unfold faultyValue faultySignals node nodeWith
  beta_reduce
  by_cases h1 : j < N.inputs
  · rw [getD_foldl_faultyGate_of_lt _ _ _ (by omega), List.getD_ofFn_append]
    simp [List.getD_eq_getElem?_getD, h1]
  by_cases h2 : j < N.inputs + N.regs
  · rw [getD_foldl_faultyGate_of_lt _ _ _ (by omega), List.getD_ofFn_append]
    have h3 : j - N.inputs < N.regs := by omega
    rcases t with _ | t
    · simp [List.getD_eq_getElem?_getD, h1, h2, h3, Nat.add_sub_cancel' (not_lt.1 h1), faultyRun]
    · have := hlit (N.next.getD (j - N.inputs) 0) t.succ_pos
      simp only [h1, h2, h3, dite_false, dite_true, ite_false, ite_true, Nat.add_one_ne_zero,
        Nat.add_sub_cancel' (not_lt.1 h1), List.map_cons, List.map_nil, List.getD_cons_zero, this]
      rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = N.inputs + N.regs + i := ⟨j - (N.inputs + N.regs), by omega⟩
    have hi : i < N.gates.length := by simp only [signalCount] at hj; omega
    rw [ite_eq_right h1, ite_eq_right h2, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi,
      ← hlen,
      getD_foldl_faultyGate _ _ _ i _ (List.getElem?_eq_getElem hi), hlen]
    congr 2
    funext a
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_map,
      List.getElem_finRange]
    simp only [Fin.val_cast]
    cases N.gates[i].2[a.val]? with
    | none => exact h0.symm
    | some w =>
      simp only [Option.elim_some]
      split_ifs with hw
      · exact (hsig w (by omega)).symm
      · exact h0.symm

/-! ### The assignment of a silent witness -/

/-- The allowed index `i` is selected for the faults `F`: its fault is the first fault of `F` at
its signal and cycle, and `i` is its first index in the allowed list. -/
private def selected (F : List Fault) (i : ℕ) : Bool :=
  match P.allowed[i]? with
  | some a => Fault.first F a.cycle a.loc == some a && P.allowed.idxOf a == i
  | none => false

/-- The number of selected indices below `i`. -/
private def selCount (F : List Fault) (i : ℕ) : ℕ := (List.range i).countP (selected P F)

/-- The assignment of the faults `F` corrupting the observations at cycle `t₀`. -/
private def witness (F : List Fault) (t₀ n : ℕ) : Bool :=
  let T := P.horizon
  let A := P.allowed.length
  let S := N.signalCount
  if n = 0 then false
  else if n < 1 + T then n - 1 == t₀
  else if n < 1 + T + A then selected P F (n - (1 + T))
  else if n < 1 + T + A + T * S then
    N.faultyValue F us x ((n - (1 + T + A)) / S) ((n - (1 + T + A)) % S)
  else decide ((n - (1 + T + A + T * S)) % k + 1 ≤ selCount P F ((n - (1 + T + A + T * S)) / k))

variable {P k}

private theorem witness_time (F : List Fault) (t₀ : ℕ) {t : ℕ} (ht : t < P.horizon) :
    witness (N := N) (us := us) (x := x) P k F t₀ (1 + t) = (t == t₀) := by
  simp only [witness]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem witness_sel (F : List Fault) (t₀ : ℕ) {i : ℕ} (hi : i < P.allowed.length) :
    witness (N := N) (us := us) (x := x) P k F t₀ (1 + P.horizon + i) = selected P F i := by
  simp only [witness]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

private theorem witness_sigVar (F : List Fault) (t₀ : ℕ) {t j : ℕ} (ht : t < P.horizon)
    (hj : j < N.signalCount) :
    witness (N := N) (us := us) (x := x) P k F t₀ (N.sigVar P t j) = N.faultyValue F us x t j := by
  have hlt : j + t * N.signalCount < P.horizon * N.signalCount :=
    calc j + t * N.signalCount < (t + 1) * N.signalCount := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  rw [show N.sigVar P t j = 1 + P.horizon + P.allowed.length + (j + t * N.signalCount) from rfl]
  simp only [witness]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega),
    Nat.add_sub_cancel_left, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem witness_lit (F : List Fault) (t₀ : ℕ) {t : ℕ} (ht : t < P.horizon) (j : ℕ) :
    witness (N := N) (us := us) (x := x) P k F t₀ (N.lit P t j) = N.faultyValue F us x t j := by
  unfold lit
  split_ifs with hj
  · exact witness_sigVar F t₀ ht hj
  · rw [faultyValue_of_le F (not_lt.1 hj)]
    rfl

private theorem witness_cntVar (F : List Fault) (t₀ : ℕ) {i c : ℕ} (hc : c < k) :
    witness (N := N) (us := us) (x := x) P k F t₀ (N.cntVar P k i c) =
      decide (c + 1 ≤ selCount P F i) := by
  rw [show N.cntVar P k i c =
    1 + P.horizon + P.allowed.length + P.horizon * N.signalCount + (c + i * k) from rfl]
  simp only [witness]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    Nat.add_sub_cancel_left, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

private theorem selCount_le_length (F : List Fault) (i : ℕ) :
    selCount P F i ≤ F.length := by
  classical
  rw [selCount, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine (Finset.card_le_card_of_injOn (fun i => P.allowed[i]?) (t := (F.map some).toFinset)
    ?_ ?_).trans ((List.toFinset_card_le _).trans (by simp))
  · intro n hn
    simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq, selected] at hn
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]
    split at hn
    · rename_i a ha
      simp only [Bool.and_eq_true, beq_iff_eq] at hn
      exact ⟨a, List.mem_of_find?_eq_some hn.2.1, ha.symm⟩
    · simp at hn
  · intro n hn n' hn' h
    simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq, selected] at hn hn'
    simp only at h
    split at hn <;> split at hn' <;> simp_all

/-- At most `k` faults give at most `k` selected indices. -/
private theorem selCount_le (F : List Fault) (hF : Admissible P k F) (i : ℕ) :
    selCount P F i ≤ k :=
  (selCount_le_length F i).trans hF.1

/-- The selected faults at signal `j` and cycle `t`: the first fault of `F` there, at its first
index, if `F` has one, and none otherwise. -/
private theorem selected_iff (F : List Fault) (hF : ∀ f ∈ F, f ∈ P.allowed) {t j : ℕ} :
    (∀ p ∈ P.allowed.zipIdx.filter (fun p => p.1.loc == j && p.1.cycle == t),
      selected P F p.2 = true → Fault.first F t j = some p.1) ∧
    (∀ f, Fault.first F t j = some f →
      ∃ p ∈ P.allowed.zipIdx.filter (fun p => p.1.loc == j && p.1.cycle == t),
        p.1 = f ∧ selected P F p.2 = true) := by
  constructor
  · rintro ⟨a, i⟩ hp hs
    simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?, Bool.and_eq_true, beq_iff_eq]
      at hp
    simp only [selected, hp.1, Bool.and_eq_true, beq_iff_eq] at hs
    rw [← hp.2.1, ← hp.2.2]
    exact hs.1
  · intro f hf
    have hfa := hF f (List.mem_of_find?_eq_some hf)
    have hlj := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hlj
    refine ⟨(f, P.allowed.idxOf f), ?_, rfl, ?_⟩
    · simp [List.mem_zipIdx_iff_getElem?, List.getElem?_idxOf hfa, hlj]
    · simp [selected, List.getElem?_idxOf hfa, hlj, hf]

/-! ### The sequential counter -/

private theorem countP_range_succ (sel : ℕ → Bool) (i : ℕ) :
    (List.range (i + 1)).countP sel = (List.range i).countP sel + if sel i then 1 else 0 := by
  simp [List.range_succ, List.countP_append]

/-- **The sequential counter is sound** [Sinz2005]: if the selector of each allowed index `i` is
`sel i`, at most `k` of these are `true`, and the counter variable `N.cntVar P k i c` says that at
least `c + 1` of the first `i` are, then the counter clauses hold. -/
theorem counterClauses_eval {sel : ℕ → Bool} (hk : (List.range P.allowed.length).countP sel ≤ k)
    {σ : ℕ → Bool} (hsel : ∀ i < P.allowed.length, σ (1 + P.horizon + i) = sel i)
    (hcnt : ∀ i, ∀ c < k, σ (N.cntVar P k i c) = decide (c + 1 ≤ (List.range i).countP sel)) :
    (N.counterClauses P k).eval σ = true := by
  have hC {i c : ℕ} {b : Bool} {cl : Clause ℕ} (hm : (N.cntVar P k i c, b) ∈ cl) (hc : c < k)
      (hb : decide (c + 1 ≤ (List.range i).countP sel) = b) : ∃ l ∈ cl, σ l.1 = l.2 :=
    ⟨_, hm, (hcnt i c hc).trans hb⟩
  refine (CNF.eval_eq_true_iff _ _).2 fun cl hc => (Clause.eval_eq_true_iff _ _).2 ?_
  simp only [counterClauses, counterClausesUpTo, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨c, hc, rfl⟩ | ⟨i, hi, rfl | ⟨c, hc, rfl | rfl⟩⟩
  · exact hC (List.mem_singleton_self _) hc (by simp)
  · cases hs : sel i
    · exact ⟨_, List.mem_cons_self .., (hsel i hi).trans hs⟩
    have h1 := countP_range_succ sel i
    have h2 : (List.range (i + 1)).countP sel ≤ k := (List.range_sublist.2 hi).countP_le.trans hk
    rw [ite_eq_left hs] at h1
    rcases k with _ | k
    · omega
    · exact hC (i := i) (c := k) (b := false) (by simp) (by omega) (by simp; omega)
  · have : (List.range i).countP sel ≤ (List.range (i + 1)).countP sel :=
      (List.range_sublist.2 (Nat.le_add_right i 1)).countP_le
    by_cases h : c + 1 ≤ (List.range i).countP sel
    · exact hC (i := i + 1) (b := true) (by simp) hc (by simp; omega)
    · exact hC (i := i) (b := false) (by simp) hc (by simpa using h)
  · cases hs : sel i
    · exact ⟨_, List.mem_cons_self .., (hsel i hi).trans hs⟩
    have h1 := countP_range_succ sel i
    rw [ite_eq_left hs] at h1
    by_cases h : c ≤ (List.range i).countP sel
    · exact hC (i := i + 1) (b := true) (by simp) hc (by simp; omega)
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact hC (i := i) (c := c) (b := false) (by simp) (by omega) (by simp; omega)

/-! ### Soundness -/

private theorem eq_map_of_mismatch (σ : ℕ → Bool) :
    ∀ (ops : List ℕ) (α : List Bool), α.length = ops.length →
      (¬∃ l ∈ mismatch ops α, σ l.1 = l.2) → α = ops.map σ
  | [], [], _, _ => rfl
  | v :: ops, b :: α, hl, h => by
    simp only [mismatch, List.zipWith_cons_cons, List.mem_cons, exists_eq_or_imp,
      not_or] at h
    have hb : b = σ v := by cases b <;> cases hv : σ v <;> simp_all
    simp only [List.map_cons, hb, List.cons.injEq, true_and]
    exact eq_map_of_mismatch σ ops α (by simpa using hl) h.2

/-- **A silent witness satisfies the formula.** -/
theorem satisfiable_faultCNF {F : List Fault} (hF : Admissible P k F) (hS : Silent P us x F) :
    (N.faultCNF P us x k).Satisfiable := by
  obtain ⟨t₀, ht₀, ⟨j₀, hj₀, hne⟩, hna⟩ := hS
  let σ := witness (N := N) (us := us) (x := x) P k F t₀
  refine ⟨σ, (CNF.eval_eq_true_iff _ _).2 fun c hc => (Clause.eval_eq_true_iff _ _).2 ?_⟩
  simp only [faultCNF, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with rfl | ((⟨t, ht, j, hj, hc⟩ | hc) | hc)
  · exact ⟨(0, false), List.mem_singleton_self _, rfl⟩
  · -- the node clauses: split on the clause, then on the selected fault at `(j, t)`
    have hval := faultyValue_eq_node (N := N) (us := us) (x := x) P F σ rfl hj
      (fun w hw => witness_sigVar F t₀ ht hw) (fun w h => witness_lit F t₀ (by omega) w)
    simp only [nodeClauses, nodeClausesWith, List.mem_flatMap, List.mem_cons, List.mem_map] at hc
    obtain ⟨α, hα, hc⟩ := hc
    set n := N.node P us x t j
    by_cases hm : ∃ l ∈ mismatch n.1 α, σ l.1 = l.2
    · obtain ⟨l, hl, hσl⟩ := hm
      exact ⟨l, by rcases hc with rfl | ⟨p, -, rfl⟩ <;> simp [hl], hσl⟩
    obtain rfl := eq_map_of_mismatch σ _ _ (BitString.length_of_mem_enumList hα) hm
    obtain ⟨hsel1, hsel2⟩ := selected_iff F hF.2 (t := t) (j := j)
    have hpi : ∀ p ∈ P.allowed.zipIdx.filter (fun p => p.1.loc == j && p.1.cycle == t),
        p.2 < P.allowed.length := fun p hp => by
      simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?] at hp
      exact (List.getElem?_eq_some_iff.1 hp.1).1
    rcases hc with rfl | ⟨p, hp, rfl⟩
    · rcases hfirst : Fault.first F t j with _ | f
      · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          (witness_sigVar F t₀ ht hj).trans ?_⟩
        rw [hval, Fault.tamper_eq_first, hfirst]
      · obtain ⟨p₀, hp₀, rfl, hs₀⟩ := hsel2 _ hfirst
        exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp₀)),
          (witness_sel F t₀ (hpi _ hp₀)).trans hs₀⟩
    · cases hs : selected P F p.2
      · exact ⟨(1 + P.horizon + p.2, false), by simp, (witness_sel F t₀ (hpi p hp)).trans hs⟩
      · refine ⟨(N.sigVar P t j, p.1.effect.apply (n.2 (n.1.map σ))), by simp,
          (witness_sigVar F t₀ ht hj).trans ?_⟩
        rw [hval, Fault.tamper_eq_first, hsel1 p hp hs]
  · -- the silence clauses: off the observed cycle, the cycle literal holds
    simp only [silenceClauses, silenceClausesWith, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.mem_map] at hc
    rcases hc with rfl | ⟨t, ht, hc⟩
    · exact ⟨(1 + t₀, true), List.mem_map.2 ⟨t₀, List.mem_range.2 ht₀, rfl⟩,
        (witness_time F t₀ ht₀).trans (by simp)⟩
    by_cases htt : t = t₀
    · subst htt
      rcases hc with rfl | ⟨s, hs, rfl⟩
      · refine ⟨(N.lit P t j₀, !N.value us x t j₀),
          List.mem_cons_of_mem _ (List.mem_map.2 ⟨j₀, hj₀, rfl⟩), (witness_lit F t ht j₀).trans ?_⟩
        cases h : N.value us x t j₀ <;> simp_all
      · exact ⟨(N.lit P s P.alert, false), by simp, (witness_lit F t (by omega) _).trans
          (by simpa [Alerted] using hna s (by omega))⟩
    · exact ⟨(1 + t, false), by rcases hc with rfl | ⟨s, -, rfl⟩ <;> simp,
        (witness_time F t₀ ht).trans (by simpa using htt)⟩
  · exact (Clause.eval_eq_true_iff _ _).1 ((CNF.eval_eq_true_iff _ _).1
      (counterClauses_eval (sel := selected P F) (selCount_le F hF _) (fun _ => witness_sel F t₀)
        fun _ _ => witness_cntVar F t₀) _ hc)

/-- An unsatisfiable formula proves that `k` faults are detected. -/
theorem faultDetected_of_not_satisfiable (h : ¬(N.faultCNF P us x k).Satisfiable) :
    FaultDetected P us x k := by
  by_contra hd
  obtain ⟨F, hF, hS⟩ := (not_faultDetected_iff P us x k).1 hd
  exact h (satisfiable_faultCNF hF hS)

/-- **Detection by an LRAT certificate**: a certificate that `checkLRATKernel` accepts on the
formula proves that `k` faults are detected. -/
theorem faultDetected_of_checkLRATKernel {cert : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : (N.faultCNF P us x k).checkLRATKernel cert = true) : FaultDetected P us x k :=
  faultDetected_of_not_satisfiable
    (CNF.not_satisfiable_of_checkLRATRat ((CNF.checkLRATKernel_eq_checkLRATRat _ _) ▸ h))

/-! ### Client: pairs of faults in a triplicated register -/

/-- The majority of the operands `I0`, `I1`, `I2` of a lookup table. -/
private abbrev maj : Op := .lut4 0xE8E8

/-- A triplicated register: flip-flops `0`, `1`, `2` hold copies of one bit, each reloads the
majority of the three through its own voter (signals `3`, `4`, `5`), and the alert (signal `8`) is
raised when the copies disagree (signals `6`, `7`). -/
private def tmr : Netlist where
  inputs := 0
  next := [3, 4, 5]
  gates := [(maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (.xor, [0, 1]),
    (.xor, [1, 2]), (.or, [6, 7])]

/-- The three copies are observed over two cycles, with every fault at the flip-flops and the
voters. -/
private def tmrSpec : FaultSpec := ⟨[0, 1, 2], 8, 2, Fault.grid (List.range 6) 2⟩

/-- An LRAT certificate for the formula of two faults from the state `0`, found by CaDiCaL and
trimmed to the steps the empty clause depends on. -/
private def certZero : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addRup 634 #[40, 41, 42, 22, 23, 24, -43] #[14], .addRup 636 #[40, 41, 42, -23, -43]
    #[16], .addRup 666 #[40, 41, 42, 28, 29, 30, -44] #[78], .addRup 668 #[40, 41, 42, -29,
    -44] #[80], .addRup 698 #[40, 41, 42, 34, 35, 36, -45] #[142], .addRup 826 #[-2, 41, 42]
    #[210, 448, 447, 215, 207], .addRup 828 #[48, -47] #[216, 217], .addRup 829 #[-48] #[448,
    450, 446], .addRup 830 #[-47] #[829, 828], .addRup 831 #[-46] #[830, 829, 215], .addRup
    832 #[-56, 57] #[444, 445], .addRup 833 #[42, 19, 20, 21, 34, 35, 36] #[830, 831, 211,
    826, 207, 446, 698, 451, 234, 832, 443, 439, 435, 449], .addRup 834 #[64, -40] #[4, 465,
    466, 460, 2, 456], .addRup 835 #[77, -41] #[831, 208, 834, 470, 475, 480, 485, 490, 8,
    497, 492, 488, 6, 498], .addRup 836 #[-42] #[830, 212, 835, 12, 502, 507, 512, 514, 517,
    10, 522, 524], .addRup 837 #[-41] #[830, 836, 211], .addRup 842 #[-2] #[837, 836, 826],
    .addRup 843 #[-40] #[837, 831, 207], .addRup 844 #[3] #[842, 446], .addRup 847 #[-57]
    #[844, 451], .addRup 848 #[-56] #[847, 832], .addRup 849 #[-55] #[848, 847, 443], .addRup
    850 #[-76, -50, 83, 44] #[512, 507, 228, 500, 503, 505, 226, 513], .addRup 851 #[-19, 43,
    44, 45] #[848, 849, 529, 527, 235, 522, 517, 440, 436, 220, 850, 495, 490, 485, 480, 481,
    475, 218, 471], .addRup 852 #[50, 51] #[849, 844, 449, 435], .addRup 853 #[51] #[848, 439,
    852], .addRup 854 #[50] #[853, 848, 440], .addRup 855 #[49] #[854, 849, 436], .addRup 856
    #[43, 44, 34, 35, 36] #[853, 843, 837, 836, 854, 855, 698, 236, 851, 833, 539, 220, 537,
    532, 527, 522, 517, 850, 495, 490, 485, 480, 481, 475, 218, 471], .addRup 857 #[82, 44]
    #[854, 228, 510, 511, 505, 226, 501], .addRup 858 #[95, -88, 34, 35, 36] #[853, 843, 837,
    836, 530, 535, 698, 236, 542, 537, 533, 833, 543], .addRup 859 #[44, 34, 36, 35] #[836,
    837, 843, 856, 857, 515, 520, 525, 858, 636, 547, 544, 552, 634, 554], .addRup 860 #[94,
    34, 35, 36] #[853, 843, 837, 836, 698, 236, 540, 541, 535, 833, 531], .addRup 861 #[101,
    34, 35, 36] #[855, 843, 837, 836, 860, 545, 550, 557, 552, 547, 858, 525, 520, 515, 510,
    505, 500, 495, 490, 485, 480, 481, 475, 476, 471, 218, 636, 548, 634, 558], .addRup 862
    #[34, 35, 36] #[836, 837, 843, 859, 861, 668, 562, 567, 572, 574, 577, 666, 582, 584],
    .addRup 863 #[100] #[843, 837, 836, 855, 555, 556, 550, 551, 545, 546, 540, 634, 535, 220,
    530, 525, 520, 515, 510, 505, 500, 495, 490, 485, 480, 481, 475, 218, 471], .addRup 864
    #[102] #[863, 560], .addRup 865 #[104] #[864, 565], .addRup 866 #[106] #[865, 570],
    .addRup 867 #[108] #[866, 575], .addRup 868 #[110] #[867, 580], .addRup 875 #[113] #[868,
    867, 866, 843, 837, 836, 854, 855, 587, 588, 582, 583, 577, 578, 572, 666, 567, 857, 562,
    515, 557, 520, 552, 525, 547, 530, 542, 535, 537, 540, 532, 545, 548, 527, 550, 553, 522,
    558, 517, 634, 850, 220, 495, 490, 485, 480, 481, 475, 218, 471], .addRup 877 #[115]
    #[875, 592], .addRup 879 #[117] #[877, 597], .addRup 881 #[119] #[879, 602], .addRup 883
    #[-34] #[881, 604], .addRup 884 #[121] #[881, 607], .addRup 885 #[-35] #[884, 609],
    .addRup 886 #[123] #[884, 612], .addRup 887 #[36] #[885, 883, 862], .addEmpty 888 #[887,
    886, 614]]

/-- The certificate from the state `1`. -/
private def certOne : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addRup 662 #[-40, -41, -42, 22, 23, 24, 43] #[74], .addRup 665 #[-40, -41, -42, -24, 43]
    #[77], .addRup 694 #[-40, -41, -42, 28, 29, 30, 44] #[138], .addRup 697 #[-40, -41, -42,
    -30, 44] #[141], .addRup 726 #[-40, -41, -42, 34, 35, 36, 45] #[202], .addRup 826 #[-2,
    -41, -42] #[213, 448, 447, 215, 208], .addRup 828 #[48, -47] #[216, 217], .addRup 829
    #[-48] #[448, 450, 446], .addRup 830 #[-47] #[829, 828], .addRup 831 #[-46] #[830, 829,
    215], .addRup 832 #[-56, 57] #[444, 445], .addRup 833 #[-42, 19, 20, 21, 34, 35, 36]
    #[830, 831, 212, 826, 208, 446, 726, 451, 238, 832, 443, 440, 436, 449], .addRup 834 #[62,
    40] #[5, 460, 461, 456, 2], .addRup 835 #[75, 41] #[831, 207, 834, 465, 470, 475, 480,
    485, 9, 492, 488, 493, 6], .addRup 836 #[42] #[830, 211, 835, 497, 502, 507, 512, 514,
    517, 519, 13, 10], .addRup 837 #[41] #[830, 836, 212], .addRup 842 #[-2] #[837, 836, 826],
    .addRup 843 #[40] #[837, 831, 208], .addRup 844 #[3] #[842, 446], .addRup 847 #[-57]
    #[844, 451], .addRup 848 #[-56] #[847, 832], .addRup 849 #[-55] #[848, 847, 443], .addRup
    850 #[-76, 81, 50, -44] #[507, 233, 500, 503, 508, 230], .addRup 851 #[-19, -43, -44, -45]
    #[848, 849, 529, 527, 239, 522, 517, 439, 512, 435, 225, 850, 495, 490, 485, 480, 475,
    476, 471, 222], .addRup 852 #[-20, -43, -44, -45] #[848, 849, 240, 534, 439, 532, 435,
    527, 225, 522, 517, 512, 850, 495, 490, 485, 480, 475, 476, 471, 222], .addRup 853 #[-50,
    -51] #[849, 844, 449, 436], .addRup 854 #[-51] #[848, 440, 853], .addRup 855 #[-50] #[854,
    848, 439], .addRup 856 #[-49] #[855, 849, 435], .addRup 857 #[80, -44] #[855, 233, 505,
    506, 501, 230], .addRup 858 #[93, -88, 34, 35, 36] #[854, 843, 837, 836, 530, 726, 241,
    537, 538, 533, 833], .addRup 859 #[-43, -44, 34, 35, 36] #[854, 843, 837, 836, 726, 241,
    851, 852, 833], .addRup 860 #[-44, 34, 35, 36] #[843, 837, 836, 857, 510, 515, 520, 525,
    858, 542, 544, 859, 547, 549, 665, 662], .addRup 861 #[92, 34, 35, 36] #[854, 843, 837,
    836, 726, 241, 535, 536, 531, 833], .addRup 862 #[99, 34, 35, 36] #[856, 843, 837, 836,
    861, 540, 545, 552, 547, 542, 858, 525, 520, 515, 510, 505, 500, 495, 490, 485, 480, 481,
    475, 476, 471, 222, 665, 548, 553, 662], .addRup 863 #[34, 35, 36] #[836, 837, 843, 860,
    862, 557, 562, 567, 572, 574, 577, 579, 697, 694], .addRup 864 #[100] #[843, 837, 836,
    856, 555, 556, 550, 551, 545, 546, 540, 662, 535, 225, 530, 525, 520, 515, 510, 505, 500,
    495, 490, 485, 480, 475, 476, 471, 222], .addRup 865 #[102] #[864, 560], .addRup 866
    #[104] #[865, 565], .addRup 867 #[106] #[866, 570], .addRup 868 #[108] #[867, 575],
    .addRup 869 #[110] #[868, 580], .addRup 876 #[113] #[869, 868, 867, 843, 837, 836, 855,
    856, 587, 588, 582, 583, 577, 578, 572, 694, 567, 857, 562, 510, 557, 515, 552, 520, 547,
    525, 542, 530, 537, 535, 532, 540, 527, 545, 548, 522, 550, 553, 517, 558, 512, 662, 850,
    225, 495, 490, 485, 480, 475, 476, 471, 222], .addRup 878 #[115] #[876, 592], .addRup 880
    #[117] #[878, 597], .addRup 882 #[119] #[880, 602], .addRup 884 #[-34] #[882, 604],
    .addRup 885 #[121] #[882, 607], .addRup 886 #[-35] #[885, 609], .addRup 887 #[123] #[885,
    612], .addRup 888 #[36] #[886, 884, 863], .addEmpty 889 #[888, 887, 614]]

/-- **Any two faults at the flip-flops and voters are detected or harmless**, from both consistent
states, by the certificates. -/
private example (b : Bool) :
    FaultDetected (N := tmr) tmrSpec (fun _ _ => false) (fun _ => b) 2 := by
  cases b
  · exact faultDetected_of_checkLRATKernel (cert := certZero) (by decide +kernel)
  · exact faultDetected_of_checkLRATKernel (cert := certOne) (by decide +kernel)

end Netlist

end Cslib.Digital
