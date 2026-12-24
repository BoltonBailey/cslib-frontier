/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.GlitchCone
import CslibFrontier.Languages.Digital.Fault
public import CslibFrontier.Probability.CountLaw

/-!
# Probes of a netlist in the standard and in the strong (transition) model

In a clock cycle of a netlist (`Cslib.Digital.Netlist`), the **stable signals** are the inputs and
the flip-flop outputs (signals `0` to `inputs + regs - 1`); a cycle is given by its inputs `u` and
its state `x`. A gate may glitch, taking on the way any value computed from the stable signals in
its combinational fan-in, its **support** (`Cslib.Digital.Netlist.support`, certified by
`Cslib.Digital.Netlist.supportCheck`).

* **Standard model** (glitch-extended probes with register transitions). A probe on a gate in
  cycle `t` observes the values in cycle `t` of the stable signals of its support
  (`Cslib.Digital.Netlist.probeSet`). A probe on a flip-flop observes its transition: its output in
  cycle `t` and its input `D`, the output in cycle `t + 1`, so the flip-flop's own output and the
  support of `D` in cycle `t` (`Cslib.Digital.Netlist.flopProbeSet`).
* **Strong model** (combinational transitions). The same probes, observed in two consecutive
  cycles: the values of the same stable signals in cycle `t - 1` and in cycle `t`
  (`Cslib.Digital.Netlist.strongView`). A gate's output switching between the two cycles, with
  glitches in either, is a function of these values.

Both are stated for a list `S` of stable signals, the **view** of `S` in a cycle being their values
(`Cslib.Digital.Netlist.view`); a probe whose set lies in `S` observes a projection of `S`'s view
(`Cslib.Digital.Netlist.view_eq_proj`), so a security proof can be carried out on a few maximal
sets (the components of a netlist) and transferred to every probe.

**Laws.** The randomness of a masked circuit is a uniform value `r` of a finite type `R`, the secret
a value `s`. A view `V s r` has a **secret-independent law** (`Cslib.Probability.LawIndep`)
when every value `a` is taken by the same number of `r` for every `s`. Any function of such a view
has one too (`Cslib.Probability.LawIndep.map`); in particular a strong view's law that does not
depend on the secret gives the same for the standard view of either of its cycles
(`Cslib.Digital.Netlist.std_of_strong`), and for every probe whose set lies in `S`
(`Cslib.Digital.Netlist.strong_probe`, `Cslib.Digital.Netlist.std_probe`).

**Independent parts.** Under uniform randomness `(r₁, r₂)` of a product type, the pair
`(V₁ s₁ r₁, V₂ s₂ r₂)` takes each value `(a, b)` exactly `lawCount (V₁ s₁) a * lawCount (V₂ s₂) b`
times (`Cslib.Probability.lawCount_prodMap`), so its law does not depend on `(s₁, s₂)` as soon as
each part's does (`Cslib.Probability.LawIndep.prod`). A probe whose stable signals are partly
from one cycle and partly from another (registers that still hold the values of a previous
evaluation, for instance) observes the selection `Cslib.Digital.Netlist.sel p S` of the two
cycles' views (`Cslib.Digital.Netlist.view_eq_sel`).

## Main definitions

* `Cslib.Digital.Netlist.stableVal`, `Cslib.Digital.Netlist.view`,
  `Cslib.Digital.Netlist.strongView`.
* `Cslib.Digital.Netlist.probeSet`, `Cslib.Digital.Netlist.flopProbeSet`.
* `Cslib.Digital.Netlist.sel`.

## Main results

* `Cslib.Digital.Netlist.getD_signals_eq_of_view_eq`, `Cslib.Digital.Netlist.step_eq_of_view_eq`:
  a probe's observed signal is determined by the view of a set containing its probe set.
* `Cslib.Digital.Netlist.std_of_strong`, `Cslib.Digital.Netlist.strong_probe`,
  `Cslib.Digital.Netlist.std_probe`: secret-independent laws of probes.
* `Cslib.Digital.Netlist.view_eq_sel`: a view drawn from two cycles.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

variable (N : Netlist)

/-- The value of stable signal `k` in the cycle with inputs `u` and state `x`: an input, a flip-flop
output, or `false` beyond the stable signals. -/
def stableVal (u : BitString N.inputs) (x : BitString N.regs) (k : ℕ) : Bool :=
  if h : k < N.inputs then u ⟨k, h⟩
  else if h' : k - N.inputs < N.regs then x ⟨k - N.inputs, h'⟩ else false

/-- **The view** of the stable signals `S` in the cycle with inputs `u` and state `x`: their
values, in the order of `S`. -/
def view (S : List ℕ) (u : BitString N.inputs) (x : BitString N.regs) : List Bool :=
  S.map (N.stableVal u x)

/-- **The strong view** of the stable signals `S` over two consecutive cycles, `(u₀, x₀)` (cycle
`t - 1`) and `(u₁, x₁)` (cycle `t`): the view in each. -/
def strongView (S : List ℕ) (u₀ : BitString N.inputs) (x₀ : BitString N.regs)
    (u₁ : BitString N.inputs) (x₁ : BitString N.regs) : List Bool × List Bool :=
  (N.view S u₀ x₀, N.view S u₁ x₁)

/-- **The probe set of signal `j`** in the support certificate `P`: the stable signals of its
support, in increasing order. A glitch-extended probe on a gate observes their values. -/
def probeSet (P j : ℕ) : List ℕ :=
  (List.range (N.inputs + N.regs)).filter fun k => (N.support P j).testBit k

/-- **The probe set of flip-flop `r`** (its transition): its output and the support of its input
`D`. -/
def flopProbeSet (P r : ℕ) : List ℕ :=
  (N.inputs + r) :: N.probeSet P (N.next.getD r 0)

variable {N}

theorem stableVal_input (u : BitString N.inputs) (x : BitString N.regs) (i : Fin N.inputs) :
    N.stableVal u x i = u i := by
  simp [stableVal, i.isLt]

theorem stableVal_reg (u : BitString N.inputs) (x : BitString N.regs) (i : Fin N.regs) :
    N.stableVal u x (N.inputs + i) = x i := by
  simp [stableVal, i.isLt]

/-- A stable signal is one of the signals of the cycle. -/
theorem getD_signals_stable (u : BitString N.inputs) (x : BitString N.regs) {k : ℕ}
    (hk : k < N.inputs + N.regs) : (N.signals u x).getD k false = N.stableVal u x k := by
  rw [← faultySignals_id, N.getD_faultySignals_of_lt _ u x hk, stableVal]

/-- The view of a list of stable signals is the list of their values as signals of the cycle. -/
theorem view_eq_map_signals {S : List ℕ} (hS : ∀ k ∈ S, k < N.inputs + N.regs)
    (u : BitString N.inputs) (x : BitString N.regs) :
    N.view S u x = S.map fun k => (N.signals u x).getD k false :=
  List.map_congr_left fun k hk => (getD_signals_stable u x (hS k hk)).symm

/-- Equal views agree at every signal of the set. -/
theorem stableVal_eq_of_view_eq {S : List ℕ} {u u' : BitString N.inputs}
    {x x' : BitString N.regs} (h : N.view S u x = N.view S u' x') {k : ℕ} (hk : k ∈ S) :
    N.stableVal u x k = N.stableVal u' x' k := by
  unfold view at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  have := congrArg (·[i]?) h
  simpa [hi] using this

/-- **A probe observes a projection of the view**: if every signal of `T` is in `S`, the view of `T`
is read off the view of `S`. -/
theorem view_eq_proj {S T : List ℕ} (hT : ∀ k ∈ T, k ∈ S) (u : BitString N.inputs)
    (x : BitString N.regs) :
    N.view T u x = T.map fun k => (N.view S u x).getD (S.idxOf k) false := by
  unfold view
  refine List.map_congr_left fun k hk => ?_
  have hlt : S.idxOf k < (S.map (N.stableVal u x)).length := by
    simpa using List.idxOf_lt_length_of_mem (hT k hk)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_idxOf]

/-- **A view filled in**: if every signal of `T` is in `S` or has the value `g k`, the view of `T`
is read off the view of `S` and `g`. -/
theorem view_eq_fill {S T : List ℕ} {u : BitString N.inputs} {x : BitString N.regs}
    {g : ℕ → Bool} (h : ∀ k ∈ T, k ∈ S ∨ N.stableVal u x k = g k) :
    N.view T u x =
      T.map fun k => if k ∈ S then (N.view S u x).getD (S.idxOf k) false else g k := by
  unfold view
  refine List.map_congr_left fun k hk => ?_
  split_ifs with hS
  · have hlt : S.idxOf k < (S.map (N.stableVal u x)).length := by
      simpa using List.idxOf_lt_length_of_mem hS
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_map, List.getElem_idxOf]
  · exact (h k hk).resolve_left hS

/-- **The observed signal is determined by the view**: if the probe set of signal `j` lies in `S`,
two cycles with the same view of `S` give signal `j` the same value. -/
theorem getD_signals_eq_of_view_eq {P : ℕ} (hP : N.supportCheck P = true) {S : List ℕ} {j : ℕ}
    (hS : ∀ k ∈ N.probeSet P j, k ∈ S) {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (h : N.view S u x = N.view S u' x') :
    (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  have hmem : ∀ k, (N.support P j).testBit k → k < N.inputs + N.regs →
      N.stableVal u x k = N.stableVal u' x' k := fun k hk hlt =>
    stableVal_eq_of_view_eq h (hS k (by simp [probeSet, hk, hlt]))
  refine getD_signals_eq_of_supportCheck hP (fun i hi => ?_) fun i hi => ?_
  · have := hmem i hi (by have := i.isLt; omega)
    rwa [stableVal_input, stableVal_input] at this
  · have := hmem _ hi (by have := i.isLt; omega)
    rwa [stableVal_reg, stableVal_reg] at this

/-- **The observed transition is determined by the view**: if the probe set of flip-flop `r` lies
in `S`, two cycles with the same view of `S` give the flip-flop the same output and the same next
value. -/
theorem step_eq_of_view_eq {P : ℕ} (hP : N.supportCheck P = true) {S : List ℕ}
    {r : Fin N.regs} (hS : ∀ k ∈ N.flopProbeSet P r, k ∈ S) {u u' : BitString N.inputs}
    {x x' : BitString N.regs} (h : N.view S u x = N.view S u' x') :
    x r = x' r ∧ N.step u x r = N.step u' x' r := by
  refine ⟨?_, getD_signals_eq_of_view_eq hP (fun k hk => hS k (List.mem_cons_of_mem _ hk)) h⟩
  have := stableVal_eq_of_view_eq h (hS _ List.mem_cons_self)
  rwa [stableVal_reg, stableVal_reg] at this

/-! ### Laws -/

open Cslib.Probability

/-- **Strong implies standard**: if the strong view of `S` has a secret-independent law, so has its
view in each of the two cycles. -/
theorem std_of_strong {σ R : Type*} [Fintype R] {S : List ℕ}
    {c₀ c₁ : σ → R → BitString N.inputs × BitString N.regs}
    (h : LawIndep fun s r => N.strongView S (c₀ s r).1 (c₀ s r).2 (c₁ s r).1 (c₁ s r).2) :
    (LawIndep fun s r => N.view S (c₀ s r).1 (c₀ s r).2) ∧
      LawIndep fun s r => N.view S (c₁ s r).1 (c₁ s r).2 :=
  ⟨h.map Prod.fst, h.map Prod.snd⟩

/-- **Every strong probe inside `S`**: if the strong view of `S` has a secret-independent law, so
has the strong view of every set `T` of stable signals in `S` (a probe set, for instance). -/
theorem strong_probe {σ R : Type*} [Fintype R] {S T : List ℕ} (hT : ∀ k ∈ T, k ∈ S)
    {c₀ c₁ : σ → R → BitString N.inputs × BitString N.regs}
    (h : LawIndep fun s r => N.strongView S (c₀ s r).1 (c₀ s r).2 (c₁ s r).1 (c₁ s r).2) :
    LawIndep fun s r => N.strongView T (c₀ s r).1 (c₀ s r).2 (c₁ s r).1 (c₁ s r).2 := by
  have := h.map fun p : List Bool × List Bool =>
    (T.map fun k => p.1.getD (S.idxOf k) false, T.map fun k => p.2.getD (S.idxOf k) false)
  simpa only [strongView, ← view_eq_proj hT] using this

/-- **Every standard probe inside `S`**, in either cycle of a strong view with a secret-independent
law. -/
theorem std_probe {σ R : Type*} [Fintype R] {S T : List ℕ} (hT : ∀ k ∈ T, k ∈ S)
    {c₀ c₁ : σ → R → BitString N.inputs × BitString N.regs}
    (h : LawIndep fun s r => N.strongView S (c₀ s r).1 (c₀ s r).2 (c₁ s r).1 (c₁ s r).2) :
    (LawIndep fun s r => N.view T (c₀ s r).1 (c₀ s r).2) ∧
      LawIndep fun s r => N.view T (c₁ s r).1 (c₁ s r).2 :=
  std_of_strong (strong_probe hT h)

/-- **The selection of two views** of the signals `S`: at each signal `s` of `S`, the value from `a`
if `p s`, from `b` otherwise. -/
def sel (p : ℕ → Bool) (S : List ℕ) (a b : List Bool) : List Bool :=
  List.zipWith (fun s ab => if p s then ab.1 else ab.2) S (a.zip b)

/-- **A view drawn from two cycles**: if every signal of `S` has, in the cycle `(u, x)`, its value
in the cycle `(u₁, x₁)` when `p` holds and in `(u₀, x₀)` otherwise, the view of `S` is the selection
of the two cycles' views. -/
theorem view_eq_sel (p : ℕ → Bool) {S : List ℕ} {u u₀ u₁ : BitString N.inputs}
    {x x₀ x₁ : BitString N.regs}
    (h : ∀ s ∈ S, N.stableVal u x s = if p s then N.stableVal u₁ x₁ s else N.stableVal u₀ x₀ s) :
    N.view S u x = sel p S (N.view S u₁ x₁) (N.view S u₀ x₀) := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    simp only [view, List.map_cons, sel, List.zip_cons_cons, List.zipWith_cons_cons] at ih ⊢
    rw [h s List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]


/-! Clients: a two-share `XOR`. -/

/-- The shares `r` (signal `0`) and `s ⊕ r` (signal `1`) of a secret bit `s`, no flip-flops, and
the gate `g = r ⊕ (s ⊕ r)` (signal `2`), which recombines them. -/
private def shareXor : Netlist := ⟨2, [], [(.xor, [0, 1])]⟩

/-- The inputs of `shareXor` for the secret `s` and the mask `r`. -/
private def shareInputs (s r : Bool) : BitString shareXor.inputs := ![r, xor s r]

/-- A share is a one-time pad: its law does not depend on the secret. -/
private example : LawIndep fun (s r : Bool) => xor s r := by
  intro s s' a
  revert s s' a
  decide

/-- The view of one share has a secret-independent law. -/
private example (x : BitString shareXor.regs) :
    LawIndep fun (s r : Bool) => shareXor.view [1] (shareInputs s r) x := by
  have h : (fun (s r : Bool) => shareXor.view [1] (shareInputs s r) x) =
      fun s r => [xor s r] := by
    funext s r
    simp [view, stableVal, shareInputs, shareXor]
  rw [h]
  have hx : LawIndep fun (s r : Bool) => xor s r := by
    intro s s' a
    revert s s' a
    decide
  exact hx.map fun b => [b]

/-- Two independently masked secrets, one share of each: the pair of views has a
secret-independent law. -/
private example (x : BitString shareXor.regs) :
    LawIndep fun (s : Bool × Bool) (r : Bool × Bool) =>
      (shareXor.view [1] (shareInputs s.1 r.1) x, shareXor.view [0] (shareInputs s.2 r.2) x) := by
  have h₁ : LawIndep fun (s r : Bool) => shareXor.view [1] (shareInputs s r) x := by
    have h : (fun (s r : Bool) => shareXor.view [1] (shareInputs s r) x) =
        fun s r => [xor s r] := by
      funext s r
      simp [view, stableVal, shareInputs, shareXor]
    rw [h]
    exact (show LawIndep fun (s r : Bool) => xor s r by
      intro s s' a; revert s s' a; decide).map fun b => [b]
  have h₂ : LawIndep fun (s r : Bool) => shareXor.view [0] (shareInputs s r) x := by
    intro s s' a
    rfl
  exact h₁.prod h₂

end Cslib.Digital.Netlist
