/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistDecomposition.Facts

/-!
# Decompositions of a flat netlist into parts, and their checker

A **decomposition** (`Cslib.Electrical.Text.Decomposition`) of a netlist `N` read from text
(`Cslib.Electrical.Text.ParsedNetlist`) splits its branches among parts. Each part
(`Cslib.Electrical.Text.DecompositionPart`) is a `Cslib.Electrical.Part`, that is a netlist in
local names with an ordered list of terminals, a local-to-global node map and an input map, together
with a **branch map** sending each local branch to the position of a branch of `N`. Each probe of
`N` is assigned to a part, with the local probe that it renames to. The decomposition is
untrusted data, for instance from a partitioner; `Cslib.Electrical.Text.Decomposition.check N D`
checks it against `N`:

* **Shapes and renaming.** Each part's node, input and branch maps have one entry per local node,
  input port and branch; each part is well-formed (`Cslib.Electrical.Netlist.check`: its branches
  refer to local nodes `0, …, nodes` and existing local inputs, including the control nodes of
  `E` and `G`); its terminals are local nodes `1, …, nodes`; its node map sends every local node
  to a global node `1, …, N.nodes` (so `0` is sent to `0` and nothing else is), and is injective;
  its input map sends every port to an input of `N`. So no out-of-range local reference is
  silently renamed to the ground or to no input. Element values and kinds are carried unchanged
  by `Cslib.Electrical.Branch.rename`, which renames the terminals, the control nodes of `E` and
  `G` and the input ports.
* **Partition.** The renamed branches of the parts, at the positions given by the branch maps,
  are exactly the branches of `N`: each branch of `N` is the renaming of exactly one local
  branch.
* **Ports.** Every global node that is the image of nodes of two parts (or of two nodes of one
  part) is the image of a terminal in each of them; equivalently, the image of a non-terminal
  local node is the image of no other local node of any part.
* **Probes.** Each probe of `N` is the renaming of a well-formed probe of the part it is assigned
  to; in particular that part contains the probed nodes or branch.

A rejected decomposition is reported with a message: `Cslib.Electrical.Text.Decomposition.validate`
returns the first failure.

**Cost.** The partition and port checks sort, by the merge sort `List.sortBy` that the kernel
evaluates, the list of renamed branches by global position and the list of node uses by global
node, and then scan the sorted lists once; the injectivity check sorts each node map. The node
uses are read along the node maps, with each part's terminals sorted once and consumed in order.
Renaming reads the node and input maps, and the probe check reads the list of parts and the
branch maps (also for the bound on the branch of a current probe), through balanced trees
(`List.IndexTree`) built once, with a logarithmic number of steps per read. Each stage also walks
the list of parts, and the shape checks walk each part's maps and terminals. So the size that
the cost depends on is `s`, the number of parts plus the number of probes plus, summed over the
parts, the lengths of the node, input and branch maps and of the terminal lists. On an accepted
decomposition these lengths are the numbers of local nodes, input ports and branches of each
part, and the branch maps together have one entry per branch of `N`. Parts and input ports count
even when they contribute no branch or node: appending parts with no nodes, branches or terminals
to an accepted decomposition keeps it accepted and adds work to every stage, and so does a long
input map that no branch reads. On an accepted decomposition, `validate` takes `O(s log s)`
structural operations: steps over list and tree constructors, and comparisons and arithmetic on
natural numbers, each counted as one operation. To these add a positivity test of each local
resistance, capacitance and inductance (`Cslib.Electrical.Netlist.check`) and one comparison of
each renamed branch with the branch of `N`, both on rationals. A rejection stops at the first
failure, and then also builds its message, reading names of `N` by position.

This counts operations; it is not a bound on the kernel's running time. The kernel computes on
natural-number literals in binary, so an arithmetic step or comparison costs time growing with
the length of the numbers, and the time of a rational comparison depends on its numerals. The
count also takes each tree as built once, which in the kernel depends on its caching of
reductions, not on these definitions.

Only the fact that the sort returns a permutation of its input is used in the proofs: the scans
check the order they rely on themselves, so a wrong order can only cause a rejection.

**The exact-join theorem.** If `D.check N = true`, then the Kirchhoff trajectories of `N` are
exactly the joins of the parts (`Cslib.Electrical.IsJoinOn`), with the part trajectories the
restrictions of the global ones:

* `Cslib.Electrical.Text.Decomposition.isTrajectoryOn_iff_isJoinOn`: `(Φ, I)` is a trajectory of
  `N` if and only if the restrictions `(D.restrictPot Φ, D.restrictCur I)` form a join with
  global potentials `Φ`;
* `Cslib.Electrical.Text.Decomposition.isJoinOn_iff`: every join of the parts with global
  potentials `Φ` is the restriction of a trajectory `(Φ, I)` of `N`, and the restriction of
  currents is injective (`Cslib.Electrical.Text.Decomposition.restrictCur_injective`), so
  `I ↦ D.restrictCur I` is a bijection from the trajectories of `N` with potentials `Φ` to the
  joins with global potentials `Φ`;
* `Cslib.Electrical.Text.Decomposition.eval_probe`: each probe of `N` reads the same value as
  its local probe on the restriction to its part.

Each part's semantics is open at its terminals (`Cslib.Electrical.Netlist.IsOpenTrajectoryOn`),
its inputs are the global inputs at the images of its input ports, and node `0` is the shared
ground. The check involves no numbers beyond the equality of element values, and no certificate
of the parts: any well-posedness or stability of the parts or of their interconnection is a
separate matter.

## Main definitions

* `Cslib.Electrical.Text.DecompositionPart`, `Cslib.Electrical.Text.ProbeAssignment`,
  `Cslib.Electrical.Text.Decomposition`.
* `Cslib.Electrical.Text.Decomposition.validate`, `Cslib.Electrical.Text.Decomposition.check`.
* `Cslib.Electrical.Text.Decomposition.restrictPot`,
  `Cslib.Electrical.Text.Decomposition.restrictCur`.

## Main results

* `Cslib.Electrical.Text.Decomposition.isTrajectoryOn_iff_isJoinOn`.
* `Cslib.Electrical.Text.Decomposition.isJoinOn_iff`.
* `Cslib.Electrical.Text.Decomposition.restrictCur_injective`.
* `Cslib.Electrical.Text.Decomposition.eval_probe`.
* `Cslib.Electrical.Text.Decomposition.nodup_nodeMap_of_check`,
  `Cslib.Electrical.Text.Decomposition.netlist_check_of_check`,
  `Cslib.Electrical.Text.Decomposition.check_netlist_of_check`.
* The steps of the exact-join theorem, for joins with injected currents:
  `Cslib.Electrical.Text.Decomposition.terminalCurrent_eq_sum`,
  `Cslib.Electrical.Text.Decomposition.forall_law_iff`,
  `Cslib.Electrical.Text.Decomposition.restrictCur_surjective`,
  `Cslib.Electrical.Text.Decomposition.node_ne_zero_of_check`,
  `Cslib.Electrical.Text.Decomposition.node_ne_of_not_mem_terminals`,
  `Cslib.Electrical.Text.Decomposition.node_le_of_check`,
  `Cslib.Electrical.Text.Decomposition.terminal_range_of_check`.
-/

public section

open Finset

namespace Cslib.Electrical.Text.Decomposition

/-! ### The exact-join theorem -/

section Soundness

open validate

variable {N : ParsedNetlist} {D : Decomposition}
variable {u : ℝ → Fin N.netlist.inputs → ℝ} {Φ : ℝ → Fin N.netlist.nodes → ℝ} {s : Set ℝ}

/-- **A checked decomposition is a join (restriction form).** If `D.check N = true`, then node
potentials `Φ` and branch currents `I` form a Kirchhoff trajectory of `N` exactly when their
restrictions to the parts form a join of the parts at their terminals, with global potentials
`Φ`. -/
theorem isTrajectoryOn_iff_isJoinOn (h : D.check N = true)
    {I : ℝ → Fin N.netlist.branches.length → ℝ} :
    N.netlist.IsTrajectoryOn u Φ I s ↔
      IsJoinOn D.part N.netlist.nodes u Φ (D.restrictPot Φ) (D.restrictCur I) s := by
  have hF := facts h
  constructor
  · intro hN
    have hkcl : ∀ t ∈ s, ∀ p (k : Fin (D.part p).netlist.nodes),
        (k : ℕ) + 1 ∉ (D.part p).terminals →
        (D.part p).netlist.terminalCurrent (D.restrictCur I p t) ((k : ℕ) + 1) = 0 := by
      intro t ht p k hk
      obtain ⟨h0, hn⟩ := hF.node_range p k
      have hk0 := hN.kcl t ht ⟨(D.part p).node ((k : ℕ) + 1) - 1, by omega⟩
      have e : (((D.part p).node ((k : ℕ) + 1) - 1 : ℕ) + 1) = (D.part p).node ((k : ℕ) + 1) :=
        by omega
      rw [hF.kcl_sum] at hk0
      simp only [e] at hk0
      rw [sum_eq_single p] at hk0
      · rwa [sum_eq_single_of_mem k (by simp)] at hk0
        intro k' hk' hne
        exact absurd (mem_filter.1 hk').2 (hF.port hk fun h => hne (Fin.ext h.2.symm))
      · intro q _ hq
        refine sum_eq_zero fun k' hk' => absurd (mem_filter.1 hk').2 (hF.port hk ?_)
        exact fun h => hq h.1.symm
      · simp
    have hpart : ∀ p, (D.part p).netlist.IsOpenTrajectoryOn (D.part p).terminals
        ((D.part p).inputSignal u) (D.restrictPot Φ p) (D.restrictCur I p) s :=
      fun p => ⟨fun t ht k hk => hkcl t ht p k hk,
        fun t ht l => (hF.law_iff I s t p l).1 (hN.law t ht _)⟩
    refine ⟨hpart, fun _ _ _ => rfl, fun t ht g => ?_⟩
    have := hN.kcl t ht g
    rw [hF.kcl_sum] at this
    rw [← this]
    exact sum_congr rfl fun p _ => ((hpart p).sum_terminalCurrent_filter ht _).symm
  · intro hJ
    refine ⟨fun t ht g => ?_, fun t ht j => ?_⟩
    · rw [hF.kcl_sum, ← hJ.kcl t ht g]
      exact sum_congr rfl fun p _ => (hJ.part p).sum_terminalCurrent_filter ht _
    · obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
      rw [hF.equiv_apply]
      exact (hF.law_iff I s t p l).2 ((hJ.part p).law t ht l)

/-- **The restriction of currents is injective** for a checked decomposition: every branch of
the netlist is a branch of some part. -/
theorem restrictCur_injective (h : D.check N = true) {α : Type*} [Zero α] :
    Function.Injective (D.restrictCur (α := α) (nb := N.netlist.branches.length)) := by
  have hF := facts h
  intro I J hIJ
  funext t j
  obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
  have := congrFun (congrFun (congrFun hIJ p) t) l
  rw [hF.equiv_apply]
  rwa [hF.restrictCur_eq, hF.restrictCur_eq] at this

/-- **A checked decomposition is a join (exact form).** If `D.check N = true`, then the joins of
the parts at their terminals with global potentials `Φ` are exactly the restrictions of the
Kirchhoff trajectories of `N` with potentials `Φ`. With `restrictCur_injective`, the restriction
is a bijection between the two. -/
theorem isJoinOn_iff (h : D.check N = true)
    {φ : ∀ p, ℝ → Fin (D.part p).netlist.nodes → ℝ}
    {i : ∀ p, ℝ → Fin (D.part p).netlist.branches.length → ℝ} :
    IsJoinOn D.part N.netlist.nodes u Φ φ i s ↔
      ∃ I, N.netlist.IsTrajectoryOn u Φ I s ∧ φ = D.restrictPot Φ ∧ i = D.restrictCur I := by
  have hF := facts h
  constructor
  · intro hJ
    have hφ : φ = D.restrictPot Φ := funext fun p => funext fun t => funext fun k =>
      hJ.potential_eq p t k
    have hi : i = D.restrictCur (fun t j => i (hF.equiv.symm j).1 t (hF.equiv.symm j).2) := by
      funext p t l
      rw [hF.restrictCur_eq, ← hF.equiv_apply ⟨p, l⟩, hF.equiv.symm_apply_apply]
    refine ⟨_, (isTrajectoryOn_iff_isJoinOn h).2 ?_, hφ, hi⟩
    rwa [← hφ, ← hi]
  · rintro ⟨I, hI, rfl, rfl⟩
    exact (isTrajectoryOn_iff_isJoinOn h).1 hI

/-- **Probes are read in their parts.** If `D.check N = true`, each probe `q` of `N`, with its
assignment `a`, reads on a global trajectory the value that the local probe `a.probe` reads on
the restriction to part `a.part`. -/
theorem eval_probe (h : D.check N = true) {a : ProbeAssignment} {q : Probe}
    (hq : (a, q) ∈ D.probes.zip N.probes) :
    ∃ hp : a.part < D.parts.length, ∀ (I : ℝ → Fin N.netlist.branches.length → ℝ) (t : ℝ),
      q.eval (Φ t) (I t) =
        a.probe.eval (D.restrictPot Φ ⟨a.part, hp⟩ t) (D.restrictCur I ⟨a.part, hp⟩ t) := by
  obtain ⟨P, hP, hc, rfl⟩ := (facts h).probes a q hq
  obtain ⟨hp, hPe⟩ := List.getElem?_eq_some_iff.1 hP
  refine ⟨hp, fun I t => ?_⟩
  have hpart : D.part ⟨a.part, hp⟩ = P.toPart := by simp [part, hPe]
  rcases a with ⟨r, x | l⟩
  · simp only [renameProbe, Probe.eval, Indexed.node_ofPart]
    have e := fun y => Part.potential_eq (D.part ⟨r, hp⟩) (φ := D.restrictPot Φ ⟨r, hp⟩ t)
      (Φ := Φ t) (fun _ => rfl) y
    rw [e, e, hpart]
  · simp only [Probe.check] at hc
    have hl : l < (D.part ⟨r, hp⟩).netlist.branches.length := by simpa [hpart] using hc
    simp only [renameProbe, Probe.eval, hl, restrictCur]
    simp [hPe, Indexed.ofPart, List.getD_eq_getElem?_getD]

/-! ### The pieces of the exact-join theorem

These are the steps of `isTrajectoryOn_iff_isJoinOn`, stated separately so that joins with
currents injected at the global nodes (the ports of `CslibFrontier.Languages.Electrical.PortWiring`)
can use them. -/

/-- **The current leaving a global node is the sum of the parts' terminal currents** at the
local nodes sent there, for a checked decomposition and any global branch currents `I`. -/
theorem terminalCurrent_eq_sum (h : D.check N = true) {K : Type*} [DivisionRing K] [CharZero K]
    (I : ℝ → Fin N.netlist.branches.length → K) (t : ℝ) (g : Fin N.netlist.nodes) :
    N.netlist.terminalCurrent (I t) ((g : ℕ) + 1) =
      ∑ p, ∑ k ∈ univ.filter (fun k : Fin (D.part p).netlist.nodes =>
          (D.part p).node ((k : ℕ) + 1) = (g : ℕ) + 1),
        (D.part p).netlist.terminalCurrent (D.restrictCur I p t) ((k : ℕ) + 1) :=
  (facts h).kcl_sum I t g

/-- **Element laws hold globally exactly when they hold in the parts**, for a checked
decomposition, with the parts' potentials and currents the restrictions of the global ones. -/
theorem forall_law_iff (h : D.check N = true) (I : ℝ → Fin N.netlist.branches.length → ℝ)
    (t : ℝ) :
    (∀ j, (N.netlist.branches.get j).elem.Law
        (fun τ => potential (Φ τ) (N.netlist.branches.get j).pos -
          potential (Φ τ) (N.netlist.branches.get j).neg) (fun τ => I τ j) Φ u s t) ↔
      ∀ p l, ((D.part p).netlist.branches.get l).elem.Law
        (fun τ => potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).pos -
          potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).neg)
        (fun τ => D.restrictCur I p τ l) (D.restrictPot Φ p) ((D.part p).inputSignal u) s t := by
  have hF := facts h
  refine ⟨fun hN p l => (hF.law_iff I s t p l).1 (hN _), fun hP j => ?_⟩
  obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
  rw [hF.equiv_apply]
  exact (hF.law_iff I s t p l).2 (hP p l)

/-- **Every family of part currents is a restriction** of global currents, for a checked
decomposition: with `restrictCur_injective`, `restrictCur` is a bijection. -/
theorem restrictCur_surjective (h : D.check N = true) {α : Type*} [Zero α] :
    Function.Surjective (D.restrictCur (α := α) (nb := N.netlist.branches.length)) := by
  have hF := facts h
  intro i
  refine ⟨fun t j => i (hF.equiv.symm j).1 t (hF.equiv.symm j).2, ?_⟩
  funext p t l
  rw [hF.restrictCur_eq, ← hF.equiv_apply ⟨p, l⟩, hF.equiv.symm_apply_apply]

/-- In a checked decomposition, every local node of a part is sent to a non-ground node of the
netlist. -/
theorem node_ne_zero_of_check (h : D.check N = true) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) :
    (D.part p).node ((k : ℕ) + 1) ≠ 0 ∧ (D.part p).node ((k : ℕ) + 1) ≤ N.netlist.nodes :=
  (facts h).node_range p k

/-- In a checked decomposition, a local node that is not a terminal shares its global node with
no other local node of any part. -/
theorem node_ne_of_not_mem_terminals (h : D.check N = true) {p q : Fin D.parts.length}
    {k : Fin (D.part p).netlist.nodes} {k' : Fin (D.part q).netlist.nodes}
    (hk : (k : ℕ) + 1 ∉ (D.part p).terminals) (hne : ¬ (p = q ∧ (k : ℕ) = k')) :
    (D.part q).node ((k' : ℕ) + 1) ≠ (D.part p).node ((k : ℕ) + 1) :=
  (facts h).port hk hne

/-- In a checked decomposition, every node of a part (local nodes out of range go to the ground)
is sent to a node of the netlist. -/
theorem node_le_of_check (h : D.check N = true) (p : Fin D.parts.length) (x : ℕ) :
    (D.part p).node x ≤ N.netlist.nodes := by
  by_cases hx : x ≠ 0 ∧ x ≤ (D.part p).netlist.nodes
  · have := (node_ne_zero_of_check h p ⟨x - 1, by omega⟩).2
    rwa [show x - 1 + 1 = x by omega] at this
  · unfold Part.node
    rw [ite_eq_right hx]
    exact Nat.zero_le _

/-- In a checked decomposition, the terminals of every part are local nodes other than the
ground. -/
theorem terminal_range_of_check (h : D.check N = true) (p : Fin D.parts.length) {k : ℕ}
    (hk : k ∈ (D.part p).terminals) : k ≠ 0 ∧ k ≤ (D.part p).netlist.nodes :=
  (facts h).terminals_range _ (List.get_mem _ _) k hk

private theorem input_all_of_check (h : D.check N = true) (p : Fin D.parts.length)
    (o : Option ℕ) : ((D.part p).input o).all (· < N.netlist.inputs) = true := by
  rcases o with _ | k
  · rfl
  · simp only [Part.input, Option.bind_some]
    split_ifs
    · cases hg : (D.part p).inputMap[k]? with
      | none => rfl
      | some g =>
        simpa using (netlist_check_of_check h (D.parts.get p) (List.get_mem _ _)).2 g
          (List.mem_of_getElem? hg)
    · rfl

private theorem check_rename (h : D.check N = true) (p : Fin D.parts.length) {e : Element}
    (he : e.check (D.part p).netlist.nodes (D.part p).netlist.inputs = true) :
    (e.rename (D.part p).node (D.part p).input).check N.netlist.nodes N.netlist.inputs = true := by
  have hi := input_all_of_check h p
  cases e <;> simp_all [Element.rename, Element.check, node_le_of_check h p]

/-- **The joined netlist of a checked decomposition is well-formed**: every branch is a renamed
branch of a well-formed part. -/
theorem check_netlist_of_check (h : D.check N = true) : N.netlist.check = true := by
  have hF := facts h
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro br hbr
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hbr
  obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
  rw [hF.equiv_apply, hF.get_glob]
  have hc := (netlist_check_of_check h (D.parts.get p) (List.get_mem _ _)).1
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨⟨node_le_of_check h p _, node_le_of_check h p _⟩,
    check_rename h p (hc _ (List.get_mem _ l)).2⟩

end Soundness

end Cslib.Electrical.Text.Decomposition
