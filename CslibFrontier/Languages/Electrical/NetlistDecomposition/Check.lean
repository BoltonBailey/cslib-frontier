/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.IsSortedLT
public import CslibFrontier.Foundations.Data.List.SortBy
public import CslibFrontier.Languages.Electrical.NetlistJoin
public import CslibFrontier.Languages.Electrical.NetlistText

/-!
# Netlist decomposition data types, executable checker, and restrictions

This module defines decompositions of a flat parsed netlist (`Cslib.Electrical.Text.ParsedNetlist`)
into local parts (`Cslib.Electrical.Text.DecompositionPart`,
`Cslib.Electrical.Text.ProbeAssignment`, `Cslib.Electrical.Text.Decomposition`), together with the
executable validation checker (`Cslib.Electrical.Text.Decomposition.validate`,
`Cslib.Electrical.Text.Decomposition.check`) and trajectory restriction maps
(`Cslib.Electrical.Text.Decomposition.part`, `Cslib.Electrical.Text.Decomposition.restrictPot`,
`Cslib.Electrical.Text.Decomposition.restrictCur`).

## Main definitions

* `Cslib.Electrical.Text.DecompositionPart`, `Cslib.Electrical.Text.ProbeAssignment`,
  `Cslib.Electrical.Text.Decomposition`: decomposition data types.
* `Cslib.Electrical.Text.Decomposition.validate`, `Cslib.Electrical.Text.Decomposition.check`:
  executable checker for part shapes, branch partition, shared ports, and probe assignments.
* `Cslib.Electrical.Text.Decomposition.part`, `Cslib.Electrical.Text.Decomposition.restrictPot`,
  `Cslib.Electrical.Text.Decomposition.restrictCur`: restrictions of global potentials and
  branch currents to individual parts.

## Main results

* `Cslib.Electrical.Text.Decomposition.validate.Indexed.node_ofPart`: indexed tree node lookup
  agrees with `Cslib.Electrical.Part.node`.
* `Cslib.Electrical.Text.Decomposition.validate.Indexed.probeCheck_ofPart`: indexed tree probe
  check agrees with `Cslib.Electrical.Text.Probe.check`.
* `Cslib.Electrical.Text.Decomposition.validate.branchEntries_eq`: `branchEntries` rewritten using
  `Cslib.Electrical.Part.node` and `Cslib.Electrical.Part.input`.
-/

public section

namespace Cslib.Electrical.Text

/-- A part of a decomposition: a `Cslib.Electrical.Part` and the position in the decomposed
netlist of the branch that each local branch renames to. -/
structure DecompositionPart extends Part where
  /-- The global position of each local branch, in order. -/
  branchMap : List ℕ

/-- The assignment of a probe of the decomposed netlist to a part: the part's position and the
local probe that renames to the probe. -/
structure ProbeAssignment where
  /-- The position of the part in `Decomposition.parts`. -/
  part : ℕ
  /-- The local probe, in the part's names. -/
  probe : Probe

/-- **A decomposition** of a netlist into parts: the parts, and one probe assignment per probe of
the netlist, in order. -/
structure Decomposition where
  /-- The parts. -/
  parts : List DecompositionPart
  /-- The assignment of each probe of the netlist to a part. -/
  probes : List ProbeAssignment

namespace Decomposition

/-! ### The checks

The helpers of `validate` are in the namespace `Decomposition.validate`. They are public only so
that the kernel can evaluate `validate` in importing modules. -/

namespace validate

open Cslib.ForMathlib.List (isSortedLT)

/-- The text of a natural number. -/
@[expose] def numName (k : ℕ) : String := String.ofList (Nat.toDecimal k)

/-- The name of global node `g` of `N`. -/
@[expose] def nodeName (N : ParsedNetlist) (g : ℕ) : String :=
  if g = 0 then "0" else String.ofList (N.nodeNames.getD (g - 1) [])

/-- The name of the branch of `N` at position `j`. -/
@[expose] def branchName (N : ParsedNetlist) (j : ℕ) : String :=
  String.ofList (N.branchNames.getD j [])

/-- A part with its node, input and branch maps as trees (`List.IndexTree`), which the checks
read in a logarithmic number of steps. -/
structure Indexed where
  /-- The part. -/
  part : DecompositionPart
  /-- The node map. -/
  nodes : List.IndexTree ℕ
  /-- The input map. -/
  inputs : List.IndexTree ℕ
  /-- The branch map. -/
  branches : List.IndexTree ℕ

/-- The part with the trees of its maps. -/
@[expose] def Indexed.ofPart (P : DecompositionPart) : Indexed :=
  ⟨P, .ofList P.nodeMap, .ofList P.inputMap, .ofList P.branchMap⟩

/-- `Cslib.Electrical.Part.node`, read from the tree of the node map. -/
@[expose] def Indexed.node (x : Indexed) (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ k ≤ x.part.netlist.nodes then (x.nodes.get? (k - 1)).getD 0 else 0

/-- `Cslib.Electrical.Part.input`, read from the tree of the input map. -/
@[expose] def Indexed.input (x : Indexed) (o : Option ℕ) : Option ℕ :=
  o.bind fun k => if k < x.part.netlist.inputs then x.inputs.get? k else none

/-- `Cslib.Electrical.Probe.check` on the part's netlist, with the bound on a current probe's branch
read from the tree of the branch map, in a logarithmic number of steps: the branch map has one
entry per branch of a checked part. -/
@[expose] def Indexed.probeCheck (x : Indexed) : Probe → Bool
  | .voltage a b => a ≤ x.part.netlist.nodes && b ≤ x.part.netlist.nodes
  | .current l => (x.branches.get? l).isSome

/-- The indexed tree node lookup matches `Part.node`. -/
theorem Indexed.node_ofPart (P : DecompositionPart) :
    (Indexed.ofPart P).node = P.toPart.node := by
  funext k
  simp [Indexed.node, Indexed.ofPart, Part.node, List.getD_eq_getElem?_getD]

private theorem Indexed.input_ofPart (P : DecompositionPart) :
    (Indexed.ofPart P).input = P.toPart.input := by
  funext o
  simp [Indexed.input, Indexed.ofPart, Part.input]

/-- The indexed tree probe check matches `Probe.check` when the branch map has the right length. -/
theorem Indexed.probeCheck_ofPart {P : DecompositionPart}
    (h : P.branchMap.length = P.netlist.branches.length) (pr : Probe) :
    (Indexed.ofPart P).probeCheck pr = pr.check P.netlist := by
  cases pr with
  | voltage => rfl
  | current l =>
    rw [Indexed.probeCheck, Indexed.ofPart, Probe.check, List.IndexTree.get?_ofList,
      Bool.eq_iff_iff, isSome_getElem?, decide_eq_true_eq, h]

/-- The shape and renaming checks of the part at position `p`, or the first failure. -/
@[expose] def checkPart (N : ParsedNetlist) (P : DecompositionPart) (p : ℕ) : Option String :=
  let msg := fun s => some ("part " ++ numName p ++ ": " ++ s)
  if P.nodeMap.length ≠ P.netlist.nodes then msg "node map of the wrong length"
  else if P.inputMap.length ≠ P.netlist.inputs then msg "input map of the wrong length"
  else if P.branchMap.length ≠ P.netlist.branches.length then msg "branch map of the wrong length"
  else if !P.netlist.check then
    msg "a branch refers to a missing local node or input, or has a nonpositive value"
  else if !P.terminals.all (fun k => k != 0 && k ≤ P.netlist.nodes) then
    msg "terminal out of range"
  else if !P.nodeMap.all (fun g => g != 0 && g ≤ N.netlist.nodes) then
    msg "node map sends a node to the ground or out of range"
  else if !P.inputMap.all (· < N.netlist.inputs) then
    msg "input map sends a port out of range"
  else if !isSortedLT (List.sortBy (fun a b => decide (a ≤ b)) P.nodeMap) then
    msg "node map is not injective"
  else none

/-- The checks of the parts from position `p` on, or the first failure. -/
@[expose] def checkParts (N : ParsedNetlist) : ℕ → List DecompositionPart → Option String
  | _, [] => none
  | p, P :: Ps => (checkPart N P p).or (checkParts N (p + 1) Ps)

/-- The renamed branches of the parts, each with its global position. -/
@[expose] def branchEntries (D : Decomposition) : List (ℕ × Branch) :=
  D.parts.flatMap fun P =>
    let x := Indexed.ofPart P
    P.branchMap.zip (P.netlist.branches.map (Branch.rename x.node x.input))

/-- `branchEntries` expressed directly using `Part.node` and `Part.input`. -/
theorem branchEntries_eq (D : Decomposition) : branchEntries D =
    D.parts.flatMap fun P =>
      P.branchMap.zip (P.netlist.branches.map (Branch.rename P.toPart.node P.toPart.input)) := by
  simp only [branchEntries, Indexed.node_ofPart, Indexed.input_ofPart]

/-- Comparing the renamed branches, sorted by global position, with the branches of `N` from
position `j` on. -/
@[expose] def scanBranches (N : ParsedNetlist) :
    ℕ → List (ℕ × Branch) → List Branch → Option String
  | _, [], [] => none
  | j, [], _ :: _ => some ("missing branch " ++ branchName N j)
  | j, e :: es, bs =>
    if e.1 < j then some ("duplicated branch " ++ branchName N e.1)
    else if j < e.1 then some ("missing branch " ++ branchName N j)
    else match bs with
      | [] => some ("branch position out of range: " ++ numName e.1)
      | b :: bs =>
        if e.2 = b then scanBranches N (j + 1) es bs
        else some ("renamed branch differs from the netlist: " ++ branchName N j)

/-- The partition check. -/
@[expose] def checkBranches (N : ParsedNetlist) (D : Decomposition) : Option String :=
  scanBranches N 0 (List.sortBy (fun a b => decide (a.1 ≤ b.1)) (branchEntries D))
    N.netlist.branches

/-- A use of a global node by a part: the global node, the part's position, the local node and
whether it is a terminal of the part. -/
structure NodeUse where
  /-- The global node. -/
  global : ℕ
  /-- The position of the part. -/
  part : ℕ
  /-- The local node. -/
  node : ℕ
  /-- Whether the local node is a terminal of the part. -/
  terminal : Bool
  deriving @[expose] DecidableEq

/-- The uses of the global nodes `gs` by the local nodes `k, k + 1, …` of the part at position
`p`, with the part's terminals `ts` in increasing order: the terminals below `k` are dropped as
`k` grows, so the flags cost one pass over `ts`. -/
@[expose] def usesFrom (p : ℕ) : List ℕ → ℕ → List ℕ → List NodeUse
  | _, _, [] => []
  | ts, k, g :: gs =>
    let ts' := ts.dropWhile fun t => decide (t < k)
    ⟨g, p, k, ts'.head? == some k⟩ :: usesFrom p ts' (k + 1) gs

/-- The uses of global nodes by the local nodes `1, …, nodes` of the parts, read along the node
maps. -/
@[expose] def nodeUses (D : Decomposition) : List NodeUse :=
  D.parts.zipIdx.flatMap fun x =>
    usesFrom x.2 (List.sortBy (fun a b => decide (a ≤ b)) x.1.terminals) 1 x.1.nodeMap

/-- The scan of the node uses sorted by global node: neighbours are in order, and neighbours with
the same global node are terminals. -/
@[expose] def scanPorts (N : ParsedNetlist) : List NodeUse → Option String
  | a :: b :: l =>
    if b.global < a.global then some "node uses out of order"
    else if a.global = b.global then
      if !a.terminal && !b.terminal then
        some ("non-terminal node used by two parts: " ++ nodeName N a.global)
      else if !a.terminal then
        some ("shared node " ++ nodeName N a.global ++ " is not a terminal of part " ++
          numName a.part)
      else if !b.terminal then
        some ("shared node " ++ nodeName N a.global ++ " is not a terminal of part " ++
          numName b.part)
      else scanPorts N (b :: l)
    else scanPorts N (b :: l)
  | _ => none

/-- The port check. -/
@[expose] def checkPorts (N : ParsedNetlist) (D : Decomposition) : Option String :=
  scanPorts N (List.sortBy (fun a b => decide (a.global ≤ b.global)) (nodeUses D))

/-- The probe of a part renamed into global names: its nodes by the node map, its branch by the
branch map. -/
@[expose] def renameProbe (x : Indexed) : Probe → Probe
  | .voltage a b => .voltage (x.node a) (x.node b)
  | .current l => .current ((x.branches.get? l).getD 0)

/-- The probe check, from probe `j` on, with the parts in a tree. -/
@[expose] def scanProbes (parts : List.IndexTree Indexed) : ℕ → List ProbeAssignment →
    List Probe → Option String
  | _, [], [] => none
  | j, a :: as, q :: qs =>
    match parts.get? a.part with
    | none => some ("probe " ++ numName j ++ ": no part " ++ numName a.part)
    | some x =>
      if x.probeCheck a.probe && renameProbe x a.probe == q then
        scanProbes parts (j + 1) as qs
      else some ("probe " ++ numName j ++ " is not in part " ++ numName a.part)
  | _, _, _ => some "one probe assignment per probe is needed"

end validate

open validate in
/-- **The decomposition checker, with messages**: `none` if `D` is accepted for `N`, and otherwise
the first failure, checking the parts' shapes and renamings, the partition of the branches, the
ports and the probes in this order. -/
@[expose] def validate (N : ParsedNetlist) (D : Decomposition) : Option String :=
  (checkParts N 0 D.parts).or <| (checkBranches N D).or <| (checkPorts N D).or <|
    scanProbes (.ofList (D.parts.map Indexed.ofPart)) 0 D.probes N.probes

/-- **The decomposition checker**: whether `validate` accepts `D` for `N`. -/
@[expose] def check (N : ParsedNetlist) (D : Decomposition) : Bool := (validate N D).isNone

/-! ### Restrictions of global trajectories to the parts -/

/-- The part at position `p`. -/
@[expose] def part (D : Decomposition) (p : Fin D.parts.length) : Part := (D.parts.get p).toPart

/-- The potentials of part `p`: the global potentials `Φ` at the images of its nodes. The
potentials are real (DC and time-domain semantics) or complex phasors. -/
@[expose] noncomputable def restrictPot (D : Decomposition) {α : Type*} [Zero α] {n : ℕ}
    (Φ : ℝ → Fin n → α) (p : Fin D.parts.length) (t : ℝ) (k : Fin (D.part p).netlist.nodes) : α :=
  potential (Φ t) ((D.part p).node ((k : ℕ) + 1))

/-- The branch currents of part `p`: the global currents `I` at the positions given by its branch
map (`0` beyond the global branches, which a checked decomposition excludes). The currents are real
or complex phasors. -/
@[expose] noncomputable def restrictCur (D : Decomposition) {α : Type*} [Zero α] {nb : ℕ}
    (I : ℝ → Fin nb → α) (p : Fin D.parts.length) (t : ℝ)
    (l : Fin (D.part p).netlist.branches.length) : α :=
  if h : (D.parts.get p).branchMap.getD l 0 < nb then I t ⟨_, h⟩ else 0

end Decomposition

end Cslib.Electrical.Text
