/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutRun
import CslibFrontier.Foundations.Logic.Function.Iterate

/-!
# A step-by-step machine for gate descent in a circuit DAG

`Dag.gateDesc` finds gate `g` of a `Dag` node by recursion on the nodes. Each level renames the
argument wires returned by a child into its parent's numbering. `gateDescStep` performs the same
descent one step at a time, downwards only: each step moves to the child that holds the gate and
pushes the `OutCont` frame that renames the child's wires. A state (`GateDescState`) is a call on
gate `g` of node `i`, a target gate found under a stack of frames, or no gate.

At a balanced node, `balGateStep` halves the member interval. It stops at a gate of a single
member, or at a gate of the operator that joins the two halves, under a frame that renames the
operator's wires.

`gateDescBounded` reads the target gate with `gateLeafLookup` and renames each of its argument
wires by running the output-descent machine `outRun` on the frames, with a step budget.

## Main definitions

* `BalGateState`, `balGateStep`, `balGateRun`: interval halving at a balanced node.
* `GateDescState`, `gateDescStep`: the states and steps of gate descent.
* `gateLeafLookup`: the gate at the target of a descent.
* `gateDescBounded`: gate descent by the machines, with a step budget for each argument wire.

## Main results

* `gateDescBounded_eq`: in a `Dag` whose children precede their parents, with bounded wires and a
  valid cache, for a node `i` below the fuel and a budget of at least `dagOutSteps D i` steps,
  `gateDescBounded` returns `Dag.gateDesc`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Cslib.Algorithms.Lean Circuit

/-! ### The machines -/

/-- States of interval halving at a balanced node. -/
inductive BalGateState
  /-- Find gate `g` of the balanced code of members `[lo, lo + len)` with interval fuel `bf`,
  under the frames `ks`. -/
  | active (bf lo len g : ℕ) (ks : List OutCont)
  /-- Halving ended at gate `g` of member `t`, under the frames `ks`. -/
  | member (t g : ℕ) (ks : List OutCont)
  /-- Halving ended at gate `g` of the operator, under the frames `ks`. -/
  | op (g : ℕ) (ks : List OutCont)

/-- States of gate descent. -/
inductive GateDescState
  /-- Find gate `g` of node `i` with node fuel `fuel`, under the frames `ks`. -/
  | call (fuel i g : ℕ) (ks : List OutCont)
  /-- Descent ended at gate `gl` of member `sub` of node `il`, under the frames `ks`. At a node
  without members, `sub` is `0`. -/
  | found (il sub gl : ℕ) (ks : List OutCont)
  /-- There is no such gate, or the node fuel ran out. -/
  | missing

section Machine

variable {W S F : Type*} [DagCodeFamily F]

/-- The gate at the target of a gate descent: gate `g` of member `sub` of node `i` at a `pi` or
balanced node, and gate `g` of node `i` at a `leaf`, `gen`, `subst` or `propagate` node, whose
gates are read directly. A missing node, a `wire` node and a node that combines children
(`comp`, `append`, `replicate`, `parallel`) give `none`. -/
def gateLeafLookup (D : Dag W S F) (i sub g : ℕ) : Option (Op × List ℕ) :=
  match D.nodes[i]? with
  | none => none
  | some nd =>
    match nd with
    | .leaf _ cd => cd.1[g]?
    | .gen _ fam t => (DagCodeFamily.member fam t).1[g]?
    | .subst .. => ([(.const false, []), (.const true, [])] : List (Op × List ℕ))[g]?
    | .pi _ _ fam => (DagCodeFamily.member fam sub).1[g]?
    | .balanced _ _ _ _ fam => (DagCodeFamily.member fam sub).1[g]?
    | .propagate count =>
      if g = 0 then some (.const false, [])
      else if g < 1 + 2 * count then
        let j := (g - 1) / 2
        if (g - 1) % 2 = 0 then some (.and, [count + j, 2 * count + 2 * j])
        else some (.or, [j, 2 * count + 2 * j + 1])
      else none
    | .comp .. | .append .. | .replicate .. | .parallel .. | .wire .. => none

variable [DagCodeFamilySums F]

/-- One step of interval halving at the balanced node `balNode` on `n` inputs, with family `fam`,
an operator of `sop` gates and node fuel `f`. An interval of at most one member returns member
`lo`. Otherwise a gate of the left half continues there, a gate of the right half continues there
under the frame that shifts past the left half, and a gate of the operator returns under the
balanced frame. An interval without interval fuel and a finished state stay unchanged. -/
def balGateStep (n sop : ℕ) (fam : F) (f balNode : ℕ) : BalGateState → BalGateState
  | .active (bf + 1) lo len g ks =>
    if len ≤ 1 then .member lo g ks
    else
      let h := len / 2
      let sL := dagBalSize sop fam lo h
      let sR := dagBalSize sop fam (lo + h) (len - h)
      if g < sL + sR then
        if g < sL then .active bf lo h g ks
        else .active bf (lo + h) (len - h) (g - sL) (.shift n sL :: ks)
      else .op (g - (sL + sR)) (.bal f balNode bf lo len :: ks)
  | .active 0 lo len g ks => .active 0 lo len g ks
  | .member t g ks => .member t g ks
  | .op g ks => .op g ks

/-- Interval halving for `bf` steps from gate `g` of members `[lo, lo + len)` under the frames
`ks`. A run that has not finished is still active. -/
def balGateRun (n sop : ℕ) (fam : F) (f balNode bf lo len g : ℕ) (ks : List OutCont) :
    BalGateState :=
  (balGateStep n sop fam f balNode)^[bf] (.active bf lo len g ks)

/-- One step of gate descent on `D` with cached counts `K`. A call without node fuel, or on a
missing or `wire` node, finds no gate. A call on a `leaf`, `gen`, `subst` or `propagate` node finds
the gate there. A call on a `pi` node locates the member holding the gate and pushes the frame
that shifts its wires; past the last member it finds no gate. A call on a `comp`, `append`,
`replicate` or `parallel` node calls the child that holds the gate after pushing the frame that
renames the child's wires; past the last copy of a `replicate` node it finds no gate. A balanced
node without members calls its unit. Otherwise it runs interval halving, and finds a member's gate
or calls its operator. A finished state stays unchanged. -/
def gateDescStep (D : Dag W S F) (K : DagCache) : GateDescState → GateDescState
  | .call 0 _ _ _ => .missing
  | .call (f + 1) i g ks =>
    match D.nodes[i]? with
    | none => .missing
    | some (.leaf ..) => .found i 0 g ks
    | some (.gen ..) => .found i 0 g ks
    | some (.wire ..) => .missing
    | some (.subst ..) => .found i 0 g ks
    | some (.propagate ..) => .found i 0 g ks
    | some (.pi n k fam) =>
      if g < memberSizeSum fam k then
        let t := locateBlock (memberSizeSum fam) k g
        .found i t (g - memberSizeSum fam t) (.shift n (memberSizeSum fam t) :: ks)
      else .missing
    | some (.comp n d c) =>
      if g < K.size c then .call f c g ks
      else .call f d (g - K.size c) (.compC f c n (K.size c) (K.outputCount c) :: ks)
    | some (.append n c d) =>
      if g < K.size c then .call f c g ks
      else .call f d (g - K.size c) (.shift n (K.size c) :: ks)
    | some (.replicate n k c) =>
      if 0 < K.size c ∧ g / K.size c < k then
        .call f c (g % K.size c) (.rep n (K.size c) k (g / K.size c) :: ks)
      else .missing
    | some (.parallel n p a b) =>
      if g < K.size a then .call f a g (.parL n p :: ks)
      else .call f b (g - K.size a) (.parR n p (K.size a) :: ks)
    | some (.balanced n op unit k fam) =>
      if k = 0 then .call f unit g ks
      else
        match balGateRun n (K.size op) fam f i (dagBalFuel k) 0 k g ks with
        | .member t g' ks' => .found i t g' ks'
        | .op g' ks' => .call f op g' ks'
        | .active .. => .missing
  | .found il sub gl ks => .found il sub gl ks
  | .missing => .missing

/-- Gate descent leaves a found gate unchanged. -/
private theorem gateDescStep_iterate_found {D : Dag W S F} {K : DagCache} (il sub gl : ℕ)
    (ks : List OutCont) (s : ℕ) :
    (gateDescStep D K)^[s] (.found il sub gl ks) = .found il sub gl ks :=
  Function.iterate_fixed rfl s

/-- Gate descent leaves a missing gate unchanged. -/
private theorem gateDescStep_iterate_missing {D : Dag W S F} {K : DagCache} (s : ℕ) :
    (gateDescStep D K)^[s] .missing = .missing :=
  Function.iterate_fixed rfl s

/-- The wire returned by the output-descent machine with an empty stack, and `0` otherwise. -/
def outRetGet : OutState → ℕ
  | .ret (some w) [] => w
  | .ret (some _) (_ :: _) | .ret none _ | .call .. | .fail => 0

variable [DagWireMap W] [DagSubstMap S]

/-- Gate descent by the machines with node fuel `fuel`, from gate `g` of node `i`. It runs
`gateDescStep` for `fuel` steps, reads the target gate, and renames each argument wire by `outRun`
on the frames, with a budget of `steps` steps. It gives `none` if the descent has not found a
gate. `gateDescBounded_eq` identifies it with `Dag.gateDesc` when the budget covers
`dagOutSteps`. -/
def gateDescBounded (D : Dag W S F) (K : DagCache) (steps fuel i g : ℕ) :
    Option (Op × List ℕ) :=
  match (gateDescStep D K)^[fuel] (.call fuel i g []) with
  | .found il sub gl ks =>
    (gateLeafLookup D il sub gl).map fun gate =>
      (gate.1, gate.2.map fun w =>
        outRetGet (outRun D K (dagWireCap D K) steps (.ret (some w) ks)))
  | .call .. | .missing => none

end Machine

/-! ### Correctness -/

section Correct

variable {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilySums F]
  {D : Dag W S F} {K : DagCache} {wireCap : ℕ}

private theorem dagRelabel_comp (f g : ℕ → ℕ) :
    dagRelabel f ∘ dagRelabel g = dagRelabel (f ∘ g) := by
  funext ⟨op, ws⟩
  simp [dagRelabel, List.map_map, Function.comp_def]

private theorem dagRelabel_id : dagRelabel id = id := by
  funext ⟨op, ws⟩
  simp [dagRelabel]

/-- The gate at which interval halving ends: a gate of a member, or a gate of the operator `op`
read with node fuel `f`. -/
private def BalGateState.gate (D : Dag W S F) (K : DagCache) (f op : ℕ) (fam : F) :
    BalGateState → Option (Op × List ℕ)
  | .member t g _ => (DagCodeFamily.member fam t).1[g]?
  | .op g _ => D.gateDesc K f op g
  | .active .. => none

/-- The bound on the wires of the numbering in which interval halving ends: the inputs plus the
gates of a member, or twice the outputs plus the gates of the operator `op`. -/
private def BalGateState.limit (D : Dag W S F) (n op : ℕ) (fam : F) : BalGateState → ℕ
  | .member t _ _ => n + (DagCodeFamily.member fam t).1.length
  | .op _ _ => (D.code op).2.length + (D.code op).2.length + (D.code op).1.length
  | .active .. => 0

/-- The frames of a state of interval halving. -/
private def BalGateState.frames : BalGateState → List OutCont
  | .active _ _ _ _ ks | .member _ _ ks | .op _ ks => ks

/-- Interval halving over `len` members ended at a member below `k`, or at the operator if
`2 ≤ len`. -/
private def BalGateState.Valid (k len : ℕ) : BalGateState → Prop
  | .member t _ _ => t < k
  | .op _ _ => 2 ≤ len
  | .active .. => False

/-- A halving step that continues on a subinterval continues the run there. -/
private theorem balGateRun_step {n sop f balNode bf lo len g lo' len' g' : ℕ} {fam : F}
    {ks ks' : List OutCont}
    (h : balGateStep n sop fam f balNode (.active (bf + 1) lo len g ks) =
      .active bf lo' len' g' ks') :
    balGateRun n sop fam f balNode (bf + 1) lo len g ks =
      balGateRun n sop fam f balNode bf lo' len' g' ks' := by
  rw [balGateRun, Function.iterate_succ_apply, h, balGateRun]

/-- A halving step that reaches a state left unchanged by halving ends the run there. -/
private theorem balGateRun_done {n sop f balNode bf lo len g : ℕ} {fam : F} {ks : List OutCont}
    {res : BalGateState}
    (h : balGateStep n sop fam f balNode (.active (bf + 1) lo len g ks) = res)
    (fixed : balGateStep n sop fam f balNode res = res) :
    balGateRun n sop fam f balNode (bf + 1) lo len g ks = res := by
  rw [balGateRun, Function.iterate_succ_apply, h, Function.iterate_fixed fixed]

/-- The renaming budget of an interval of `m` members with interval fuel `bf`, plus one step, fits
in the budget of an interval of `len ≥ 2` members with one more fuel. -/
private theorem balGateCost_succ {m len bf : ℕ} (hlen : ¬len ≤ 1) (hbf : 1 ≤ bf) (c : ℕ) :
    (if m ≤ 1 then 0 else (bf - 1) * (c + 3) + 1) + 1 ≤
      if len ≤ 1 then 0 else (bf + 1 - 1) * (c + 3) + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, bf = b + 1 := ⟨bf - 1, by omega⟩
  simp only [hlen, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_mul]
  split_ifs <;> omega

/-- In a `Dag` whose children precede their parents, with bounded wires, a valid cache `K` and a
cap `wireCap` at least `dagWireCap D K`, take a balanced node whose operator `op` is below the fuel
`f`, and an interval `[lo, lo + len)` of `len ≥ 1` members within its family with
`2 * len ≤ 2 ^ bf`. Interval halving from gate `g` with interval fuel `bf` ends at a gate of a
member `t < k`, or, for `len ≥ 2`, at a gate of the operator. Renamed by some `fW`, that gate is
the one `dagBalGate` reads. The frames pushed by halving rename each wire `w` of the member's or
operator's numbering to `fW w`, below the node's inputs plus the interval's gates. For `len ≥ 2`
they take at most `(bf - 1) * (dagOutSteps D op + 3) + 1` steps, and for one member none. -/
private theorem balGateRun_eval (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) {f balNode n op unit k : ℕ} {fam : F}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit k fam)) (hopLt : op < f) :
    ∀ bf lo len, 1 ≤ len → lo + len ≤ k → 2 * len ≤ 2 ^ bf → ∀ g ks,
      let r := balGateRun n (K.size op) fam f balNode bf lo len g ks
      r.Valid k len ∧ ∃ fW : ℕ → ℕ,
        dagBalGate n fam (K.size op) (K.outputCount op) (D.gateDesc K f op)
            (D.outDesc K f op) bf lo len g = (r.gate D K f op fam).map (dagRelabel fW) ∧
        ∀ w, w < r.limit D n op fam →
          ∃ s ≤ (if len ≤ 1 then 0 else (bf - 1) * (dagOutSteps D op + 3) + 1),
            (outRunStep D K wireCap)^[s] (.ret (some w) r.frames) = .ret (some (fW w)) ks ∧
            fW w < n + dagBalSize (K.size op) fam lo len := by
  intro bf
  induction bf with
  | zero => exact fun _ _ hlen _ hpow => absurd (hpow.trans_eq (pow_zero 2)) (by omega)
  | succ bf ih =>
    intro lo len hlen hlo hpow g ks
    by_cases h1 : len ≤ 1
    · obtain rfl : len = 1 := by omega
      rw [balGateRun_done (res := .member lo g ks) (by simp [balGateStep]) rfl]
      refine ⟨Nat.lt_of_succ_le hlo, id, ?_, fun w hw => ?_⟩
      · rw [dagBalGate, ite_eq_left h1, dagRelabel_id, Option.map_id]
        rfl
      · exact ⟨0, Nat.zero_le _, rfl, by rwa [dagBalSize_one]⟩
    have hlen2 : 2 ≤ len := by omega
    have hhalves := two_mul_halves_le_two_pow hlen2 hpow
    have hroom := dagBalSize_le_cap hD hK hcap hbal hlo
    have hsEq := dagBalSize_halves (K.size op) fam lo hlen2
    have hbf : 1 ≤ bf := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_add, pow_one] at hpow
      omega
    -- A child's end check carries over, since a split interval has at least two members.
    have keep {m : ℕ} : ∀ r : BalGateState, r.Valid k m → r.Valid k len
      | .member .., valid => valid
      | .op .., _ => hlen2
      | .active .., valid => valid.elim
    set sL := dagBalSize (K.size op) fam lo (len / 2)
    set sR := dagBalSize (K.size op) fam (lo + len / 2) (len - len / 2)
    rw [dagBalGate, ite_eq_right h1, dagCompGate]
    by_cases hgt : g < sL + sR
    · rw [ite_eq_left hgt, dagAppendGate]
      by_cases hgL : g < sL
      · rw [ite_eq_left hgL, balGateRun_step (lo' := lo) (len' := len / 2) (g' := g) (ks' := ks)
          (by simp only [balGateStep, h1, hgt, hgL, ↓reduceIte, sL, sR])]
        obtain ⟨valid, label, eq, run⟩ := ih lo (len / 2) (by omega) (by omega) hhalves.1 g ks
        refine ⟨keep _ valid, label, eq, fun w hw => ?_⟩
        obtain ⟨s, hs, finish, bound⟩ := run w hw
        exact ⟨s, hs.trans ((Nat.le_succ _).trans (balGateCost_succ h1 hbf _)), finish, by omega⟩
      · rw [ite_eq_right hgL, balGateRun_step (lo' := lo + len / 2) (len' := len - len / 2)
          (g' := g - sL) (ks' := .shift n sL :: ks)
          (by simp only [balGateStep, h1, hgt, hgL, ↓reduceIte, sL, sR])]
        obtain ⟨valid, label, eq, run⟩ := ih (lo + len / 2) (len - len / 2) (by omega) (by omega)
          hhalves.2 (g - sL) (.shift n sL :: ks)
        refine ⟨keep _ valid, fun w => shiftCodeWire n sL (label w), ?_, fun w hw => ?_⟩
        · rw [eq, Option.map_map]
          congr 1
          exact dagRelabel_comp _ _
        obtain ⟨s, hs, finish, bound⟩ := run w hw
        have hshift : shiftCodeWire n sL (label w) < n + dagBalSize (K.size op) fam lo len := by
          unfold shiftCodeWire
          split_ifs <;> omega
        refine ⟨s + 1, (Nat.succ_le_succ hs).trans (balGateCost_succ h1 hbf _), ?_, hshift⟩
        rw [Function.iterate_succ_apply', finish]
        simp only [outRunStep, outRetWire, ite_eq_left (hshift.le.trans hroom)]
    · rw [ite_eq_right hgt, balGateRun_done (res := .op (g - (sL + sR))
        (.bal f balNode bf lo len :: ks)) (by simp only [balGateStep, h1, hgt, ↓reduceIte, sL, sR])
        rfl]
      refine ⟨hlen2, dagBalWire n fam (K.size op) (K.outputCount op) (D.outDesc K f op) bf lo len,
        rfl, fun w hw => ?_⟩
      rw [ite_eq_right h1, Nat.add_sub_cancel]
      exact outRun_bal_eval hD hB hK hcap hbal hopLt bf lo len hlen2 hlo hpow w ks hw

/-- The state `result` of gate descent from gate `g` of node `i` with node fuel `fuel` and frames
`ks` agrees with `Dag.gateDesc`. No gate means that `Dag.gateDesc` has no such gate. A target gate,
renamed by some `fW`, is the gate of `Dag.gateDesc`, and the output-descent machine with cap
`wireCap` renames each of its argument wires `w` to `fW w` on the frames of the result, within
`budget` steps, below the inputs plus the gates of node `i`. A call does not agree. -/
private abbrev GateDescReturns (D : Dag W S F) (K : DagCache) (wireCap budget fuel i g : ℕ)
    (ks : List OutCont) : GateDescState → Prop
  | .missing => D.gateDesc K fuel i g = none
  | .found il sub gl stk =>
    ∃ fW : ℕ → ℕ,
      D.gateDesc K fuel i g = (gateLeafLookup D il sub gl).map (dagRelabel fW) ∧
      ∀ gate, gateLeafLookup D il sub gl = some gate → ∀ w ∈ gate.2,
        ∃ s ≤ budget,
          (outRunStep D K wireCap)^[s] (.ret (some w) stk) = .ret (some (fW w)) ks ∧
          fW w < D.inputs i + (D.code i).1.length
  | .call .. => False

/-- A target gate of node `i` is read with renamed wires below the node's inputs plus gates, so a
renaming run of each wire within the cap returns the result. -/
private theorem GateDescReturns.returned (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hcap : dagWireCap D K ≤ wireCap) {budget fuel i g il sub gl : ℕ}
    {ks stk : List OutCont} (hi : i < fuel) (label : ℕ → ℕ)
    (eq : D.gateDesc K fuel i g = (gateLeafLookup D il sub gl).map (dagRelabel label))
    (run : ∀ gate, gateLeafLookup D il sub gl = some gate → ∀ w ∈ gate.2, label w ≤ wireCap →
      ∃ s ≤ budget, (outRunStep D K wireCap)^[s] (.ret (some w) stk) = .ret (some (label w)) ks) :
    GateDescReturns D K wireCap budget fuel i g ks (.found il sub gl stk) := by
  refine ⟨label, eq, fun gate hg w hw => ?_⟩
  rw [D.gateDesc_eq hD hK fuel i hi g, hg, Option.map_some] at eq
  have bound : label w < D.inputs i + (D.code i).1.length :=
    (hB.code i).1 _ (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? eq, List.mem_map.2 ⟨w, hw, rfl⟩⟩)
  have hcapi := dagWireCap_inputs_add_size_lt (D := D) (K := K) (j := i)
  rw [(hK i).1] at hcapi
  obtain ⟨s, hs, finish⟩ := run gate hg w hw (by omega)
  exact ⟨s, hs, finish, bound⟩

/-- A call on a child `j` whose wires the frames rename by `f` within `cost` steps gives the result
of the parent, if the child's budget plus `cost` fits in the parent's. -/
private theorem GateDescReturns.relabel (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hcap : dagWireCap D K ≤ wireCap) {budget fuel i g j g' cost : ℕ}
    {ks stk : List OutCont} {result : GateDescState} (hi : i < fuel + 1)
    (child : GateDescReturns D K wireCap (dagOutSteps D j) fuel j g' stk result) (f : ℕ → ℕ)
    (eq : D.gateDesc K (fuel + 1) i g = (D.gateDesc K fuel j g').map (dagRelabel f))
    (room : dagOutSteps D j + cost ≤ budget)
    (resume : ∀ w, w < D.inputs j + (D.code j).1.length → f w ≤ wireCap → ∃ t ≤ cost,
      (outRunStep D K wireCap)^[t] (.ret (some w) stk) = .ret (some (f w)) ks) :
    GateDescReturns D K wireCap budget (fuel + 1) i g ks result := by
  rcases result with _ | ⟨il, sub, gl, tail⟩ | _
  · exact child
  · obtain ⟨label, heq, run⟩ := child
    refine GateDescReturns.returned hD hB hK hcap hi (f ∘ label) ?_ fun gate hg w hw hw' => ?_
    · rw [eq, heq, Option.map_map, dagRelabel_comp]
    obtain ⟨s, hs, childRun, hwChild⟩ := run gate hg w hw
    obtain ⟨t, ht, finish⟩ := resume (label w) hwChild hw'
    refine ⟨t + s, by omega, ?_⟩
    rw [Function.iterate_add_apply, childRun, finish]
    rfl
  · have hnone : D.gateDesc K fuel j g' = none := child
    change D.gateDesc K (fuel + 1) i g = none
    simp [eq, hnone]

/-- A call on a child that holds the gate in the parent's numbering gives the parent's result. -/
private theorem GateDescReturns.relabelId (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hcap : dagWireCap D K ≤ wireCap) {budget fuel i g j g' : ℕ}
    {ks : List OutCont} {result : GateDescState} (hi : i < fuel + 1)
    (child : GateDescReturns D K wireCap (dagOutSteps D j) fuel j g' ks result)
    (eq : D.gateDesc K (fuel + 1) i g = D.gateDesc K fuel j g')
    (room : dagOutSteps D j ≤ budget) :
    GateDescReturns D K wireCap budget (fuel + 1) i g ks result :=
  GateDescReturns.relabel hD hB hK hcap hi child id (by simpa [dagRelabel_id] using eq)
    (cost := 0) room fun _ _ _ => ⟨0, le_rfl, rfl⟩

/-- A call on a child under one frame `k` that renames its wires by `f` in one step gives the
parent's result. -/
private theorem GateDescReturns.relabel1 (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hcap : dagWireCap D K ≤ wireCap) {budget fuel i g j g' : ℕ}
    {ks : List OutCont} {k : OutCont} {result : GateDescState} (hi : i < fuel + 1)
    (child : GateDescReturns D K wireCap (dagOutSteps D j) fuel j g' (k :: ks) result)
    (f : ℕ → ℕ) (eq : D.gateDesc K (fuel + 1) i g = (D.gateDesc K fuel j g').map (dagRelabel f))
    (room : dagOutSteps D j + 1 ≤ budget)
    (frame : ∀ w, outRunStep D K wireCap (.ret (some w) (k :: ks)) =
      outRetWire wireCap (f w) ks := by exact fun _ => rfl) :
    GateDescReturns D K wireCap budget (fuel + 1) i g ks result :=
  GateDescReturns.relabel hD hB hK hcap hi child f eq (cost := 1) room
    fun w _ hw => ⟨1, le_rfl, by simp [frame, outRetWire, hw]⟩

/-- At a `pi` node, gate descent locates the member holding the gate and returns it under the frame
that shifts its wires, or finds no gate past the last member. -/
private theorem gateDescStep_pi (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) {fuel i n k g : ℕ} {fam : F} {ks : List OutCont}
    (hx : D.nodes[i]? = some (.pi n k fam)) (hi : i < fuel + 1) :
    GateDescReturns D K wireCap 1 (fuel + 1) i g ks
      ((gateDescStep D K)^[fuel] (gateDescStep D K (.call (fuel + 1) i g ks))) := by
  by_cases hpi : g < memberSizeSum fam k
  · simp only [gateDescStep, hx, hpi, ↓reduceIte, gateDescStep_iterate_found]
    let t := locateBlock (memberSizeSum fam) k g
    refine GateDescReturns.returned hD hB hK hcap hi (shiftCodeWire n (memberSizeSum fam t)) ?_
      fun _ _ w _ hw => ⟨1, le_rfl, by simp [outRunStep, outRetWire, hw, t]⟩
    simp only [Dag.gateDesc, gateLeafLookup, hx, DagCodeFamily.gateAt, DagCodeFamily.lookup, hpi,
      ↓reduceIte, t]
    rfl
  · simp only [gateDescStep, hx, hpi, ↓reduceIte, gateDescStep_iterate_missing, GateDescReturns,
      Dag.gateDesc, DagCodeFamily.gateAt, DagCodeFamily.lookup]

/-- At a balanced node, gate descent calls the unit if there are no members. Otherwise interval
halving finds a member's gate, or a gate of the operator to descend into, given the results of
calls on the operator. -/
private theorem gateDescStep_balanced (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hcap : dagWireCap D K ≤ wireCap) {fuel i n op unit k g : ℕ} {fam : F}
    {ks : List OutCont} (hx : D.nodes[i]? = some (.balanced n op unit k fam)) (hi : i < fuel + 1)
    (ih : ∀ j ∈ (DagNode.balanced n op unit k fam : DagNode W S F).children, ∀ g' ks',
      GateDescReturns D K wireCap (dagOutSteps D j) fuel j g' ks'
        ((gateDescStep D K)^[fuel] (.call fuel j g' ks'))) :
    GateDescReturns D K wireCap
      (dagOutStepsStep (.balanced n op unit k fam : DagNode W S F) (dagOutSteps D))
      (fuel + 1) i g ks
      ((gateDescStep D K)^[fuel] (gateDescStep D K (.call (fuel + 1) i g ks))) := by
  simp only [dagOutStepsStep, gateDescStep, hx]
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]
    exact GateDescReturns.relabelId hD hB hK hcap hi (ih unit (by simp [DagNode.children]) g ks)
      (by simp [Dag.gateDesc, hx, hk0]) (by omega)
  have hWB := hB.balanced_pos hx (Nat.pos_of_ne_zero hk0)
  have hEqBal : D.gateDesc K (fuel + 1) i g = dagBalGate n fam (K.size op) (K.outputCount op)
      (D.gateDesc K fuel op) (D.outDesc K fuel op) (dagBalFuel k) 0 k g := by
    simp only [Dag.gateDesc, hx, hk0, ↓reduceIte]
  obtain ⟨valid, fW, hfEq, hRun⟩ := balGateRun_eval hD hB hK hcap hx
    (Nat.lt_of_lt_of_le (hD.lt hx (by simp [DagNode.children])) (Nat.le_of_lt_succ hi))
    (dagBalFuel k) 0 k (by omega) (by omega) (two_mul_le_two_pow_dagBalFuel k) g ks
  have hcost : dagBalFuel k * (dagOutSteps D op + 3) =
      (dagBalFuel k - 1) * (dagOutSteps D op + 3) + (dagOutSteps D op + 3) := Nat.succ_mul _ _
  simp only [hk0, ↓reduceIte]
  rcases hbr : balGateRun n (K.size op) fam fuel i (dagBalFuel k) 0 k g ks with
    _ | ⟨lo', g', ks'⟩ | ⟨g', ks'⟩
  · simp [hbr, BalGateState.Valid] at valid
  · simp only [hbr, BalGateState.Valid, BalGateState.gate, BalGateState.limit,
      BalGateState.frames] at valid hfEq hRun
    rw [gateDescStep_iterate_found]
    refine GateDescReturns.returned hD hB hK hcap hi fW
      (by simp only [gateLeafLookup, hx, hEqBal, hfEq]) fun gate hg w hw _ => ?_
    simp only [gateLeafLookup, hx] at hg
    obtain ⟨s, hs, hrun, _⟩ := hRun w
      (((hWB.2 lo' valid).1).1 _ (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hg, hw⟩))
    refine ⟨s, ?_, hrun⟩
    split_ifs at hs ⊢ <;> omega
  · simp only [hbr, BalGateState.Valid, BalGateState.gate, BalGateState.limit,
      BalGateState.frames] at valid hfEq hRun
    refine GateDescReturns.relabel hD hB hK hcap hi (ih op (by simp [DagNode.children]) g' ks') fW
      (hEqBal.trans hfEq) (by split_ifs <;> omega)
      (cost := if k ≤ 1 then 0 else (dagBalFuel k - 1) * (dagOutSteps D op + 3) + 1)
      fun w hw _ => (hRun w (hWB.1 ▸ hw)).imp fun _ h => ⟨h.1, h.2.1⟩

/-- In a `Dag` whose children precede their parents, with bounded wires, a valid cache `K` and a
cap `wireCap` at least `dagWireCap D K`, gate descent from gate `g` of a node `i < fuel` under the
frames `ks` agrees with `Dag.gateDesc`, with the budget `dagOutSteps D i` for renaming each
argument wire of the gate found. -/
private theorem gateDescStep_iterate_eval (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hcap : dagWireCap D K ≤ wireCap) :
    ∀ fuel i, i < fuel → ∀ g ks, GateDescReturns D K wireCap (dagOutSteps D i) fuel i g ks
      ((gateDescStep D K)^[fuel] (.call fuel i g ks))
  | 0, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, i, hi, g, ks => by
    rw [Function.iterate_succ_apply]
    rcases hx : D.nodes[i]? with _ | x
    · simp only [gateDescStep, hx, gateDescStep_iterate_missing]
      exact Dag.gateDesc_of_getElem?_eq_none K hx _ g
    have ih : ∀ j ∈ x.children, ∀ g' ks', GateDescReturns D K wireCap (dagOutSteps D j) fuel j g'
        ks' ((gateDescStep D K)^[fuel] (.call fuel j g' ks')) := fun j hj =>
      gateDescStep_iterate_eval hD hB hK hcap fuel j ((hD.lt hx hj).trans_le (Nat.le_of_lt_succ hi))
    rw [dagOutSteps_of_getElem? hD hx]
    cases x with
    | leaf | gen | subst | propagate =>
      simp only [gateDescStep, hx, gateDescStep_iterate_found]
      exact GateDescReturns.returned hD hB hK hcap hi id (by simp [Dag.gateDesc, gateLeafLookup, hx,
        dagRelabel_id]) fun _ _ _ _ _ => ⟨0, by simp, rfl⟩
    | wire => simp only [gateDescStep, hx, gateDescStep_iterate_missing, GateDescReturns,
        Dag.gateDesc]
    | pi => exact gateDescStep_pi hD hB hK hcap hx hi
    | balanced => exact gateDescStep_balanced hD hB hK hcap hx hi ih
    | append n c d =>
      by_cases hgc : g < K.size c <;> simp only [gateDescStep, hx, hgc, ↓reduceIte, dagOutStepsStep]
      · exact GateDescReturns.relabelId hD hB hK hcap hi (ih c (by simp [DagNode.children]) g ks)
          (by simp [Dag.gateDesc, hx, dagAppendGate, hgc]) (by omega)
      · exact GateDescReturns.relabel1 hD hB hK hcap hi
          (ih d (by simp [DagNode.children]) (g - K.size c) (.shift n (K.size c) :: ks))
          (shiftCodeWire n (K.size c)) (by simp [Dag.gateDesc, hx, dagAppendGate, hgc, dagRelabel])
          (by omega)
    | parallel n p a b =>
      by_cases hga : g < K.size a <;> simp only [gateDescStep, hx, hga, ↓reduceIte, dagOutStepsStep]
      · exact GateDescReturns.relabel1 hD hB hK hcap hi
          (ih a (by simp [DagNode.children]) g (.parL n p :: ks)) (shiftCodeWire n p)
          (by simp [Dag.gateDesc, hx, dagAppendGate, hga]) (by omega)
      · exact GateDescReturns.relabel1 hD hB hK hcap hi
          (ih b (by simp [DagNode.children]) (g - K.size a) (.parR n p (K.size a) :: ks))
          (fun w => shiftCodeWire (n + p) (K.size a) (shiftCodeWire 0 n w))
          (by
            simp only [Dag.gateDesc, hx, dagAppendGate, hga, ↓reduceIte, Option.map_map]
            exact congrArg (Option.map · _) (dagRelabel_comp _ _)) (by omega)
    | replicate n k c =>
      by_cases hrep : 0 < K.size c ∧ g / K.size c < k
      · simp only [gateDescStep, hx, ite_eq_left hrep, dagOutStepsStep]
        exact GateDescReturns.relabel1 hD hB hK hcap hi
          (ih c (by simp [DagNode.children]) (g % K.size c)
            (.rep n (K.size c) k (g / K.size c) :: ks))
          (replicateWire n (K.size c) k (g / K.size c))
          (by simp only [Dag.gateDesc, hx, ite_eq_left hrep]) (by omega)
      · simp [gateDescStep, hx, hrep, gateDescStep_iterate_missing, GateDescReturns, Dag.gateDesc]
    | comp n d c =>
      by_cases hgc : g < K.size c <;> simp only [gateDescStep, hx, hgc, ↓reduceIte, dagOutStepsStep]
      · exact GateDescReturns.relabelId hD hB hK hcap hi (ih c (by simp [DagNode.children]) g ks)
          (by simp [Dag.gateDesc, hx, dagCompGate, hgc]) (by omega)
      · exact GateDescReturns.relabel hD hB hK hcap hi
          (ih d (by simp [DagNode.children]) (g - K.size c)
            (.compC fuel c n (K.size c) (K.outputCount c) :: ks))
          (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c))
          (by simp [Dag.gateDesc, hx, dagCompGate, hgc, dagRelabel])
          (cost := dagOutSteps D c + 1) (by omega) fun w _ hw => outRun_compC_eval hD hB hK hcap
            ((hD.lt hx (by simp [DagNode.children])).trans_le (by omega)) hw

/-- In a `Dag` whose children precede their parents, with bounded wires and a valid cache `K`,
for a node `i < fuel` and a budget of at least `dagOutSteps D i` steps, `gateDescBounded` returns
the gate descent `Dag.gateDesc`. -/
theorem gateDescBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {steps fuel i g : ℕ} (hi : i < fuel) (hsteps : dagOutSteps D i ≤ steps) :
    gateDescBounded D K steps fuel i g = D.gateDesc K fuel i g := by
  unfold gateDescBounded
  have h := gateDescStep_iterate_eval hD hB hK le_rfl fuel i hi g []
  rcases hr : (gateDescStep D K)^[fuel] (.call fuel i g []) with
    _ | ⟨il, sub, gl, ks'⟩ | _ <;> rw [hr] at h
  · exact h.elim
  · obtain ⟨fW, hfEq, hRun⟩ := h
    dsimp only
    rw [hfEq]
    cases hg : gateLeafLookup D il sub gl with
    | none => rfl
    | some gate =>
      simp only [Option.map_some, dagRelabel, Option.some.injEq, Prod.map, id_eq,
        Prod.mk.injEq, true_and]
      refine List.map_congr_left fun w hw => ?_
      obtain ⟨s, hs, hrun, _⟩ := hRun gate hg w hw
      have fixed : outRunStep D K (dagWireCap D K) (.ret (some (fW w)) []) =
          .ret (some (fW w)) [] := rfl
      rw [outRun, ← Nat.sub_add_cancel (hs.trans hsteps),
        Function.iterate_trans hrun (Function.iterate_fixed fixed _)]
      rfl
  · exact h.symm

end Correct

end Cslib.Circuits.Boolean
