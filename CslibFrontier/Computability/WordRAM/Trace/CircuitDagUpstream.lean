/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagArgPrevRun
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagGateRun
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevSearch
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagConsumerOrder

/-!
# Reading the pair sweep's upstream ports and pair words from a `Dag`

The native pair sweep processes the consumers of a circuit `C` in the canonical order
`consumerOrder C`. Its memory `circuitConsumerMemory C` lists, for each consumer, the wire it reads
and its receiving port. `PairSweep.upstream` gives the port of a wire's most recent junction before
consumer `k`, or the wire's own port if no earlier consumer reads it, and `PairSweep.pairWords` the
four words that the sweep writes for consumer `k`.

When the code of node `i` of a `Dag` is that of `C`, both can be read from the `Dag` without
building that code: `Dag.prevConsumerWith` finds the last consumer before `k` that reads wire `w`,
and the descents `Dag.argDesc`, `Dag.gateDesc` and `Dag.outDesc` find consumer `k` and its wire.
The search has a step budget and may answer `unknown`; the queries of this file then return `none`.
Under the conditions of the soundness theorems below, every `some` answer equals the pair sweep's
value. For `Dag.upstreamWith` this needs the cutoff `k` to be at most the consumer count: past the
last consumer the sweep reads memory that `circuitConsumerMemory` leaves to its argument `rest`, and
the two can disagree there. The proofs state `PairSweep.upstream` as the
`listPrevIdx?` search over the wires the consumers read, which `Dag.prevConsumerWith_sound`
describes. They identify those wires with `circuitWire` through `Dag.consumerWire_eq_allWires` and
`Dag.consumerWire_eq_circuitWire`.

## Main definitions

* `Dag.upstreamWith`: `PairSweep.upstream` of wire `w` before consumer `k` of node `i`, read from
  the `Dag`.
* `Dag.terminalPortWith`: the upstream port of wire `w` after all consumers of node `i`.
* `Dag.pairWordsWith`: the four words of `PairSweep.pairWords` at consumer `k` of node `i`.
* `prevConsumerBounded`, `upstreamBounded`, `terminalPortBounded`, `pairWordsBounded`: the
  step-bounded counterparts of these queries, with every search run by a step-bounded machine
  (`argPrevBounded`, `outPreimagesBounded`, `gateDescBounded`, `outDescBounded`).

## Main results

* `Dag.upstreamWith_eq`, `Dag.terminalPortWith_eq`, `Dag.pairWordsWith_eq`: on a `Dag` whose
  children precede their parents and whose wires are bounded, with a valid cache, at a node whose
  code is that of `C` and with the search run on `D.allGates`, a `some` answer agrees with
  `PairSweep.upstream` or `PairSweep.pairWords` on `circuitConsumerMemory C`; for
  `Dag.upstreamWith_eq` the cutoff `k` must be at most `L.count`.
* `Dag.upstreamWith_fst_eq`: on such a `Dag`, when the search does not answer `unknown`,
  `Dag.upstreamWith` is the port that `listPrevIdx?` picks among the consumer wires of node `i`.
* `Dag.pairWordsWith_isSome`: on a `Dag` whose children precede their parents, with a valid cache,
  `Dag.pairWordsWith` answers `some` at every consumer `k < D.consumerCount i` whose wire gets an
  upstream port. By `Dag.upstreamWith_isSome_iff`, that port exists when `Dag.prevConsumerWith`
  does not answer `unknown`.
* `prevConsumerBounded_eq`, `upstreamBounded_eq`, `terminalPortBounded_eq`, `pairWordsBounded_eq`:
  under `ArgPrevRunOk` and `PreExecBound` at node `i`, the step-bounded queries give the answers of
  `Dag.prevConsumerWith`, `Dag.upstreamWith`, `Dag.terminalPortWith` and `Dag.pairWordsWith` at
  fallback budget `4`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

/-- `upstream` on a memory whose first `L.count` consumer rows read the entries of `l` is decided
by `listPrevIdx?` on `l`. -/
private theorem upstream_eq_listPrevIdx? {L : Layout} {mem : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ j < L.count, l[j]? = some (mem (L.useBase + 2 * j))) (wire : ℕ) :
    ∀ k ≤ L.count, upstream L mem wire k =
      match listPrevIdx? l (· == wire) k with
      | some j => 3 * (L.wireCount + j) + 2
      | none => 3 * wire + 2 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [upstream_succ, Cslib.listPrevIdx?_succ, hl k (by omega), Option.any_some]
    by_cases heq : mem (L.useBase + 2 * k) = wire
    · simp [heq]
    · simp only [heq, ↓reduceIte, beq_eq_false_iff_ne.2 heq, Bool.false_eq_true]
      exact ih (by omega)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace Cslib.Circuits.Boolean.Dag

open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

/-- `PairSweep.upstream` of wire `w` before consumer `k` of node `i`, where `wireCount` is the
number of wires: the junction port of the previous consumer reading `w` that
`Dag.prevConsumerWith` finds, or the wire's own port if it reports none. The answer is `none` when
the search returns `unknown`; the second component is the remaining budget. -/
def upstreamWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem i wireCount w k : ℕ) : Option ℕ × ℕ :=
  let res := D.prevConsumerWith K AG budget rem i w k
  match res.1 with
  | .hit j => (some (3 * (wireCount + j) + 2), res.2)
  | .miss => (some (3 * w + 2), res.2)
  | .unknown => (none, res.2)

/-- The upstream port of wire `w` after all consumers of node `i`: `Dag.upstreamWith` at the
consumer count `K.arity i + K.outputCount i`. -/
def terminalPortWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem i wireCount w : ℕ) : Option ℕ × ℕ :=
  D.upstreamWith K AG budget rem i wireCount w (K.arity i + K.outputCount i)

/-- The four words of `PairSweep.pairWords` at consumer `k` of node `i`, for a circuit with `n`
inputs and `wireCount` wires: the upstream port of the wire that consumer `k` reads, the two ports
of junction `wireCount + k`, and the consumer's receiving port. The answer is `none` when consumer
`k` or its wire is not found, or when `Dag.upstreamWith` returns `none`. -/
def pairWordsWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem n i wireCount k : ℕ) : Option (Fin 4 → ℕ) × ℕ :=
  let fuel := D.nodes.length
  let consumer := dagCat (K.arity i) (fun j => (D.argDesc K fuel i j).map Sum.inl)
    (fun o => if o < K.outputCount i then some (.inr o) else none) k
  match consumer with
  | none => (none, rem)
  | some c =>
    let wireOpt := match c with
      | .inl (g, a) => (D.gateDesc K fuel i g).bind fun x => x.2[a]?
      | .inr o => D.outDesc K fuel i o
    match wireOpt with
    | none => (none, rem)
    | some w =>
      let owner := dagConsumerOwner n (K.size i) c
      let up := D.upstreamWith K AG budget rem i wireCount w k
      match up.1 with
      | none => (none, up.2)
      | some u =>
        let vertex := wireCount + k
        (some ![u, 3 * vertex, 3 * vertex + 1, owner], up.2)

/-- `Dag.upstreamWith` answers `some` exactly when `Dag.prevConsumerWith` does not answer
`unknown`. -/
theorem upstreamWith_isSome_iff {D : Dag WireExpr SubstExpr F} {K : DagCache} {AG : List Bool}
    {budget rem i wireCount w k : ℕ} :
    (D.upstreamWith K AG budget rem i wireCount w k).1.isSome ↔
      (D.prevConsumerWith K AG budget rem i w k).1 ≠ .unknown := by
  unfold upstreamWith
  dsimp only
  cases (D.prevConsumerWith K AG budget rem i w k).1 <;> simp

/-- On a `Dag` whose children precede their parents and whose wires are bounded, with a valid cache,
`Dag.upstreamWith` answers, when the search does not return `unknown`, with the junction port of the
last consumer of `w` before `k` among the argument wires and outputs of node `i`, or with the wire's
own port if there is none. -/
theorem upstreamWith_fst_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    {budget rem i wireCount w k : ℕ}
    (h : (D.prevConsumerWith K D.allGates budget rem i w k).1 ≠ .unknown) :
    (D.upstreamWith K D.allGates budget rem i wireCount w k).1 =
      some (match listPrevIdx? (argWires (D.code i) ++ (D.code i).2) (· == w) k with
        | some j => 3 * (wireCount + j) + 2
        | none => 3 * w + 2) := by
  have hsound := prevConsumerWith_sound hD hB hK budget rem i w k
  unfold upstreamWith
  dsimp only
  cases hr : (D.prevConsumerWith K D.allGates budget rem i w k).1 with
  | unknown => exact absurd hr h
  | hit _ | miss =>
    rw [hr] at hsound
    simp only [PrevResult.Sound] at hsound
    rw [hsound]

/-- Soundness of `Dag.upstreamWith`: for consumers `k ≤ L.count` of a node whose code is that of
`C`, an answer `some u` equals `PairSweep.upstream` on `circuitConsumerMemory C`. -/
theorem upstreamWith_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n m : ℕ} {C : Circuit signature n m}
    (hC : D.code i = C.code) {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem w k u : ℕ} (hk : k ≤ L.count)
    (hu : (D.upstreamWith K D.allGates budget rem i L.wireCount w k).1 = some u) :
    u = upstream L (circuitConsumerMemory C L ((finCongr hcount).trans (consumerOrder C)) rest)
      w k := by
  have hl : ∀ j < L.count, (argWires (D.code i) ++ (D.code i).2)[j]? =
      some (circuitConsumerMemory C L ((finCongr hcount).trans (consumerOrder C)) rest
        (L.useBase + 2 * j)) := fun j hj => by
    rw [← consumerWire_eq_allWires hD,
      (consumerWire_eq_circuitWire hD hC ⟨j, hcount ▸ hj⟩ : D.consumerWire i j = _),
      circuitConsumerMemory_wire C L _ rest ⟨j, hj⟩]
    rfl
  rw [upstream_eq_listPrevIdx? hl w k hk]
  rw [upstreamWith_fst_eq hD hB hK (upstreamWith_isSome_iff.1 (by rw [hu]; rfl))] at hu
  exact (Option.some.inj hu).symm

/-- Soundness of `Dag.terminalPortWith`: at a node whose code is that of `C`, an answer `some u`
equals `PairSweep.upstream` on `circuitConsumerMemory C` after all `L.count` consumers. -/
theorem terminalPortWith_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n m : ℕ} {C : Circuit signature n m}
    (hC : D.code i = C.code) {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem w u : ℕ}
    (hu : (D.terminalPortWith K D.allGates budget rem i L.wireCount w).1 = some u) :
    u = upstream L (circuitConsumerMemory C L ((finCongr hcount).trans (consumerOrder C)) rest)
      w L.count := by
  have htot : K.arity i + K.outputCount i = L.count := by
    rw [hcount, ← consumerCount_eq_length_orderedConsumers hC,
      consumerCount_eq D, (hK i).2.2, (hK i).2.1,
      Circuit.length_argSlots, dagArity]
  rw [terminalPortWith, htot] at hu
  exact upstreamWith_eq hD hB hK hC hcount rest le_rfl hu

/-- In a `Dag` whose children precede their parents, with a valid cache, `Dag.pairWordsWith`
reads consumer `k` of node `i` and its wire as `Dag.consumerAt` and `Dag.consumerWire` give them.
Only the upstream port depends on the search budget. -/
theorem pairWordsWith_fst {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {i : ℕ} (AG : List Bool) (budget rem n wireCount k : ℕ) :
    (D.pairWordsWith K AG budget rem n i wireCount k).1 = (do
      let c ← D.consumerAt i k
      let w ← D.consumerWire i k
      let u ← (D.upstreamWith K AG budget rem i wireCount w k).1
      let vertex := wireCount + k
      pure ![u, 3 * vertex, 3 * vertex + 1, dagConsumerOwner n (K.size i) c]) := by
  by_cases hi : i < D.nodes.length
  swap
  · -- Past the end, node `i` has empty code and so no consumers.
    have hn := D.code_of_getElem?_eq_none (List.getElem?_eq_none (Nat.le_of_not_gt hi))
    rw [consumerAt_eq_slots hD, hn]
    simp [pairWordsWith, dagCat, (hK i).2.2, (hK i).2.1, hn, Circuit.argSlots]
  have hconsEq : dagCat (K.arity i) (fun j => (D.argDesc K D.nodes.length i j).map Sum.inl)
      (fun o => if o < K.outputCount i then some (.inr o) else none) k =
      D.consumerAt i k := by
    rw [consumerAt, (hK i).2.2, (hK i).2.1, (D.cache_valid i).2.2, (D.cache_valid i).2.1]
    unfold dagCat
    split_ifs with hlt
    · dsimp only; rw [argAt_eq hD, argDesc_eq hD hK D.nodes.length i hi]
    · rfl
  unfold pairWordsWith
  dsimp only
  rw [hconsEq, consumerWire_eq_slots hD]
  cases D.consumerAt i k with
  | none => rfl
  | some c =>
    rcases c with ⟨g, a⟩ | o
    all_goals
      simp only [gateDesc_eq hD hK _ _ hi, outDesc_eq hD hK _ _ hi, Option.bind_eq_bind,
        Option.bind_some]
      split
      · rename_i h
        rw [h]
        rfl
      · rename_i w h
        rw [h, Option.bind_some]
        cases (D.upstreamWith K AG budget rem i wireCount w k).1 <;> rfl

/-- In a `Dag` whose children precede their parents, with a valid cache, `Dag.pairWordsWith`
answers `some` at every consumer `k` of node `i` when `Dag.upstreamWith` answers `some` for the
wire that consumer `k` reads. -/
theorem pairWordsWith_isSome {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {AG : List Bool} {budget rem n i wireCount k : ℕ}
    (hk : k < D.consumerCount i)
    (hup : ∀ w ∈ D.consumerWire i k, (D.upstreamWith K AG budget rem i wireCount w k).1.isSome) :
    (D.pairWordsWith K AG budget rem n i wireCount k).1.isSome := by
  have hwire : (D.consumerWire i k).isSome := by
    simpa [consumerWire_eq_allWires hD, consumerCount_eq] using hk
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hwire
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp ((consumerWire_eq_slots hD i k).symm.trans hw)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hup w hw)
  rw [pairWordsWith_fst hD hK]
  simp [hc, hw, hu]

/-- Soundness of `Dag.pairWordsWith`: at a node whose code is that of `C`, an answer `some vec` at
consumer `k` equals `PairSweep.pairWords` on `circuitConsumerMemory C`. Such an answer forces
`k < L.count`. -/
theorem pairWordsWith_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n m : ℕ} {C : Circuit signature n m}
    (hC : D.code i = C.code) {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem k : ℕ} {vec : Fin 4 → ℕ}
    (hvec : (D.pairWordsWith K D.allGates budget rem n i L.wireCount k).1 = some vec) :
    vec = pairWords L (circuitConsumerMemory C L ((finCongr hcount).trans (consumerOrder C)) rest)
      k := by
  set order : Fin L.count ≃ CircuitConsumer C :=
    (finCongr hcount).trans (consumerOrder C)
  rw [pairWordsWith_fst hD hK] at hvec
  dsimp only [Option.bind_eq_bind] at hvec
  -- An answer finds consumer `k`, so `k` is below the consumer count.
  have hk' : k < (orderedConsumers C).length := by
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hvec
    have h := (List.getElem?_eq_some_iff.mp ((consumerAt_eq_slots hD i k).symm.trans hc)).1
    rw [List.length_append, List.length_map, List.length_map, Circuit.length_argSlots,
      List.length_range] at h
    rw [← consumerCount_eq_length_orderedConsumers hC, consumerCount_eq]
    exact h
  have hk : k < L.count := by omega
  rw [consumerAt_eq_rawConsumer hD hC ⟨k, hk'⟩, consumerWire_eq_circuitWire hD hC ⟨k, hk'⟩] at hvec
  dsimp only [Option.bind_some] at hvec
  obtain ⟨u, hup, hvec⟩ := Option.bind_eq_some_iff.mp hvec
  rw [← Option.some.inj hvec]
  have hpair := circuitConsumerMemory_pair C L order rest ⟨k, hk⟩
  have hord : order ⟨k, hk⟩ = consumerOrder C ⟨k, hk'⟩ := rfl
  have hown : dagConsumerOwner n (K.size i) (rawConsumer C (consumerOrder C ⟨k, hk'⟩)) =
      circuitOwner C (consumerOrder C ⟨k, hk'⟩) := by
    rw [circuitOwner_eq_dagConsumerOwner, (hK i).1, hC, Circuit.length_code_fst]
  unfold pairWords
  rw [hpair.1, hpair.2, hord, ← upstreamWith_eq hD hB hK hC hcount rest (le_of_lt hk) hup, ← hown]

end Cslib.Circuits.Boolean.Dag

namespace Cslib.Circuits.Boolean

open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep (dagConsumerOwner)

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-! ### Bounded evaluators -/

/-- The step-bounded counterpart of `Dag.prevConsumerWith`, with the argument slots searched by
`argPrevBounded` and the outputs listed by `outPreimagesBounded`, both with the query `members`
and node fuel `D.nodes.length`. `prevConsumerBounded_eq` identifies it with
`Dag.prevConsumerWith` at fallback budget `4` under `ArgPrevRunOk` and `PreExecBound` at `i`. -/
def prevConsumerBounded (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (AG : List Bool) (outSteps cap preSteps rem i w k : ℕ) : PrevResult :=
  let fuel := D.nodes.length
  let Ai := K.arity i
  let Oi := K.outputCount i
  if k ≤ Ai then argPrevBounded members D K AG outSteps cap preSteps fuel rem i w k
  else
    let limOut := min (k - Ai) Oi
    if limOut = 0 then argPrevBounded members D K AG outSteps cap preSteps fuel rem i w Ai
    else match outPreimagesBounded members D K AG outSteps cap preSteps fuel i w with
      | none => .unknown
      | some opt =>
        match opt with
        | none => .unknown
        | some os =>
          match ((os.filter fun o => decide (o < limOut)).map some).foldr max none with
          | some o => .hit (Ai + o)
          | none => argPrevBounded members D K AG outSteps cap preSteps fuel rem i w Ai

/-- The step-bounded counterpart of `Dag.upstreamWith`, from `prevConsumerBounded`.
`upstreamBounded_eq` identifies it with `Dag.upstreamWith` at fallback budget `4` under
`ArgPrevRunOk` and `PreExecBound` at `i`. -/
def upstreamBounded (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (AG : List Bool) (outSteps cap preSteps rem i wireCount w k : ℕ) : Option ℕ :=
  match prevConsumerBounded members D K AG outSteps cap preSteps rem i w k with
  | .hit j => some (3 * (wireCount + j) + 2)
  | .miss => some (3 * w + 2)
  | .unknown => none

/-- The step-bounded counterpart of `Dag.terminalPortWith`: `upstreamBounded` at the consumer count
`K.arity i + K.outputCount i`. `terminalPortBounded_eq` identifies it with `Dag.terminalPortWith`
at fallback budget `4` under `ArgPrevRunOk` and `PreExecBound` at `i`. -/
def terminalPortBounded (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (AG : List Bool) (outSteps cap preSteps rem i wireCount w : ℕ) : Option ℕ :=
  upstreamBounded members D K AG outSteps cap preSteps rem i wireCount w
    (K.arity i + K.outputCount i)

/-- The step-bounded counterpart of `Dag.pairWordsWith`, as a tuple of the four words: consumer `k`
and its wire are found by `Dag.argDesc` with `gateDescBounded`, or by `outDescBounded`, each with
`outSteps` steps, and the upstream port by `upstreamBounded`. `pairWordsBounded_eq` identifies it
with `Dag.pairWordsWith` at fallback budget `4` under `ArgPrevRunOk` and `PreExecBound` at `i`. -/
def pairWordsBounded (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (AG : List Bool) (outSteps cap preSteps rem n i wireCount k : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  let fuel := D.nodes.length
  let Ai := K.arity i
  if k < Ai then
    match D.argDesc K fuel i k with
    | none => none
    | some (g, a) =>
      match (gateDescBounded D K outSteps fuel i g).bind fun x => x.2[a]? with
      | none => none
      | some w =>
        match upstreamBounded members D K AG outSteps cap preSteps rem i wireCount w k with
        | none => none
        | some u => some (u, 3 * (wireCount + k), 3 * (wireCount + k) + 1, 3 * (n + g) + a)
  else if k - Ai < K.outputCount i then
    match outDescBounded D K outSteps fuel i (k - Ai) with
    | none => none
    | some val =>
      match val with
      | none => none
      | some w =>
        match upstreamBounded members D K AG outSteps cap preSteps rem i wireCount w k with
        | none => none
        | some u =>
          some (u, 3 * (wireCount + k), 3 * (wireCount + k) + 1, 3 * (n + K.size i + (k - Ai)))
  else none

variable [DagCodeFamilyPrev F] {members : F → ℕ → ℕ → ℕ → List ℕ} {D : Dag WireExpr SubstExpr F}
  {K : DagCache} {outSteps cap preSteps : ℕ}

/-- Under `ArgPrevRunOk` and `PreExecBound` at node `i`, on a `Dag` whose children precede their
parents, with bounded wires and a valid cache, `prevConsumerBounded` with the `Dag.allGates` table
gives the answer of `Dag.prevConsumerWith` at fallback budget `4`. -/
theorem prevConsumerBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hok : ArgPrevRunOk members D K outSteps cap preSteps) {rem i w k : ℕ}
    (hPre : PreExecBound members D K outSteps cap i preSteps) :
    prevConsumerBounded members D K D.allGates outSteps cap preSteps rem i w k =
      (D.prevConsumerWith K D.allGates 4 rem i w k).1 := by
  have args (j : ℕ) := argPrevBounded_eq hD hB hK hok (fuel := D.nodes.length) (rem := rem)
    (i := i) (w := w) (k := j) le_rfl fun _ h => h
  unfold prevConsumerBounded Dag.prevConsumerWith
  dsimp only
  split_ifs with _ hlim
  · exact args k
  · exact args _
  -- Past the end, node `i` has no outputs, so this branch is not taken.
  have hi : i < D.nodes.length := by
    by_contra! h
    simp [(hK i).2.1, D.code_of_getElem?_eq_none (List.getElem?_eq_none h)] at hlim
  rw [outPreimagesBounded_eq hPre hi le_rfl]
  rcases D.outPreimagesDesc K D.allGates D.nodes.length i w with _ | os
  · rfl
  dsimp only
  cases ((os.filter fun o => decide (o < min (k - K.arity i) (K.outputCount i))).map some).foldr
      max none
  · exact args _
  · rfl

/-- Under the conditions of `prevConsumerBounded_eq`, `upstreamBounded` with the `Dag.allGates`
table gives the answer of `Dag.upstreamWith` at fallback budget `4`. -/
theorem upstreamBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hok : ArgPrevRunOk members D K outSteps cap preSteps) {rem i wireCount w k : ℕ}
    (hPre : PreExecBound members D K outSteps cap i preSteps) :
    upstreamBounded members D K D.allGates outSteps cap preSteps rem i wireCount w k =
      (D.upstreamWith K D.allGates 4 rem i wireCount w k).1 := by
  unfold upstreamBounded Dag.upstreamWith
  rw [prevConsumerBounded_eq hD hB hK hok hPre]
  dsimp only
  cases (D.prevConsumerWith K D.allGates 4 rem i w k).1 <;> rfl

/-- Under the conditions of `prevConsumerBounded_eq`, `terminalPortBounded` with the
`Dag.allGates` table gives the answer of `Dag.terminalPortWith` at fallback budget `4`. -/
theorem terminalPortBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hok : ArgPrevRunOk members D K outSteps cap preSteps) {rem i wireCount w : ℕ}
    (hPre : PreExecBound members D K outSteps cap i preSteps) :
    terminalPortBounded members D K D.allGates outSteps cap preSteps rem i wireCount w =
      (D.terminalPortWith K D.allGates 4 rem i wireCount w).1 :=
  upstreamBounded_eq hD hB hK hok hPre

/-- Under the conditions of `prevConsumerBounded_eq`, `pairWordsBounded` with the `Dag.allGates`
table gives the four words of `Dag.pairWordsWith` at fallback budget `4`. -/
theorem pairWordsBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hok : ArgPrevRunOk members D K outSteps cap preSteps) {rem n i wireCount k : ℕ}
    (hPre : PreExecBound members D K outSteps cap i preSteps) :
    pairWordsBounded members D K D.allGates outSteps cap preSteps rem n i wireCount k =
      (D.pairWordsWith K D.allGates 4 rem n i wireCount k).1.map fun v =>
        (v 0, v 1, v 2, v 3) := by
  by_cases hi : i < D.nodes.length
  swap
  · -- Past the end, node `i` has empty code and so no consumers.
    have hn := D.code_of_getElem?_eq_none (List.getElem?_eq_none (Nat.le_of_not_gt hi))
    simp [pairWordsBounded, Dag.pairWordsWith, dagCat, (hK i).2.2, (hK i).2.1, hn, Circuit.argSlots]
  have hOS := hok.outSteps_le i hi
  unfold pairWordsBounded Dag.pairWordsWith dagCat
  dsimp only
  split_ifs
  · rcases D.argDesc K D.nodes.length i k with _ | ⟨g, a⟩
    · rfl
    dsimp only [Option.map_some]
    rw [gateDescBounded_eq hD hB hK hi hOS]
    rcases (D.gateDesc K D.nodes.length i g).bind fun x => x.2[a]? with _ | w
    · rfl
    dsimp only
    rw [upstreamBounded_eq hD hB hK hok hPre]
    cases (D.upstreamWith K D.allGates 4 rem i wireCount w k).1 <;> simp [dagConsumerOwner]
  · dsimp only
    rw [outDescBounded_eq hD hB hK hi hOS]
    rcases D.outDesc K D.nodes.length i (k - K.arity i) with _ | w
    · rfl
    dsimp only
    rw [upstreamBounded_eq hD hB hK hok hPre]
    cases (D.upstreamWith K D.allGates 4 rem i wireCount w k).1 <;> simp [dagConsumerOwner]
  · rfl

end Cslib.Circuits.Boolean
