/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Scheme
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shared CCR reduction compiler for global-offset binary garbling

Library infrastructure (original shared construction; not a cited theorem or definition of
[ZahurRosulekEvans2015], [KolesnikovSchneider2008] or [ChoiKatzKumaresanZhou2012]).

Given a `WordGadget` `G`, a `RedGadget G` specifies each non-free gate's `numQuery` CCR queries at
the reserved tweaks `numQuery * g + j` (`j < numQuery`) and how to build its active output label and
ciphertext block from the oracle replies. Free gates (`G.isFreeTable tt = true`) make no queries,
XOR their argument labels and emit an empty block. Both `HalfGates.prvSimReduction` (`numQuery = 2`)
and `FreeXOR.prvSimReduction` (`numQuery = 8`) execute their canonical typed reductions while
transferring `IsOraclePPT` from this compiler via `runWith_buildView`.

## Main definitions

* `Cslib.Crypto.Garbling.GateGadget.RedGateIn`, `encRedGateIn`: per-gate input record and encoding.
* `Cslib.Crypto.Garbling.GateGadget.RedGadget`: per-gate CCR reduction gadget over a `WordGadget`.
* `Cslib.Crypto.Garbling.GateGadget.RedGadget.buildView`, `prvSimReduction`: single-circuit view
  builder and compiled `OracleDistinguisher` for a `prv.sim` adversary.
* `Cslib.Crypto.Garbling.GateGadget.RedGadget.IsPolyTime`: per-gate polynomial-time certificates.

## Main results

* `Cslib.Crypto.Garbling.GateGadget.uniformList_map_offsetKey_labels`: uniform coin-splitting law
  for an offset key and label block.
* `Cslib.Crypto.Garbling.GateGadget.RedGadget.isTweakUnique_prvSimReduction`: tweak uniqueness at
  every security parameter.
* `Cslib.Crypto.Garbling.GateGadget.RedGadget.exists_of_mem_support_runWith_prvSimReduction`: exact
  logged transcript length (`numQuery` per non-free gate on valid bounded queries, `0` otherwise).
* `Cslib.Crypto.Garbling.GateGadget.RedGadget.run_buildView`, `runWith_buildView`,
  `eval_run_prvSimReduction`: fixed-oracle and stateful-oracle execution equations.
* `Cslib.Crypto.Garbling.GateGadget.RedGadget.prvSimAdvantage_eq_ccr_of_prog`,
  `Cslib.Crypto.Garbling.GateGadget.RedGadget.prvSimAdvantage_eq_ccr`: exact `prv.sim`-to-CCR
  advantage transfer along an arbitrary query embedding.
* `Cslib.Crypto.Garbling.GateGadget.RedGadget.IsPolyTime.isOraclePPT_prvSimReduction`: uniform
  strict oracle-PPT certificate.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
* [S. G. Choi, J. Katz, R. Kumaresan, H.-S. Zhou, *On the Security of the "Free-XOR"
  Technique*][ChoiKatzKumaresanZhou2012]
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling.GateGadget

open Cslib.Circuits Probability Turing.MultiTapeTM

/-! ### Per-gate reduction input and gadget -/

/-- Per-gate word and plaintext inputs supplied to a `RedGadget` at each non-free gate. -/
structure RedGateIn where
  /-- Security parameter `k` (labels have `k + 2` bits, tweaks have `k` bits; encoded in unary). -/
  secParam : ℕ
  /-- Zero-based gate index `g` (encoded in unary). -/
  gate : ℕ
  /-- Active label word of the first argument wire. -/
  left : List Bool
  /-- Active label word of the second argument wire. -/
  right : List Bool
  /-- Plaintext value of the first argument wire. -/
  leftVal : Bool
  /-- Plaintext value of the second argument wire. -/
  rightVal : Bool
  /-- Plaintext value of the gate's output wire. -/
  outVal : Bool
  /-- Four-bit truth table `[G 0 0, G 0 1, G 1 0, G 1 1]` of the gate. -/
  table : List Bool
  /-- Fresh `(k + 2)`-bit gate coin label when `G.hasGateCoin = true`, or `[]` otherwise. -/
  gateCoin : List Bool

/-- Encoding of `RedGateIn`: unary `secParam`, unary `gate`, `left`, `right`, `leftVal`, `rightVal`,
`outVal`, `table`, and `gateCoin` in field order, with every field except the last framed. -/
enc_structure encRedGateIn : RedGateIn where
  secParam : encUnary, gate : encUnary, left : encBits, right : encBits,
  leftVal : encBool, rightVal : encBool, outVal : encBool,
  table : encBits, gateCoin : encBits

/-- Library infrastructure (no cited definition): per-gate CCR reduction gadget for a global-offset
`WordGadget` `G`. At each non-free gate `g`, the compiler issues `numQuery` queries at the tweaks
`BitString.lowBits k (numQuery * g + j)` for `j < numQuery`, using `queryLabel` and `queryBit`,
then computes the gate's active output label and concatenated ciphertext block via `outLabel` and
`outBlock`. -/
structure RedGadget (G : WordGadget) where
  /-- Number of CCR oracle queries issued per non-free gate. -/
  numQuery : ℕ
  /-- Label word for query slot `j` of a non-free gate. -/
  queryLabel : RedGateIn → ℕ → List Bool
  /-- Circular offset bit for query slot `j` of a non-free gate. -/
  queryBit : RedGateIn → ℕ → Bool
  /-- Active output label word of a non-free gate from its inputs and truncated oracle replies. -/
  outLabel : RedGateIn → List (List Bool) → List Bool
  /-- Concatenated ciphertext block of a non-free gate from its inputs and oracle replies. -/
  outBlock : RedGateIn → List (List Bool) → List Bool
  /-- Non-free active output labels have at most `k + 2` bits when `gateCoin` does. -/
  length_outLabel_le : ∀ (inp : RedGateIn) (rs : List (List Bool)),
    inp.gateCoin.length ≤ inp.secParam + 2 →
    (outLabel inp rs).length ≤ inp.secParam + 2
  /-- Non-free ciphertext blocks have at most `G.numCt * (k + 2)` bits when `gateCoin` has at most
  `k + 2` bits. -/
  length_outBlock_le : ∀ (inp : RedGateIn) (rs : List (List Bool)),
    inp.gateCoin.length ≤ inp.secParam + 2 →
    (outBlock inp rs).length ≤ G.numCt * (inp.secParam + 2)

/-! ### Shared coin-splitting lemma -/

/-- Uniform `((k + 1) + m * (k + 2))`-bit garbler coins split into an independent uniform offset
key `offsetKey k` and a uniform `α`-indexed family of labels read via `inputWord` along
`e : α ≃ Fin m`. -/
theorem uniformList_map_offsetKey_labels {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (e : α ≃ Fin m) (k : ℕ) :
    (BitString.uniformList ((k + 1) + m * (k + 2))).map
        (fun coins => (offsetKey k coins,
          fun a : α => labelOfWord k (inputWord k coins (e a)))) =
      PMF.uniformOfFintype (BitString (k + 1) × (α → BitString (k + 1) × Bool)) := by
  rw [BitString.uniformList_add, PMF.map_bind]
  calc _ = (BitString.uniformList (k + 1)).bind fun front =>
        ((BitString.uniformList (m * (k + 2))).map fun back (a : α) =>
          labelOfWord k (BitString.listRow (k + 2) (e a) back)).map
            fun Z => (BitString.ofList (k + 1) front, Z) := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun front hfront => ?_
        have hlen := BitString.length_of_mem_support_uniformList hfront
        rw [PMF.map_comp, PMF.map_comp]
        congr 1
        funext back
        refine Prod.ext (BitString.ofList_append_of_le hlen.ge _) (funext fun a => ?_)
        simp only [Function.comp_apply, inputWord, List.drop_left' hlen]
    _ = _ := by
        rw [uniformList_map_labelOfWord_equiv e k, ← PMF.uniformOfFintype_prod,
          ← BitString.uniformList_ofList, PMF.bind_map]
        rfl

/-! ### Gate-loop records and compiled reduction -/

/-- Read-only parameters carried through the reduction's gate loop. -/
private structure GateLoopData where
  /-- Security parameter `k` (encoded in unary). -/
  param : ℕ
  /-- Input wire count `n` (encoded in unary). -/
  inputCount : ℕ
  /-- Gate records `(A, B, table)` of the circuit, in topological order. -/
  gates : List (ℕ × ℕ × List Bool)
  /-- Plaintext values of all wires of the circuit on the chosen input. -/
  wireValues : List Bool
  /-- Sampled label coins (`n` or `n + q` blocks of `k + 2` bits). -/
  coins : List Bool

/-- Mutable state threaded through the reduction's gate loop. -/
private structure GateLoopState where
  /-- Active label words for the wires processed so far. -/
  labels : List (List Bool)
  /-- Ciphertext block (empty for free gates) for each gate processed so far. -/
  blocks : List (List Bool)

private def nextGate (d : GateLoopData) (labels : List (List Bool)) : ℕ × ℕ × List Bool :=
  d.gates.getD (labels.length - d.inputCount) (0, 0, [])

private def leftArg (d : GateLoopData) (labels : List (List Bool)) : ℕ :=
  min (labels.length + 1) (nextGate d labels).1 - 1

private def rightArg (d : GateLoopData) (labels : List (List Bool)) : ℕ :=
  min (labels.length + 1) (nextGate d labels).2.1 - 1

private def mkGateIn (G : WordGadget) (d : GateLoopData) (labels : List (List Bool)) : RedGateIn :=
  let g := labels.length - d.inputCount
  let ia := leftArg d labels
  let ib := rightArg d labels
  { secParam := d.param
    gate := g
    left := labels.getD ia []
    right := labels.getD ib []
    leftVal := d.wireValues.getD ia false
    rightVal := d.wireValues.getD ib false
    outVal := d.wireValues.getD (d.inputCount + g) false
    table := (nextGate d labels).2.2
    gateCoin := if G.hasGateCoin then
        BitString.listRow (d.param + 2) (d.inputCount + g) d.coins
      else [] }

private def reductionView (G : WordGadget) (k : ℕ) (f : ConventionalCircuit)
    (ws coins : List Bool) (st : GateLoopState) : PrvView where
  fn := PointPermute.encFn ((k, f.n, f.m, f.gateList.length),
    taggedBody 1 G.freeTag f.n f.gateList.length 0
      (fun g => (f.gateList.getD g (0, 0, [])).1)
      (fun g => (f.gateList.getD g (0, 0, [])).2.1)
      (fun g => G.isFreeTable (f.gateList.getD g (0, 0, [])).2.2)
      (fun g _ _ _ => st.blocks.getD g []))
  input := ((List.range f.n).map fun i => BitString.listRow (k + 2) i coins).flatten
  decInfo := (List.range f.m).map fun o =>
    colourWord k (st.labels.getD (f.n + f.gateList.length - f.m + o) []) ^^
      ws.getD (f.n + f.gateList.length - f.m + o) false

namespace RedGadget

variable {G : WordGadget} (R : RedGadget G)

private def slotRequest (inp : RedGateIn) (j : ℕ) : List Bool :=
  R.queryLabel inp j ++
    (BitString.lowBits inp.secParam (R.numQuery * inp.gate + j) ++ [R.queryBit inp j])

private noncomputable def queryGate (inp : RedGateIn) : FunctionOracleComp Unit
    (List (List Bool)) :=
  OracleComp.iterate R.numQuery
    (fun rs => replyStepWord (inp.secParam + 2) (R.slotRequest inp rs.length) rs) []

private noncomputable def reductionStep (d : GateLoopData) (st : GateLoopState) :
    FunctionOracleComp Unit GateLoopState :=
  if G.isFreeTable (nextGate d st.labels).2.2 then
    pure ⟨st.labels ++ [(List.zipWith xor (st.labels.getD (leftArg d st.labels) [])
        (st.labels.getD (rightArg d st.labels) [])).take (d.param + 2)],
      st.blocks ++ [[]]⟩
  else do
    let inp := mkGateIn G d st.labels
    let rs ← R.queryGate inp
    pure ⟨st.labels ++ [R.outLabel inp rs], st.blocks ++ [R.outBlock inp rs]⟩

/-- Run `R`'s gate-by-gate oracle loop on circuit `f`, input `x` and sampled label coins `coins`
at parameter `k`, and return the assembled privacy view `(F, X, d)`. -/
noncomputable def buildView (k : ℕ) (f : ConventionalCircuit) (x coins : List Bool) :
    FunctionOracleComp Unit PrvView := do
  let ws := f.wires x f.q
  let st ← OracleComp.iterate f.q (R.reductionStep ⟨k, f.n, f.gateList, ws, coins⟩)
    ⟨BitString.listRows f.n (k + 2) coins, []⟩
  pure (reductionView G k f ws coins st)

/-- The compiled CCR reduction for a `prv.sim` adversary `B` over circuit type `Fn`: runs
`B.choose ()`; when `x` has `f.n` bits and `R.numQuery * f.q ≤ 2 ^ k`, samples the active label
coins (`n + q` labels if `G.hasGateCoin`, else `n`), calls `buildView`, and hands the view to
`B.guess`; otherwise runs `B.guess` on `⊥` without querying. -/
@[expose] noncomputable def prvSimReduction {Fn σ : Type} (toConv : Fn → ConventionalCircuit)
    (B : ℕ → PrvSimAdversary Fn σ) : OracleDistinguisher :=
  fun k _ => do
    let (query, state) ← ProbOracleComp.sample ((B k).choose ())
    if query.input.length = (toConv query.fn).n ∧
        R.numQuery * (toConv query.fn).q ≤ 2 ^ k then do
      let coins ← ProbOracleComp.sample (BitString.sampleList
        ((if G.hasGateCoin then (toConv query.fn).n + (toConv query.fn).q
          else (toConv query.fn).n) * (k + 2)))
      let view ← R.buildView k (toConv query.fn) query.input coins
      ProbOracleComp.sample ((B k).guess state (some view))
    else ProbOracleComp.sample ((B k).guess state none)

/-! ### Legality (tweak uniqueness) -/

private theorem tweakCost_request_le (k idx : ℕ) (t : BitString k) (a : List Bool) (c : Bool) :
    CCR.tweakCost k t ((), a ++ (BitString.lowBits k idx ++ [c])) ≤
      if BitString.lowBits k idx = List.ofFn t then 1 else 0 := by
  unfold CCR.tweakCost
  split_ifs with h₁ h₂
  · exact le_rfl
  · obtain ⟨hlen, htw⟩ := h₁
    have ha : a.length = k + 2 := by
      simp only [List.length_append, BitString.length_lowBits, List.length_singleton] at hlen
      omega
    rw [List.drop_left' ha, List.take_left' (BitString.length_lowBits k idx)] at htw
    exact absurd htw h₂
  · exact Nat.zero_le _
  · exact le_rfl

private theorem lowBits_budget_add {k off a b : ℕ} (hbound : off + (a + b) ≤ 2 ^ k)
    (t : BitString k) :
    (if ∃ j < a, BitString.lowBits k (off + j) = List.ofFn t then 1 else 0) +
      (if ∃ j < b, BitString.lowBits k (off + a + j) = List.ofFn t then 1 else 0) ≤
      if ∃ j < a + b, BitString.lowBits k (off + j) = List.ofFn t then 1 else 0 := by
  by_cases h₁ : ∃ j < a, BitString.lowBits k (off + j) = List.ofFn t
  · obtain ⟨i, hi, hit⟩ := h₁
    have h₂ : ¬ ∃ j < b, BitString.lowBits k (off + a + j) = List.ofFn t := by
      rintro ⟨j, hj, hjt⟩
      have := BitString.lowBits_injective_of_lt (by omega : off + i < 2 ^ k)
        (by omega : off + a + j < 2 ^ k) (hit.trans hjt.symm)
      omega
    have h₃ : ∃ j < a + b, BitString.lowBits k (off + j) = List.ofFn t :=
      ⟨i, by omega, hit⟩
    simp [show ∃ j < a, BitString.lowBits k (off + j) = List.ofFn t from ⟨i, hi, hit⟩, h₂, h₃]
  · by_cases h₂ : ∃ j < b, BitString.lowBits k (off + a + j) = List.ofFn t
    · obtain ⟨j, hj, hjt⟩ := h₂
      have h₃ : ∃ m < a + b, BitString.lowBits k (off + m) = List.ofFn t :=
        ⟨a + j, by omega, by rwa [← Nat.add_assoc]⟩
      simp [h₁, show ∃ j < b, BitString.lowBits k (off + a + j) = List.ofFn t from ⟨j, hj, hjt⟩, h₃]
    · simp [h₁, h₂]

private theorem isCostBounded_iterate_slotRequest (inp : RedGateIn) (t : BitString inp.secParam)
    (m : ℕ) (hm : R.numQuery * inp.gate + m ≤ 2 ^ inp.secParam) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (CCR.tweakCost inp.secParam t))
      (OracleComp.iterate m
        (fun rs => replyStepWord (inp.secParam + 2) (R.slotRequest inp rs.length) rs) [])
      (if ∃ j < m, BitString.lowBits inp.secParam (R.numQuery * inp.gate + j) = List.ofFn t
        then 1 else 0) ∧
    ∀ rs ∈ (OracleComp.iterate m
        (fun rs => replyStepWord (inp.secParam + 2) (R.slotRequest inp rs.length) rs) []).support,
      rs.length = m := by
  induction m with
  | zero =>
    refine ⟨OracleComp.IsCostBounded.pure _ _, fun rs hrs => ?_⟩
    supp_cases hrs [OracleComp.iterate_zero]
    rfl
  | succ m ih =>
    obtain ⟨hcost, hlen⟩ := ih (by omega)
    rw [OracleComp.iterate_succ]
    refine ⟨(hcost.bind_on_support
        (m := if BitString.lowBits inp.secParam (R.numQuery * inp.gate + m) = List.ofFn t
          then 1 else 0)
        fun rs hrs => ?_).mono ?_,
      fun rs hrs => ?_⟩
    · refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.isCostBounded_query _ _))).mono ?_
      rw [hlen rs hrs]
      exact tweakCost_request_le inp.secParam _ t _ _
    · have hstep := lowBits_budget_add (k := inp.secParam) (off := R.numQuery * inp.gate)
        (a := m) (b := 1) hm t
      simpa only [Nat.lt_one_iff, exists_eq_left, Nat.add_zero] using hstep
    · supp_cases hrs [replyStepWord]
      simp [hlen _ ‹_›]

private theorem exists_of_mem_support_reductionStep {d : GateLoopData} {st next : GateLoopState}
    (hnext : next ∈ (R.reductionStep d st).support) :
    ∃ label block, next = ⟨st.labels ++ [label], st.blocks ++ [block]⟩ ∧
      label.length ≤ d.param + 2 ∧ block.length ≤ G.numCt * (d.param + 2) := by
  supp_cases hnext [reductionStep]
  · exact ⟨_, _, rfl, List.length_take_le _ _, Nat.zero_le _⟩
  · have hcoin : (mkGateIn G d st.labels).gateCoin.length ≤ (mkGateIn G d st.labels).secParam + 2 :=
      by dsimp only [mkGateIn]; split <;> simp
    exact ⟨_, _, rfl, R.length_outLabel_le _ _ hcoin, R.length_outBlock_le _ _ hcoin⟩

private theorem isCostBounded_iterate_reductionStep (d : GateLoopData) (t : BitString d.param)
    (init : GateLoopState) (hinit : init.labels.length = d.inputCount)
    (c : ℕ) (hc : R.numQuery * c ≤ 2 ^ d.param) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (CCR.tweakCost d.param t))
      (OracleComp.iterate c (R.reductionStep d) init)
      (if ∃ j < R.numQuery * c, BitString.lowBits d.param j = List.ofFn t then 1 else 0) ∧
    ∀ st ∈ (OracleComp.iterate c (R.reductionStep d) init).support,
      st.labels.length = d.inputCount + c := by
  induction c with
  | zero =>
    refine ⟨OracleComp.IsCostBounded.pure _ _, fun st hst => ?_⟩
    supp_cases hst [OracleComp.iterate_zero]
    exact hinit
  | succ c ih =>
    have hmul : R.numQuery * (c + 1) = R.numQuery * c + R.numQuery := Nat.mul_succ _ _
    obtain ⟨hcost, hlen⟩ := ih (by omega)
    rw [OracleComp.iterate_succ]
    refine ⟨(hcost.bind_on_support
        (m := if ∃ j < R.numQuery, BitString.lowBits d.param (R.numQuery * c + j) = List.ofFn t
          then 1 else 0)
        fun st hst => ?_).mono ?_, fun st hst => ?_⟩
    · unfold reductionStep
      split
      · exact OracleComp.IsCostBounded.pure _ _
      · have hgate : (mkGateIn G d st.labels).gate = c := by
          simp [mkGateIn, hlen st hst]
        have hq := (R.isCostBounded_iterate_slotRequest (mkGateIn G d st.labels) t R.numQuery
          (by
            change R.numQuery * (mkGateIn G d st.labels).gate + R.numQuery ≤ 2 ^ d.param
            rw [hgate]
            omega)).1
        rw [hgate] at hq
        exact hq.bind_pure.mono (by simp [mkGateIn])
    · rw [hmul]
      simpa only [Nat.zero_add] using
        lowBits_budget_add (k := d.param) (off := 0) (a := R.numQuery * c) (b := R.numQuery)
          (by omega) t
    · supp_cases hst with ⟨st', hst', hnext⟩
      obtain ⟨label, block, rfl, -, -⟩ := R.exists_of_mem_support_reductionStep hnext
      simp [hlen st' hst', Nat.add_assoc]

/-- At every security parameter `k`, the compiled reduction `R.prvSimReduction`, adapted through
`CCR.codec k`, queries each `k`-bit tweak at most once on every execution path. -/
theorem isTweakUnique_prvSimReduction {Fn σ : Type} (toConv : Fn → ConventionalCircuit)
    (B : ℕ → PrvSimAdversary Fn σ) (k : ℕ) :
    CCR.IsTweakUnique ((CCR.codec k).adapt (R.prvSimReduction toConv B k [])) := by
  intro t
  refine (CCR.codec k).isCostBounded_adapt (wordCost := CCR.tweakCost k t)
    (CCR.tweakCost_encodeQuery k t) ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun ⟨query, state⟩ => ?_
  dsimp only
  by_cases hguard : query.input.length = (toConv query.fn).n ∧
      R.numQuery * (toConv query.fn).q ≤ 2 ^ k
  · rw [ite_eq_left hguard]
    refine ProbOracleComp.isCostBounded_sample_bind fun coins => ?_
    have hloop := (R.isCostBounded_iterate_reductionStep
      ⟨k, (toConv query.fn).n, (toConv query.fn).gateList,
        (toConv query.fn).wires query.input (toConv query.fn).q, coins⟩
      t ⟨BitString.listRows (toConv query.fn).n (k + 2) coins, []⟩
      (by simp) (toConv query.fn).q hguard.2).1
    exact (hloop.bind_pure.bind_zero_right fun _ =>
      ProbOracleComp.isCostBounded_sample _ _).mono (by split_ifs <;> omega)
  · rw [ite_eq_right hguard]
    exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)

/-! ### Exact logged transcript length -/

private theorem length_transcript_iterate_replyStepWord {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (len : ℕ) (req : ℕ → List Bool) (m : ℕ) (s : State)
    (tr₀ : OracleComp.Transcript fun _ : Unit × List Bool => List Bool)
    {rs : List (List Bool)} {s' : State}
    {tr : OracleComp.Transcript fun _ : Unit × List Bool => List Bool}
    (h : (rs, s', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
      (OracleComp.iterate m (fun rs => replyStepWord len (req rs.length) rs) [])
      (s, tr₀)).support) :
    tr.length = tr₀.length + m := by
  induction m generalizing rs s' tr with
  | zero =>
    supp_cases h [runWith_norm, OracleComp.iterate_zero]
    rfl
  | succ m ih =>
    supp_cases h [runWith_norm, OracleComp.iterate_succ, replyStepWord, OracleComp.withTranscript]
    have := ih ‹_›
    simp only [List.length_cons]
    omega

private theorem length_transcript_iterate_reductionStep {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (d : GateLoopData) (init : GateLoopState) (hinit : init.labels.length = d.inputCount)
    {c : ℕ} (hc : c ≤ d.gates.length) (s : State)
    (tr₀ : OracleComp.Transcript fun _ : Unit × List Bool => List Bool)
    {st : GateLoopState} {s' : State}
    {tr : OracleComp.Transcript fun _ : Unit × List Bool => List Bool}
    (h : (st, s', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
      (OracleComp.iterate c (R.reductionStep d) init) (s, tr₀)).support) :
    st.labels.length = d.inputCount + c ∧
      tr.length = tr₀.length + R.numQuery *
        ((d.gates.take c).countP fun gate => !G.isFreeTable gate.2.2) := by
  induction c generalizing st s' tr with
  | zero =>
    supp_cases h [runWith_norm, OracleComp.iterate_zero]
    exact ⟨hinit, by simp⟩
  | succ c ih =>
    have hclt : c < d.gates.length := hc
    supp_cases h [runWith_norm, OracleComp.iterate_succ] with ⟨⟨st₁, s₁, tr₁⟩, h₁, h₂⟩
    obtain ⟨hlen₁, htr₁⟩ := ih hclt.le h₁
    have hnext : nextGate d st₁.labels = d.gates[c] := by
      simp [nextGate, hlen₁, List.getD_eq_getElem?_getD, hclt]
    rw [List.take_add_one, List.getElem?_eq_getElem hclt, Option.toList_some, List.countP_append,
      List.countP_singleton]
    unfold reductionStep at h₂
    rw [hnext] at h₂
    cases hfr : G.isFreeTable d.gates[c].2.2
    · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h₂ ⊢
      supp_cases h₂ [runWith_norm, queryGate] with ⟨⟨rs, s₂, tr₂⟩, hrs, hst, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      subst hst
      have hqlen := length_transcript_iterate_replyStepWord oracle _ _ R.numQuery s₁ tr₁ hrs
      refine ⟨by simp [hlen₁, Nat.add_assoc], ?_⟩
      rw [hqlen, htr₁, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    · simp only [hfr, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.add_zero] at h₂ ⊢
      supp_cases h₂ [runWith_norm]
      exact ⟨by simp [hlen₁, Nat.add_assoc], htr₁⟩

/-- On any logged execution of `R.prvSimReduction toConv B k []` against a stateful function oracle,
the transcript length is determined by the adversary's chosen query: `R.numQuery` requests per
non-free gate when the query is valid and `R.numQuery * f.q ≤ 2 ^ k`, and `0` otherwise. -/
theorem exists_of_mem_support_runWith_prvSimReduction {Fn σ State : Type}
    (toConv : Fn → ConventionalCircuit) (B : ℕ → PrvSimAdversary Fn σ) (k : ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) {s s' : State} {result : Bool}
    {transcript : OracleComp.Transcript fun _ : Unit × List Bool => List Bool}
    (hmem : (result, s', transcript) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (R.prvSimReduction toConv B k []) (s, [])).support) :
    ∃ q st, (q, st) ∈ (ProbComp.eval ((B k).choose ())).support ∧
      transcript.length =
        if q.input.length = (toConv q.fn).n ∧ R.numQuery * (toConv q.fn).q ≤ 2 ^ k then
          R.numQuery * (List.ofFn fun g : Fin (toConv q.fn).q =>
            G.isFreeTable (truthTable ((toConv q.fn).G g))).count false
        else 0 := by
  supp_cases hmem [runWith_norm, prvSimReduction] with ⟨⟨q, st⟩, hq, h₂⟩
  refine ⟨q, st, hq, ?_⟩
  by_cases hguard : q.input.length = (toConv q.fn).n ∧ R.numQuery * (toConv q.fn).q ≤ 2 ^ k
  · rw [ite_eq_left hguard] at h₂ ⊢
    supp_cases h₂ [runWith_norm] with ⟨coins, -, ⟨v, s₁, tr₁⟩, hbv, -, -, -, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    supp_cases hbv [runWith_norm, buildView] with ⟨⟨st', s₂, tr₂⟩, hloop, -, hpair₂⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair₂
    have htr := (R.length_transcript_iterate_reductionStep oracle _ _ (by simp)
      (by simp : (toConv q.fn).q ≤ (toConv q.fn).gateList.length) s [] hloop).2
    rw [htr, List.length_nil, Nat.zero_add,
      List.take_of_length_le (by simp : (toConv q.fn).gateList.length ≤ (toConv q.fn).q),
      List.count_eq_countP]
    congr 1
    simp only [ConventionalCircuit.gateList, truthTable, List.ofFn_eq_map, List.countP_map]
    rfl
  · rw [ite_eq_right hguard] at h₂ ⊢
    supp_cases h₂ [runWith_norm]
    rfl

/-! ### Execution against a fixed oracle -/

private theorem run_queryGate {k : ℕ} (inp : RedGateIn) (hk : inp.secParam = k)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool)
    (qs : Fin R.numQuery → CCR.Query (BitString (k + 1) × Bool) (BitString k))
    (hqs : ∀ j : Fin R.numQuery,
      R.queryLabel inp j = labelBits (qs j).label ∧
        BitString.lowBits k (R.numQuery * inp.gate + j) = List.ofFn (qs j).tweak ∧
        R.queryBit inp j = (qs j).bit) :
    ProbOracleComp.run (R.queryGate inp) ((CCR.codec k).functionOracle fun q => pure (O q)) =
      pure (List.ofFn fun j : Fin R.numQuery => labelBits (O (qs j))) := by
  unfold queryGate
  rw [hk, run_iterate_replyStepWord (k + 2) R.numQuery (R.slotRequest inp)
      ((CCR.codec k).functionOracle fun q => (pure (O q) : ProbComp _))
      (fun idx => if h : idx < R.numQuery then labelBits (O (qs ⟨idx, h⟩)) else [])
      (fun idx hidx => by
        obtain ⟨hl, ht, hb⟩ := hqs ⟨idx, hidx⟩
        have henc : ((), R.slotRequest inp idx) = (CCR.codec k).encodeQuery (qs ⟨idx, hidx⟩) := by
          simp only [slotRequest, hk, hl, ht, hb, CCR.codec]
        rw [henc, CCR.functionOracle_codec_encodeQuery, dite_eq_left hidx])]
  congr 1
  rw [List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [j.isLt, ↓reduceDIte]
  exact List.take_of_length_le (by simp)

private def labelsUpTo {k n sz : ℕ} (E : Wire n sz → BitString (k + 1) × Bool) (s : ℕ) :
    List (List Bool) :=
  (List.ofFn fun v : Fin (n + sz) => labelBits (E (Wire.ofNat v v.isLt))).take (n + s)

private def blocksUpTo (G : WordGadget) (f : ConventionalCircuit)
    (blk : Fin f.q → List Bool) (s : ℕ) : List (List Bool) :=
  (List.ofFn fun g : Fin f.q =>
    if G.isFreeTable (truthTable (f.G g)) then [] else blk g).take s

section Run

variable {k : ℕ} (f : ValidCircuit) (x coins : List Bool)
  (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool)
  {leftW rightW : Fin f.val.q → Wire f.val.n f.val.q} {outputs : Fin f.val.m → Wire f.val.n f.val.q}
  {trace : Wire f.val.n f.val.q → Bool}
  (E : Wire f.val.n f.val.q → BitString (k + 1) × Bool) (blk : Fin f.val.q → List Bool)

private def stepGateIn (g : Fin f.val.q) : RedGateIn :=
  ⟨k, g.val, labelBits (E (leftW g)), labelBits (E (rightW g)),
    trace (leftW g), trace (rightW g), trace (.gate g), truthTable (f.val.G g),
    if G.hasGateCoin then BitString.listRow (k + 2) (f.val.n + g.val) coins else []⟩

private theorem stepData_eq {k : ℕ} (f : ValidCircuit) (x coins : List Bool)
    (E : Wire f.val.n f.val.q → BitString (k + 1) × Bool)
    {leftW rightW : Fin f.val.q → Wire f.val.n f.val.q}
    (g : Fin f.val.q)
    (hlg : (leftW g).toNat = f.val.A g - 1) (hrg : (rightW g).toNat = f.val.B g - 1) :
    let d : GateLoopData := ⟨k, f.val.n, f.val.gateList, f.val.wires x f.val.q, coins⟩
    let ls := labelsUpTo E g.val
    ls.length = f.val.n + g.val ∧
      nextGate d ls = (f.val.A g, f.val.B g, truthTable (f.val.G g)) ∧
      leftArg d ls = (leftW g).toNat ∧
      rightArg d ls = (rightW g).toNat ∧
      ls.getD (leftW g).toNat [] = labelBits (E (leftW g)) ∧
      ls.getD (rightW g).toNat [] = labelBits (E (rightW g)) := by
  intro d ls
  have hAB : f.val.A g < f.val.B g := f.property.A_lt_B g
  have hBg : f.val.B g < f.val.n + 1 + g.val := f.property.B_lt_gate g
  have hlen : ls.length = f.val.n + g.val := by
    simp only [ls, labelsUpTo, List.length_take, List.length_ofFn]
    omega
  have hnext : nextGate d ls = (f.val.A g, f.val.B g, truthTable (f.val.G g)) := by
    rw [nextGate, hlen, Nat.add_sub_cancel_left, gateList_getD]
  refine ⟨hlen, hnext, ?_, ?_, ?_, ?_⟩
  · simp only [leftArg, hnext, hlen, hlg]
    omega
  · simp only [rightArg, hnext, hlen, hrg]
    omega
  · exact (PointPermute.getD_take_labels E (by omega) (by omega)).trans (by rw [Wire.ofNat_toNat])
  · exact (PointPermute.getD_take_labels E (by omega) (by omega)).trans (by rw [Wire.ofNat_toNat])

private theorem labelsUpTo_zero {k n sz : ℕ} (coins : List Bool)
    (E : Wire n sz → BitString (k + 1) × Bool)
    (hinit : ∀ i : Fin n, E (.input i) = labelOfWord k (BitString.listRow (k + 2) i coins)) :
    BitString.listRows n (k + 2) coins = labelsUpTo E 0 := by
  refine List.ext_getElem (by simp [labelsUpTo]) fun i h₁ _ => ?_
  simp only [BitString.length_listRows] at h₁
  simp [labelsUpTo, BitString.listRows,
    show (Wire.ofNat i (by omega) : Wire n sz) = .input ⟨i, h₁⟩ from
      Wire.toNat_injective (by simp),
    hinit ⟨i, h₁⟩, labelBits_labelOfWord (BitString.length_listRow _ _ _)]

private theorem labelsUpTo_succ {k n sz : ℕ} (E : Wire n sz → BitString (k + 1) × Bool)
    (g : Fin sz) :
    labelsUpTo E (g.val + 1) = labelsUpTo E g.val ++ [labelBits (E (.gate g))] := by
  simp [labelsUpTo, ← Nat.add_assoc, List.take_add_one, Nat.add_lt_add_left g.isLt _,
    show (Wire.ofNat (n + g.val) (Nat.add_lt_add_left g.isLt _) : Wire n sz) =
      .gate g from Wire.toNat_injective (by simp)]

private theorem blocksUpTo_succ (G : WordGadget) (f : ConventionalCircuit)
    (blk : Fin f.q → List Bool) (g : Fin f.q) :
    blocksUpTo G f blk (g.val + 1) = blocksUpTo G f blk g.val ++
      [if G.isFreeTable (truthTable (f.G g)) then [] else blk g] := by
  simp [blocksUpTo, List.take_add_one, g.isLt]

private theorem run_reductionStep
    (hleft : ∀ g, (leftW g).toNat = f.val.A g - 1)
    (hright : ∀ g, (rightW g).toNat = f.val.B g - 1)
    (htrace : ∀ w, (f.val.wires x f.val.q).getD w.toNat false = trace w)
    (g : Fin f.val.q)
    (hfree : G.isFreeTable (truthTable (f.val.G g)) = true →
      E (.gate g) = E (leftW g) + E (rightW g))
    (hnonfree : G.isFreeTable (truthTable (f.val.G g)) = false →
      let inp := stepGateIn (G := G) f coins E (leftW := leftW) (rightW := rightW)
        (trace := trace) g
      ∃ qs : Fin R.numQuery → CCR.Query (BitString (k + 1) × Bool) (BitString k),
        (∀ j : Fin R.numQuery, R.queryLabel inp j = labelBits (qs j).label ∧
          BitString.lowBits k (R.numQuery * g.val + j) = List.ofFn (qs j).tweak ∧
          R.queryBit inp j = (qs j).bit) ∧
        R.outLabel inp (List.ofFn fun j => labelBits (O (qs j))) = labelBits (E (.gate g)) ∧
        R.outBlock inp (List.ofFn fun j => labelBits (O (qs j))) = blk g) :
    ProbOracleComp.run (R.reductionStep
        ⟨k, f.val.n, f.val.gateList, f.val.wires x f.val.q, coins⟩
        ⟨labelsUpTo E g.val, blocksUpTo G f.val blk g.val⟩)
        ((CCR.codec k).functionOracle fun q => pure (O q)) =
      pure ⟨labelsUpTo E (g.val + 1), blocksUpTo G f.val blk (g.val + 1)⟩ := by
  let ls := labelsUpTo E g.val
  let d : GateLoopData := ⟨k, f.val.n, f.val.gateList, f.val.wires x f.val.q, coins⟩
  obtain ⟨hlen, hnext, hl, hr, hla, hlb⟩ := stepData_eq f x coins E g (hleft g) (hright g)
  change ls.length = _ at hlen
  change nextGate d ls = _ at hnext
  change leftArg d ls = _ at hl
  change rightArg d ls = _ at hr
  change ls.getD (leftW g).toNat [] = _ at hla
  change ls.getD (rightW g).toNat [] = _ at hlb
  have hlabels : labelsUpTo E (g.val + 1) = ls ++ [labelBits (E (.gate g))] :=
    labelsUpTo_succ E g
  change ProbOracleComp.run (R.reductionStep d ⟨ls, _⟩) _ = _
  simp only [reductionStep, hlabels, blocksUpTo_succ, hnext, hl, hr, hla, hlb]
  cases hfr : G.isFreeTable (truthTable (f.val.G g))
  · obtain ⟨qs, hqs, hout, hblk⟩ := hnonfree hfr
    have hinp : mkGateIn G d ls =
        stepGateIn (G := G) f coins E (leftW := leftW) (rightW := rightW) (trace := trace) g := by
      simp only [mkGateIn, stepGateIn, hnext, hlen, hl, hr, hla, hlb, d, Nat.add_sub_cancel_left,
        htrace, show (f.val.wires x f.val.q).getD (f.val.n + g.val) false = trace (.gate g) from
          htrace (.gate g)]
    simp only [Bool.false_eq_true, ↓reduceIte, hinp, ProbOracleComp.run_bind]
    rw [R.run_queryGate (k := k) _ rfl O qs hqs, pure_bind, ProbOracleComp.run_pure, hout, hblk]
  · simp only [↓reduceIte, ProbOracleComp.run_pure, ← labelBits_add, d,
      List.take_of_length_le (length_labelBits _).le, hfree hfr]

private theorem reductionView_eq_of_labels
    (hout : ∀ o, (outputs o).toNat = f.val.n + f.val.q - f.val.m + o.val)
    (htrace : ∀ w, (f.val.wires x f.val.q).getD w.toNat false = trace w)
    (hinit : ∀ i : Fin f.val.n,
      E (.input i) = labelOfWord k (BitString.listRow (k + 2) i coins)) :
    reductionView G k f.val (f.val.wires x f.val.q) coins
        ⟨labelsUpTo E f.val.q, blocksUpTo G f.val blk f.val.q⟩ =
      { fn := PointPermute.encFn ((k, f.val.n, f.val.m, f.val.q),
          (List.ofFn fun g : Fin f.val.q =>
            let isFree := G.isFreeTable (truthTable (f.val.G g))
            BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q) (f.val.A g) ++
              BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q) (f.val.B g) ++
              [isFree == G.freeTag] ++ if isFree then [] else blk g).flatten)
        input := (List.ofFn fun i : Fin f.val.n => labelBits (E (.input i))).flatten
        decInfo := List.ofFn fun o : Fin f.val.m => (E (outputs o)).2 + trace (outputs o) } := by
  have hm : f.val.m ≤ f.val.q := f.property.m_le_q
  simp only [reductionView, PrvView.mk.injEq, ConventionalCircuit.length_gateList,
    List.map_range_eq_ofFn]
  refine ⟨?_, ?_, ?_⟩
  · rw [taggedBody_eq_ofFn f.val.A f.val.B (fun g => G.isFreeTable (truthTable (f.val.G g)))
      (fun g _ => (blocksUpTo G f.val blk f.val.q).getD g.val [])
      (fun g => by rw [gateList_getD]) (fun g => by rw [gateList_getD])
      (fun g => by rw [gateList_getD]) (fun _ _ => rfl)]
    refine congrArg (fun b => PointPermute.encFn (_, b.flatten))
      (congrArg List.ofFn (funext fun g => ?_))
    cases hfr : G.isFreeTable (truthTable (f.val.G g)) <;>
      simp [blocksUpTo, List.take_of_length_le List.length_ofFn.le,
        List.getD_eq_getElem?_getD, g.isLt, hfr]
  · simp [hinit, labelBits_labelOfWord (BitString.length_listRow _ _ _)]
  · refine congrArg List.ofFn (funext fun o => ?_)
    have ho := hout o
    rw [← ho, labelsUpTo, PointPermute.getD_take_labels E (by omega) (by omega),
      Wire.ofNat_toNat, colourWord_labelBits, htrace, Bool.add_eq_xor]

end Run

/-- **Fixed-oracle execution of `buildView`.** When a typed wire labelling `E` and per-gate payload
`blk` match the input coins, add on free gates, and match `R`'s queries and outputs on every
non-free gate against a fixed CCR oracle `O`, `R.buildView` returns the corresponding encoded
`PrvView`. -/
theorem run_buildView {k sz : ℕ} (f : ValidCircuit) (hsz : sz = f.val.q) (x coins : List Bool)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool)
    {leftW rightW : Fin sz → Wire f.val.n sz} {outputs : Fin f.val.m → Wire f.val.n sz}
    {trace : Wire f.val.n sz → Bool}
    (E : Wire f.val.n sz → BitString (k + 1) × Bool) (blk : Fin sz → List Bool)
    (hleft : ∀ g, (leftW g).toNat = f.val.A (g.cast hsz) - 1)
    (hright : ∀ g, (rightW g).toNat = f.val.B (g.cast hsz) - 1)
    (hout : ∀ o, (outputs o).toNat = f.val.n + f.val.q - f.val.m + o.val)
    (htrace : ∀ w, (f.val.wires x f.val.q).getD w.toNat false = trace w)
    (hinit : ∀ i : Fin f.val.n,
      E (.input i) = labelOfWord k (BitString.listRow (k + 2) i coins))
    (hfree : ∀ g : Fin sz, G.isFreeTable (truthTable (f.val.G (g.cast hsz))) = true →
      E (.gate g) = E (leftW g) + E (rightW g))
    (hnonfree : ∀ g : Fin sz, G.isFreeTable (truthTable (f.val.G (g.cast hsz))) = false →
      let inp : RedGateIn :=
        ⟨k, g.val, labelBits (E (leftW g)), labelBits (E (rightW g)),
          trace (leftW g), trace (rightW g), trace (.gate g), truthTable (f.val.G (g.cast hsz)),
          if G.hasGateCoin then BitString.listRow (k + 2) (f.val.n + g.val) coins else []⟩
      ∃ qs : Fin R.numQuery → CCR.Query (BitString (k + 1) × Bool) (BitString k),
        (∀ j : Fin R.numQuery, R.queryLabel inp j = labelBits (qs j).label ∧
          BitString.lowBits k (R.numQuery * g.val + j) = List.ofFn (qs j).tweak ∧
          R.queryBit inp j = (qs j).bit) ∧
        R.outLabel inp (List.ofFn fun j => labelBits (O (qs j))) = labelBits (E (.gate g)) ∧
        R.outBlock inp (List.ofFn fun j => labelBits (O (qs j))) = blk g) :
    ProbOracleComp.run (R.buildView k f.val x coins)
        ((CCR.codec k).functionOracle fun q => pure (O q)) =
      pure
        { fn := PointPermute.encFn ((k, f.val.n, f.val.m, sz),
            (List.ofFn fun g : Fin sz =>
              let gc := g.cast hsz
              let isFree := G.isFreeTable (truthTable (f.val.G gc))
              BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q) (f.val.A gc) ++
                BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q) (f.val.B gc) ++
                [isFree == G.freeTag] ++ if isFree then [] else blk g).flatten)
          input := (List.ofFn fun i : Fin f.val.n => labelBits (E (.input i))).flatten
          decInfo := List.ofFn fun o : Fin f.val.m => (E (outputs o)).2 + trace (outputs o) } := by
  subst hsz
  have hiter : ∀ s ≤ f.val.q,
      ProbOracleComp.run (OracleComp.iterate s
          (R.reductionStep ⟨k, f.val.n, f.val.gateList, f.val.wires x f.val.q, coins⟩)
          ⟨BitString.listRows f.val.n (k + 2) coins, []⟩)
          ((CCR.codec k).functionOracle fun q => pure (O q)) =
        pure ⟨labelsUpTo E s, blocksUpTo G f.val blk s⟩ := by
    intro s hs
    induction s with
    | zero =>
      rw [OracleComp.iterate_zero, ProbOracleComp.run_pure, labelsUpTo_zero coins E hinit]
      rfl
    | succ s ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.run_bind, ih (by omega), pure_bind]
      exact R.run_reductionStep f x coins O E blk hleft hright htrace ⟨s, hs⟩
        (hfree ⟨s, hs⟩) (hnonfree ⟨s, hs⟩)
  simp only [buildView, ProbOracleComp.run_bind, hiter f.val.q le_rfl, pure_bind,
    ProbOracleComp.run_pure, reductionView_eq_of_labels f x coins E blk hout htrace hinit,
    Fin.cast_refl, id_eq]

private theorem labelsUpTo_congr {k n sz : ℕ}
    {E₁ E₂ : Wire n sz → BitString (k + 1) × Bool} {s : ℕ}
    (h : ∀ w : Wire n sz, w.toNat < n + s → E₁ w = E₂ w) :
    labelsUpTo E₁ s = labelsUpTo E₂ s := by
  refine List.ext_getElem (by simp [labelsUpTo]) fun i h₁ h₂ => ?_
  simp only [labelsUpTo, List.length_take, List.length_ofFn, lt_min_iff] at h₁
  simp only [labelsUpTo, List.getElem_take, List.getElem_ofFn]
  congr 1
  exact h _ (by simpa only [Wire.toNat_ofNat] using h₁.1)

private theorem blocksUpTo_congr {G : WordGadget} {f : ConventionalCircuit}
    {blk₁ blk₂ : Fin f.q → List Bool} {s : ℕ}
    (h : ∀ g : Fin f.q, g.val < s → blk₁ g = blk₂ g) :
    blocksUpTo G f blk₁ s = blocksUpTo G f blk₂ s := by
  refine List.ext_getElem (by simp [blocksUpTo]) fun i h₁ h₂ => ?_
  simp only [blocksUpTo, List.length_take, List.length_ofFn, lt_min_iff] at h₁
  simp only [blocksUpTo, List.getElem_take, List.getElem_ofFn]
  split_ifs
  · rfl
  · exact h ⟨i, h₁.2⟩ h₁.1

/-- **Stateful-oracle execution of `buildView`.** When a typed gate-by-gate oracle loop
`typedLoop` over state `T` and query type `Q` (mapped to CCR queries via `toCCR`) tracks wire
labellings `E` and gate blocks `blk` matching `R`'s queries and outputs on every gate,
`R.buildView` has the exact same stateful `runWith` distribution as `typedLoop sz` followed by
view encoding against every stateful function oracle. -/
theorem runWith_buildView {P Q T State : Type} [DecidableEq P] {k sz : ℕ}
    (f : ValidCircuit) (hsz : sz = f.val.q) (x coins : List Bool)
    (toCCR : Q → CCR.Query (BitString (k + 1) × Bool) (BitString k))
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    {leftW rightW : Fin sz → Wire f.val.n sz} {outputs : Fin f.val.m → Wire f.val.n sz}
    {trace : Wire f.val.n sz → Bool}
    (typedLoop : ℕ → ProbOracleComp (fun _ : Q => BitString (k + 1) × Bool) T)
    (typedStep : Fin sz → T → ProbOracleComp (fun _ : Q => BitString (k + 1) × Bool) T)
    (t₀ : T)
    (E : T → Wire f.val.n sz → BitString (k + 1) × Bool) (blk : T → Fin sz → List Bool)
    (hleft : ∀ g, (leftW g).toNat = f.val.A (g.cast hsz) - 1)
    (hright : ∀ g, (rightW g).toNat = f.val.B (g.cast hsz) - 1)
    (hout : ∀ o, (outputs o).toNat = f.val.n + f.val.q - f.val.m + o.val)
    (htrace : ∀ w, (f.val.wires x f.val.q).getD w.toNat false = trace w)
    (hinit : ∀ i : Fin f.val.n,
      E t₀ (.input i) = labelOfWord k (BitString.listRow (k + 2) i coins))
    (hloop0 : ∀ s,
      ProbOracleComp.runWith
        (fun q s' => (oracle ((CCR.codec k).encodeQuery (toCCR q)) s').map
          fun p => (labelOfWord k p.1, p.2))
        (typedLoop 0) s = PMF.pure (t₀, s))
    (hloopS : ∀ (g : Fin sz) (s : State),
      ProbOracleComp.runWith
        (fun q s' => (oracle ((CCR.codec k).encodeQuery (toCCR q)) s').map
          fun p => (labelOfWord k p.1, p.2))
        (typedLoop (g.val + 1)) s =
      (ProbOracleComp.runWith
        (fun q s' => (oracle ((CCR.codec k).encodeQuery (toCCR q)) s').map
          fun p => (labelOfWord k p.1, p.2))
        (typedLoop g.val) s).bind fun p =>
          ProbOracleComp.runWith
            (fun q s' => (oracle ((CCR.codec k).encodeQuery (toCCR q)) s').map
              fun p => (labelOfWord k p.1, p.2))
            (typedStep g p.1) p.2)
    (hfree : ∀ (g : Fin sz) (t : T), G.isFreeTable (truthTable (f.val.G (g.cast hsz))) = true →
      ∃ t', (∀ s, ProbOracleComp.runWith
          (fun q s' => (oracle ((CCR.codec k).encodeQuery (toCCR q)) s').map
            fun p => (labelOfWord k p.1, p.2))
          (typedStep g t) s = PMF.pure (t', s)) ∧
        (∀ w : Wire f.val.n sz, w.toNat < f.val.n + g.val → E t' w = E t w) ∧
        (∀ g' : Fin sz, g'.val < g.val → blk t' g' = blk t g') ∧
        E t' (.gate g) = E t (leftW g) + E t (rightW g))
    (hnonfree : ∀ (g : Fin sz) (t : T), G.isFreeTable (truthTable (f.val.G (g.cast hsz))) = false →
      let inp : RedGateIn :=
        ⟨k, g.val, labelBits (E t (leftW g)), labelBits (E t (rightW g)),
          trace (leftW g), trace (rightW g), trace (.gate g), truthTable (f.val.G (g.cast hsz)),
          if G.hasGateCoin then BitString.listRow (k + 2) (f.val.n + g.val) coins else []⟩
      ∃ (ps : List P) (q : P → Q) (upd : (P → BitString (k + 1) × Bool) → T),
        ps.length = R.numQuery ∧
        (∀ s, ProbOracleComp.runWith
            (fun x s' => (oracle ((CCR.codec k).encodeQuery (toCCR x)) s').map
              fun p => (labelOfWord k p.1, p.2))
            (typedStep g t) s =
          (ProbOracleComp.runWith
            (fun x s' => (oracle ((CCR.codec k).encodeQuery (toCCR x)) s').map
              fun p => (labelOfWord k p.1, p.2))
            (ProbOracleComp.tabulate q ps) s).map fun p => (upd p.1, p.2)) ∧
        (∀ (j : ℕ) (hj : j < ps.length),
          R.queryLabel inp j = labelBits (toCCR (q ps[j])).label ∧
          BitString.lowBits k (R.numQuery * g.val + j) = List.ofFn (toCCR (q ps[j])).tweak ∧
          R.queryBit inp j = (toCCR (q ps[j])).bit) ∧
        (∀ rs : List (List Bool),
          let tbl : P → BitString (k + 1) × Bool :=
            fun x => if x ∈ ps then labelOfWord k (rs.getD (ps.idxOf x) []) else 0
          R.outLabel inp rs = labelBits (E (upd tbl) (.gate g)) ∧
          R.outBlock inp rs = blk (upd tbl) g) ∧
        (∀ tbl,
          (∀ w : Wire f.val.n sz, w.toNat < f.val.n + g.val → E (upd tbl) w = E t w) ∧
          (∀ g' : Fin sz, g'.val < g.val → blk (upd tbl) g' = blk t g')))
    (s₀ : State) :
    ProbOracleComp.runWith oracle (R.buildView k f.val x coins) s₀ =
      (ProbOracleComp.runWith
          (fun q s' => (oracle ((CCR.codec k).encodeQuery (toCCR q)) s').map
            fun p => (labelOfWord k p.1, p.2))
          (typedLoop sz) s₀).map
        fun p =>
          ({ fn := PointPermute.encFn ((k, f.val.n, f.val.m, sz),
              (List.ofFn fun g : Fin sz =>
                let gc := g.cast hsz
                let isFree := G.isFreeTable (truthTable (f.val.G gc))
                BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q) (f.val.A gc) ++
                  BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q) (f.val.B gc) ++
                  [isFree == G.freeTag] ++ if isFree then [] else blk p.1 g).flatten),
             input := (List.ofFn fun i : Fin f.val.n => labelBits (E p.1 (.input i))).flatten,
             decInfo := List.ofFn fun o : Fin f.val.m =>
               (E p.1 (outputs o)).2 + trace (outputs o) },
           p.2) := by
  subst hsz
  let d : GateLoopData := ⟨k, f.val.n, f.val.gateList, f.val.wires x f.val.q, coins⟩
  let adaptedOracle : Q → StateT State PMF (BitString (k + 1) × Bool) :=
    fun q s' => (oracle ((CCR.codec k).encodeQuery (toCCR q)) s').map
      fun p => (labelOfWord k p.1, p.2)
  have hstep : ∀ (g : Fin f.val.q) (t : T) (s : State),
      ProbOracleComp.runWith oracle
          (R.reductionStep d ⟨labelsUpTo (E t) g.val, blocksUpTo G f.val (blk t) g.val⟩) s =
        (ProbOracleComp.runWith adaptedOracle (typedStep g t) s).map
          fun p => (⟨labelsUpTo (E p.1) (g.val + 1), blocksUpTo G f.val (blk p.1) (g.val + 1)⟩,
            p.2) := by
    intro g t s
    let ls := labelsUpTo (E t) g.val
    obtain ⟨hlen, hnext, hl, hr, hla, hlb⟩ := stepData_eq f x coins (E t) g
      (by simpa only [Fin.cast_refl, id_eq] using hleft g)
      (by simpa only [Fin.cast_refl, id_eq] using hright g)
    change ls.length = _ at hlen
    change nextGate d ls = _ at hnext
    change leftArg d ls = _ at hl
    change rightArg d ls = _ at hr
    change ls.getD (leftW g).toNat [] = _ at hla
    change ls.getD (rightW g).toNat [] = _ at hlb
    change ProbOracleComp.runWith oracle (R.reductionStep d ⟨ls, _⟩) s = _
    simp only [reductionStep, hnext, hl, hr, hla, hlb]
    cases hfr : G.isFreeTable (truthTable (f.val.G g))
    · obtain ⟨ps, q, upd, hpslen, hstepEq, hqs, houtEq, hstab⟩ := hnonfree g t hfr
      simp only [Fin.cast_refl, id_eq] at hqs houtEq
      have hinp : mkGateIn G d ls =
          stepGateIn (G := G) f coins (E t) (leftW := leftW) (rightW := rightW)
            (trace := trace) g := by
        simp only [mkGateIn, stepGateIn, hnext, hlen, hl, hr, hla, hlb, d, Nat.add_sub_cancel_left,
          htrace, show (f.val.wires x f.val.q).getD (f.val.n + g.val) false = trace (.gate g) from
            htrace (.gate g)]
      simp only [Bool.false_eq_true, ↓reduceIte, hinp, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure]
      rw [show ProbOracleComp.runWith adaptedOracle (typedStep g t) s = _ from hstepEq s,
        PMF.map_comp]
      have hqg := runWith_iterate_replyStepWord_tabulate (k + 2)
        (fun x => (CCR.codec k).encodeQuery (toCCR x)) (labelOfWord k) (labelOfWord_take k) oracle
        (R.slotRequest (stepGateIn (G := G) f coins (E t) (leftW := leftW) (rightW := rightW)
          (trace := trace) g)) q ps [] s fun idx hidx => by
        obtain ⟨hl', ht', hb'⟩ := hqs idx hidx
        simp only [List.length_nil, Nat.zero_add, slotRequest, stepGateIn, hl', ht', hb', CCR.codec]
      rw [hpslen] at hqg
      change (ProbOracleComp.runWith oracle (R.queryGate _) s).map
          (fun p => (GateLoopState.mk (ls ++ [R.outLabel _ p.1])
            (blocksUpTo G f.val (blk t) g.val ++ [R.outBlock _ p.1]), p.2)) = _
      rw [← hqg, PMF.map_comp]
      refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨rs, s'⟩ => ?_)
      dsimp only [Function.comp_def, List.length_nil, Nat.zero_add]
      set tbl : P → BitString (k + 1) × Bool :=
        fun x => if x ∈ ps then labelOfWord k (rs.getD (ps.idxOf x) []) else 0
      obtain ⟨hL, hB⟩ := houtEq rs
      obtain ⟨hEstab, hBstab⟩ := hstab tbl
      simp only [Nat.zero_add, stepGateIn, hL, hB, labelsUpTo_succ, blocksUpTo_succ, hfr,
        Bool.false_eq_true, ↓reduceIte, ls]
      rw [← labelsUpTo_congr hEstab, ← blocksUpTo_congr hBstab]
    · obtain ⟨t', hstepEq, hEstab, hBstab, hEgate⟩ := hfree g t hfr
      simp only [↓reduceIte, ProbOracleComp.runWith_pure, ← labelBits_add, d,
        List.take_of_length_le (length_labelBits _).le, ← hEgate]
      rw [show ProbOracleComp.runWith adaptedOracle (typedStep g t) s = _ from hstepEq s,
        PMF.pure_map]
      simp only [labelsUpTo_succ, blocksUpTo_succ, hfr, ↓reduceIte, labelsUpTo_congr hEstab,
        blocksUpTo_congr hBstab, ls]
  have hiter : ∀ (n : ℕ) (hn : n ≤ f.val.q),
      ProbOracleComp.runWith oracle
          (OracleComp.iterate n (R.reductionStep d)
            ⟨BitString.listRows f.val.n (k + 2) coins, []⟩) s₀ =
        (ProbOracleComp.runWith adaptedOracle (typedLoop n) s₀).map
          fun p => (⟨labelsUpTo (E p.1) n, blocksUpTo G f.val (blk p.1) n⟩, p.2) := by
    intro n hn
    induction n with
    | zero =>
      rw [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
        show ProbOracleComp.runWith adaptedOracle (typedLoop 0) s₀ = _ from hloop0 s₀, PMF.pure_map,
        labelsUpTo_zero coins (E t₀) hinit]
      rfl
    | succ n ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.bind_map,
        show ProbOracleComp.runWith adaptedOracle (typedLoop (n + 1)) s₀ = _ from
          hloopS ⟨n, hn⟩ s₀, PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨t, s⟩ _ => hstep ⟨n, hn⟩ t s
  have hsupp_init : ∀ (n : ℕ) (hn : n ≤ f.val.q) {t : T} {s : State},
      (t, s) ∈ (ProbOracleComp.runWith adaptedOracle (typedLoop n) s₀).support →
        ∀ i : Fin f.val.n, E t (.input i) = labelOfWord k (BitString.listRow (k + 2) i coins) := by
    intro n hn
    induction n with
    | zero =>
      intro t s hmem
      rw [show ProbOracleComp.runWith adaptedOracle (typedLoop 0) s₀ = _ from hloop0 s₀] at hmem
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.1 ▸ hinit
    | succ n ih =>
      intro t s hmem i
      rw [show ProbOracleComp.runWith adaptedOracle (typedLoop (n + 1)) s₀ = _ from
        hloopS ⟨n, hn⟩ s₀, PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨t₁, s₁⟩, ht₁, ht₂⟩ := hmem
      have hi : (Wire.input i : Wire f.val.n f.val.q).toNat < f.val.n + n := by
        simp [Wire.toNat]; omega
      cases hfr : G.isFreeTable (truthTable (f.val.G ⟨n, hn⟩))
      · obtain ⟨ps, q, upd, _, hstepEq, _, _, hstab⟩ := hnonfree ⟨n, hn⟩ t₁ hfr
        rw [show ProbOracleComp.runWith adaptedOracle (typedStep ⟨n, hn⟩ t₁) s₁ = _ from
          hstepEq s₁, PMF.mem_support_map_iff] at ht₂
        obtain ⟨⟨tbl, _⟩, _, hpair⟩ := ht₂
        exact (Prod.mk.inj hpair).1 ▸ ((hstab tbl).1 (.input i) hi).trans (ih (by omega) ht₁ i)
      · obtain ⟨t', hstepEq, hEstab, _, _⟩ := hfree ⟨n, hn⟩ t₁ hfr
        rw [show ProbOracleComp.runWith adaptedOracle (typedStep ⟨n, hn⟩ t₁) s₁ = _ from
          hstepEq s₁, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ht₂
        exact ht₂.1 ▸ (hEstab (.input i) hi).trans (ih (by omega) ht₁ i)
  simp only [buildView, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [hiter f.val.q le_rfl, PMF.bind_map, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨t, s⟩ hmem => ?_
  simp only [Function.comp_def, reductionView_eq_of_labels f x coins (E t) (blk t) hout htrace
    (hsupp_init f.val.q le_rfl hmem), Fin.cast_refl, id_eq]

/-- **Fixed-oracle law of `prvSimReduction`.** Unfolds the choose stage, validity/capacity guard
and coin sampling of `R.prvSimReduction` against any fixed CCR oracle `O`. -/
theorem eval_run_prvSimReduction {Fn σ : Type} (toConv : Fn → ConventionalCircuit)
    (B : ℕ → PrvSimAdversary Fn σ) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool)
    (rhs : Query Fn → σ → PMF Bool)
    (hrhs : ∀ (query : Query Fn) (state : σ),
      query.input.length = (toConv query.fn).n →
      R.numQuery * (toConv query.fn).q ≤ 2 ^ k →
      (BitString.uniformList
        ((if G.hasGateCoin then (toConv query.fn).n + (toConv query.fn).q
          else (toConv query.fn).n) * (k + 2))).bind (fun coins =>
        (ProbComp.eval (ProbOracleComp.run
          (R.buildView k (toConv query.fn) query.input coins)
          ((CCR.codec k).functionOracle fun q => pure (O q)))).bind fun v =>
          ProbComp.eval ((B k).guess state (some v))) = rhs query state) :
    ProbComp.eval (((CCR.codec k).adapt (R.prvSimReduction toConv B k [])).run
        fun q => pure (O q)) =
      (ProbComp.eval ((B k).choose ())).bind fun (query, state) =>
        if query.input.length = (toConv query.fn).n ∧
            R.numQuery * (toConv query.fn).q ≤ 2 ^ k then
          rhs query state
        else ProbComp.eval ((B k).guess state none) := by
  simp only [prvSimReduction, OracleCodec.run_adapt, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨query, state⟩ => ?_)
  dsimp only
  by_cases hguard : query.input.length = (toConv query.fn).n ∧
      R.numQuery * (toConv query.fn).q ≤ 2 ^ k
  · rw [ite_eq_left hguard, ite_eq_left hguard]
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      BitString.eval_sampleList]
    exact hrhs query state hguard.1 hguard.2
  · rw [ite_eq_right hguard, ite_eq_right hguard, ProbOracleComp.run_sample]

/-! ### Exact `prv.sim`-to-CCR advantage transfer -/

/-- **Exact `prv.sim`-to-CCR advantage transfer for any oracle program.** Whenever `prog` agrees
against every fixed full-label oracle `O` with a typed reduction `typedRed` lifted along a query
embedding `embed` whose real and ideal `PRF` experiments match the real `prvView` and simulated
view `S` on valid bounded queries, and every valid query in the support of `(B k).choose ()`
satisfies `R.numQuery * f.q ≤ 2 ^ k`, the `prv.sim` advantage equals the level-`k` CCR advantage of
`prog`. -/
theorem prvSimAdvantage_eq_ccr_of_prog {Fn Λ σ Q : Type} [Fintype Q] [DecidableEq Q]
    (hash : List Bool → List Bool → List Bool) (toConv : Fn → ConventionalCircuit)
    (Φ : SideInfo Fn Λ) (S : PrvSimulator Λ) (B : ℕ → PrvSimAdversary Fn σ) (k : ℕ)
    (prog : FunctionOracleComp Unit Bool)
    (embed : Q ↪ CCR.Query (BitString (k + 1) × Bool) (BitString k))
    (keyedQ : BitString (k + 1) → Q → BitString (k + 1) × Bool)
    (hkeyed : ∀ key q,
      CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset key (embed q) = keyedQ key q)
    (typedRed : Query Fn → σ → PRF.Adversary Q (BitString (k + 1) × Bool))
    (hrun : ∀ O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool,
      ProbComp.eval (((CCR.codec k).adapt prog).run fun q => pure (O q)) =
        (ProbComp.eval ((B k).choose ())).bind fun (query, state) =>
          if query.input.length = (toConv query.fn).n ∧
              R.numQuery * (toConv query.fn).q ≤ 2 ^ k then
            ProbComp.eval ((typedRed query state).run fun q => pure (O (embed q)))
          else ProbComp.eval ((B k).guess state none))
    (hreal : ∀ query state,
      query.input.length = (toConv query.fn).n →
      R.numQuery * (toConv query.fn).q ≤ 2 ^ k →
      ProbComp.eval (PRF.realExperiment keyedQ (typedRed query state)) =
        (ProbComp.eval ((G.scheme toConv).prvView k query)).bind fun v =>
          ProbComp.eval ((B k).guess state (some v)))
    (hideal : ∀ query state,
      query.input.length = (toConv query.fn).n →
      R.numQuery * (toConv query.fn).q ≤ 2 ^ k →
      ProbComp.eval (PRF.idealExperiment (typedRed query state)) =
        (ProbComp.eval (S ((toConv query.fn).evalCirc query.input) (Φ.phi query.fn))).bind fun v =>
          ProbComp.eval ((B k).guess state (some v)))
    (hq : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = (toConv query.fn).n → R.numQuery * (toConv query.fn).q ≤ 2 ^ k) :
    Experiment.advantage
        (prvSimExperiment (G.scheme toConv) Φ k S (B k) false)
        (prvSimExperiment (G.scheme toConv) Φ k S (B k) true) =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset ((CCR.codec k).adapt prog) := by
  have hprvTrue := eval_prvSimExperiment_eq_bind (G.scheme toConv) Φ k S (B k) true
    (fun q => R.numQuery * (toConv q.fn).q ≤ 2 ^ k) hq (fun _ => id)
    (fun q => ProbComp.eval ((G.scheme toConv).prvView k q))
    (fun _ _ _ _ => by simp [PMF.map_id])
  have hprvFalse := eval_prvSimExperiment_eq_bind (G.scheme toConv) Φ k S (B k) false
    (fun q => R.numQuery * (toConv q.fn).q ≤ 2 ^ k) hq (fun _ => id)
    (fun q => ProbComp.eval (S ((toConv q.fn).evalCirc q.input) (Φ.phi q.fn)))
    (fun _ _ _ _ => by simp [WordGadget.scheme, PMF.map_id])
  have hccrReal :
      ProbComp.eval (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          ((CCR.codec k).adapt prog)) =
        ProbComp.eval (prvSimExperiment (G.scheme toConv) Φ k S (B k) true) := by
    rw [hprvTrue]
    simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, hrun]
    pmf_swap with qs
    rcases qs with ⟨query, state⟩
    dsimp only [id]
    by_cases hguard : query.input.length = (toConv query.fn).n ∧
        R.numQuery * (toConv query.fn).q ≤ 2 ^ k
    · simp only [show (G.scheme toConv).inLen query.fn = (toConv query.fn).n from rfl,
        hguard, and_self, ↓reduceIte]
      rw [← hreal query state hguard.1 hguard.2]
      simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, hkeyed]
    · simp only [show (G.scheme toConv).inLen query.fn = (toConv query.fn).n from rfl,
        hguard, ↓reduceIte, PMF.bind_const]
  have hccrIdeal :
      ProbComp.eval (PRF.idealExperiment ((CCR.codec k).adapt prog)) =
        ProbComp.eval (prvSimExperiment (G.scheme toConv) Φ k S (B k) false) := by
    rw [hprvFalse]
    simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, hrun]
    pmf_swap with qs
    rcases qs with ⟨query, state⟩
    dsimp only [id]
    by_cases hguard : query.input.length = (toConv query.fn).n ∧
        R.numQuery * (toConv query.fn).q ≤ 2 ^ k
    · simp only [show (G.scheme toConv).inLen query.fn = (toConv query.fn).n from rfl,
        hguard, and_self, ↓reduceIte]
      rw [← hideal query state hguard.1 hguard.2]
      simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [← PMF.uniformOfFintype_pi_map_comp_embedding embed, PMF.bind_map]
      rfl
    · simp only [show (G.scheme toConv).inLen query.fn = (toConv query.fn).n from rfl,
        hguard, ↓reduceIte, PMF.bind_const]
  rw [Experiment.advantage, Game.advantage_comm, CCR.advantage, PRF.advantage,
    hccrReal, hccrIdeal]

/-- **Exact `prv.sim`-to-CCR advantage transfer.** Whenever `R.prvSimReduction` agrees against every
fixed full-label oracle `O` with a typed reduction `typedRed` lifted along a query embedding `embed`
whose real and ideal `PRF` experiments match the real `prvView` and simulated view `S` on valid
bounded queries, and every valid query in the support of `(B k).choose ()` satisfies
`R.numQuery * f.q ≤ 2 ^ k`, the `prv.sim` advantage equals the level-`k` CCR advantage. -/
theorem prvSimAdvantage_eq_ccr {Fn Λ σ Q : Type} [Fintype Q] [DecidableEq Q]
    (hash : List Bool → List Bool → List Bool) (toConv : Fn → ConventionalCircuit)
    (Φ : SideInfo Fn Λ) (S : PrvSimulator Λ) (B : ℕ → PrvSimAdversary Fn σ) (k : ℕ)
    (embed : Q ↪ CCR.Query (BitString (k + 1) × Bool) (BitString k))
    (keyedQ : BitString (k + 1) → Q → BitString (k + 1) × Bool)
    (hkeyed : ∀ key q,
      CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset key (embed q) = keyedQ key q)
    (typedRed : Query Fn → σ → PRF.Adversary Q (BitString (k + 1) × Bool))
    (hrun : ∀ O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool,
      ProbComp.eval (((CCR.codec k).adapt (R.prvSimReduction toConv B k [])).run
          fun q => pure (O q)) =
        (ProbComp.eval ((B k).choose ())).bind fun (query, state) =>
          if query.input.length = (toConv query.fn).n ∧
              R.numQuery * (toConv query.fn).q ≤ 2 ^ k then
            ProbComp.eval ((typedRed query state).run fun q => pure (O (embed q)))
          else ProbComp.eval ((B k).guess state none))
    (hreal : ∀ query state,
      query.input.length = (toConv query.fn).n →
      R.numQuery * (toConv query.fn).q ≤ 2 ^ k →
      ProbComp.eval (PRF.realExperiment keyedQ (typedRed query state)) =
        (ProbComp.eval ((G.scheme toConv).prvView k query)).bind fun v =>
          ProbComp.eval ((B k).guess state (some v)))
    (hideal : ∀ query state,
      query.input.length = (toConv query.fn).n →
      R.numQuery * (toConv query.fn).q ≤ 2 ^ k →
      ProbComp.eval (PRF.idealExperiment (typedRed query state)) =
        (ProbComp.eval (S ((toConv query.fn).evalCirc query.input) (Φ.phi query.fn))).bind fun v =>
          ProbComp.eval ((B k).guess state (some v)))
    (hq : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = (toConv query.fn).n → R.numQuery * (toConv query.fn).q ≤ 2 ^ k) :
    Experiment.advantage
        (prvSimExperiment (G.scheme toConv) Φ k S (B k) false)
        (prvSimExperiment (G.scheme toConv) Φ k S (B k) true) =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (R.prvSimReduction toConv B k [])) :=
  R.prvSimAdvantage_eq_ccr_of_prog hash toConv Φ S B k (R.prvSimReduction toConv B k [])
    embed keyedQ hkeyed typedRed hrun hreal hideal hq

/-! ### Efficiency -/

/-- Polynomial-time certificates for the per-gate operations of a `RedGadget`. -/
structure IsPolyTime (R : RedGadget G) : Prop where
  /-- The free-gate truth-table predicate runs in polynomial time. -/
  isFreeTable : ComputableInPolyTime G.isFreeTable encBits encBool
  /-- Per-slot query label computation runs in polynomial time. -/
  queryLabel : ComputableInPolyTime (fun p : RedGateIn × ℕ => R.queryLabel p.1 p.2)
    (encProd encRedGateIn encUnary) encBits
  /-- Per-slot circular offset bit computation runs in polynomial time. -/
  queryBit : ComputableInPolyTime (fun p : RedGateIn × ℕ => R.queryBit p.1 p.2)
    (encProd encRedGateIn encUnary) encBool
  /-- Non-free active output label computation runs in polynomial time. -/
  outLabel : ComputableInPolyTime
    (fun p : RedGateIn × List (List Bool) => R.outLabel p.1 p.2)
    (encProd encRedGateIn (encList encBits)) encBits
  /-- Non-free ciphertext block computation runs in polynomial time. -/
  outBlock : ComputableInPolyTime
    (fun p : RedGateIn × List (List Bool) => R.outBlock p.1 p.2)
    (encProd encRedGateIn (encList encBits)) encBits

end RedGadget

/-- Right-nested framed encoding of `GateLoopData`. -/
private enc_structure encGateLoopData : GateLoopData where
  param : encUnary, inputCount : encUnary,
  gates : (encList (encProd encNat (encProd encNat encBits))),
  wireValues : encBits, coins : encBits

/-- Right-nested framed encoding of `GateLoopState`. -/
private enc_structure encGateLoopState : GateLoopState where
  labels : (encList encBits), blocks : (encList encBits)

/-- Private input record `(secParam, query, state, coins)` for the querying branch of
`RedGadget.IsPolyTime.isOraclePPT_prvSimReduction`. -/
private structure PrvSimGuessIn (Fn σ : Type) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Circuit and input query chosen by the adversary. -/
  query : Query Fn
  /-- Adversary state carried from the choose stage. -/
  state : σ
  /-- Sampled label coins. -/
  coins : List Bool

/-- Right-nested framed encoding of `PrvSimGuessIn Fn σ`. -/
private enc_structure encPrvSimGuessIn (Fn : Type) (σ : Type) (encFn : Fn ↪ List Bool)
    (encσ : σ ↪ List Bool) : PrvSimGuessIn Fn σ where
  secParam : encUnary, query : (encQuery Fn encFn), state : encσ, coins : encBits

@[local fun_prop]
private theorem nextGate_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → GateLoopData} {labels : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn encGateLoopData)
    (hlabels : ComputableInPolyTime labels encIn (encList encBits)) :
    ComputableInPolyTime (fun x => nextGate (d x) (labels x)) encIn
      (encProd encNat (encProd encNat encBits)) := by
  realize_ppt [nextGate]

@[local fun_prop]
private theorem leftArg_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → GateLoopData} {labels : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn encGateLoopData)
    (hlabels : ComputableInPolyTime labels encIn (encList encBits)) :
    ComputableInPolyTime (fun x => leftArg (d x) (labels x)) encIn encUnary := by
  realize_ppt [leftArg]

@[local fun_prop]
private theorem rightArg_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → GateLoopData} {labels : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn encGateLoopData)
    (hlabels : ComputableInPolyTime labels encIn (encList encBits)) :
    ComputableInPolyTime (fun x => rightArg (d x) (labels x)) encIn encUnary := by
  realize_ppt [rightArg]

@[local fun_prop]
private theorem mkGateIn_polyTime (G : WordGadget) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → GateLoopData} {labels : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn encGateLoopData)
    (hlabels : ComputableInPolyTime labels encIn (encList encBits)) :
    ComputableInPolyTime (fun x => mkGateIn G (d x) (labels x)) encIn encRedGateIn := by
  cases G.hasGateCoin <;> realize_ppt [mkGateIn, BitString.listRow]

namespace RedGadget.IsPolyTime

variable {G : WordGadget} {R : RedGadget G} (hR : R.IsPolyTime)

include hR in
private theorem isOraclePPTOn_queryGate :
    IsOraclePPTOn encRedGateIn (encList encBits) R.queryGate := by
  have _ := hR.queryLabel
  have _ := hR.queryBit
  unfold RedGadget.queryGate
  exact isOraclePPTOn_iterate_replyStepWord
    (count := fun _ => R.numQuery) (len := fun inp => inp.secParam + 2)
    (req := fun p => R.slotRequest p.1 p.2.length)
    (by realize_ppt) (by realize_ppt) (by realize_ppt [RedGadget.slotRequest])

include hR in
private theorem isOraclePPTOn_reductionStep :
    IsOraclePPTOn (encProd encGateLoopData encGateLoopState) encGateLoopState
      (fun p : GateLoopData × GateLoopState => R.reductionStep p.1 p.2) := by
  have _ := hR.isFreeTable
  have _ := hR.outLabel
  have _ := hR.outBlock
  have _ := hR.isOraclePPTOn_queryGate
  realize_ppt [RedGadget.reductionStep]

private theorem length_encGateLoopState_le {d : GateLoopData} {st next : GateLoopState}
    (hnext : next ∈ (R.reductionStep d st).support) :
    (encGateLoopState next).length ≤
      (encGateLoopState st).length +
        (4 * (d.param + 2) + 2 * (G.numCt * (d.param + 2)) + 8) := by
  obtain ⟨label, block, rfl, hl, hb⟩ := R.exists_of_mem_support_reductionStep hnext
  enc_len [encGateLoopState_apply, encList_append]

include hR in
private theorem reductionView_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k : γ → ℕ}
    {f : γ → ValidCircuit} {ws coins : γ → List Bool} {st : γ → GateLoopState}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hf : ComputableInPolyTime f encIn encValidCircuit)
    (hws : ComputableInPolyTime ws encIn encBits)
    (hcoins : ComputableInPolyTime coins encIn encBits)
    (hst : ComputableInPolyTime st encIn encGateLoopState) :
    ComputableInPolyTime (fun x => reductionView G (k x) (f x).val (ws x) (coins x) (st x))
      encIn encPrvView := by
  have _ := hR.isFreeTable
  have hbody := taggedBody_polyTime (encIn := encIn) 1 G.freeTag
    (n := fun x => (f x).val.n) (q := fun x => (f x).val.gateList.length) (cap := fun _ => 0)
    (A := fun x g => ((f x).val.gateList.getD g (0, 0, [])).1)
    (B := fun x g => ((f x).val.gateList.getD g (0, 0, [])).2.1)
    (isFree := fun x g => G.isFreeTable ((f x).val.gateList.getD g (0, 0, [])).2.2)
    (ct := fun x g _ _ _ => (st x).blocks.getD g [])
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact encPrvView_mk_polyTime
    (((by realize_ppt : ComputableInPolyTime _ encIn PointPermute.encHeader).prod
      hbody).encoding_comp)
    (by realize_ppt [BitString.listRow]) (by realize_ppt [colourWord])

include hR in
private theorem isOraclePPTOn_buildView {Fn σ : Type} {encFn : Fn ↪ List Bool}
    {encσ : σ ↪ List Bool} {toValid : Fn → ValidCircuit}
    (hval : ComputableInPolyTime toValid encFn encValidCircuit) :
    IsOraclePPTOn (encPrvSimGuessIn Fn σ encFn encσ) encPrvView
      (fun p => R.buildView p.secParam (toValid p.query.fn).val p.query.input p.coins) := by
  let E := encPrvSimGuessIn Fn σ encFn encσ
  have _ := wires_polyTime
  have _ := hR.isOraclePPTOn_reductionStep
  let d (p : PrvSimGuessIn Fn σ) : GateLoopData :=
    let f := (toValid p.query.fn).val
    ⟨p.secParam, f.n, f.gateList, f.wires p.query.input f.q, p.coins⟩
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (step := fun p => R.reductionStep (d p))
    (initial := fun p : PrvSimGuessIn Fn σ =>
      (⟨BitString.listRows (toValid p.query.fn).val.n (p.secParam + 2) p.coins, []⟩ :
        GateLoopState))
    (growth := fun p : PrvSimGuessIn Fn σ =>
      4 * (p.secParam + 2) + 2 * (G.numCt * (p.secParam + 2)) + 8)
    (by realize_ppt : ComputableInPolyTime
      (fun p : PrvSimGuessIn Fn σ => (toValid p.query.fn).val.q) E encUnary)
    (by realize_ppt [BitString.listRows, BitString.listRow])
    (by realize_ppt [d])
    (show ComputableInPolyTime _ E encUnary by realize_ppt).polyBounded
    (fun _ _ _ hnext => length_encGateLoopState_le hnext)
  have _ := hR.reductionView_polyTime (encIn := encProd E encGateLoopState)
    (k := fun p => p.1.secParam) (f := fun p => toValid p.1.query.fn)
    (ws := fun p => (toValid p.1.query.fn).val.wires p.1.query.input (toValid p.1.query.fn).val.q)
    (coins := fun p => p.1.coins) (st := fun p => p.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [RedGadget.buildView]

include hR in
/-- **Efficiency of the compiled reduction.** For every circuit type `Fn` with a polynomial-time
projection `toValid : Fn → ValidCircuit` and every uniform strict PPT `prv.sim` adversary `B`,
`R.prvSimReduction` is uniform strict oracle PPT. -/
theorem isOraclePPT_prvSimReduction {Fn σ : Type} {encFn : Fn ↪ List Bool}
    {encσ : σ ↪ List Bool} {toValid : Fn → ValidCircuit}
    (hval : ComputableInPolyTime toValid encFn encValidCircuit)
    {B : ℕ → PrvSimAdversary Fn σ}
    (hB : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView)
      encBool encσ B) :
    IsOraclePPT encBool (R.prvSimReduction (fun f => (toValid f).val) B) := by
  have hcoins : ComputableInPolyTime (fun p : ℕ × Fn =>
      (if G.hasGateCoin then (toValid p.2).val.n + (toValid p.2).val.q
        else (toValid p.2).val.n) * (p.1 + 2))
      (encProd encUnary encFn) encUnary := by
    cases G.hasGateCoin <;> realize_ppt
  have hguess : IsOraclePPTOn (encPrvSimGuessIn Fn σ encFn encσ) encBool
      (fun p => do
        let view ← R.buildView p.secParam (toValid p.query.fn).val p.query.input p.coins
        ProbOracleComp.sample ((B p.secParam).guess p.state (some view))) := by
    have _ := hR.isOraclePPTOn_buildView (σ := σ) (encσ := encσ) hval
    have _ := hB.guess
    realize_ppt
  exact isOraclePPT_prvSimReduction_of_bounded hB R.numQuery
    (validCircuit_n_polyTime hval) (validCircuit_q_polyTime hval) hcoins
    (fun k query state coins => do
      let view ← R.buildView k (toValid query.fn).val query.input coins
      ProbOracleComp.sample ((B k).guess state (some view)))
    (hguess.preprocess (by realize_ppt [encPrvChosen] : ComputableInPolyTime
      (fun (((k, _), (q, st)), coins) => PrvSimGuessIn.mk k q st coins)
      (encProd (encPrvChosen encFn encσ) encBits) (encPrvSimGuessIn Fn σ encFn encσ)))

end RedGadget.IsPolyTime

end Cslib.Crypto.Garbling.GateGadget
