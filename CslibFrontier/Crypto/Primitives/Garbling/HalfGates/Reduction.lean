/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Simulator
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Languages.Probabilistic.Oracle.CodecSimulate
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# The CCR reduction for the privacy of half-gates garbling

The `prv.sim` advantage of an adversary `B` against the simulator `simWord` of
`HalfGates.scheme hash`, with the side information `Φ_circ`, is exactly the circular correlation
robustness advantage of an explicit, certified reduction `prvSimReduction hash B`, at every
parameter `k` where every circuit `B` can choose has `2 q ≤ 2 ^ k` (`prvSimAdvantage_simWord_eq`).

The reduction follows the hybrid `G₁^O` of the proof of Theorem 1 of Zahur, Rosulek and Evans
[ZahurRosulekEvans2015] (Fig. 3, p. 13), on words and with this library's tweaks. It runs `B`'s
choice of a query `(f, x)`. When `x` has `f.n` bits and `2 q ≤ 2 ^ k`, it executes the canonical
typed reduction `HalfGates.reduction` of
`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Privacy` on `toCircuit f` through
`ProbOracleComp.simulate` with `CCR.codec k` and `labelOfWord k`, feeding the serialized view word
to `B`'s guess. Efficiency is transferred via stateful-oracle bisimulation from the shared
`GateGadget.RedGadget` of `CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction` with
`numQuery = 2`: sampling the labels the evaluator holds on the inputs and walking the gates in
order, knowing the value `v` of every wire from `x`. An XOR gate adds its argument labels `a` and
`b`. An AND gate asks its oracle `(a, t, col(b) ⊕ v_b)` and `(b, t', v_a)`, at the tweaks `t`
and `t'` of its two slots, and adds the parts of the two ciphertexts the evaluator can compute:
`TG = H(a, t) ⊕ O(a, t, col(b) ⊕ v_b)` and `TE = H(b, t') ⊕ a ⊕ O(b, t', v_a)`; its label is
the evaluator's AND gate on them. Each query is asked once the labels it reads are known, so
later queries depend on earlier answers. The reduction then runs `B`'s guess on the view
`(F, X, d)` with these ciphertexts, the input labels and, for each output, the colour of its
label plus its value. Otherwise it runs `B`'s guess on `⊥` without querying: on an invalid query,
as the `prv.sim` game does, and when `2 q > 2 ^ k`, where the `k`-bit tweaks of distinct slots
could coincide.

Because `prvSimReduction` executes `HalfGates.reduction` directly under `CCR.codec k`, averaged
over `B`'s choice its circular game is the real `prv.sim` experiment by
`HalfGates.realGame_reduction`, and its random-function game is the simulated one by
`HalfGates.simGame_reduction`, since distinct slots have distinct tweaks while `2 q ≤ 2 ^ k`.
The reduction asks every tweak at most once on every run, at every level, which is the legality
condition of `CircularCorrelationRobust` (`isTweakUnique_prvSimReduction`), and it is uniform
strict oracle PPT for every adversary certified by `TwoStage.IsPPT` and every hash computed in
polynomial time (`isOraclePPT_prvSimReduction`).

## Main definitions

* `Cslib.Crypto.Garbling.HalfGates.prvSimReduction`: the CCR reduction.

## Main results

* `Cslib.Crypto.Garbling.HalfGates.isTweakUnique_prvSimReduction`: the reduction is legal.
* `Cslib.Crypto.Garbling.HalfGates.prvSimAdvantage_simWord_eq`: the `prv.sim` advantage is the
  reduction's CCR advantage.
* `Cslib.Crypto.Garbling.HalfGates.isOraclePPT_prvSimReduction`: the reduction is oracle PPT.

## References

* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling.HalfGates

open Cslib.Circuits Probability GateGadget

/-! ### The reduction -/

section Words

variable (hash : List Bool → List Bool → List Bool)

/-- Generator-half ciphertext `TG = H(a, t) ⊕ rG` assembled from slot-`0` oracle reply `rG`. -/
private def redTG (inp : RedGateIn) (rs : List (List Bool)) : List Bool :=
  List.zipWith xor (hashWord hash inp.secParam inp.left (tweakWord inp.secParam inp.gate false))
    (padLabel inp.secParam (rs.getD 0 []))

/-- Evaluator-half ciphertext `TE = H(b, t') ⊕ a ⊕ rE` assembled from slot-`1` oracle reply `rE`. -/
private def redTE (inp : RedGateIn) (rs : List (List Bool)) : List Bool :=
  List.zipWith xor
    (List.zipWith xor (hashWord hash inp.secParam inp.right (tweakWord inp.secParam inp.gate true))
      inp.left)
    (padLabel inp.secParam (rs.getD 1 []))

/-- Per-gate CCR reduction gadget for half-gates garbling (`2` queries per AND gate). -/
private def redGadget : RedGadget (gadget hash) where
  numQuery := 2
  queryLabel inp j := if j = 0 then inp.left else inp.right
  queryBit inp j :=
    if j = 0 then colourWord inp.secParam inp.right ^^ inp.rightVal else inp.leftVal
  outLabel inp rs :=
    andWord hash inp.secParam inp.gate (redTG hash inp rs) (redTE hash inp rs) inp.left inp.right
  outBlock inp rs := redTG hash inp rs ++ redTE hash inp rs
  length_outLabel_le _ _ _ := length_andWord_le hash _ _ _ _ _ _
  length_outBlock_le _ _ _ := by
    simp only [redTG, redTE, gadget, List.length_append, List.length_zipWith, length_hashWord]
    omega

/-- **The CCR reduction** for a `prv.sim` adversary `B` against half-gates garbling, at parameter
`k`: run `B`'s choice of a query `(f, x)`. When `x` has `f.n` bits and `2 q ≤ 2 ^ k`, run the typed
reduction `HalfGates.reduction` on `toCircuit f` through `CCR.codec k`; otherwise run `B`'s guess
on `⊥` without querying. -/
noncomputable def prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary XorAndCircuit σ) :
    OracleDistinguisher :=
  fun k _ => do
    let (query, state) ← ProbOracleComp.sample ((B k).choose ())
    if query.input.length = query.fn.circuit.n ∧ 2 * query.fn.circuit.q ≤ 2 ^ k then
      ProbOracleComp.simulate
        (fun q => labelOfWord k <$> ProbOracleComp.query ((CCR.codec k).encodeQuery q))
        (reduction (toCircuit query.fn) (CCR.atLevel hash k) (slotTweak _ k)
          (BitString.ofList query.fn.circuit.n query.input)
          (fun V => (B k).guess state (some (viewWord k _ V))))
    else ProbOracleComp.sample ((B k).guess state none)

/-- **Distinct slots have distinct tweaks** while `2 q ≤ 2 ^ k`: slot `s` of gate `g` has the
tweak `2 g + s`, which is below `2 ^ k`. -/
private theorem slotTweak_injective (k : ℕ) (f : XorAndCircuit) (hk : 2 * f.circuit.q ≤ 2 ^ k) :
    Function.Injective (slotTweak (toCircuit f) k) := by
  have hsize := size_toCircuit f
  have hbound (g : Fin (toCircuit f).size) (b : Bool) : 2 * (g : ℕ) + b.toNat < 2 ^ k := by
    have := g.isLt
    have := Bool.toNat_le b
    omega
  rintro ⟨⟨g, hg⟩, b⟩ ⟨⟨g', hg'⟩, b'⟩ h
  have h' := congrArg List.ofFn h
  rw [ofFn_slotTweak, ofFn_slotTweak] at h'
  have heq := BitString.lowBits_injective_of_lt (hbound g b) (hbound g' b') h'
  obtain rfl : b = b' := by
    cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at heq ⊢ <;> omega
  obtain rfl : g = g' := Fin.ext (by omega)
  rfl

/-- **The reduction is legal at every level.** At every level `k`, the reduction for `B`, read
through `CCR.codec k`, asks each tweak at most once on every run: it asks only when
`2 q ≤ 2 ^ k`, and then at the tweaks `2 g + s` of distinct slots, which are distinct below
`2 ^ k`. -/
theorem isTweakUnique_prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary XorAndCircuit σ)
    (k : ℕ) : CCR.IsTweakUnique ((CCR.codec k).adapt (prvSimReduction hash B k [])) := by
  intro t
  rw [prvSimReduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample]
  refine ProbOracleComp.isCostBounded_sample_bind fun ⟨query, state⟩ => ?_
  dsimp only
  by_cases hguard : query.input.length = query.fn.circuit.n ∧ 2 * query.fn.circuit.q ≤ 2 ^ k
  · rw [ite_eq_left hguard, OracleCodec.adapt_simulate_id (CCR.codec k) (fun _ => labelOfWord k)
      (fun _ => labelOfWord_labelBits)]
    exact isTweakUnique_reduction (toCircuit query.fn) (CCR.atLevel hash k) (slotTweak _ k)
      (BitString.ofList query.fn.circuit.n query.input) (slotTweak_injective k query.fn hguard.2)
      _ t
  · rw [ite_eq_right hguard, OracleCodec.adapt_sample]
    exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)

end Words

/-! ### Against every oracle the reduction runs the typed reduction -/

section Run

private theorem runWith_buildView_eq {State : Type} (hash : List Bool → List Bool → List Bool)
    {k : ℕ} (f : XorAndCircuit) {x : List Bool} (hx : x.length = f.circuit.n) (coins : List Bool)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s₀ : State) :
    let X : Fin f.circuit.n → BitString (k + 1) × Bool :=
      fun i => labelOfWord k (BitString.listRow (k + 2) i coins)
    ProbOracleComp.runWith oracle ((redGadget hash).buildView k f.circuit x coins) s₀ =
      (ProbOracleComp.runWith
          (fun q s' => (oracle ((CCR.codec k).encodeQuery q) s').map
            fun p => (labelOfWord k p.1, p.2))
          (tableRun (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
            (BitString.ofList f.circuit.n x) X (toCircuit f).size) s₀).map
        fun p => (viewWord k (toCircuit f) (simulateWith (toCircuit f) (CCR.atLevel hash k)
          (slotTweak _ k) ((toCircuit f).eval interpretation (BitString.ofList f.circuit.n x))
          X p.1), p.2) := by
  intro X
  let C := toCircuit f
  let x' := BitString.ofList f.circuit.n x
  let E : (Slot C → BitString (k + 1) × Bool) → Wire f.circuit.n C.size →
      BitString (k + 1) × Bool :=
    fun ct => evalLabels C (CCR.atLevel hash k) (slotTweak C k) ct X
  let blk : (Slot C → BitString (k + 1) × Bool) → Fin C.size → List Bool := fun ct g =>
    if h : op C g = .and then labelBits (ct (⟨g, h⟩, false)) ++ labelBits (ct (⟨g, h⟩, true))
    else []
  have hfix (ct : Slot C → BitString (k + 1) × Bool) :
      evalStep C (CCR.atLevel hash k) (slotTweak C k) ct X (E ct) = E ct :=
    (isLocal_evalStep_const C (CCR.atLevel hash k) (slotTweak C k) ct X).isFixed_iterate 0
  have hinit (ct : Slot C → BitString (k + 1) × Bool) (i : Fin f.circuit.n) :
      E ct (.input i) = X i := by
    simpa [evalStep] using (congrFun (hfix ct) (.input i)).symm
  rw [(redGadget hash).runWith_buildView (P := Slot C) f.val (size_toCircuit f) x coins id oracle
    (trace := C.program.trace interpretation x')
    (tableRun C (CCR.atLevel hash k) (slotTweak C k) x' X)
    (fun g ct => gateStep C (CCR.atLevel hash k) (slotTweak C k) x' X g.val ct) 0 E blk
    (toNat_left_toCircuit f) (toNat_right_toCircuit f) (toNat_outputs_toCircuit f)
    (fun w => by rw [trace_toCircuit, BitString.ofFn_ofList hx]) (hinit 0)
    (fun s => ProbOracleComp.runWith_pure _ _ s)
    (fun g s => ProbOracleComp.runWith_bind _ _ _ s)
    (fun g ct hfr => by
      have hop : op C g ≠ .and := by simp_all [C, gadget, truthTable, op_toCircuit, opOf]
      refine ⟨ct, fun s => ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      · have hgs : gateSlots C g.val = [] := by
          simp only [gateSlots, C, g.isLt, ↓reduceDIte, Fin.eta, hop]
        have hct : (fun s : Slot C => if (s.gate : ℕ) = g.val then
            slotKnown C (CCR.atLevel hash k) (slotTweak C k) (E ct) s + 0 else ct s) = ct := by
          funext s
          have hne : (s.gate : ℕ) ≠ g.val := fun h => hop (by
            have : s.gate = g := Fin.ext h
            exact this ▸ s.fst.property)
          simp [hne]
        simp only [gateStep, hgs, ProbOracleComp.tabulate, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_pure, PMF.pure_bind, Pi.zero_apply]
        simpa only [E] using congrArg (fun x => PMF.pure (x, s)) hct
      · simpa [evalStep, hop] using (congrFun (hfix ct) (.gate g)).symm)
    (fun g ct hfr => by
      have hop : op C g = .and := by simp_all [C, gadget, truthTable, op_toCircuit, opOf]
      have ht₀ := ofFn_slotTweak C k g hop false
      have ht₁ := ofFn_slotTweak C k g hop true
      let s₀ : Slot C := (⟨g, hop⟩, false)
      let s₁ : Slot C := (⟨g, hop⟩, true)
      let upd : (Slot C → BitString (k + 1) × Bool) → Slot C → BitString (k + 1) × Bool :=
        fun tbl s => if (s.gate : ℕ) = g.val then
          slotKnown C (CCR.atLevel hash k) (slotTweak C k) (E ct) s + tbl s else ct s
      have hgs : gateSlots C g.val = [s₀, s₁] := by
        simp only [gateSlots, C, g.isLt, ↓reduceDIte, Fin.eta, hop, s₀, s₁]
      refine ⟨[s₀, s₁], slotQuery C (slotTweak C k) x' (E ct), upd,
        rfl, fun s => ?_, fun j hj => ?_, fun rs => ?_, fun tbl => ?_⟩
      · simp only [gateStep, hgs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
          PMF.map, upd, E]
        rfl
      · have hj2 : j < 2 := by simpa using hj
        interval_cases j <;>
          simp [s₀, s₁, C, redGadget, slotQuery, colourWord_labelBits, Bool.add_eq_xor,
            ht₀, ht₁, tweakWord]
      · intro tbl
        let inp : GateGadget.RedGateIn :=
          ⟨k, g.val, labelBits (E ct (left C g)), labelBits (E ct (right C g)),
            C.program.trace interpretation x' (left C g),
            C.program.trace interpretation x' (right C g),
            C.program.trace interpretation x' (.gate g),
            truthTable (f.val.val.G (g.cast (size_toCircuit f))), []⟩
        have hne01 : s₀ ≠ s₁ := by simp [s₀, s₁]
        have htbl0 : tbl s₀ = labelOfWord k (rs.getD 0 []) := by
          simp only [tbl, List.mem_cons, true_or, ↓reduceIte, List.idxOf_cons_self]
        have htbl1 : tbl s₁ = labelOfWord k (rs.getD 1 []) := by
          simp only [tbl, List.mem_cons, true_or, or_true, ↓reduceIte]
          rw [@List.idxOf_cons_ne _ instBEqOfDecidableEq _ _ _ _ hne01]
          simp only [List.idxOf_cons_self]
        have hTG : redTG hash inp rs = labelBits (upd tbl s₀) := by
          simp only [redTG, inp, padLabel, ← labelBits_labelOfWord_eq_take, ← htbl0, upd, s₀,
            Slot.gate, ↓reduceIte, slotKnown, Bool.false_eq_true, labelBits_add, labelBits_atLevel,
            ht₀]
        have hTE : redTE hash inp rs = labelBits (upd tbl s₁) := by
          simp only [redTE, inp, padLabel, ← labelBits_labelOfWord_eq_take, ← htbl1, upd, s₁,
            Slot.gate, ↓reduceIte, slotKnown, labelBits_add, labelBits_atLevel, ht₁]
        have hcongr (w : Wire f.val.val.n C.size) (hw : w.toNat < f.val.val.n + g.val) :
            E (upd tbl) w = E ct w :=
          evalLabels_congr C (CCR.atLevel hash k) (slotTweak C k) X g.val
            (fun s hs => by simp [upd, Nat.ne_of_lt hs]) w hw
        dsimp only [C, inp] at hTG hTE hcongr
        refine ⟨?_, ?_⟩
        · simp only [redGadget, gadget, Bool.false_eq_true, ↓reduceIte, C, hTG, hTE]
          rw [← hcongr _ (toNat_left_lt C g), ← hcongr _ (toNat_right_lt C g),
            ← labelBits_andEval hash k g.val ht₀ ht₁, ← congrFun (hfix (upd tbl)) (.gate g)]
          simp [evalStep, hop, C, s₀, s₁]
        · simp only [redGadget, gadget, Bool.false_eq_true, ↓reduceIte, blk, hop, ↓reduceDIte, C,
            hTG, hTE, s₀, s₁]
      · refine ⟨fun w hw => evalLabels_congr C (CCR.atLevel hash k) (slotTweak C k) X g.val
            (fun s hs => by simp [upd, Nat.ne_of_lt hs]) w hw,
          fun g' hg' => ?_⟩
        simp only [blk, upd, Slot.gate, Nat.ne_of_lt hg', ↓reduceIte]) s₀]
  refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨ct, s⟩ => Prod.ext ?_ rfl)
  simp only [viewWord, simulateWith, encodeFn, PrvView.mk.injEq, hinit ct, true_and]
  refine ⟨?_, rfl⟩
  congr 2
  refine congrArg (List.flatten ∘ List.ofFn) (funext fun g => ?_)
  rw [encodeGate_toCircuit]
  cases hG : f.circuit.G (g.cast (size_toCircuit f)) true true <;>
    simp [gadget, truthTable, blk, C, op_toCircuit, opOf, hG]

private theorem runWith_prvSimReductionWord_eq {σ State : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary XorAndCircuit σ)
    (k : ℕ) (aux : List Bool) (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) :
    ProbOracleComp.runWith oracle ((redGadget hash).prvSimReduction XorAndCircuit.circuit B k aux)
        s =
      ProbOracleComp.runWith oracle (prvSimReduction hash B k aux) s := by
  simp only [RedGadget.prvSimReduction, prvSimReduction, ProbOracleComp.runWith_sample_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨query, state⟩ _ => ?_
  dsimp only
  rw [show (redGadget hash).numQuery = 2 from rfl]
  by_cases hguard : query.input.length = query.fn.circuit.n ∧ 2 * query.fn.circuit.q ≤ 2 ^ k
  · rw [ite_eq_left hguard, ite_eq_left hguard, ProbOracleComp.runWith_simulate,
      show (gadget hash).hasGateCoin = false from rfl]
    simp only [reduction, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_sample_bind,
      BitString.eval_sampleList, ProbComp.eval_uniform]
    have hdec : (fun q => ProbOracleComp.runWith oracle
        (labelOfWord k <$> ProbOracleComp.query ((CCR.codec k).encodeQuery q))) =
        fun q s' => (oracle ((CCR.codec k).encodeQuery q) s').map
          fun p => (labelOfWord k p.1, p.2) := by
      funext q s'
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rfl
    rw [← uniformList_map_labelOfWord k query.fn.circuit.n, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    simp only [Function.comp_def, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, hdec]
    rw [runWith_buildView_eq hash query.fn hguard.1 coins oracle s, PMF.bind_map]
    rfl
  · rw [ite_eq_right hguard, ite_eq_right hguard]

/-- **The word reduction runs the typed reduction.** Against every fixed oracle `O`, the
reduction for `B` at parameter `k` runs `B`'s choice of `(f, x)`. When `x` has `f.n` bits and
`2 q ≤ 2 ^ k`, it then runs the typed reduction on `toCircuit f` with `B`'s guess on the words of
the view; otherwise it runs `B`'s guess on `⊥`. -/
private theorem eval_run_prvSimReduction (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → PrvSimAdversary XorAndCircuit σ) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    ProbComp.eval (((CCR.codec k).adapt (prvSimReduction hash B k [])).run
        fun q => pure (O q)) =
      (ProbComp.eval ((B k).choose ())).bind fun (query, state) =>
        if query.input.length = query.fn.circuit.n ∧
            2 * query.fn.circuit.q ≤ 2 ^ k then
          ProbComp.eval ((reduction (toCircuit query.fn) (CCR.atLevel hash k) (slotTweak _ k)
            (BitString.ofList query.fn.circuit.n query.input)
            (fun V => (B k).guess state (some (viewWord k _ V)))).run fun q => pure (O q))
        else ProbComp.eval ((B k).guess state none) := by
  simp only [prvSimReduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨query, state⟩ => ?_)
  dsimp only
  split_ifs
  · rw [OracleCodec.adapt_simulate_id (CCR.codec k) (fun _ => labelOfWord k)
      (fun _ => labelOfWord_labelBits)]
  · simp only [OracleCodec.adapt_sample, ProbOracleComp.run_sample]

end Run

/-! ### The exact equality -/

section Exact

variable (hash : List Bool → List Bool → List Bool)

/-- **The real view is the typed real view.** For a query `(f, x)` with `x` of `f.n` bits, the
real view at parameter `k` is the words of the typed view, on `x`, of the typed garbling of
`toCircuit f`. -/
private theorem eval_prvView (k : ℕ) (q : Query XorAndCircuit)
    (hx : q.input.length = q.fn.circuit.n) :
    ProbComp.eval ((scheme hash).prvView k q) =
      (ProbComp.eval (garble (toCircuit q.fn) (CCR.atLevel hash k) (slotTweak _ k))).map
        fun G => viewWord k _ (G.view (BitString.ofList q.fn.circuit.n q.input)) := by
  have hcoins : (scheme hash).coins k q.fn = (k + 1) + q.fn.circuit.n * (k + 2) := rfl
  simp only [Scheme.prvView, garble, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_bind,
    Scheme.eval_garble, ProbComp.eval_uniform, hcoins, PMF.map_comp, Function.comp_def,
    PMF.uniformOfFintype_bind_map,
    ← uniformList_map_offsetKey_labels (Equiv.refl (Fin q.fn.circuit.n)) k]
  refine congrArg _ (funext fun coins => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  rw [gb_eq_encodeGarbled]
  simp only [viewWord, encodeGarbled, Garbled.view, PrvView.mk.injEq]
  exact ⟨rfl, PointPermute.projectiveEncode_labelBits (n := q.fn.circuit.n) _ hx, rfl⟩

/-- **The `prv.sim` advantage against the simulator is the reduction's CCR advantage.** At
parameter `k`, if every valid query that `B k` can choose has a circuit with `2 q ≤ 2 ^ k`, the
`prv.sim` advantage of `B k` against `simWord hash k`, with the side information `Φ_circ`, equals
the finite circular correlation robustness advantage `CCR.advantage (CCR.atLevel hash k)
CCR.offset CCR.offset` of `prvSimReduction hash B` at level `k`, read through `CCR.codec k`. -/
theorem prvSimAdvantage_simWord_eq {σ : Type} (B : ℕ → PrvSimAdversary XorAndCircuit σ) (k : ℕ)
    (hq : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ k) :
    Experiment.advantage
        (prvSimExperiment (scheme hash) (SideInfo.circ (scheme hash)) k (simWord hash k) (B k)
          false)
        (prvSimExperiment (scheme hash) (SideInfo.circ (scheme hash)) k (simWord hash k) (B k)
          true) =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (prvSimReduction hash B k [])) := by
  exact (redGadget hash).prvSimAdvantage_eq_ccr_of_prog hash XorAndCircuit.circuit
    (SideInfo.circ (scheme hash)) (simWord hash k) B k (prvSimReduction hash B k [])
    (.refl _) (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset) (fun _ _ => rfl)
    (fun query state => reduction (toCircuit query.fn) (CCR.atLevel hash k) (slotTweak _ k)
      (BitString.ofList query.fn.circuit.n query.input)
      (fun V => (B k).guess state (some (viewWord k _ V))))
    (eval_run_prvSimReduction hash B k)
    (fun query state hx _ => by
      rw [realGame_reduction _ _ _ _ BitString.add_self,
        show (gadget hash).scheme XorAndCircuit.circuit = scheme hash from rfl,
        eval_prvView hash k query hx, PMF.bind_map]
      simp [realGame, ProbComp.eval_bind, Function.comp_def])
    (fun query state hx hcap => by
      have hy : BitString.ofList query.fn.circuit.m (query.fn.circuit.evalCirc query.input) =
          (toCircuit query.fn).eval interpretation
            (BitString.ofList query.fn.circuit.n query.input) := by
        have h := eval_toCircuit query.fn (BitString.ofList query.fn.circuit.n query.input)
        rw [BitString.ofFn_ofList hx] at h
        rw [← h, BitString.ofList_ofFn]
      rw [simGame_reduction _ _ _ _ (slotTweak_injective k query.fn hcap),
        show (SideInfo.circ (scheme hash)).phi query.fn = query.fn from rfl,
        eval_simWord, hy, PMF.bind_map]
      simp [simGame, ProbComp.eval_bind, Function.comp_def])
    hq

end Exact

/-! ### Efficiency -/

section Efficiency

open Turing.MultiTapeTM

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

attribute [local fun_prop] hashWord_polyTime tweakWord_polyTime andWord_polyTime

include hf in
private theorem redGadget_isPolyTime : (redGadget hash).IsPolyTime where
  isFreeTable := by realize_ppt [gadget]
  queryLabel := by realize_ppt [redGadget]
  queryBit := by realize_ppt [redGadget, colourWord]
  outLabel := by realize_ppt [redGadget, redTG, redTE, padLabel]
  outBlock := by realize_ppt [redGadget, redTG, redTE, padLabel]

variable {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → PrvSimAdversary XorAndCircuit σ}
  (hB : TwoStage.IsPPT encUnit (encQuery XorAndCircuit encXorAndCircuit)
    (encSilentOption encPrvView) encBool encσ B)

include hf hB in
/-- **Efficiency of the reduction.** For every hash family computed in polynomial time and every
uniform strict PPT `prv.sim` adversary `B`, `prvSimReduction hash B` is uniform strict oracle
PPT. -/
theorem isOraclePPT_prvSimReduction : IsOraclePPT encBool (prvSimReduction hash B) :=
  ((redGadget_isPolyTime hf).isOraclePPT_prvSimReduction XorAndCircuit.val_polyTime hB).congr
    fun k aux _ oracle s => runWith_prvSimReductionWord_eq hash B k aux oracle s

end Efficiency

end Cslib.Crypto.Garbling.HalfGates
