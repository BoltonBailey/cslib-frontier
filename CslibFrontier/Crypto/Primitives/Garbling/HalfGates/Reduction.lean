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
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# The CCR reduction for the privacy of half-gates garbling

The `prv.sim` advantage of an adversary `B` against the simulator `simWord` of
`HalfGates.scheme hash`, with the side information `Φ_circ`, is exactly the circular correlation
robustness advantage of an explicit, certified reduction `prvSimReduction hash B`, at every
parameter `k` where every circuit `B` can choose has `2 q ≤ 2 ^ k` (`prvSimAdvantage_simWord_eq`).

The reduction follows the hybrid `G₁^O` of the proof of Theorem 1 of Zahur, Rosulek and Evans
[ZahurRosulekEvans2015] (Fig. 3, p. 13), on words and with this library's tweaks, compiled through
the shared `GateGadget.RedGadget` of `CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction`
with `numQuery = 2`. It runs `B`'s choice of a query `(f, x)`. When `x` has `f.n` bits and
`2 q ≤ 2 ^ k`, it samples the labels the evaluator holds on the inputs and walks the gates in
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

Against every fixed oracle the reduction runs the typed reduction `HalfGates.reduction` of
`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Privacy` on `toCircuit f`, with `B`'s guess on
the words of the view. So, averaged over `B`'s choice, its circular game is the real `prv.sim`
experiment by `HalfGates.realGame_reduction`, and its random-function game is the simulated one
by `HalfGates.simGame_reduction`, since distinct slots have distinct tweaks while `2 q ≤ 2 ^ k`.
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
    (rs.getD 0 [])

/-- Evaluator-half ciphertext `TE = H(b, t') ⊕ a ⊕ rE` assembled from slot-`1` oracle reply `rE`. -/
private def redTE (inp : RedGateIn) (rs : List (List Bool)) : List Bool :=
  List.zipWith xor
    (List.zipWith xor (hashWord hash inp.secParam inp.right (tweakWord inp.secParam inp.gate true))
      inp.left)
    (rs.getD 1 [])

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
`k`: run `B`'s choice of a query `(f, x)`. When `x` has `f.n` bits and `2 q ≤ 2 ^ k`, sample the
input labels, build the ciphertexts gate by gate with the oracle and run `B`'s guess on the
resulting view; otherwise run `B`'s guess on `⊥` without querying. -/
noncomputable def prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary XorAndCircuit σ) :
    OracleDistinguisher :=
  (redGadget hash).prvSimReduction XorAndCircuit.circuit B

/-- **The reduction is legal at every level.** At every level `k`, the reduction for `B`, read
through `CCR.codec k`, asks each tweak at most once on every run: it asks only when
`2 q ≤ 2 ^ k`, and then at the tweaks `2 g + s` of distinct slots, which are distinct below
`2 ^ k`. -/
theorem isTweakUnique_prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary XorAndCircuit σ)
    (k : ℕ) : CCR.IsTweakUnique ((CCR.codec k).adapt (prvSimReduction hash B k [])) :=
  (redGadget hash).isTweakUnique_prvSimReduction XorAndCircuit.circuit B k

end Words

/-! ### Against every oracle the reduction runs the typed reduction -/

section Run

private theorem run_buildView_eq (hash : List Bool → List Bool → List Bool) {k : ℕ}
    (f : XorAndCircuit) {x : List Bool} (hx : x.length = f.circuit.n) (coins : List Bool)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    let X : Fin f.circuit.n → BitString (k + 1) × Bool :=
      fun i => labelOfWord k (BitString.listRow (k + 2) i coins)
    let T := oracleTable (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
      (BitString.ofList f.circuit.n x) O X
    ProbOracleComp.run ((redGadget hash).buildView k f.circuit x coins)
        ((CCR.codec k).functionOracle fun q => pure (O q)) =
      pure (viewWord k (toCircuit f) (simulateWith (toCircuit f) (CCR.atLevel hash k)
        (slotTweak _ k) ((toCircuit f).eval interpretation (BitString.ofList f.circuit.n x))
        X T)) := by
  intro X T
  let C := toCircuit f
  let x' := BitString.ofList f.circuit.n x
  let E := evalLabels C (CCR.atLevel hash k) (slotTweak C k) T X
  have hEeq : E = oracleLabels C (CCR.atLevel hash k) (slotTweak C k) x' O X :=
    evalLabels_oracleTable C (CCR.atLevel hash k) (slotTweak C k) x' O X
  have hfix : evalStep C (CCR.atLevel hash k) (slotTweak C k) T X E = E :=
    hEeq ▸ (isLocal_entry C (CCR.atLevel hash k) (slotTweak C k) x' O X).isFixed_iterate 0
  have hT : T = entry C (CCR.atLevel hash k) (slotTweak C k) x' O E := hEeq ▸ rfl
  have hinit (i : Fin f.circuit.n) : E (.input i) = X i := by
    simpa [evalStep] using (congrFun hfix (.input i)).symm
  let blk : Fin C.size → List Bool := fun g =>
    if h : op C g = .and then labelBits (T (⟨g, h⟩, false)) ++ labelBits (T (⟨g, h⟩, true)) else []
  rw [(redGadget hash).run_buildView f.val (size_toCircuit f) x coins O
    (trace := C.program.trace interpretation x') E blk
    (toNat_left_toCircuit f) (toNat_right_toCircuit f) (toNat_outputs_toCircuit f)
    (fun w => by rw [trace_toCircuit, BitString.ofFn_ofList hx]) hinit
    (fun g hfr => by
      have hop : op C g ≠ .and := by simp_all [C, gadget, truthTable, op_toCircuit, opOf]
      simpa [evalStep, hop] using (congrFun hfix (.gate g)).symm)
    (fun g hfr => by
      have hop : op C g = .and := by simp_all [C, gadget, truthTable, op_toCircuit, opOf]
      have ht₀ := ofFn_slotTweak C k g hop false
      have ht₁ := ofFn_slotTweak C k g hop true
      let qs : Fin 2 → _ := fun j => slotQuery C (slotTweak C k) x' E (⟨g, hop⟩, j.val = 1)
      have hTG : List.zipWith xor (hashWord hash k (labelBits (E (left C g)))
          (tweakWord k g false)) (labelBits (O (qs 0))) = labelBits (T (⟨g, hop⟩, false)) := by
        simp [qs, hT, entry, slotKnown, labelBits_add, labelBits_atLevel, ht₀]
      have hTE : List.zipWith xor (List.zipWith xor (hashWord hash k (labelBits (E (right C g)))
          (tweakWord k g true)) (labelBits (E (left C g)))) (labelBits (O (qs 1))) =
          labelBits (T (⟨g, hop⟩, true)) := by
        simp [qs, hT, entry, slotKnown, labelBits_add, labelBits_atLevel, ht₁]
      refine ⟨qs, fun j => ?_, ?_, by simp [redGadget, redTG, redTE, blk, hop, List.ofFn_succ,
          hTG, hTE, C]⟩
      · fin_cases j <;> simp [qs, C, redGadget, slotQuery, colourWord_labelBits, Bool.add_eq_xor,
          ht₀, ht₁, tweakWord]
      · simp only [redGadget, redTG, redTE, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero,
          List.getD_cons_succ, Fin.succ_zero_eq_one, hTG, hTE, C]
        rw [← labelBits_andEval hash k g.val ht₀ ht₁, ← congrFun hfix (.gate g)]
        simp [evalStep, hop, C])]
  congr 1
  simp only [viewWord, simulateWith, encodeFn, PrvView.mk.injEq, hinit, true_and]
  refine ⟨?_, rfl⟩
  congr 2
  refine congrArg (List.flatten ∘ List.ofFn) (funext fun g => ?_)
  rw [encodeGate_toCircuit]
  cases hG : f.circuit.G (g.cast (size_toCircuit f)) true true <;>
    simp [gadget, truthTable, blk, C, op_toCircuit, opOf, hG]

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
  exact (redGadget hash).eval_run_prvSimReduction XorAndCircuit.circuit B k O
    (fun query state => ProbComp.eval ((reduction (toCircuit query.fn) (CCR.atLevel hash k)
      (slotTweak _ k) (BitString.ofList query.fn.circuit.n query.input)
      (fun V => (B k).guess state (some (viewWord k _ V)))).run fun q => pure (O q)))
    fun query state hx _ => by
      rw [eval_run_reduction, ← uniformList_map_labelOfWord, PMF.bind_map]
      refine congrArg (PMF.bind (BitString.uniformList _)) (funext fun coins => ?_)
      rw [run_buildView_eq hash query.fn hx coins O, ProbComp.eval_pure, PMF.pure_bind]
      rfl

end Run

/-! ### The exact equality -/

section Exact

variable (hash : List Bool → List Bool → List Bool)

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
        ((CCR.codec k).adapt (prvSimReduction hash B k [])) :=
  (redGadget hash).prvSimAdvantage_eq_ccr hash XorAndCircuit.circuit
    (SideInfo.circ (scheme hash)) (simWord hash k) B k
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
  outLabel := by realize_ppt [redGadget, redTG, redTE]
  outBlock := by realize_ppt [redGadget, redTG, redTE]

variable {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → PrvSimAdversary XorAndCircuit σ}
  (hB : TwoStage.IsPPT encUnit (encQuery XorAndCircuit encXorAndCircuit)
    (encSilentOption encPrvView) encBool encσ B)

include hf hB in
/-- **Efficiency of the reduction.** For every hash family computed in polynomial time and every
uniform strict PPT `prv.sim` adversary `B`, `prvSimReduction hash B` is uniform strict oracle
PPT. -/
theorem isOraclePPT_prvSimReduction : IsOraclePPT encBool (prvSimReduction hash B) :=
  (redGadget_isPolyTime hf).isOraclePPT_prvSimReduction XorAndCircuit.val_polyTime hB

end Efficiency

end Cslib.Crypto.Garbling.HalfGates
