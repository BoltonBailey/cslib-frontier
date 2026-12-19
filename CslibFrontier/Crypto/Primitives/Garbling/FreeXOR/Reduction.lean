/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Simulator
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# The CCR reduction for the privacy of Free-XOR garbling

Library infrastructure (no cited result): the word-level CCR reduction `FreeXOR.prvSimReduction` for
`FreeXOR.scheme`, compiled through the shared `GateGadget.RedGadget` of
`CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction` with `numQuery = 8`, together with
its legality, exact logged query count, fixed-oracle run equality, exact advantage equality and
oracle-PPT certificate.

The `prv.sim` advantage of an adversary `B` against the simulator `simWord` of
`FreeXOR.scheme hash`, with the side information `phiXor`, is exactly the circular correlation
robustness advantage of `prvSimReduction hash B`, at every parameter `k` where every valid circuit
`B` can choose has `8 q ≤ 2 ^ k` (`prvSimAdvantage_simWord_eq`).

The reduction runs `B`'s choice of a query `(f, x)`. When `x` has `f.n` bits and `8 q ≤ 2 ^ k`, it
samples `n + q` active `(k + 2)`-bit base labels and walks the gates in order using the plaintext
wire values of `f` on `x`. An XOR gate adds its argument labels and makes no queries. A non-XOR
gate issues 8 CCR queries `((key, true), tweak, bit)` at tweaks `8 g + j` (`j < 8`, matching
`PointPermute.tweak k g (j / 2) (j % 2)`), keeps its fresh coin label as its active output label
(so later queries never depend on earlier oracle replies), and builds its four garbled rows from
the replies. It then hands the assembled view `(F, X, d)` to `B`'s guess. Otherwise (on an invalid
input length or when `8 q > 2 ^ k`), it makes no oracle queries and runs `B`'s guess on `⊥`.

Key-only queries `H'(x, t) = CCR.atLevel hash k (x, false) t` embed into full-label queries via
`CCR.keyOnlyEmbed`, since `(x, true) + (R, true) = (x + R, false)`. Against every fixed full-label
oracle `O`, the word reduction runs the typed reduction `FreeXOR.reduction` of
`CslibFrontier.Crypto.Primitives.Garbling.FreeXOR` on `toCircuit f` (`eval_run_prvSimReduction`).
Thus, by `FreeXOR.realGame_reduction` and `FreeXOR.idealGame_reduction`, its CCR advantage equals
the `prv.sim` advantage (`prvSimAdvantage_simWord_eq`).

## Main definitions

* `Cslib.Crypto.Garbling.FreeXOR.prvSimReduction`: the CCR reduction.

## Main results

* `Cslib.Crypto.Garbling.FreeXOR.isTweakUnique_prvSimReduction`: the reduction is tweak-unique.
* `Cslib.Crypto.Garbling.FreeXOR.exists_of_mem_support_runWith_prvSimReduction`: logged execution
  request count.
* `Cslib.Crypto.Garbling.FreeXOR.eval_run_prvSimReduction`: fixed-oracle agreement with the typed
  reduction.
* `Cslib.Crypto.Garbling.FreeXOR.prvSimAdvantage_simWord_eq`: the `prv.sim` advantage equals the
  reduction's CCR advantage while `8 q ≤ 2 ^ k`.
* `Cslib.Crypto.Garbling.FreeXOR.isOraclePPT_prvSimReduction`: the reduction is oracle PPT.
-/

public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits Probability ConventionalCircuit GateGadget

namespace FreeXOR

/-! ### The word-level reduction -/

section Words

variable (hash : List Bool → List Bool → List Bool)

/-- Row `i` of a non-XOR gate built from its `RedGateIn` and the 8 oracle replies for that gate. -/
private def redRow (inp : RedGateIn) (rs : List (List Bool)) (i : ℕ) : List Bool :=
  let f₀ := i.testBit 1 ^^ colourWord inp.secParam inp.left
  let f₁ := i.testBit 0 ^^ colourWord inp.secParam inp.right
  let o₀ := if f₀ then rs.getD (2 * i) []
    else keyHashWord hash inp.secParam inp.left (PointPermute.tweak inp.secParam inp.gate i 0)
  let o₁ := if f₁ then rs.getD (2 * i + 1) []
    else keyHashWord hash inp.secParam inp.right (PointPermute.tweak inp.secParam inp.gate i 1)
  List.zipWith xor inp.gateCoin (List.zipWith xor o₀ o₁)

/-- Per-gate CCR reduction gadget for Free-XOR garbling (`8` queries per non-XOR gate, two per
row, with active output label read directly from `gateCoin`). -/
private def redGadget : RedGadget (gadget hash) where
  numQuery := 8
  queryLabel inp j :=
    (if j % 2 = 0 then inp.left else inp.right).take (inp.secParam + 1) ++ [true]
  queryBit inp j :=
    let i := j / 2
    let f₀ := i.testBit 1 ^^ colourWord inp.secParam inp.left
    let f₁ := i.testBit 0 ^^ colourWord inp.secParam inp.right
    let rbit := inp.outVal ^^ inp.table.getD
      ((if f₀ ^^ inp.leftVal then 2 else 0) + (if f₁ ^^ inp.rightVal then 1 else 0)) false
    (if j % 2 = 0 then f₀ else !f₀ && f₁) && rbit
  outLabel inp _ := inp.gateCoin
  outBlock inp rs := ((List.range 4).map (redRow hash inp rs)).flatten
  length_outLabel_le _ _ hc := hc
  length_outBlock_le inp rs hc := by
    have hrow (i : ℕ) : (redRow hash inp rs i).length ≤ inp.secParam + 2 :=
      (List.length_zipWith ..).trans_le ((min_le_left _ _).trans hc)
    have h₀ := hrow 0
    have h₁ := hrow 1
    have h₂ := hrow 2
    have h₃ := hrow 3
    simp only [gadget, List.map_range_eq_ofFn, List.ofFn_succ, List.ofFn_zero,
      List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
      Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
    omega

/-- Library construction (no cited definition): **The CCR reduction** for a `prv.sim` adversary `B`
against Free-XOR garbling, at parameter `k`. Runs `B`'s choice of `(f, x)`. When `x` has `f.n` bits
and `8 q ≤ 2 ^ k`, it samples `(n + q)` active `(k + 2)`-bit labels, walks the gates propagating
XOR labels and issuing 8 CCR queries per non-XOR gate (whose inputs depend only on the coins and
query, not on earlier replies), assembles the view `(F, X, d)`, and runs `B`'s guess. Otherwise it
makes no queries and runs `B`'s guess on `⊥`. -/
noncomputable def prvSimReduction {σ : Type}
    (B : ℕ → PrvSimAdversary ValidCircuit σ) : OracleDistinguisher :=
  (redGadget hash).prvSimReduction Subtype.val B

/-- Library infrastructure (no cited result): **Legality of the reduction.** At every level `k`
and for every `prv.sim` adversary `B`, the adapted reduction asks each `k`-bit tweak at most once on
every execution path. -/
theorem isTweakUnique_prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k : ℕ) :
    CCR.IsTweakUnique ((CCR.codec k).adapt (prvSimReduction hash B k [])) :=
  (redGadget hash).isTweakUnique_prvSimReduction Subtype.val B k

/-- Library infrastructure (no cited result): on any logged execution of
`prvSimReduction hash B k []` against a stateful function oracle, the adversary's choice `(q, st)`
determines the request trace length: `8` requests per non-XOR gate of `q.fn` when `q` is valid and
`8 * q.fn.val.q ≤ 2 ^ k`, and `0` otherwise. -/
theorem exists_of_mem_support_runWith_prvSimReduction {σ State : Type}
    (B : ℕ → PrvSimAdversary ValidCircuit σ) (k : ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) {s s' : State} {result : Bool}
    {transcript : OracleComp.Transcript fun _ : Unit × List Bool => List Bool}
    (hmem : (result, s', transcript) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (prvSimReduction hash B k []) (s, [])).support) :
    ∃ q st, (q, st) ∈ (ProbComp.eval ((B k).choose ())).support ∧
      transcript.length =
        if q.input.length = q.fn.val.n ∧ 8 * q.fn.val.q ≤ 2 ^ k then
          8 * (phiXor.phi q.fn).free.count false
        else 0 := by
  obtain ⟨q, st, hq, hlen⟩ :=
    (redGadget hash).exists_of_mem_support_runWith_prvSimReduction Subtype.val B k oracle hmem
  refine ⟨q, st, hq, ?_⟩
  simpa only [redGadget, gadget, truthTable, isXorTable_eq, phiXor, isXorGate] using hlen

end Words

/-! ### Against a fixed oracle -/

section Run

private noncomputable def wireEquiv (f : ValidCircuit) :
    Wire f.val.n (toCircuit f).size ≃ Fin (f.val.n + f.val.q) :=
  (Wire.equivFin f.val.n (toCircuit f).size).trans (finCongr (by rw [size_toCircuit]))

private theorem flipped_eq_xor {k : ℕ} (f : ValidCircuit)
    (A : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (g : Fin (toCircuit f).size) (hg : freeCircuit f g = false) (i : ℕ) (s : Fin 2) :
    flipped A (garbledRowOf (toCircuit f).topology g hg i)
        (Fin.cast (arity_topology_toCircuit f g).symm s) =
      (i.testBit (1 - s.val) ^^ (A ((toCircuit f).topology.wires g
        (Fin.cast (arity_topology_toCircuit f g).symm s))).2) := by
  simp [flipped, garbledRowOf, arity_topology_toCircuit f g, Bool.add_eq_xor]

private theorem isFirst_two {a : ℕ} (ha : a = 2) (p : Fin a → Bool) (s : Fin 2) :
    isFirst p (Fin.cast ha.symm s) =
      if s.val = 0 then p (Fin.cast ha.symm 0)
      else !p (Fin.cast ha.symm 0) && p (Fin.cast ha.symm 1) := by
  subst ha
  fin_cases s
  · simp [isFirst]
  · simp only [isFirst, Fin.cast_refl, id_eq, Fin.mk_one, one_ne_zero, ↓reduceIte,
      Fin.forall_fin_two, Fin.zero_lt_one, lt_self_iff_false, forall_true_left, IsEmpty.forall_iff,
      and_true, Bool.decide_eq_false, Bool.and_comm]

private theorem redRow_eq_reductionTable (hash : List Bool → List Bool → List Bool) {k : ℕ}
    (f : ValidCircuit) (g : Fin (toCircuit f).size) (hg : freeCircuit f g = false)
    (A : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (O' : GarbledSlot (toCircuit f).topology (freeCircuit f) → BitString (k + 1) × Bool)
    (va vb vg : Bool) (tt : List Bool) (i : Fin 4) :
    let har := arity_topology_toCircuit f g
    let w₀ := (toCircuit f).topology.wires g (Fin.cast har.symm 0)
    let w₁ := (toCircuit f).topology.wires g (Fin.cast har.symm 1)
    let inp : RedGateIn :=
      ⟨k, g.val, labelBits (A w₀), labelBits (A w₁), va, vb, vg, tt, labelBits (A (.gate g))⟩
    let rs := List.ofFn fun j : Fin 8 =>
      labelBits (O' ⟨garbledRowOf (toCircuit f).topology g hg (j.val / 2),
        Fin.cast har.symm ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩⟩)
    redRow hash inp rs i.val =
      labelBits (reductionTable (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit f).topology (freeCircuit f) k) A O'
        (garbledRowOf (toCircuit f).topology g hg i.val)) := by
  intro har w₀ w₁ inp rs
  let r := garbledRowOf (toCircuit f).topology g hg i.val
  let w (s : Fin 2) := (toCircuit f).topology.wires g (Fin.cast har.symm s)
  have hside (s : Fin 2) :
      (if (i.val.testBit (1 - s.val) ^^ (A (w s)).2) = true then rs.getD (2 * i.val + s.val) []
        else keyHashWord hash k (labelBits (A (w s))) (PointPermute.tweak k g i s)) =
      labelBits (if flipped A r (Fin.cast har.symm s) = true then O' ⟨r, Fin.cast har.symm s⟩
        else CCR.atLevel hash k ((A (w s)).1, false)
          (slotTweak (toCircuit f).topology (freeCircuit f) k ⟨r, Fin.cast har.symm s⟩)) := by
    rw [apply_ite labelBits]
    refine ite_congr (congrArg (· = true) (flipped_eq_xor f A g hg i s).symm) (fun _ => ?_)
      fun _ => ((labelBits_atLevel_key ..).trans (congrArg _
        (ofFn_slotTweak_garbledRowOf f k g hg i.isLt (Fin.cast har.symm s)))).symm
    simp only [rs, r, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 2 * i.val + s.val < 8 by omega, ↓reduceDIte, Option.getD_some,
      show (2 * i.val + s.val) % 2 = s.val by omega, Fin.eta]
    rw [show (2 * i.val + s.val) / 2 = i.val by omega]
  rw [reductionTable]
  change redRow hash inp rs i.val =
    labelBits (A (.gate g) + ∑ a : Fin ((toCircuit f).topology.arity g), _)
  rw [labelBits_add, ← Fin.sum_congr' _ har.symm, Fin.sum_univ_two, labelBits_add]
  simp only [redRow, inp, colourWord_labelBits]
  exact congrArg (List.zipWith xor _) (congrArg₂ (List.zipWith xor) (hside 0) (hside 1))

private theorem run_buildView_eq (hash : List Bool → List Bool → List Bool) {k : ℕ}
    (f : ValidCircuit) {x : List Bool} (hx : x.length = f.val.n) (coins : List Bool)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    let C := toCircuit f
    let A := propagate C.topology (freeCircuit f) (simBaseLabels k coins)
    let O' : GarbledSlot C.topology (freeCircuit f) → BitString (k + 1) × Bool := fun p =>
      O (CCR.keyOnlyEmbed _ _ (reductionQuery C fullInterpretation
        (slotTweak C.topology (freeCircuit f) k) (BitString.ofList f.val.n x) A p))
    ProbOracleComp.run ((redGadget hash).buildView k f.val x coins)
        ((CCR.codec k).functionOracle fun q => pure (O q)) =
      pure (viewWord k C.topology (freeCircuit f)
        (FreeXOR.reductionView C.topology (fun key t => CCR.atLevel hash k (key, false) t)
          (slotTweak C.topology (freeCircuit f) k)
          (C.eval fullInterpretation (BitString.ofList f.val.n x)) A O')) := by
  intro C A O'
  let x' := BitString.ofList f.val.n x
  have hfeq (g : Fin C.size) : (gadget hash).isFreeTable
      (truthTable (f.val.G (g.cast (size_toCircuit f)))) = freeCircuit f g := isXorTable_eq _
  let T := reductionTable (fun key t => CCR.atLevel hash k (key, false) t)
    (slotTweak C.topology (freeCircuit f) k) A O'
  let blk (g : Fin C.size) : List Bool := if hg : freeCircuit f g = false then
    (List.ofFn fun i : Fin 4 => labelBits (T (garbledRowOf C.topology g hg i))).flatten else []
  have har (g : Fin C.size) := arity_topology_toCircuit f g
  rw [(redGadget hash).run_buildView f (size_toCircuit f) x coins O
    (leftW := fun g => C.topology.wires g (Fin.cast (har g).symm 0))
    (rightW := fun g => C.topology.wires g (Fin.cast (har g).symm 1))
    (trace := C.program.trace fullInterpretation x') A blk
    (fun g => by simpa using PointPermute.toNat_wires_toCircuit f g (Fin.cast (har g).symm 0))
    (fun g => by simpa using PointPermute.toNat_wires_toCircuit f g (Fin.cast (har g).symm 1))
    (toNat_outputs_toCircuit f) (fun w => by rw [trace_toCircuit, BitString.ofFn_ofList hx])
    (fun i => propagate_input C.isOrdered_topology (freeCircuit f) (simBaseLabels k coins) i)
    (fun g hfr => (propagate_gate_of_free C.isOrdered_topology _ (hfeq g ▸ hfr)).trans
      (by rw [← Fin.sum_congr' _ (har g).symm, Fin.sum_univ_two]))
    (fun g hfr => by
      rw [hfeq] at hfr
      have hcoin : BitString.listRow (k + 2) (f.val.n + g) coins = labelBits (A (.gate g)) := by
        simp [A, propagate_gate_of_not_free C.isOrdered_topology _ hfr, simBaseLabels,
          labelBits_labelOfWord (BitString.length_listRow _ _ _)]
      refine ⟨fun j => CCR.keyOnlyEmbed _ _ (reductionQuery C fullInterpretation
          (slotTweak C.topology (freeCircuit f) k) x' A ⟨garbledRowOf C.topology g hfr (j.val / 2),
            Fin.cast (har g).symm ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩⟩),
        fun j => ?_, by simp [redGadget, gadget, hcoin], ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rcases Nat.mod_two_eq_zero_or_one j.val with hs | hs <;>
          · simp only [redGadget, hs, one_ne_zero, ↓reduceIte, take_labelBits, CCR.keyOnlyEmbed,
              Function.Embedding.coeFn_mk, reductionQuery]
            rw [labelBits_apply]
            rfl
        · refine ((ofFn_slotTweak_garbledRowOf f k g hfr
              (Nat.div_lt_of_lt_mul j.isLt) _).trans ?_).symm
          simp only [PointPermute.tweak, redGadget, Fin.cast]
          exact congrArg (BitString.lowBits k) (by omega)
        · have hf₀ := flipped_eq_xor f A g hfr (j.val / 2) 0
          have hf₁ := flipped_eq_xor f A g hfr (j.val / 2) 1
          simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self] at hf₀ hf₁
          simp only [redGadget, colourWord_labelBits, getD_truthTable, CCR.keyOnlyEmbed,
            Function.Embedding.coeFn_mk, reductionQuery, C]
          rw [← hf₀, ← hf₁]
          refine congrArg₂ and (isFirst_two (har g) _ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).symm ?_
          dsimp only [rowBit, GarbledRow.gate, garbledRowOf]
          erw [fullInterpretation_lines_toCircuit f g]
          rfl
      · simp only [redGadget, gadget, ↓reduceIte, hcoin, List.map_range_eq_ofFn, blk, hfr,
          ↓reduceDIte]
        exact congrArg (List.flatten ∘ List.ofFn) (funext fun i =>
          redRow_eq_reductionTable hash f g hfr A O' _ _ _ _ i))]
  refine congrArg pure (by
    simp only [viewWord, FreeXOR.reductionView, encodeFn, PrvView.mk.injEq, true_and]
    refine ⟨congrArg (fun b => PointPermute.encFn (_, b))
      (congrArg (List.flatten ∘ List.ofFn) (funext fun g => ?_)), rfl⟩
    rw [encodeGate_toCircuit, hfeq]
    by_cases hg : freeCircuit f g = false <;>
      simp [gadget, blk, hg, T, C, show isXorGate f.val _ = freeCircuit f g from rfl])

variable (hash : List Bool → List Bool → List Bool) in
/-- Library infrastructure (no cited result): **The word reduction runs the typed reduction.**
Against every fixed full-label oracle `O`, the reduction for `B` at parameter `k` runs `B`'s choice
of `(f, x)`. When `x` has `f.n` bits and `8 q ≤ 2 ^ k`, it runs the typed reduction
`FreeXOR.reduction` on `toCircuit f` with key-only queries lifted via `CCR.keyOnlyEmbed` and `B`'s
guess on the view words; otherwise it runs `B`'s guess on `⊥`. -/
theorem eval_run_prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    ProbComp.eval (((CCR.codec k).adapt (prvSimReduction hash B k [])).run
        fun q => pure (O q)) =
      (ProbComp.eval ((B k).choose ())).bind fun (query, state) =>
        if query.input.length = query.fn.val.n ∧ 8 * query.fn.val.q ≤ 2 ^ k then
          ProbComp.eval ((FreeXOR.reduction (toCircuit query.fn) fullInterpretation
            (fun key t => CCR.atLevel hash k (key, false) t)
            (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k)
            (BitString.ofList query.fn.val.n query.input)
            (fun V => (B k).guess state
              (some (viewWord k _ (freeCircuit query.fn) V)))).run
              fun q => pure (O (CCR.keyOnlyEmbed _ _ q)))
        else ProbComp.eval ((B k).guess state none) := by
  exact (redGadget hash).eval_run_prvSimReduction Subtype.val B k O
    (fun query state => ProbComp.eval ((FreeXOR.reduction (toCircuit query.fn) fullInterpretation
      (fun key t => CCR.atLevel hash k (key, false) t)
      (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k)
      (BitString.ofList query.fn.val.n query.input)
      (fun V => (B k).guess state
        (some (viewWord k _ (freeCircuit query.fn) V)))).run
        fun q => pure (O (CCR.keyOnlyEmbed _ _ q))))
    fun query state hx _ => by
      rw [eval_run_reduction,
        ← uniformList_map_labelOfWord_equiv (wireEquiv query.fn) k, PMF.bind_map]
      refine congrArg (PMF.bind (BitString.uniformList _)) (funext fun coins => ?_)
      rw [run_buildView_eq hash query.fn hx coins O, ProbComp.eval_pure, PMF.pure_bind]
      rfl

end Run

/-! ### The exact equality -/

section Exact

variable (hash : List Bool → List Bool → List Bool)

private theorem slotTweak_injective (k : ℕ) (f : ValidCircuit) (hk : 8 * f.val.q ≤ 2 ^ k) :
    Function.Injective (slotTweak (toCircuit f).topology (freeCircuit f) k) := by
  rintro ⟨⟨⟨g, hg⟩, r⟩, s⟩ ⟨⟨⟨g', hg'⟩, r'⟩, s'⟩ h
  have hinj := @PointPermute.slotTweak_injective k f hk ⟨⟨g, r⟩, s⟩ ⟨⟨g', r'⟩, s'⟩ h
  obtain rfl : g = g' := congrArg (·.1.1) hinj
  cases hinj
  rfl

/-- **The real view is the typed real view.** For a query `(f, x)` with `x` of `f.n` bits, the
real view at parameter `k` is the words of the typed view, on `x`, of the typed garbling of
`toCircuit f`. -/
private theorem eval_prvView (k : ℕ) (query : Query ValidCircuit)
    (hx : query.input.length = query.fn.val.n) :
    ProbComp.eval ((scheme hash).prvView k query) =
      (ProbComp.eval (FreeXOR.garble (toCircuit query.fn) fullInterpretation
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k))).map
        fun G => viewWord k _ (freeCircuit query.fn)
          (G.view (BitString.ofList query.fn.val.n query.input)) := by
  have hcoins : (scheme hash).coins k query.fn =
      (k + 1) + (query.fn.val.n + query.fn.val.q) * (k + 2) := rfl
  simp only [Scheme.prvView, garble, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_bind,
    Scheme.eval_garble, ProbComp.eval_uniform, hcoins, PMF.map_comp, Function.comp_def,
    PMF.uniformOfFintype_bind_map, ← uniformList_map_offsetKey_labels (wireEquiv query.fn) k]
  refine congrArg _ (funext fun coins => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  rw [gb_eq_encodeGarbled]
  simp only [viewWord, encodeGarbled, Garbled.view, PrvView.mk.injEq]
  exact ⟨rfl, PointPermute.projectiveEncode_labelBits (n := query.fn.val.n) _ hx, rfl⟩

/-- Library infrastructure (no cited result): **The `prv.sim` advantage against the simulator
is the reduction's CCR advantage.** At parameter `k`, if every valid query that `B k` can choose
has `8 q ≤ 2 ^ k`, the `prv.sim` advantage of `B k` against `simWord hash k`, with side information
`phiXor`, equals the finite CCR advantage `CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset`
of `prvSimReduction hash B` at level `k`, read through `CCR.codec k`. -/
theorem prvSimAdvantage_simWord_eq {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ) (k : ℕ)
    (hq : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → 8 * query.fn.val.q ≤ 2 ^ k) :
    Experiment.advantage
        (prvSimExperiment (scheme hash) phiXor k (simWord hash k) (B k) false)
        (prvSimExperiment (scheme hash) phiXor k (simWord hash k) (B k) true) =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (prvSimReduction hash B k [])) :=
  (redGadget hash).prvSimAdvantage_eq_ccr hash Subtype.val phiXor (simWord hash k) B k
    (CCR.keyOnlyEmbed (BitString (k + 1)) (BitString k))
    (CCR.keyed (fun key t => CCR.atLevel hash k (key, false) t) id (·, true))
    (fun R q => by
      change CCR.atLevel hash k (q.label + R, true + true) q.tweak + bitOffset (R, true) q.bit = _
      rw [show (true + true : Bool) = false by decide]
      rfl)
    (fun query state => FreeXOR.reduction (toCircuit query.fn) fullInterpretation
      (fun key t => CCR.atLevel hash k (key, false) t)
      (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k)
      (BitString.ofList query.fn.val.n query.input)
      (fun V => (B k).guess state (some (viewWord k _ (freeCircuit query.fn) V))))
    (eval_run_prvSimReduction hash B k)
    (fun query state hx _ => by
      rw [FreeXOR.realGame_reduction _ _ _ _ _ _ (hfree_toCircuit query.fn) BitString.add_self,
        show (gadget hash).scheme Subtype.val = scheme hash from rfl,
        eval_prvView hash k query hx, PMF.bind_map]
      simp [FreeXOR.realGame, ProbComp.eval_bind, Function.comp_def])
    (fun query state hx hcap => by
      have hy : BitString.ofList query.fn.val.m (query.fn.val.evalCirc query.input) =
          (toCircuit query.fn).eval fullInterpretation
            (BitString.ofList query.fn.val.n query.input) := by
        have h := eval_toCircuit query.fn (BitString.ofList query.fn.val.n query.input)
        rw [BitString.ofFn_ofList hx] at h
        rw [← h, BitString.ofList_ofFn]
      rw [FreeXOR.idealGame_reduction _ _ _ _ _ _ (slotTweak_injective k query.fn hcap),
        eval_simWord, hy, PMF.bind_map]
      simp [FreeXOR.simGame, ProbComp.eval_bind, Function.comp_def])
    hq

end Exact

/-! ### Efficiency -/

section Efficiency

open Turing.MultiTapeTM

attribute [local fun_prop] PointPermute.tweak_polyTime keyHashWord_polyTime

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

include hf in
private theorem redRow_polyTime :
    ComputableInPolyTime (fun p : (RedGateIn × List (List Bool)) × ℕ =>
        redRow hash p.1.1 p.1.2 p.2)
      (encProd (encProd encRedGateIn (encList encBits)) encUnary) encBits := by
  realize_ppt [redRow, colourWord]

include hf in
private theorem redGadget_isPolyTime : (redGadget hash).IsPolyTime where
  isFreeTable := isXorTable_polyTime
  queryLabel := by realize_ppt [redGadget]
  queryBit := by realize_ppt [redGadget, colourWord]
  outLabel := by realize_ppt [redGadget]
  outBlock := by
    have _ := redRow_polyTime hf
    realize_ppt [redGadget]

variable {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → PrvSimAdversary ValidCircuit σ}
  (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encSilentOption encPrvView)
    encBool encσ B)

include hf hB in
/-- **Efficiency of the reduction.** For every hash family computed in polynomial time and every
uniform strict PPT `prv.sim` adversary `B`, `prvSimReduction hash B` is uniform strict oracle
PPT. -/
theorem isOraclePPT_prvSimReduction : IsOraclePPT encBool (prvSimReduction hash B) :=
  (redGadget_isPolyTime hf).isOraclePPT_prvSimReduction .id' hB

end Efficiency

end FreeXOR

end Cslib.Crypto.Garbling
