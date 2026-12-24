/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Scheme
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Conventional

/-!
# Half-gates garbling as a garbling scheme

Definitions and correctness only. The efficiency certificates of the scheme
(`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Efficient`), its word simulator
(`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Simulator`) and its simulation privacy
(`prv.sim`) under `CircularCorrelationRobust`, by a certified reduction
(`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim`), build on it.

The half-gates garbling of `CslibFrontier.Crypto.Primitives.Garbling.HalfGates`, after Zahur,
Rosulek and Evans [ZahurRosulekEvans2015] (Figure 2, p. 9), as a garbling scheme in the sense of
Bellare, Hoang and Rogaway [BellareHoangRogaway2012] (`Garbling.Scheme`) over XOR–AND
conventional circuits (`XorAndCircuit`): `HalfGates.scheme hash`, with the hash family `hash`,
compiled via `GateGadget.WordGadget` (`HalfGates.gadget hash`).

At security parameter `k`, a label is a `(k + 1)`-bit key followed by its colour bit, and the hash
of a label and a `k`-bit tweak is `CCR.atLevel hash k` (`GateGadget.hashWord` on words). Slot `s`
of gate `g`, `false` for the generator half and `true` for the evaluator half, has the tweak
`2 g + s`, reduced modulo `2 ^ k` (`HalfGates.tweakWord`). The coins are the `k + 1` bits of the
offset key `R`, then the `n` input zero labels; the offset is `CCR.offset R = (R, true)`.

The tweaks of different slots need not differ: at `k = 0` every tweak is empty, and at `k = 1` the
generator halves of gates `0` and `1` both get the tweak `[false]`. For a circuit with `q` gates
they are all distinct when `2 q ≤ 2 ^ k`. Correctness does not use distinct tweaks, and
`HalfGates.scheme_correct` holds for every hash family.

`Gb` writes the garbled function `F` as the header `(k, n, m, q)`, in unary, followed for each gate
by its two argument wires `A g` and `B g` as `w`-bit numbers, `w` the bit length of `n + q`, a bit
that is set for an AND gate, and for an AND gate its two ciphertexts, the generator half then the
evaluator half. XOR gates have no ciphertexts [KolesnikovSchneider2008]. The encoding information
`e` lists the two labels of each input wire, for bit `0` and bit `1`, as in point-and-permute
garbling, so `En` is the projective encoding `projectiveEncode`; the decoding information `d`
lists the colours of the zero labels of the `m` output wires, and `De` is
`PointPermute.decodeWord`.

Three choices differ from Figure 2 of [ZahurRosulekEvans2015] (p. 9): the tweaks are numbered by
gate, `2 g + s` modulo `2 ^ k`, where Figure 2 takes `j` and `j'` from the counter `NextIndex`,
which advances only at AND gates; `e` is projective, listing both labels of each input, where
Figure 2 sets `e_i = W_i^0` and encodes `X_i = e_i ⊕ x_i R`; and labels have `k + 2` bits, where
Figure 2 has `k`-bit labels and `R ∈ {0,1}^{k-1}1`.

The scheme is correct (`HalfGates.scheme_correct`) but not valid in the sense of
[BellareHoangRogaway2012] (§3.1, p. 7). The length of `F` depends on the number of AND gates, so
the length condition fails, and `d` holds the colours of output zero labels derived through the
hash from the gates, so it depends on `f` and non-degeneracy fails too. The scheme of
[ZahurRosulekEvans2015] behaves the same way: Figure 2 sends `F_i` only for AND gates and sets
`d_i = lsb(W_i^0)`. Simulation privacy does not use validity.

The garbler and the evaluator are list programs. The garbler writes the typed garbling
`HalfGates.garbleWith` of `HalfGates.toCircuit f` (`HalfGates.gb_eq_encodeGarbled`), and the
evaluator follows every fixed point of the typed evaluation round
(`HalfGates.evalWord_encodeFn`), so correctness follows from `HalfGates.Garbled.run_garbleWith`
and `HalfGates.eval_toCircuit`.

## Main definitions

* `Cslib.Crypto.Garbling.HalfGates.gadget`: the half-gates `GateGadget.WordGadget`.
* `Cslib.Crypto.Garbling.HalfGates.scheme`: half-gates garbling as a garbling scheme.
* `Cslib.Crypto.Garbling.HalfGates.encodeFn`, `Cslib.Crypto.Garbling.HalfGates.encodeGarbled`: the
  words of a typed garbled table and of a typed garbled circuit.

## Main results

* `Cslib.Crypto.Garbling.HalfGates.gb_eq_encodeGarbled`: the garbler computes `garbleWith`.
* `Cslib.Crypto.Garbling.HalfGates.evalWord_encodeFn`: the evaluator computes the typed
  evaluation.
* `Cslib.Crypto.Garbling.HalfGates.scheme_correct`: the scheme is correct.

## References

* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
-/

public section

namespace Cslib.Crypto.Garbling.HalfGates

open Cslib.Circuits GateGadget

/-! ### Words and gate gadget -/

/-- The tweak of slot `s` of gate `g` at parameter `k`, `s = false` for the generator half: the
`k` low bits of `2 g + s`, least significant first. Different slots get the same tweak when
`2 g + s` agree modulo `2 ^ k`; correctness does not need distinct tweaks. -/
@[expose] def tweakWord (k g : ℕ) (s : Bool) : List Bool :=
  BitString.lowBits k (2 * g + s.toNat)

variable (hash : List Bool → List Bool → List Bool)

/-- The generator half `H(a, t) + H(a + Δ, t) + p_b Δ` of gate `g`, from the zero labels `a`, `b`
of its arguments (`genCt`). -/
@[expose] def genWord (k g : ℕ) (Δ a b : List Bool) : List Bool :=
  List.zipWith xor (List.zipWith xor (hashWord hash k a (tweakWord k g false))
    (hashWord hash k (List.zipWith xor a Δ) (tweakWord k g false))) (maskWord k Δ (colourWord k b))

/-- The evaluator half `H(b, t') + H(b + Δ, t') + a` of gate `g`, from the zero labels `a`, `b` of
its arguments (`evCt`). -/
@[expose] def evWord (k g : ℕ) (Δ a b : List Bool) : List Bool :=
  List.zipWith xor (List.zipWith xor (hashWord hash k b (tweakWord k g true))
    (hashWord hash k (List.zipWith xor b Δ) (tweakWord k g true))) a

/-- The evaluator's AND gate `g` on words, from its ciphertexts `TG`, `TE` and the labels `a`, `b`
of its arguments: `(H(a, t) + s_a TG) + (H(b, t') + s_b (TE + a))` (`andEval`). -/
@[expose] def andWord (k g : ℕ) (TG TE a b : List Bool) : List Bool :=
  List.zipWith xor
    (List.zipWith xor (hashWord hash k a (tweakWord k g false)) (maskWord k TG (colourWord k a)))
    (List.zipWith xor (hashWord hash k b (tweakWord k g true))
      (maskWord k (List.zipWith xor TE a) (colourWord k b)))

/-- The evaluator's AND gate writes at most `k + 2` bits. -/
theorem length_andWord_le (k g : ℕ) (TG TE a b : List Bool) :
    (andWord hash k g TG TE a b).length ≤ k + 2 := by
  simp only [andWord, List.length_zipWith, length_hashWord]
  omega

/-- The half-gates word-level gate gadget: XOR gates (`tt.getD 3 false = false`) are free with tag
bit `false` and no ciphertexts; AND gates carry tag bit `true`, allocate no per-gate coin, and emit
two ciphertexts (the generator half then the evaluator half). -/
@[expose] def gadget : WordGadget where
  numCt := 2
  hasGateCoin := false
  freeTag := false
  isFreeTable tt := !tt.getD 3 false
  zeroOut inp :=
    andWord hash inp.secParam inp.gate
      (genWord hash inp.secParam inp.gate inp.offset inp.left inp.right)
      (evWord hash inp.secParam inp.gate inp.offset inp.left inp.right)
      inp.left inp.right
  garbleCt inp :=
    if inp.slot = 0 then
      genWord hash inp.secParam inp.gate inp.offset inp.left inp.right
    else
      evWord hash inp.secParam inp.gate inp.offset inp.left inp.right
  evalOut inp :=
    andWord hash inp.secParam inp.gate (inp.cts.getD 0 []) (inp.cts.getD 1 []) inp.left inp.right
  length_zeroOut_le _ _ _ _ := length_andWord_le hash _ _ _ _ _ _
  length_evalOut_le _ := length_andWord_le hash _ _ _ _ _ _

/-- `Ev(F, X)`: evaluate a half-gates garbled function `F` on garbled input `X`. -/
@[expose] def evalWord (F X : List Bool) : List Bool :=
  (gadget hash).evalWord F X

/-- **Half-gates garbling** as a garbling scheme over XOR–AND conventional circuits, with the hash
family `hash`. -/
@[expose] def scheme : Scheme XorAndCircuit :=
  (gadget hash).scheme XorAndCircuit.circuit

/-! ### The typed garbling -/

/-- The tweaks of the slots of a circuit at parameter `k`: slot `s` of gate `g` gets
`tweakWord k g s`. -/
@[expose] def slotTweak {n m : ℕ} (C : Circuit signature n m) (k : ℕ) : Slot C → BitString k
  | (⟨g, _⟩, s) => BitString.ofList k (tweakWord k g s)

/-- The input zero labels read from the coins. -/
@[expose] def inputLabels {n : ℕ} (k : ℕ) (coins : List Bool) (i : Fin n) :
    BitString (k + 1) × Bool :=
  labelOfWord k (inputWord k coins i)

/-- The block of gate `g` of a garbled table over `C` at parameter `k`: the numbers of its
argument wires, from `1`, as `w`-bit numbers, its AND bit, and for an AND gate its two
ciphertexts, the generator half first. -/
@[expose] def encodeGate {n m : ℕ} (k w : ℕ) (C : Circuit signature n m)
    (table : Slot C → BitString (k + 1) × Bool) (g : Fin C.size) : List Bool :=
  BitString.lowBits w ((left C g).toNat + 1) ++ BitString.lowBits w ((right C g).toNat + 1) ++
    [decide (op C g = .and)] ++
    if h : op C g = .and then
      labelBits (table (⟨g, h⟩, false)) ++ labelBits (table (⟨g, h⟩, true))
    else []

/-- The garbled function of a table over `C` at parameter `k`: the header `(k, n, m, s)`, then the
blocks of the gates. -/
@[expose] def encodeFn {n m : ℕ} (k : ℕ) (C : Circuit signature n m)
    (table : Slot C → BitString (k + 1) × Bool) : List Bool :=
  PointPermute.encFn ((k, n, m, C.size), (List.ofFn fun g =>
    encodeGate k (PointPermute.wireWidth n C.size) C table g).flatten)

/-- The words `(F, e, d)` of a typed garbling of `toCircuit f` at parameter `k`. -/
@[expose] noncomputable def encodeGarbled (k : ℕ) (f : XorAndCircuit)
    (G : Garbled (toCircuit f) (BitString (k + 1))) : Scheme.Garbled where
  fn := encodeFn k (toCircuit f) G.table
  encInfo := (List.ofFn fun j : Fin (2 * f.circuit.n) =>
    labelBits (G.encoding ⟨j / 2, by omega⟩ (j.val.testBit 0))).flatten
  decInfo := List.ofFn G.decoding

/-- A tweak word has `k` bits. -/
@[simp] theorem length_tweakWord (k g : ℕ) (s : Bool) : (tweakWord k g s).length = k := by
  simp [tweakWord]

/-- The tweak of a slot, as a word, is `tweakWord`. -/
theorem ofFn_slotTweak {n m : ℕ} (C : Circuit signature n m) (k : ℕ) (g : Fin C.size)
    (h : op C g = .and) (s : Bool) :
    List.ofFn (slotTweak C k (⟨g, h⟩, s)) = tweakWord k g s :=
  BitString.ofFn_ofList (length_tweakWord k g s)

/-- The generator half on words is `genCt`. -/
private theorem labelBits_genCt (k g : ℕ) {t : BitString k} (ht : List.ofFn t = tweakWord k g false)
    (Δ a b : BitString (k + 1) × Bool) :
    labelBits (genCt (CCR.atLevel hash k) Δ t a b) =
      genWord hash k g (labelBits Δ) (labelBits a) (labelBits b) := by
  simp only [genCt, genWord, labelBits_add, labelBits_atLevel, ht,
    labelBits_bitOffset, colourWord_labelBits]

/-- The evaluator half on words is `evCt`. -/
private theorem labelBits_evCt (k g : ℕ) {t : BitString k} (ht : List.ofFn t = tweakWord k g true)
    (Δ a b : BitString (k + 1) × Bool) :
    labelBits (evCt (CCR.atLevel hash k) Δ t a b) =
      evWord hash k g (labelBits Δ) (labelBits a) (labelBits b) := by
  simp only [evCt, evWord, labelBits_add, labelBits_atLevel, ht]

/-- The evaluator's AND gate on words is `andEval`. -/
theorem labelBits_andEval (k g : ℕ) {t t' : BitString k} (ht : List.ofFn t = tweakWord k g false)
    (ht' : List.ofFn t' = tweakWord k g true) (TG TE a b : BitString (k + 1) × Bool) :
    labelBits (andEval (CCR.atLevel hash k) t t' TG TE a b) =
      andWord hash k g (labelBits TG) (labelBits TE) (labelBits a) (labelBits b) := by
  simp only [andEval, andWord, labelBits_add, labelBits_atLevel, ht, ht',
    labelBits_bitOffset, colourWord_labelBits]

/-- An input zero label read from the coins, as a word, is `inputWord`. -/
private theorem labelBits_inputLabels {n : ℕ} (k : ℕ) (coins : List Bool) (i : Fin n) :
    labelBits (inputLabels k coins i) = inputWord k coins i :=
  labelBits_labelOfWord (length_inputWord _ _ _)

private theorem left_toCircuit (f : XorAndCircuit) (g : Fin (toCircuit f).size) :
    left (toCircuit f) g = Wire.ofNat (f.circuit.A (g.cast (size_toCircuit f)) - 1) (by
      have := toNat_left_lt (toCircuit f) g
      have := toNat_left_toCircuit f g
      omega) :=
  Wire.toNat_injective (by
    simp only [Wire.toNat_ofNat]
    exact toNat_left_toCircuit f g)

private theorem right_toCircuit (f : XorAndCircuit) (g : Fin (toCircuit f).size) :
    right (toCircuit f) g = Wire.ofNat (f.circuit.B (g.cast (size_toCircuit f)) - 1) (by
      have := toNat_right_lt (toCircuit f) g
      have := toNat_right_toCircuit f g
      omega) :=
  Wire.toNat_injective (by
    simp only [Wire.toNat_ofNat]
    exact toNat_right_toCircuit f g)

private theorem zeroWords_q (k : ℕ) (f : XorAndCircuit) (coins : List Bool) :
    (gadget hash).zeroWords k f.circuit coins f.circuit.q =
      List.ofFn fun v : Fin (f.circuit.n + (toCircuit f).size) =>
        labelBits (zeroLabels (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
          (CCR.offset (offsetKey k coins)) (inputLabels k coins) (Wire.ofNat v v.isLt)) := by
  have hW := zeroLabels_isFixed (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
    (CCR.offset (offsetKey k coins)) (inputLabels k coins)
  set W := zeroLabels (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
    (CCR.offset (offsetKey k coins)) (inputLabels k coins)
  simp only [WordGadget.zeroWords, ConventionalCircuit.topo]
  refine (topoFold_eq_take_labels (size_toCircuit f)
    (fun g => by
      have := f.isValid.one_le_A g
      have := f.isValid.A_lt_B g
      have := f.isValid.B_lt_gate g
      simp only [ConventionalCircuit.topo] at *
      omega)
    (fun g => by
      have := f.isValid.one_le_A g
      have := f.isValid.A_lt_B g
      have := f.isValid.B_lt_gate g
      simp only [ConventionalCircuit.topo] at *
      omega)
    (inputWord k coins) _ W
    (fun i => by
      rw [← congrFun hW (.input i)]
      simpa only [evalStep] using (labelBits_inputLabels k coins i).symm)
    (fun g hA hB => by
      simp only [gadget, truthTable, List.getD_cons_succ, List.getD_cons_zero,
        ← congrFun hW (.gate g), ← left_toCircuit f g, ← right_toCircuit f g,
        evalStep, garbleTable, Slot.gate, Bool.false_eq_true, ↓reduceIte]
      cases hG : f.circuit.G (g.cast (size_toCircuit f)) true true
      · have hop : op (toCircuit f) g = .xor := by simp [op_toCircuit, opOf, hG]
        simp [hop, labelBits_add]
      · have hop : op (toCircuit f) g = .and := by simp [op_toCircuit, opOf, hG]
        simp only [hop, ↓reduceDIte, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Fin.val_cast,
          labelBits_andEval hash k g (ofFn_slotTweak _ k g hop false)
            (ofFn_slotTweak _ k g hop true),
          labelBits_genCt hash k g (ofFn_slotTweak _ k g hop false),
          labelBits_evCt hash k g (ofFn_slotTweak _ k g hop true), labelBits_offset])
    f.circuit.q).trans (List.take_of_length_le (by simp [size_toCircuit]))

private theorem decide_op_toCircuit (f : XorAndCircuit) (g : Fin (toCircuit f).size) :
    decide (op (toCircuit f) g = .and) = f.circuit.G (g.cast (size_toCircuit f)) true true := by
  rw [op_toCircuit, opOf]
  cases f.circuit.G (g.cast (size_toCircuit f)) true true <;> rfl

/-- **Gate `g` of a typed garbled table over `toCircuit f`, as a word**: the argument wires
`A g` and `B g` of `f` as `w`-bit numbers, `w` the bit length of `n + q`, the AND bit `G g 1 1`,
and for an AND gate the words of its two ciphertexts, the generator half first. -/
theorem encodeGate_toCircuit (k : ℕ) (f : XorAndCircuit)
    (table : Slot (toCircuit f) → BitString (k + 1) × Bool) (g : Fin (toCircuit f).size) :
    encodeGate k (PointPermute.wireWidth f.circuit.n (toCircuit f).size) (toCircuit f) table g =
      BitString.lowBits (PointPermute.wireWidth f.circuit.n f.circuit.q)
          (f.circuit.A (g.cast (size_toCircuit f))) ++
        BitString.lowBits (PointPermute.wireWidth f.circuit.n f.circuit.q)
          (f.circuit.B (g.cast (size_toCircuit f))) ++
        [f.circuit.G (g.cast (size_toCircuit f)) true true] ++
        if h : op (toCircuit f) g = .and then
          labelBits (table (⟨g, h⟩, false)) ++ labelBits (table (⟨g, h⟩, true))
        else [] := by
  have hA₁ := f.isValid.one_le_A (g.cast (size_toCircuit f))
  have hAB := f.isValid.A_lt_B (g.cast (size_toCircuit f))
  simp only [ConventionalCircuit.topo] at hA₁ hAB
  simp only [encodeGate, size_toCircuit, toNat_left_toCircuit, toNat_right_toCircuit,
    Nat.sub_add_cancel hA₁, Nat.sub_add_cancel (hA₁.trans hAB.le), decide_op_toCircuit]

private theorem encodeGate_garbleTable (k : ℕ) (f : XorAndCircuit) (coins : List Bool)
    (g : Fin (toCircuit f).size) :
    encodeGate k (PointPermute.wireWidth f.circuit.n (toCircuit f).size) (toCircuit f)
        (garbleTable (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
          (CCR.offset (offsetKey k coins))
          (zeroLabels (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
            (CCR.offset (offsetKey k coins)) (inputLabels k coins))) g =
      (gadget hash).gateWord k (PointPermute.wireWidth f.circuit.n f.circuit.q) f.circuit
        (offsetWord k coins)
        ((gadget hash).zeroWords k f.circuit coins f.circuit.q) (g.cast (size_toCircuit f)) := by
  set W := zeroLabels (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
    (CCR.offset (offsetKey k coins)) (inputLabels k coins) with hWdef
  have hAB := f.isValid.A_lt_B (g.cast (size_toCircuit f))
  have hBg := f.isValid.B_lt_gate (g.cast (size_toCircuit f))
  simp only [ConventionalCircuit.topo, Fin.val_cast] at hAB hBg
  have hgs := g.isLt
  rw [encodeGate_toCircuit, zeroWords_q, ← hWdef]
  simp only [WordGadget.gateWord, gadget, truthTable, List.getD_cons_succ, List.getD_cons_zero]
  rw [getD_ofFn_labels W (by omega), getD_ofFn_labels W (by omega),
    ← left_toCircuit f g, ← right_toCircuit f g]
  cases hG : f.circuit.G (g.cast (size_toCircuit f)) true true
  · have hop : op (toCircuit f) g = .xor := by simp [op_toCircuit, opOf, hG]
    simp [hop]
  · have hop : op (toCircuit f) g = .and := by simp [op_toCircuit, opOf, hG]
    simp only [hop, ↓reduceDIte, Bool.not_true, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, garbleTable, Slot.gate, Fin.val_cast,
      labelBits_genCt hash k g (ofFn_slotTweak _ k g hop false),
      labelBits_evCt hash k g (ofFn_slotTweak _ k g hop true), labelBits_offset]

/-- **The garbler computes the typed garbling.** At parameter `k`, `Gb` on any coins writes the
words of the typed half-gates garbling `garbleWith` of `toCircuit f`, with the hash
`CCR.atLevel hash k`, the tweaks `slotTweak` and the offset key and input zero labels read from
the coins. -/
theorem gb_eq_encodeGarbled (k : ℕ) (f : XorAndCircuit) (coins : List Bool) :
    (scheme hash).gb k f coins = encodeGarbled k f
      (garbleWith (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k) (offsetKey k coins)
        (inputLabels k coins)) := by
  have hsize := size_toCircuit f
  simp only [scheme, WordGadget.scheme, encodeGarbled, garbleWith, Scheme.Garbled.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [WordGadget.fnWord, encodeFn, encodeGate_garbleTable]
    congr 2
    · rw [hsize]
    · rw [List.ofFn_congr hsize]
      rfl
  · simp only [encInfoWord, labelBits_add, labelBits_inputLabels,
      labelBits_bitOffset, labelBits_offset]
  · simp only [WordGadget.decInfoWord, zeroWords_q]
    congr 1
    funext o
    have hm : f.circuit.m ≤ f.circuit.q := f.isValid.m_le_q
    have hout : (Wire.ofNat (f.circuit.n + f.circuit.q - f.circuit.m + o) (by omega) :
        Wire f.circuit.n (toCircuit f).size) = (toCircuit f).outputs o :=
      Wire.toNat_injective (by rw [Wire.toNat_ofNat, toNat_outputs_toCircuit])
    rw [getD_ofFn_labels _ (by omega), hout, colourWord_labelBits]

/-! ### Evaluation and correctness -/

/-- **`Ev` follows a fixed point of an evaluation round.** If the labelling `A` of the wires of
`toCircuit f` is left unchanged by one round of the typed evaluation of `table` on the input labels
`X`, then `Ev` on the garbled function of `table` and the words of `X` returns the labels `A` of the
output wires. -/
theorem evalWord_encodeFn (k : ℕ) (f : XorAndCircuit)
    (table : Slot (toCircuit f) → BitString (k + 1) × Bool)
    (X : Fin f.circuit.n → BitString (k + 1) × Bool)
    (A : Wire f.circuit.n (toCircuit f).size → BitString (k + 1) × Bool)
    (hA : ∀ w, evalStep (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k) table X A w = A w) :
    evalWord hash (encodeFn k (toCircuit f) table)
        (List.ofFn fun i => labelBits (X i)).flatten =
      (List.ofFn fun o => labelBits (A ((toCircuit f).outputs o))).flatten := by
  refine (gadget hash).evalWord_encFn _ (left (toCircuit f)) (right (toCircuit f)) X A
    (fun i => by simpa only [evalStep] using (hA (.input i)).symm)
    (fun o => by rw [toNat_outputs_toCircuit, size_toCircuit])
    (toNat_left_lt _) (toNat_right_lt _) fun g => ?_
  by_cases hop : op (toCircuit f) g = .and
  · right
    refine ⟨![labelBits (table (⟨g, hop⟩, false)), labelBits (table (⟨g, hop⟩, true))],
      fun i => by fin_cases i <;> exact length_labelBits _,
      by simp [encodeGate, gadget, hop, List.ofFn_succ], ?_⟩
    rw [← hA (.gate g)]
    simp only [gadget, evalStep, hop, ↓reduceDIte, List.ofFn_succ, List.ofFn_zero,
      List.getD_cons_zero, List.getD_cons_succ,
      labelBits_andEval hash k g (ofFn_slotTweak _ k g hop false) (ofFn_slotTweak _ k g hop true)]
    rfl
  · left
    exact ⟨by simp [encodeGate, gadget, hop], by simpa [evalStep, hop] using (hA (.gate g)).symm⟩

/-- **Correctness**: decoding the evaluation of an encoded input gives the circuit's output, for
every hash family. -/
theorem scheme_correct : (scheme hash).Correct := by
  intro k _ f x hx g hg
  obtain ⟨coins, -, rfl⟩ := (scheme hash).mem_support_eval_garble_iff.mp hg
  replace hx : x.length = f.circuit.n := hx
  have hfix := evalStep_activeLabel (toCircuit f) BitString.add_self (CCR.atLevel hash k)
    (slotTweak _ k) (offsetKey k coins) (inputLabels k coins) (BitString.ofList f.circuit.n x) _
    (zeroLabels_isFixed _ _ _ _ _)
  have hev := (isLocal_evalStep_const (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k) _
    _).eq_of_isFixed (evalLabels_isFixed _ _ _ _ _) hfix
  have hrun := Garbled.run_garbleWith (toCircuit f) BitString.add_self (CCR.atLevel hash k)
    (slotTweak _ k) (offsetKey k coins) (inputLabels k coins) (BitString.ofList f.circuit.n x)
  rw [gb_eq_encodeGarbled]
  simp only [scheme, WordGadget.scheme, encodeGarbled, garbleWith]
  rw [PointPermute.projectiveEncode_labelBits (n := f.circuit.n)
      (fun i b => inputLabels k coins i + bitOffset (CCR.offset (offsetKey k coins)) b) hx]
  change PointPermute.decodeWord _ (evalWord hash _ _) = _
  rw [evalWord_encodeFn hash k f _ _ _ (fun w => congrFun hfix w), PointPermute.decodeWord_ofFn]
  conv_rhs => rw [← BitString.ofFn_ofList hx, ← eval_toCircuit, ← hrun]
  congr 2 with o
  simp only [Garbled.run, evaluate, garbleWith, Garbling.decode]
  exact congrArg (fun y : BitString (k + 1) × Bool => y.2 + _)
    (congrFun hev ((toCircuit f).outputs o)).symm

end Cslib.Crypto.Garbling.HalfGates
