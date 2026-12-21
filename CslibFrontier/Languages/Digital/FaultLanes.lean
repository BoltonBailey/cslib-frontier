/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.FaultRun
public import CslibFrontier.Languages.Digital.Lanes
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Runs with flipped nets in lanes, for kernel reduction

To run a netlist (`Cslib.Digital.Netlist`) under many faults at once, its signals are simulated
in `L` **lanes**: lane `ℓ` is one run, and the values of one signal in all lanes are the bits of
one natural number (a *word*), so that a gate is one Boolean operation on words for all lanes
(`Cslib.Digital.Netlist.opLanes`). Each lane has its own flipped nets: the flips of a signal in
all lanes are a word, its *mask*, xored into the signal's word (`Cslib.Digital.Netlist.xorMask`).

The words of the signals are kept in a complete binary tree (`Cslib.Digital.Netlist.WordTree`),
addressed by the bits of the signal number, least significant first, so that reading an operand
and storing a gate's word take a number of reduction steps proportional to the depth. The tree's
reading and writing are defined with the recursor of the tree rather than by pattern matching,
which the kernel reduces faster; they are therefore `noncomputable`, and only meant for kernel
reduction (`decide +kernel`).

**Soundness.** Lane `ℓ < L` of the evaluation is the faulty cycle
(`Cslib.Digital.Netlist.faultySignals`) with the flipped nets of lane `ℓ`
(`Cslib.Digital.Netlist.flipMap`) on the inputs and state of lane `ℓ`
(`Cslib.Digital.Netlist.testBit_cycleT`), and so is the next state
(`Cslib.Digital.Netlist.testBit_nextT`).

## Main definitions

* `Cslib.Digital.Netlist.WordTree`, `Cslib.Digital.Netlist.WordTree.get`,
  `Cslib.Digital.Netlist.WordTree.set`.
* `Cslib.Digital.Netlist.evalT`, `Cslib.Digital.Netlist.cycleT`, `Cslib.Digital.Netlist.nextT`.

## Main results

* `Cslib.Digital.Netlist.WordTree.get_set`: reading after writing.
* `Cslib.Digital.Netlist.testBit_cycleT`, `Cslib.Digital.Netlist.testBit_nextT`: soundness.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

/-! ### The tree of words -/

/-- **A complete binary tree of words**, addressed least significant bit first: the word at
address `a` of `node t₀ t₁` is in `t₀` if `a` is even and in `t₁` if it is odd, at address
`a / 2`. -/
inductive WordTree where
  /-- A word. -/
  | leaf (w : ℕ)
  /-- The even and the odd addresses. -/
  | node (t₀ t₁ : WordTree)

namespace WordTree

/-- The word at address `a`. -/
noncomputable def get (t : WordTree) : ℕ → ℕ :=
  WordTree.rec (motive := fun _ => ℕ → ℕ) (fun w _ => w)
    (fun _ _ g₀ g₁ a => cond (Nat.beq (a &&& 1) 0) (g₀ (a >>> 1)) (g₁ (a >>> 1))) t

/-- The tree with the word `w` at address `a`. -/
noncomputable def set (t : WordTree) : ℕ → ℕ → WordTree :=
  WordTree.rec (motive := fun _ => ℕ → ℕ → WordTree) (fun _ _ w => leaf w)
    (fun t₀ t₁ s₀ s₁ a w =>
      cond (Nat.beq (a &&& 1) 0) (node (s₀ (a >>> 1) w) t₁) (node t₀ (s₁ (a >>> 1) w))) t

/-- The complete tree of depth `d` of zeros. -/
def full : ℕ → WordTree
  | 0 => leaf 0
  | d + 1 => node (full d) (full d)

/-- The tree is complete of depth `d`. -/
def Complete : ℕ → WordTree → Prop
  | 0, leaf _ => True
  | d + 1, node t₀ t₁ => Complete d t₀ ∧ Complete d t₁
  | _, _ => False

@[simp] theorem get_leaf (w a : ℕ) : (leaf w).get a = w := rfl

theorem get_node (t₀ t₁ : WordTree) (a : ℕ) :
    (node t₀ t₁).get a = if a % 2 = 0 then t₀.get (a / 2) else t₁.get (a / 2) := by
  change cond (Nat.beq (a &&& 1) 0) (t₀.get (a >>> 1)) (t₁.get (a >>> 1)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_one]
  by_cases h : a % 2 = 0 <;> simp [h]

@[simp] theorem set_leaf (w a v : ℕ) : (leaf w).set a v = leaf v := rfl

theorem set_node (t₀ t₁ : WordTree) (a w : ℕ) :
    (node t₀ t₁).set a w =
      if a % 2 = 0 then node (t₀.set (a / 2) w) t₁ else node t₀ (t₁.set (a / 2) w) := by
  change cond (Nat.beq (a &&& 1) 0) (node (t₀.set (a >>> 1) w) t₁)
    (node t₀ (t₁.set (a >>> 1) w)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_one]
  by_cases h : a % 2 = 0 <;> simp [h]

theorem complete_full : ∀ d, Complete d (full d)
  | 0 => trivial
  | d + 1 => ⟨complete_full d, complete_full d⟩

theorem complete_set : ∀ (d : ℕ) (t : WordTree) (a w : ℕ), Complete d t → Complete d (t.set a w)
  | 0, leaf _, _, _, _ => trivial
  | d + 1, node t₀ t₁, a, w, ⟨h₀, h₁⟩ => by
    rw [set_node]
    split_ifs
    · exact ⟨complete_set d t₀ _ _ h₀, h₁⟩
    · exact ⟨h₀, complete_set d t₁ _ _ h₁⟩

/-- **Reading after writing**, at addresses below `2 ^ d` of a complete tree of depth `d`. -/
theorem get_set : ∀ (d : ℕ) (t : WordTree) (a b w : ℕ), Complete d t → a < 2 ^ d → b < 2 ^ d →
    (t.set a w).get b = if a = b then w else t.get b
  | 0, leaf _, a, b, w, _, ha, hb => by
    have : a = b := by simp at ha hb; omega
    simp [this]
  | d + 1, node t₀ t₁, a, b, w, ⟨h₀, h₁⟩, ha, hb => by
    have ha' : a / 2 < 2 ^ d := by rw [pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ d := by rw [pow_succ] at hb; omega
    rw [set_node]
    by_cases hpa : a % 2 = 0 <;> by_cases hpb : b % 2 = 0 <;>
      simp only [hpa, hpb, ↓reduceIte, get_node, get_set d _ _ _ _ h₀ ha' hb',
        get_set d _ _ _ _ h₁ ha' hb'] <;>
      first
      | (by_cases hab : a = b
         · subst hab; simp
         · have : a / 2 ≠ b / 2 := by omega
           simp [hab, this])
      | (have : a ≠ b := by omega
         simp [this])

end WordTree

/-! ### Gates in lanes, with flips -/

/-- The word of signal `a` among the first `n` signals, `0` beyond them. -/
noncomputable def rdT (n : ℕ) (T : WordTree) (a : ℕ) : ℕ := cond (Nat.blt a n) (T.get a) 0

/-- The word `w` with the mask `m` xored in (unchanged when `m = 0`). -/
def xorMask (w m : ℕ) : ℕ := cond (Nat.beq m 0) w (w ^^^ m)

/-- The operands of a gate in lanes, read among the first `n` signals of `T` (`0` when
missing). -/
noncomputable def argT (n : ℕ) (T : WordTree) (args : List ℕ) (k : ℕ) : ℕ :=
  match args[k]? with
  | some a => rdT n T a
  | none => 0

/-- A gate in lanes, its operands read among the first `n` signals of `T`: the two-operand gates
and `not` directly, the others by `Cslib.Digital.Netlist.opLanes`. -/
noncomputable def gateT (L n : ℕ) (T : WordTree) : Op × List ℕ → ℕ
  | (.not, a :: _) => (2 ^ L - 1) ^^^ rdT n T a
  | (.and, a :: b :: _) => rdT n T a &&& rdT n T b
  | (.or, a :: b :: _) => rdT n T a ||| rdT n T b
  | (.xor, a :: b :: _) => rdT n T a ^^^ rdT n T b
  | (.xnor, a :: b :: _) => (2 ^ L - 1) ^^^ (rdT n T a ^^^ rdT n T b)
  | (op, args) => opLanes L op (argT n T args)

/-- A gate in lanes is `Cslib.Digital.Netlist.opLanes` on its operands. -/
private theorem gateT_eq (L n : ℕ) (T : WordTree) (g : Op × List ℕ) :
    gateT L n T g = opLanes L g.1 (argT n T g.2) := by
  rcases g with ⟨op, args⟩
  cases op <;> rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- **The gates `gs` in lanes**, the first being signal `n`, with the masks `ms` (in order). -/
noncomputable def evalT (L : ℕ) : ℕ → WordTree → List (Op × List ℕ) → List ℕ → WordTree
  | _, T, [], _ => T
  | n, T, g :: gs, ms =>
    evalT L (n + 1) (T.set n (xorMask (gateT L n T g) (ms.headD 0))) gs ms.tail

@[simp] theorem evalT_nil (L n : ℕ) (T : WordTree) (ms : List ℕ) : evalT L n T [] ms = T := rfl

/-- The words `ws` written at the addresses `n`, `n + 1`, .... -/
noncomputable def initT : ℕ → WordTree → List ℕ → WordTree
  | _, T, [] => T
  | n, T, w :: ws => initT (n + 1) (T.set n w) ws

@[simp] theorem initT_nil (n : ℕ) (T : WordTree) : initT n T [] = T := rfl

/-- The words `ws` with the masks `ms` xored in, in order (a missing mask is `0`). -/
def xorList : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | ws, [] => ws
  | w :: ws, m :: ms => xorMask w m :: xorList ws ms

variable (N : Netlist)

/-- **One cycle in lanes**: the tree of the words of all signals, from the words `U` of the
inputs and `X` of the flip-flops, with the masks `mi` of the inputs and flip-flops and `mg` of
the gates. The first gate's number is written `U.length + X.length` (which is
`N.inputs + N.regs` for words of the right lengths): a number that depends on the cycle's words
makes the kernel's reduction of successive cycles several times faster than a constant. -/
noncomputable def cycleT (d L : ℕ) (U X mi mg : List ℕ) : WordTree :=
  evalT L (U.length + X.length) (initT 0 (WordTree.full d) (xorList (U ++ X) mi)) N.gates mg

/-- The words of the flip-flops' next state, from the tree of a cycle. -/
noncomputable def nextT (T : WordTree) : List ℕ := N.next.map (rdT N.signalCount T)

/-- The mask of signal `j`: from `mi` for an input or flip-flop, from `mg` for a gate. -/
def maskAt (mi mg : List ℕ) (j : ℕ) : ℕ :=
  if j < N.inputs + N.regs then mi.getD j 0 else mg.getD (j - (N.inputs + N.regs)) 0

/-! ### Soundness -/

private theorem testBit_xorMask (w m ℓ : ℕ) :
    (xorMask w m).testBit ℓ = (w.testBit ℓ ^^ m.testBit ℓ) := by
  unfold xorMask
  by_cases h : m = 0
  · subst h; simp
  · have : Nat.beq m 0 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h
    simp [this, Nat.testBit_xor]

/-- The invariant of the tree after `n` signals in lane `ℓ`: it holds the values `E`, and is
complete of depth `d` with room for `n`. -/
private def TreeInv (d ℓ n : ℕ) (T : WordTree) (E : List Bool) : Prop :=
  WordTree.Complete d T ∧ E.length = n ∧ ∀ j, (rdT n T j).testBit ℓ = E.getD j false

private theorem rdT_testBit_of_ge {n j : ℕ} (T : WordTree) (ℓ : ℕ) (h : n ≤ j) :
    (rdT n T j).testBit ℓ = false := by
  have : Nat.blt j n = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
  simp [rdT, this]

/-- Writing a value at address `n` extends the invariant. -/
private theorem treeInv_set {d ℓ n : ℕ} {T : WordTree} {E : List Bool} (h : TreeInv d ℓ n T E)
    (hn : n < 2 ^ d) (w : ℕ) : TreeInv d ℓ (n + 1) (T.set n w) (E ++ [w.testBit ℓ]) := by
  obtain ⟨hc, hlen, hE⟩ := h
  refine ⟨WordTree.complete_set d T n w hc, by simp [hlen], fun j => ?_⟩
  rw [List.getD_append_singleton, hlen]
  have hblt : ∀ m, Nat.blt j m = decide (j < m) := fun m =>
    Bool.eq_iff_iff.2 (by rw [Nat.blt_eq, decide_eq_true_iff])
  have hE' := hE j
  simp only [rdT, hblt] at hE' ⊢
  rcases Nat.lt_trichotomy j n with hj | rfl | hj
  · simp only [show j < n + 1 by omega, hj, decide_true, Bool.cond_true, ↓reduceIte] at hE' ⊢
    rw [WordTree.get_set d T n j w hc hn (by omega), ← hE']
    simp [show n ≠ j by omega]
  · simp [WordTree.get_set d T j j w hc hn hn]
  · simp [show ¬ j < n + 1 by omega, show ¬ j < n by omega, show j ≠ n by omega]

/-- Lane `ℓ` of a gate's operand. -/
private theorem testBit_gateT_operand {d ℓ n : ℕ} {T : WordTree} {E : List Bool}
    (h : TreeInv d ℓ n T E) (args : List ℕ) (k : ℕ) :
    (argT n T args k).testBit ℓ = args[k]?.elim false (E.getD · false) := by
  unfold argT
  rcases args[k]? with _ | a
  · simp
  · exact h.2.2 a

/-- **The gates in lanes**: lane `ℓ < L` is the evaluation with the flips of lane `ℓ`. -/
private theorem treeInv_evalT {d L ℓ : ℕ} (hℓ : ℓ < L) :
    ∀ (gs : List (Op × List ℕ)) (ms : List ℕ) (n : ℕ) (T : WordTree) (E : List Bool)
      (F : ℕ → Bool), TreeInv d ℓ n T E → n + gs.length ≤ 2 ^ d →
      (∀ i, F (n + i) = (ms.getD i 0).testBit ℓ) →
      TreeInv d ℓ (n + gs.length) (evalT L n T gs ms) (gs.foldl (faultyGate (flipMap F)) E) := by
  intro gs
  induction gs with
  | nil => intro _ n T E _ h _ _; simpa using h
  | cons g gs ih =>
    intro ms n T E F h hn hF
    have hstep := treeInv_set h (by simp at hn; omega)
      (xorMask (gateT L n T g) (ms.headD 0))
    have := ih ms.tail (n + 1) _ _ F hstep (by simp at hn; omega) (fun i => by
      rw [show n + 1 + i = n + (i + 1) by omega, hF]
      cases ms <;> simp)
    rw [show n + (g :: gs).length = n + 1 + gs.length by simp; omega, evalT]
    have heq : (g :: gs).foldl (faultyGate (flipMap F)) E =
        gs.foldl (faultyGate (flipMap F))
          (E ++ [(xorMask (gateT L n T g) (ms.headD 0)).testBit ℓ]) := by
      rw [List.foldl_cons]
      congr 1
      simp only [faultyGate, flipMap, h.2.1]
      congr 2
      have hm : (ms.headD 0).testBit ℓ = F n := by
        rw [show n = n + 0 from rfl, hF 0]; cases ms <;> rfl
      rw [testBit_xorMask, gateT_eq, testBit_opLanes hℓ, hm]
      congr 2
      funext k
      exact (testBit_gateT_operand h g.2 k).symm
    rw [heq]
    exact this

/-- Writing a list of words keeps the invariant. -/
private theorem treeInv_initT {d ℓ : ℕ} :
    ∀ (ws : List ℕ) (n : ℕ) (T : WordTree) (E : List Bool), TreeInv d ℓ n T E →
      n + ws.length ≤ 2 ^ d →
      TreeInv d ℓ (n + ws.length) (initT n T ws) (E ++ ws.map (Nat.testBit · ℓ)) := by
  intro ws
  induction ws with
  | nil => intro n T E h _; simpa using h
  | cons w ws ih =>
    intro n T E h hn
    have := ih (n + 1) _ _ (treeInv_set h (by simp at hn; omega) w) (by simp at hn; omega)
    rw [show n + (w :: ws).length = n + 1 + ws.length by simp; omega, initT]
    simpa using this

/-- The empty tree holds no signal. -/
private theorem treeInv_full (d ℓ : ℕ) : TreeInv d ℓ 0 (WordTree.full d) [] :=
  ⟨WordTree.complete_full d, rfl, fun _ => rdT_testBit_of_ge _ _ (Nat.zero_le _)⟩

private theorem getD_xorList_testBit (ℓ : ℕ) :
    ∀ (ws ms : List ℕ) (j : ℕ), ((xorList ws ms).getD j 0).testBit ℓ =
      if j < ws.length then (ws.getD j 0).testBit ℓ ^^ (ms.getD j 0).testBit ℓ else false
  | [], _, j => by simp [xorList]
  | w :: ws, [], j => by
    simp only [xorList, List.getD_nil, Nat.zero_testBit, Bool.xor_false]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  | w :: ws, m :: ms, j => by
    rcases j with _ | j
    · simp [xorList, testBit_xorMask]
    · simp only [xorList, List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
      exact getD_xorList_testBit ℓ ws ms j

/-- The invariant depends on the values only through their lookups. -/
private theorem TreeInv.congr {d ℓ n : ℕ} {T : WordTree} {E E' : List Bool} (h : TreeInv d ℓ n T E)
    (hlen : E'.length = n) (hE : ∀ j, E.getD j false = E'.getD j false) : TreeInv d ℓ n T E' :=
  ⟨h.1, hlen, fun j => (h.2.2 j).trans (hE j)⟩

/-- The flips of lane `ℓ`: bit `ℓ` of the masks. -/
def laneFlips (mi mg : List ℕ) (ℓ : ℕ) : ℕ → Bool := fun j => (N.maskAt mi mg j).testBit ℓ

/-- The values of lane `ℓ` of words. -/
def laneOf {n : ℕ} (W : List ℕ) (ℓ : ℕ) : BitString n := fun i => (W.getD i 0).testBit ℓ

/-- **One cycle in lanes is sound**: lane `ℓ < L` of the words of the signals is the evaluation
with the flipped nets of lane `ℓ` (`Cslib.Digital.Netlist.faultySignals`) on its inputs and
state. -/
theorem testBit_cycleT {d L ℓ : ℕ} (hℓ : ℓ < L) {U X : List ℕ} (mi mg : List ℕ)
    (hU : U.length = N.inputs) (hX : X.length = N.regs) (hd : N.signalCount ≤ 2 ^ d) (j : ℕ) :
    (rdT N.signalCount (N.cycleT d L U X mi mg) j).testBit ℓ =
      (N.faultySignals (flipMap (N.laneFlips mi mg ℓ)) (laneOf U ℓ) (laneOf X ℓ)).getD j false := by
  have hn : N.inputs + N.regs ≤ 2 ^ d := by unfold signalCount at hd; omega
  have hlenx : (xorList (U ++ X) mi).length = N.inputs + N.regs := by
    have : ∀ (ws ms : List ℕ), (xorList ws ms).length = ws.length := by
      intro ws
      induction ws with
      | nil =>
        intro ms
        rfl
      | cons w ws ih =>
        intro ms
        cases ms <;> simp [xorList, ih]
    simp [this, hU, hX]
  have h0 := treeInv_initT (ℓ := ℓ) (xorList (U ++ X) mi) 0 _ [] (treeInv_full d ℓ)
    (by rw [hlenx]; omega)
  rw [Nat.zero_add, hlenx, List.nil_append] at h0
  have h1 := h0.congr
    (E' := List.ofFn (fun i : Fin N.inputs => flipMap (N.laneFlips mi mg ℓ) i (laneOf U ℓ i)) ++
      List.ofFn fun i : Fin N.regs => flipMap (N.laneFlips mi mg ℓ) (N.inputs + i) (laneOf X ℓ i))
    (by simp) (fun j => ?_)
  · have h2 := treeInv_evalT hℓ N.gates mg _ _ _ (N.laneFlips mi mg ℓ) h1
      (by unfold signalCount at hd; omega) (fun i => by
        simp [laneFlips, maskAt, show ¬ (N.inputs + N.regs + i < N.inputs + N.regs) by omega])
    unfold cycleT
    rw [hU, hX]
    exact h2.2.2 j
  rw [show false = (0 : ℕ).testBit ℓ from (Nat.zero_testBit ℓ).symm, List.getD_map,
    getD_xorList_testBit, List.length_append, hU, hX, Nat.zero_testBit]
  by_cases hj : j < N.inputs + N.regs
  · rw [List.getD_ofFn_append]
    by_cases hi : j < N.inputs
    · simp [hi, hj, laneOf, laneFlips, maskAt, flipMap,
        List.getElem?_append_left (show j < U.length by rw [hU]; exact hi)]
    · have hr : j - N.inputs < N.regs := by omega
      simp [hi, hr, hj, laneOf, laneFlips, maskAt, flipMap,
        List.getElem?_append_right (show U.length ≤ j by rw [hU]; omega), hU,
        Nat.add_sub_cancel' (not_lt.1 hi)]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [hj]

/-- **The next state in lanes is sound.** -/
theorem testBit_nextT {d L ℓ : ℕ} (hℓ : ℓ < L) {U X : List ℕ} (mi mg : List ℕ)
    (hU : U.length = N.inputs) (hX : X.length = N.regs) (hd : N.signalCount ≤ 2 ^ d)
    (i : Fin N.regs) :
    ((N.nextT (N.cycleT d L U X mi mg)).getD i 0).testBit ℓ =
      N.faultyStep (flipMap (N.laneFlips mi mg ℓ)) (laneOf U ℓ) (laneOf X ℓ) i := by
  have hi : i.val < N.next.length := i.isLt
  rw [nextT, List.getD_eq_getElem _ _ (by simp), List.getElem_map, faultyStep,
    ← testBit_cycleT N hℓ mi mg hU hX hd, List.getD_eq_getElem _ _ hi]

@[simp] theorem length_nextT (T : WordTree) : (N.nextT T).length = N.regs := by
  simp [nextT, regs]

/-! ### A client -/

/-- One input, one flip-flop storing `s₂ = s₀ ⊕ s₁`. -/
private def demo : Netlist := ⟨1, [2], [(.xor, [0, 1])]⟩

/-- Two lanes, the input `1` and the state `0`: lane `0` is the run without faults, and lane `1`
has the `XOR` gate flipped, so only lane `0` stores `1`. -/
private example : demo.nextT (demo.cycleT 2 2 [3] [0] [] [2]) = [1] := by decide +kernel

/-- The same, read through the soundness of the lanes: the flipped run of lane `1` stores `0`. -/
private example :
    demo.faultyStep (flipMap (demo.laneFlips [] [2] 1)) (laneOf [3] 1) (laneOf [0] 1)
      ⟨0, by decide⟩ = false := by
  rw [← testBit_nextT demo (d := 2) (L := 2) (U := [3]) (X := [0]) (by decide) [] [2] rfl rfl
    (by decide)]
  decide +kernel

end Cslib.Digital.Netlist
