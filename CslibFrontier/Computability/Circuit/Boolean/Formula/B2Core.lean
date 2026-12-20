/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.Formula

/-!
# Normalized `B₂` Formula Trees (`B2Core`), 1-Hole Contexts, and Centroid Splits

Shared leaf-nonempty binary-tree normal form (`B2Core`), constant/degenerate-gate folding
(`mkB2Node`, `toB2Core`), 1-hole evaluation contexts (`B2Frame`, `plugFrames`), centroid
decomposition (`findCentroid`), and De Morgan multiplexer/postcomposition gadgets (`dmMux`,
`dmPost`) used by Pratt's `L ^ (log₃ 10)` compiler
(`CslibFrontier/Computability/Circuit/Boolean/Formula/PrattB2ToDeMorganCompiler.lean`).

## Main definitions

* `Cslib.Circuits.Boolean.B2Core`: leaf-nonempty binary tree over the full binary basis `B₂`.
* `Cslib.Circuits.Boolean.mkB2Node`, `Cslib.Circuits.Boolean.toB2Core`: constant-folding and
  degenerate-gate-eliminating constructors into `Bool ⊕ B2Core n`.
* `Cslib.Circuits.Boolean.IsCleanCore`, `Cslib.Circuits.Boolean.IsCleanRes`: cleanliness invariant
  forbidding unary/constant binary gates and identical-variable leaf twins.
* `Cslib.Circuits.Boolean.B2Frame`, `Cslib.Circuits.Boolean.plugFrames`,
  `Cslib.Circuits.Boolean.findCentroid`: 1-hole `B₂` contexts and balanced centroid splitting.
* `Cslib.Circuits.Boolean.dmMux`, `Cslib.Circuits.Boolean.dmPost`: De Morgan selector and unary
  postcomposition gadgets.

## Main results

* `Cslib.Circuits.Boolean.eval_toB2Core`, `Cslib.Circuits.Boolean.resLeafSize_toB2Core_le`,
  `Cslib.Circuits.Boolean.isCleanRes_toB2Core`: normalization correctness, leaf-size contraction,
  and cleanliness preservation.
* `Cslib.Circuits.Boolean.findCentroid_spec`: balanced centroid size bounds and semantic
  preservation.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Formula

variable {n : ℕ}

/-- Leaf-nonempty binary tree normal form for `B₂` formulas, shared by the Pratt compiler and the
greedy affine-twig reduction. -/
inductive B2Core (n : ℕ) : Type
  | leaf (i : Fin n) (neg : Bool) : B2Core n
  | node (op : (Fin 2 → Bool) → Bool) (l r : B2Core n) : B2Core n

/-- Evaluation of a `B2Core` tree on an `n`-bit input. -/
@[expose] def B2Core.eval : B2Core n → BitString n → Bool
  | .leaf i neg, x => x i ^^ neg
  | .node op l r, x => op ![l.eval x, r.eval x]

/-- Number of variable-input leaves in a `B2Core` tree. -/
@[expose] def B2Core.leafSize : B2Core n → ℕ
  | .leaf _ _ => 1
  | .node _ l r => l.leafSize + r.leafSize

/-- Every `B2Core` tree has at least one variable-input leaf. -/
theorem B2Core.one_le_leafSize : ∀ t : B2Core n, 1 ≤ t.leafSize
  | .leaf _ _ => le_rfl
  | .node _ l _ => (l.one_le_leafSize).trans (Nat.le_add_right _ _)

/-- Zero-cost root negation of a `B2Core` tree. -/
@[expose] def B2Core.negate : B2Core n → B2Core n
  | .leaf i neg => .leaf i (!neg)
  | .node op l r => .node (fun v => !op v) l r

/-- `B2Core.negate` flips the evaluated Boolean value. -/
@[local simp] private theorem B2Core.eval_negate (t : B2Core n) (x : BitString n) :
    t.negate.eval x = !t.eval x := by
  cases t <;> simp [negate, eval]

/-- `B2Core.negate` preserves leaf size. -/
@[local simp] private theorem B2Core.leafSize_negate (t : B2Core n) :
    t.negate.leafSize = t.leafSize := by
  cases t <;> rfl

/-- Evaluation of a folded `B₂` result (`Bool ⊕ B2Core n`). -/
@[expose] def resEval : Bool ⊕ B2Core n → BitString n → Bool
  | .inl c, _ => c
  | .inr t, x => t.eval x

/-- Evaluation of a constant folded `B₂` result. -/
@[simp] theorem resEval_inl (c : Bool) (x : BitString n) : resEval (.inl c) x = c := rfl

/-- Evaluation of a tree folded `B₂` result. -/
@[simp] theorem resEval_inr (t : B2Core n) (x : BitString n) : resEval (.inr t) x = t.eval x := rfl

/-- Leaf size of a folded `B₂` result (`0` for constants). -/
@[expose] def resLeafSize : Bool ⊕ B2Core n → ℕ
  | .inl _ => 0
  | .inr t => t.leafSize

/-- Leaf size of a constant folded `B₂` result is zero. -/
@[simp] theorem resLeafSize_inl (c : Bool) : resLeafSize (.inl c : Bool ⊕ B2Core n) = 0 := rfl

/-- Leaf size of a tree folded `B₂` result is the tree's leaf size. -/
@[simp] theorem resLeafSize_inr (t : B2Core n) : resLeafSize (.inr t) = t.leafSize := rfl

/-- Postcompose a `B2Core` tree with the unary Boolean function sending `false ↦ f0`,
`true ↦ f1`. -/
@[expose] def postcompCore (t : B2Core n) (f0 f1 : Bool) : Bool ⊕ B2Core n :=
  if f0 = f1 then .inl f0 else if f1 then .inr t else .inr t.negate

/-- `postcompCore` evaluates to `if t.eval x then f1 else f0`. -/
@[local simp] private theorem resEval_postcompCore (t : B2Core n) (f0 f1 : Bool) (x : BitString n) :
    resEval (postcompCore t f0 f1) x = if t.eval x then f1 else f0 := by
  cases f0 <;> cases f1 <;> simp [postcompCore]

/-- `postcompCore` never increases leaf size. -/
private theorem resLeafSize_postcompCore_le (t : B2Core n) (f0 f1 : Bool) :
    resLeafSize (postcompCore t f0 f1) ≤ t.leafSize := by
  cases f0 <;> cases f1 <;> simp [postcompCore]

/-- Decidable test for whether a binary Boolean operation is independent of its second argument. -/
@[expose] def depOnly0 (op : (Fin 2 → Bool) → Bool) : Bool :=
  (op ![false, false] == op ![false, true]) && (op ![true, false] == op ![true, true])

/-- Decidable test for whether a binary Boolean operation is independent of its first argument. -/
@[expose] def depOnly1 (op : (Fin 2 → Bool) → Bool) : Bool :=
  (op ![false, false] == op ![true, false]) && (op ![false, true] == op ![true, true])

/-- Constant-folding, degenerate-gate-eliminating binary gate constructor for `Bool ⊕ B2Core n`. -/
@[expose] def mkB2Node (op : (Fin 2 → Bool) → Bool) :
    Bool ⊕ B2Core n → Bool ⊕ B2Core n → Bool ⊕ B2Core n
  | .inl a, .inl b => .inl (op ![a, b])
  | .inl a, .inr r => postcompCore r (op ![a, false]) (op ![a, true])
  | .inr l, .inl b => postcompCore l (op ![false, b]) (op ![true, b])
  | .inr l, .inr r =>
    if depOnly0 op then postcompCore l (op ![false, false]) (op ![true, false])
    else if depOnly1 op then postcompCore r (op ![false, false]) (op ![false, true])
    else match l, r with
      | .leaf i a, .leaf j b =>
        if i = j then
          postcompCore (.leaf i false) (op ![false ^^ a, false ^^ b]) (op ![true ^^ a, true ^^ b])
        else .inr (.node op (.leaf i a) (.leaf j b))
      | l, r => .inr (.node op l r)

/-- `mkB2Node` preserves the semantics of `op`. -/
theorem resEval_mkB2Node (op : (Fin 2 → Bool) → Bool)
    (l r : Bool ⊕ B2Core n) (x : BitString n) :
    resEval (mkB2Node op l r) x = op ![resEval l x, resEval r x] := by
  rcases l with a | l <;> rcases r with b | r
  · rfl
  · cases h : r.eval x <;> simp [mkB2Node, h]
  · cases h : l.eval x <;> simp [mkB2Node, h]
  · dsimp only [mkB2Node]
    split_ifs with h0 h1
    · simp only [depOnly0, Bool.and_eq_true, beq_iff_eq] at h0
      cases hl : l.eval x <;> cases hr : r.eval x <;> simp [hl, hr, h0]
    · simp only [depOnly1, Bool.and_eq_true, beq_iff_eq] at h1
      cases hl : l.eval x <;> cases hr : r.eval x <;> simp [hl, hr, h1]
    · rcases l with ⟨i, a⟩ | _ <;> rcases r with ⟨j, b⟩ | _ <;> try rfl
      dsimp only
      split_ifs with hij
      · cases h : x j <;> simp [hij, B2Core.eval, h]
      · rfl

/-- `mkB2Node` has leaf size at most the sum of its operands' leaf sizes. -/
theorem resLeafSize_mkB2Node_le (op : (Fin 2 → Bool) → Bool)
    (l r : Bool ⊕ B2Core n) :
    resLeafSize (mkB2Node op l r) ≤ resLeafSize l + resLeafSize r := by
  rcases l with _ | l <;> rcases r with _ | r
  · exact le_rfl
  · simpa [mkB2Node] using resLeafSize_postcompCore_le r _ _
  · simpa [mkB2Node] using resLeafSize_postcompCore_le l _ _
  · dsimp only [mkB2Node]
    split_ifs
    · exact (resLeafSize_postcompCore_le l _ _).trans (Nat.le_add_right _ _)
    · exact (resLeafSize_postcompCore_le r _ _).trans (Nat.le_add_left _ _)
    · rcases l with ⟨i, _⟩ | _ <;> rcases r with ⟨j, _⟩ | _ <;> try exact le_rfl
      dsimp only
      split_ifs
      · exact (resLeafSize_postcompCore_le (.leaf i false) _ _).trans (Nat.le_succ 1)
      · exact le_rfl

/-- Normalize an arbitrary `B₂` formula into either a constant or a clean `B2Core` tree. -/
@[expose] def toB2Core : Formula (fullSignature 2 Bool) n → Bool ⊕ B2Core n
  | .input i => .inr (.leaf i false)
  | .gate (.con c) _ => .inl c
  | .gate (.fn op) args =>
    mkB2Node op (toB2Core (args ⟨0, Nat.zero_lt_two⟩)) (toB2Core (args ⟨1, Nat.one_lt_two⟩))

/-- `toB2Core` preserves Boolean evaluation. -/
theorem eval_toB2Core (F : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    resEval (toB2Core F) x = F.eval fullInterpretation x := by
  induction F with
  | input i => exact Bool.xor_false (x i)
  | gate op args ih =>
    rcases op with op | _
    · simp only [toB2Core, resEval_mkB2Node, ih]
      exact congrArg op (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    · rfl

/-- The leaf size of a binary `B₂` gate is the sum of its two children's leaf sizes. -/
theorem leafSize_b2Fn_gate (op : (Fin 2 → Bool) → Bool)
    (args : Fin ((fullSignature 2 Bool).Arity (.fn op)) → Formula (fullSignature 2 Bool) n) :
    (Formula.gate (σ := fullSignature 2 Bool) (.fn op) args).leafSize =
      (args ⟨0, Nat.zero_lt_two⟩).leafSize + (args ⟨1, Nat.one_lt_two⟩).leafSize :=
  (Formula.leafSize_gate _ args).trans (Fin.sum_univ_two _)

/-- `toB2Core` never increases leaf size. -/
theorem resLeafSize_toB2Core_le (F : Formula (fullSignature 2 Bool) n) :
    resLeafSize (toB2Core F) ≤ F.leafSize := by
  induction F with
  | input _ => exact le_rfl
  | gate op args ih =>
    rcases op with op | _
    · exact (resLeafSize_mkB2Node_le op _ _).trans <|
        leafSize_b2Fn_gate op args ▸ Nat.add_le_add (ih _) (ih _)
    · exact Nat.zero_le _

/-- Cleanliness invariant for a `B2Core` tree: every internal gate depends genuinely on both
inputs (`depOnly0 = false`, `depOnly1 = false`) and no gate joins two leaves on the same input. -/
@[expose] def IsCleanCore : B2Core n → Prop
  | .leaf _ _ => True
  | .node op l r =>
    depOnly0 op = false ∧ depOnly1 op = false ∧
    (∀ i a b, l = .leaf i a → r = .leaf i b → False) ∧
    IsCleanCore l ∧ IsCleanCore r

/-- Cleanliness invariant for a folded result `Bool ⊕ B2Core n`. -/
@[expose] def IsCleanRes : Bool ⊕ B2Core n → Prop
  | .inl _ => True
  | .inr t => IsCleanCore t

/-- `B2Core.negate` preserves cleanliness. -/
private theorem isCleanCore_negate {t : B2Core n} (hc : IsCleanCore t) :
    IsCleanCore t.negate := by
  cases t with
  | leaf _ _ => trivial
  | node op l r => exact ⟨by simpa [depOnly0, Bool.eq_false_iff] using hc.1,
      by simpa [depOnly1, Bool.eq_false_iff] using hc.2.1, hc.2.2⟩

/-- `postcompCore` preserves cleanliness. -/
private theorem isCleanRes_postcompCore {t : B2Core n} (hc : IsCleanCore t) (f0 f1 : Bool) :
    IsCleanRes (postcompCore t f0 f1) := by
  cases f0 <;> cases f1 <;> simp [postcompCore, IsCleanRes, hc, isCleanCore_negate]

/-- `mkB2Node` preserves cleanliness. -/
theorem isCleanRes_mkB2Node (op : (Fin 2 → Bool) → Bool) {l r : Bool ⊕ B2Core n}
    (hl : IsCleanRes l) (hr : IsCleanRes r) : IsCleanRes (mkB2Node op l r) := by
  rcases l with _ | l <;> rcases r with _ | r
  · trivial
  · exact isCleanRes_postcompCore hr _ _
  · exact isCleanRes_postcompCore hl _ _
  · dsimp only [mkB2Node]
    split_ifs with h0 h1
    · exact isCleanRes_postcompCore hl _ _
    · exact isCleanRes_postcompCore hr _ _
    · rcases l with ⟨i, _⟩ | _ <;> rcases r with ⟨j, _⟩ | _ <;>
        try exact ⟨Bool.eq_false_iff.mpr h0, Bool.eq_false_iff.mpr h1, by simp, hl, hr⟩
      dsimp only
      split_ifs with hij
      · exact isCleanRes_postcompCore (t := .leaf i false) trivial _ _
      · exact ⟨Bool.eq_false_iff.mpr h0, Bool.eq_false_iff.mpr h1,
          fun _ _ _ h₁ h₂ => hij ((B2Core.leaf.inj h₁).1.trans (B2Core.leaf.inj h₂).1.symm),
          hl, hr⟩

/-- `toB2Core` always produces a clean result. -/
theorem isCleanRes_toB2Core (F : Formula (fullSignature 2 Bool) n) :
    IsCleanRes (toB2Core F) := by
  induction F with
  | input _ => trivial
  | gate op _ ih =>
    rcases op with op | _
    · exact isCleanRes_mkB2Node op (ih _) (ih _)
    · trivial

/-- Single 1-hole evaluation frame along a root-to-node path in a `B2Core` tree. -/
structure B2Frame (n : ℕ) where
  /-- `true` if the hole sits in the right input of `op`, `false` if in the left input. -/
  isRight : Bool
  /-- Binary operation at this frame. -/
  op : (Fin 2 → Bool) → Bool
  /-- Side subtree attached to the other input of `op`. -/
  sibling : B2Core n

/-- Total leaf size of the side subtrees in a frame stack. -/
@[expose] def framesLeafSize : List (B2Frame n) → ℕ
  | [] => 0
  | fr :: rest => fr.sibling.leafSize + framesLeafSize rest

/-- Plug a folded `B₂` value into an innermost-first list of 1-hole context frames. -/
@[expose] def plugFrames : List (B2Frame n) → Bool ⊕ B2Core n → Bool ⊕ B2Core n
  | [], x => x
  | fr :: rest, x =>
    let next := if fr.isRight then mkB2Node fr.op (.inr fr.sibling) x
      else mkB2Node fr.op x (.inr fr.sibling)
    plugFrames rest next

/-- Plugging into `frames` produces leaf size at most `framesLeafSize frames + resLeafSize x`. -/
private theorem resLeafSize_plugFrames_le (frames : List (B2Frame n)) (x : Bool ⊕ B2Core n) :
    resLeafSize (plugFrames frames x) ≤ framesLeafSize frames + resLeafSize x := by
  induction frames generalizing x with
  | nil => exact (Nat.zero_add _).ge
  | cons fr rest ih =>
    refine (ih _).trans ?_
    dsimp only [framesLeafSize]
    split_ifs <;>
      exact (Nat.add_le_add_left (resLeafSize_mkB2Node_le _ _ _) _).trans_eq
        (by simp only [resLeafSize_inr]; omega)

/-- Plugging a Boolean constant into `frames` produces leaf size at most `framesLeafSize frames`. -/
theorem resLeafSize_plugFrames_inl_le (frames : List (B2Frame n)) (k : Bool) :
    resLeafSize (plugFrames frames (.inl k)) ≤ framesLeafSize frames :=
  resLeafSize_plugFrames_le frames (.inl k)

/-- Congruence for `plugFrames` evaluation at a fixed input vector `v`. -/
theorem resEval_plugFrames_congr (frames : List (B2Frame n))
    {x y : Bool ⊕ B2Core n} {v : BitString n} (hxy : resEval x v = resEval y v) :
    resEval (plugFrames frames x) v = resEval (plugFrames frames y) v := by
  induction frames generalizing x y with
  | nil => exact hxy
  | cons fr rest ih => exact ih (by split_ifs <;> simp only [resEval_mkB2Node, hxy])

/-- Shannon expansion identity for plugging `x` into `frames`. -/
theorem resEval_plugFrames_eq_ite (frames : List (B2Frame n))
    (x : Bool ⊕ B2Core n) (v : BitString n) :
    resEval (plugFrames frames x) v =
      if resEval x v then resEval (plugFrames frames (.inl true)) v
      else resEval (plugFrames frames (.inl false)) v :=
  (resEval_plugFrames_congr frames (x := x) (y := .inl (resEval x v)) rfl).trans
    (by cases resEval x v <;> rfl)

/-- Result of splitting a `B2Core` tree at a balanced centroid node. -/
structure CentroidSplit (n : ℕ) where
  /-- 1-hole context from the centroid node upward to the root. -/
  frames : List (B2Frame n)
  /-- Binary operation at the centroid node. -/
  op : (Fin 2 → Bool) → Bool
  /-- Left child of the centroid node. -/
  left : B2Core n
  /-- Right child of the centroid node. -/
  right : B2Core n

/-- Walk down heavy children (`> L / 2`) from `cur` to find a centroid node whose children each
have leaf size at most `L / 2` while their sum exceeds `L / 2`. -/
@[expose] def findCentroid (L : ℕ) (acc : List (B2Frame n)) : B2Core n → CentroidSplit n
  | .leaf i neg => ⟨acc, fun v => v 0, .leaf i neg, .leaf i neg⟩
  | .node op l r =>
    if 2 * l.leafSize > L then findCentroid L (⟨false, op, r⟩ :: acc) l
    else if 2 * r.leafSize > L then findCentroid L (⟨true, op, l⟩ :: acc) r
    else ⟨acc, op, l, r⟩

/-- Size balance and semantic preservation specification for `findCentroid`. -/
theorem findCentroid_spec {L : ℕ} (hL : 2 ≤ L) (acc : List (B2Frame n)) (cur : B2Core n)
    (hcur : L < 2 * cur.leafSize) :
    let sp := findCentroid L acc cur
    framesLeafSize sp.frames + sp.left.leafSize + sp.right.leafSize =
      framesLeafSize acc + cur.leafSize ∧
    2 * sp.left.leafSize ≤ L ∧ 2 * sp.right.leafSize ≤ L ∧
    L < 2 * (sp.left.leafSize + sp.right.leafSize) ∧
    ∀ v : BitString n,
      resEval (plugFrames sp.frames (.inr (.node sp.op sp.left sp.right))) v =
        resEval (plugFrames acc (.inr cur)) v := by
  induction cur generalizing acc with
  | leaf _ _ => simp only [B2Core.leafSize] at hcur; omega
  | node op l r ihl ihr =>
    dsimp only [findCentroid]
    split_ifs with hl hr
    rotate_right 1
    · dsimp only
      exact ⟨by simp only [B2Core.leafSize]; omega, by omega, by omega, hcur, fun _ => rfl⟩
    all_goals
      obtain ⟨hs, h1, h2, h3, hev⟩ := by
        first | exact ihl (⟨false, op, r⟩ :: acc) hl | exact ihr (⟨true, op, l⟩ :: acc) hr
      exact ⟨by simp only [framesLeafSize, B2Core.leafSize] at hs ⊢; omega, h1, h2, h3,
        fun v => (hev v).trans
          (resEval_plugFrames_congr acc (by simp [resEval_mkB2Node, B2Core.eval]))⟩

/-- De Morgan 2-to-1 multiplexer `(sel ∧ t) ∨ (¬sel ∧ f)`. -/
@[expose] def dmMux (sel t f : Formula signature n) : Formula signature n :=
  (sel.and t).or (sel.not.and f)

/-- Unary De Morgan postcomposition sending `false ↦ g0`, `true ↦ g1` with zero leaf blowup. -/
@[expose] def dmPost (G : Formula signature n) (g0 g1 : Bool) : Formula signature n :=
  if g0 = g1 then Formula.const g0 else if g1 then G else G.not

/-- Semantic specification of `dmMux`. -/
theorem eval_dmMux (sel t f : Formula signature n) (x : BitString n) :
    (dmMux sel t f).eval interpretation x =
      if sel.eval interpretation x then t.eval interpretation x else f.eval interpretation x := by
  cases h : sel.eval interpretation x <;> simp [dmMux, h]

/-- Exact leaf size of `dmMux`. -/
theorem leafSize_dmMux (sel t f : Formula signature n) :
    (dmMux sel t f).leafSize = 2 * sel.leafSize + t.leafSize + f.leafSize := by
  simp only [dmMux, leafSize_or, leafSize_and, leafSize_not]; omega

/-- Semantic specification of `dmPost`. -/
theorem eval_dmPost (G : Formula signature n) (g0 g1 : Bool) (x : BitString n) :
    (dmPost G g0 g1).eval interpretation x = if G.eval interpretation x then g1 else g0 := by
  cases g0 <;> cases g1 <;> simp [dmPost]

/-- `dmPost` never increases leaf size. -/
theorem leafSize_dmPost_le (G : Formula signature n) (g0 g1 : Bool) :
    (dmPost G g0 g1).leafSize ≤ G.leafSize := by
  cases g0 <;> cases g1 <;> simp [dmPost]

end Cslib.Circuits.Boolean
