/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import Mathlib.Data.List.GetD

/-!
# The dual-rail translation of De Morgan circuits

A De Morgan circuit becomes a monotone circuit by computing, for every wire, both its value and
its negation [Goldschlager1977]. The monotone circuit (`Cslib.Circuits.Monotone.dualRail`) has
`2 n + 1` inputs: input `0` is the constant `true`, and the input `i` of the De Morgan circuit is
carried positively by input `2 i + 1` and negatively by input `2 i + 2` (`railBits`). Each gate is
replaced by two gates, carrying it positively and negatively: an AND gate by the AND of the
positive rails and the OR of the negative rails, an OR gate dually, a negation by copies of the
crossed rails (idempotent disjunctions), and a constant by the constant and its
negation (`dualGates`). Every wire `w` of the De Morgan circuit is then carried by the wires
`2 w + 1` and `2 w + 2` (`railWire`), uniformly for inputs and gates, so the translation of a gate
depends on the gate alone, not on its position.

The translation works on gate lists (`dualCode`): it keeps well-formedness
(`isCodeFrom_dualCode`), and evaluating the translated list on the dual-rail inputs gives the
dual-rail values (`evalCode_dualCode`). The translated circuit computes the same function on the
dual-rail inputs (`eval_dualRail`), has twice the size (`size_dualRail`), and has the exact same
depth (`depth_dualRail`). Each original AND or OR gate contributes exactly one AND gate, while
negations and constants contribute none, so the translated AND cost is exactly the original
binary-gate cost (`cost_dualRail`).

## Main definitions

* `Cslib.Circuits.Monotone.railWire`, `Cslib.Circuits.Monotone.railBits`,
  `Cslib.Circuits.Monotone.railBitString`: the dual-rail wires and inputs.
* `Cslib.Circuits.Monotone.dualGates`, `Cslib.Circuits.Monotone.dualCode`: the translation of
  gates and gate lists.
* `Cslib.Circuits.Monotone.dualRail`: the dual-rail translation of a De Morgan circuit.

## Main results

* `Cslib.Circuits.Monotone.evalCode_dualCode`: the translated gate list computes the dual-rail
  values.
* `Cslib.Circuits.Monotone.eval_dualRail`: the translated circuit computes the same function.
* `Cslib.Circuits.Monotone.size_dualRail`: the translated circuit has twice the size.
* `Cslib.Circuits.Monotone.cost_dualRail`: the translated AND cost is the original binary-gate
  cost.
* `Cslib.Circuits.Monotone.depth_dualRail`: the translated circuit has the exact same depth as the
  original.

## References

* [L. M. Goldschlager, *The monotone and planar circuit value problems are log space complete
  for P*][Goldschlager1977]
-/

@[expose] public section

namespace Cslib.Circuits.Monotone

/-! ### Dual-rail wires and inputs -/

/-- The wire carrying wire `w` positively (`b = true`), `2 w + 1`, or negatively, `2 w + 2`.
Wire `0` is the constant `true`. -/
def railWire (b : Bool) (w : ℕ) : ℕ := 2 * w + if b then 1 else 2

/-- The dual-rail values: the constant `true`, then each value followed by its negation. -/
def railBits (x : List Bool) : List Bool := true :: x.flatMap fun b => [b, !b]

/-- The dual-rail list `railBits x` has length `2 * x.length + 1`. -/
@[simp] theorem length_railBits (x : List Bool) : (railBits x).length = 2 * x.length + 1 := by
  simp [railBits, List.length_flatMap, Nat.mul_comm]

theorem railBits_append (x : List Bool) (v : Bool) :
    railBits (x ++ [v]) = railBits x ++ [v, !v] := by
  simp [railBits]

/-- Wire `0` of `railBits x` carries the constant `true`. -/
@[simp] theorem getD_railBits_zero (x : List Bool) : (railBits x).getD 0 false = true := rfl

/-- Entry `0` of `railBits x` is `true`. -/
@[simp] theorem getElem_railBits_zero (x : List Bool) (h : 0 < (railBits x).length) :
    (railBits x)[0] = true := rfl

private theorem getD_flatMap_pair {α : Type*} (f g : α → α) (d : α) (x : List α)
    {w : ℕ} (hw : w < x.length) :
    (x.flatMap fun a => [f a, g a]).getD (2 * w) d = f (x.getD w d) ∧
      (x.flatMap fun a => [f a, g a]).getD (2 * w + 1) d = g (x.getD w d) := by
  induction x generalizing w with
  | nil => simp at hw
  | cons a x ih =>
    rcases w with _ | w
    · simp
    · have hmul : 2 * (w + 1) = 2 * w + 1 + 1 := by omega
      rw [List.flatMap_cons, hmul]
      simpa [List.getD_cons_succ] using ih (by simpa using hw)

/-- The positive rail of a value. -/
theorem getD_railBits_true (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits x).getD (railWire true w) false = x.getD w false :=
  (getD_flatMap_pair id (!·) false x hw).1

/-- The negative rail of a value. -/
theorem getD_railBits_false (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits x).getD (railWire false w) false = !x.getD w false :=
  (getD_flatMap_pair id (!·) false x hw).2

/-! ### Gates -/

/-- **The two monotone gates computing a De Morgan gate positively and negatively**, from its
operation and its wires `g.2`: an AND gate by the AND of the positive rails and the OR of the
negative rails, an OR gate dually, a negation by the crossed rails (each in an idempotent
disjunction), a constant by the constant and its negation. -/
def dualGates (g : Boolean.Op × List ℕ) : List (Op × List ℕ) :=
  match g.1 with
  | .const b => [(.const b, []), (.const (!b), [])]
  | .not => [(.or, [railWire false (g.2.getD 0 0), railWire false (g.2.getD 0 0)]),
      (.or, [railWire true (g.2.getD 0 0), railWire true (g.2.getD 0 0)])]
  | .and => [(.and, [railWire true (g.2.getD 0 0), railWire true (g.2.getD 1 0)]),
      (.or, [railWire false (g.2.getD 0 0), railWire false (g.2.getD 1 0)])]
  | .or => [(.or, [railWire true (g.2.getD 0 0), railWire true (g.2.getD 1 0)]),
      (.and, [railWire false (g.2.getD 0 0), railWire false (g.2.getD 1 0)])]

/-- Each De Morgan gate translates to exactly two monotone gates. -/
@[simp] theorem length_dualGates (g : Boolean.Op × List ℕ) : (dualGates g).length = 2 := by
  rcases g with ⟨_ | _ | _ | _, _⟩ <;> rfl

/-- **The dual-rail translation of a gate list**: each gate by its two monotone gates. -/
def dualCode (gates : List (Boolean.Op × List ℕ)) : List (Op × List ℕ) := gates.flatMap dualGates

/-- The translated gate list `dualCode gates` has twice the length of `gates`. -/
@[simp] theorem length_dualCode (gates : List (Boolean.Op × List ℕ)) :
    (dualCode gates).length = 2 * gates.length := by
  simp [dualCode, List.length_flatMap, Nat.mul_comm]

theorem dualCode_append (gates gates' : List (Boolean.Op × List ℕ)) :
    dualCode (gates ++ gates') = dualCode gates ++ dualCode gates' :=
  List.flatMap_append

private theorem sum_andCost_dualCode (gates : List (Boolean.Op × List ℕ)) :
    ((dualCode gates).map fun g => andCost g.1).sum =
      (gates.map fun g => Boolean.binaryCost g.1).sum := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    rcases g with ⟨_ | _ | _ | _, _⟩ <;>
      simpa [dualCode, dualGates, andCost, Boolean.binaryCost] using ih

private theorem getD_lt_of_isCode {l : List ℕ} {B j : ℕ} (hj : j < l.length) (h : ∀ i ∈ l, i < B) :
    l.getD j 0 < B :=
  List.getD_eq_getElem _ _ hj ▸ h _ (List.getElem_mem hj)

private theorem isCodeFrom_pair {N K : ℕ} {o₁ o₂ : Op} {l₁ l₂ : List ℕ}
    (h₁ : l₁.length = signature.Arity o₁) (h₂ : l₂.length = signature.Arity o₂)
    (hl₁ : ∀ i ∈ l₁, i < N + K) (hl₂ : ∀ i ∈ l₂, i < N + K) :
    Program.IsCodeFrom signature N K [(o₁, l₁), (o₂, l₂)] :=
  ⟨⟨h₁, hl₁⟩, ⟨h₂, fun i hi => (hl₂ i hi).trans_le (by omega)⟩, trivial⟩

/-- **The translation keeps well-formedness**: the gates of a De Morgan gate list reading the
first `n + k` wires become gates reading the first `2 n + 1 + 2 k` wires. -/
theorem isCodeFrom_dualCode {n : ℕ} :
    ∀ {k : ℕ} {gates : List (Boolean.Op × List ℕ)},
      Program.IsCodeFrom Boolean.signature n k gates →
        Program.IsCodeFrom signature (2 * n + 1) (2 * k) (dualCode gates)
  | _, [], _ => trivial
  | k, g :: gates, ⟨⟨hlen, hlt⟩, hrest⟩ => by
    rw [show dualCode (g :: gates) = dualGates g ++ dualCode gates from rfl,
      Program.isCodeFrom_append, length_dualGates]
    refine ⟨?_, by simpa [Nat.mul_add] using isCodeFrom_dualCode hrest⟩
    rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hlt
    · exact isCodeFrom_pair rfl rfl (by simp) (by simp)
    all_goals
      have h₀ := getD_lt_of_isCode (j := 0) (by omega) hlt
      try have h₁ := getD_lt_of_isCode (j := 1) (by omega) hlt
      refine isCodeFrom_pair rfl rfl ?_ ?_ <;>
        simp only [railWire, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] <;>
        omega

/-- Evaluating two gates, the second reading only wires computed before the first. -/
private theorem evalCode_pair {σ : Signature} {U : Type*} (I : Interpretation σ U)
    (d : U) (vs : List U)
    (g₁ g₂ : σ.Op × List ℕ) (h₂ : ∀ i ∈ g₂.2, i < vs.length) :
    evalCode I d vs [g₁, g₂] = vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d),
      I g₂.1 fun a => g₂.2[a.val]?.elim d (vs.getD · d)] := by
  rw [show [g₁, g₂] = [g₁] ++ [g₂] from rfl, evalCode_append_singleton,
    show [g₁] = [] ++ [g₁] from rfl, evalCode_append_singleton, evalCode_nil,
    show (fun a : Fin (σ.Arity g₂.1) => g₂.2[a.val]?.elim d
        ((vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d)]).getD · d)) =
      fun a => g₂.2[a.val]?.elim d (vs.getD · d) from funext fun a => by
        rcases ha : g₂.2[a.val]? with _ | i
        · rfl
        · exact List.getD_append _ _ _ _ (h₂ i (List.mem_of_getElem? ha))]
  simp

private theorem evalCode_dualCode_of_rail {U : Type*}
    (I : Interpretation signature U) (IB : Interpretation Boolean.signature U)
    (d c₀ : U) (pos neg : U → U)
    (hconst : ∀ b : Bool,
      [I (.const b) Fin.elim0, I (.const (!b)) Fin.elim0] =
        [pos (IB (.const b) Fin.elim0), neg (IB (.const b) Fin.elim0)])
    (hnot : ∀ v : U,
      [I .or ![neg v, neg v], I .or ![pos v, pos v]] = [pos (IB .not ![v]), neg (IB .not ![v])])
    (hand : ∀ v w : U,
      [I .and ![pos v, pos w], I .or ![neg v, neg w]] =
        [pos (IB .and ![v, w]), neg (IB .and ![v, w])])
    (hor : ∀ v w : U,
      [I .or ![pos v, pos w], I .and ![neg v, neg w]] =
        [pos (IB .or ![v, w]), neg (IB .or ![v, w])])
    (x : List U) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature x.length 0 gates) :
    evalCode I d (c₀ :: x.flatMap fun v => [pos v, neg v]) (dualCode gates) =
      c₀ :: (evalCode IB d x gates).flatMap fun v => [pos v, neg v] := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at h
    obtain ⟨hgates, ⟨⟨hlen, hlt⟩, -⟩⟩ := h
    rw [dualCode_append, evalCode_append, ih hgates, evalCode_append_singleton,
      show dualCode [g] = dualGates g by simp [dualCode]]
    set vs := evalCode IB d x gates
    have hlt' : ∀ i ∈ g.2, i < vs.length := fun i hi =>
      (show i < x.length + gates.length by simpa only [Nat.zero_add] using hlt i hi).trans_eq
        (length_evalCode IB d x gates).symm
    have hlen' : (c₀ :: vs.flatMap fun v => [pos v, neg v]).length = 2 * vs.length + 1 := by
      simp [List.length_flatMap, Nat.mul_comm]
    have hget2 (w : List U) (u v : ℕ) :
        (fun j : Fin 2 => [u, v][j.val]?.elim d (w.getD · d)) = ![w.getD u d, w.getD v d] :=
      funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rcases g with ⟨op, args⟩
    cases op with
    | const b =>
      obtain rfl := List.length_eq_zero_iff.1 hlen
      rw [dualGates, evalCode_pair _ _ _ _ _ (by simp)]
      simpa [Subsingleton.elim _ Fin.elim0] using hconst b
    | not =>
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      have ha_lt : a < vs.length := hlt' a (List.mem_singleton_self a)
      have ha := getD_flatMap_pair pos neg d vs ha_lt
      rw [dualGates, List.getD_cons_zero,
        evalCode_pair _ _ _ _ _ (by rw [hlen']; simp [railWire]; omega),
        show (fun j : Fin 1 => [a][j.val]?.elim d (vs.getD · d)) = ![vs.getD a d] from
          funext fun | ⟨0, _⟩ => rfl, hget2, hget2]
      simpa only [railWire, ↓reduceIte, Bool.false_eq_true, List.getD_cons_succ, ha.1, ha.2,
        List.flatMap_append, List.flatMap_singleton, List.cons_append, List.append_assoc] using
        congrArg (fun l => c₀ :: (vs.flatMap fun v => [pos v, neg v]) ++ l) (hnot (vs.getD a d))
    | and | or =>
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha_lt : a < vs.length := hlt' a (by simp)
      have hb_lt : b < vs.length := hlt' b (by simp)
      have ha := getD_flatMap_pair pos neg d vs ha_lt
      have hb := getD_flatMap_pair pos neg d vs hb_lt
      rw [dualGates, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
        evalCode_pair _ _ _ _ _ (by rw [hlen']; simp [railWire]; omega), hget2, hget2, hget2]
      first
        | simpa only [railWire, ↓reduceIte, Bool.false_eq_true, List.getD_cons_succ,
            ha.1, ha.2, hb.1, hb.2, List.flatMap_append, List.flatMap_singleton,
            List.cons_append, List.append_assoc] using
            congrArg (fun l => c₀ :: (vs.flatMap fun v => [pos v, neg v]) ++ l)
              (hand (vs.getD a d) (vs.getD b d))
        | simpa only [railWire, ↓reduceIte, Bool.false_eq_true, List.getD_cons_succ,
            ha.1, ha.2, hb.1, hb.2, List.flatMap_append, List.flatMap_singleton,
            List.cons_append, List.append_assoc] using
            congrArg (fun l => c₀ :: (vs.flatMap fun v => [pos v, neg v]) ++ l)
              (hor (vs.getD a d) (vs.getD b d))

/-- **The translated gate list computes the dual-rail values**: on the dual-rail inputs, the
gates translating gate `j` carry the value of gate `j` and its negation. -/
theorem evalCode_dualCode (x : List Bool) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature x.length 0 gates) :
    evalCode interpretation false (railBits x) (dualCode gates) =
      railBits (evalCode Boolean.interpretation false x gates) :=
  evalCode_dualCode_of_rail interpretation Boolean.interpretation false true id (!·)
    (fun _ => by simp [interpretation, Boolean.interpretation])
    (fun _ => by simp [interpretation, Boolean.interpretation])
    (fun _ _ => by simp [interpretation, Boolean.interpretation])
    (fun _ _ => by simp [interpretation, Boolean.interpretation]) x h

/-! ### Circuits -/

section Circuit

variable {n m : ℕ}

/-- The dual-rail inputs of an input of a De Morgan circuit (`railBits`). -/
def railBitString (x : BitString n) : BitString (2 * n + 1) :=
  fun i => (railBits (List.ofFn x)).getD i false

/-- Listing the bits of `railBitString x` gives `railBits (List.ofFn x)`. -/
theorem ofFn_railBitString (x : BitString n) :
    List.ofFn (railBitString x) = railBits (List.ofFn x) :=
  List.ext_getElem (by simp) fun _ _ h₂ =>
    (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ h₂)

/-- The dual-rail code of a De Morgan circuit `c` is a valid monotone circuit code. -/
theorem isSome_ofCode_dualRail (c : Circuit Boolean.signature n m) :
    (Circuit.ofCode (2 * n + 1) m (dualCode c.code.1, c.code.2.map (railWire true)) :
      Option (Circuit signature (2 * n + 1) m)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_dualCode c.isCodeFrom_code, by simp [Circuit.code], fun i hi => ?_⟩
  simp only [Circuit.code, List.mem_map, List.mem_ofFn] at hi
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hi
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  simp only [length_dualCode, railWire, ↓reduceIte]
  omega

/-- **The dual-rail translation of a De Morgan circuit**: a monotone circuit on the `2 n + 1`
dual-rail inputs with two gates for every gate. -/
def dualRail (c : Circuit Boolean.signature n m) : Circuit signature (2 * n + 1) m :=
  (Circuit.ofCode (2 * n + 1) m (dualCode c.code.1, c.code.2.map (railWire true))).get
    (isSome_ofCode_dualRail c)

/-- The code of `dualRail c` consists of `dualCode c.code.1` and the positive output rails. -/
theorem code_dualRail (c : Circuit Boolean.signature n m) :
    (dualRail c).code = (dualCode c.code.1, c.code.2.map (railWire true)) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- The dual-rail translation has twice the size. -/
theorem size_dualRail (c : Circuit Boolean.signature n m) : (dualRail c).size = 2 * c.size := by
  rw [← Circuit.length_code_fst, code_dualRail, length_dualCode, Circuit.length_code_fst]

/-- The dual-rail translation has exactly one AND gate per original binary AND or OR gate.
Negations become idempotent OR gates and therefore have no AND cost. -/
theorem cost_dualRail (c : Circuit Boolean.signature n m) :
    (dualRail c).program.cost andCost = c.program.cost Boolean.binaryCost := by
  have h := congrArg (fun code => (code.1.map fun g => andCost g.1).sum) (code_dualRail c)
  rw [sum_andCost_dualCode] at h
  simpa only [Circuit.code, Program.code_eq_ofFn_lines, List.map_ofFn, Function.comp_apply,
    Line.code_fst, List.sum_ofFn, ← Program.cost_eq_sum] using h

private theorem toNat_outputs_dualRail (c : Circuit Boolean.signature n m) (j : Fin m) :
    ((dualRail c).outputs j).toNat = railWire true (c.outputs j).toNat := by
  simpa [Circuit.code] using congrArg (fun code => code.2[j.val]?) (code_dualRail c)

/-- **The dual-rail translation computes the same function** on the dual-rail inputs. -/
theorem eval_dualRail (c : Circuit Boolean.signature n m) (x : BitString n) (j : Fin m) :
    (dualRail c).eval interpretation (railBitString x) j = c.eval Boolean.interpretation x j := by
  rw [Circuit.eval_eq_getD _ _ false, Circuit.eval_eq_getD _ _ false, code_dualRail,
    toNat_outputs_dualRail, ofFn_railBitString,
    evalCode_dualCode _ (by simpa using c.isCodeFrom_code)]
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  exact getD_railBits_true _ (by simp only [length_evalCode, List.length_ofFn]; omega)

private def railDepths (ds : List ℕ) : List ℕ :=
  0 :: ds.flatMap fun d => [d, d]

private theorem railDepths_replicate_zero (n : ℕ) :
    railDepths (List.replicate n 0) = List.replicate (2 * n + 1) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    simpa [railDepths, List.replicate_succ, hstep] using congrArg (0 :: 0 :: ·) ih

private theorem evalCode_depth_dualCode (ds : List ℕ) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature ds.length 0 gates) :
    evalCode (depthInterpretation (σ := signature) fun _ => 1) 0
      (railDepths ds) (dualCode gates) =
    railDepths (evalCode (depthInterpretation (σ := Boolean.signature) fun _ => 1) 0 ds gates) :=
  evalCode_dualCode_of_rail _ _ 0 0 id id
    (fun _ => by simp [depthInterpretation])
    (fun _ => by simp [depthInterpretation, Fin.foldl_succ])
    (fun _ _ => by simp [depthInterpretation, Fin.foldl_succ])
    (fun _ _ => by simp [depthInterpretation, Fin.foldl_succ]) ds h

/-- **The dual-rail translation preserves circuit depth**: every gate translates to two parallel
monotone gates reading the positive and negative rails of its original arguments, so every output
wire—and hence the circuit—has the exact same depth as in `c`. -/
theorem depth_dualRail (c : Circuit Boolean.signature n m) :
    (dualRail c).depth = c.depth := by
  rw [← Circuit.depthWith_one, ← Circuit.depthWith_one,
    Circuit.depthWith_eq_sup, Circuit.depthWith_eq_sup]
  refine Finset.sup_congr rfl fun j _ => ?_
  change (dualRail c).program.wireDepthsWith (fun _ => 1) ((dualRail c).outputs j) =
    c.program.wireDepthsWith (fun _ => 1) (c.outputs j)
  rw [← (dualRail c).getD_evalCode_depthInterpretation (fun _ => 1) j,
    code_dualRail, ← railDepths_replicate_zero n,
    evalCode_depth_dualCode _ (by simpa only [List.length_replicate] using c.isCodeFrom_code),
    toNat_outputs_dualRail]
  simp only [railDepths, railWire, ↓reduceIte, List.getD_cons_succ]
  exact ((getD_flatMap_pair id id 0 _ (by
      rw [length_evalCode, List.length_replicate]
      exact c.toNat_outputs_lt j)).1).trans
    (c.getD_evalCode_depthInterpretation (fun _ => 1) j)

end Circuit

end Cslib.Circuits.Monotone
