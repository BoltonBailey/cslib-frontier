/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.AnfPoly
public import CslibFrontier.Languages.Digital.Fault
import Mathlib.Data.List.GetD

/-!
# Symbolic evaluation of netlist cones in algebraic normal form

A Boolean function in **algebraic normal form** (ANF) is a sum over `GF(2)` of monomials, each
monomial a product of variables. Here the variables are numbers, a monomial
(`Cslib.Digital.Anf.Mono`) is a list of variables and a polynomial (`Cslib.Digital.Anf.Poly`) a
list of monomials; the value of a polynomial under an assignment `ρ : ℕ → Bool` is
`Cslib.Digital.Anf.Poly.eval`. The operations `Cslib.Digital.Anf.pxor`, `Cslib.Digital.Anf.pmul`
and `Cslib.Digital.Anf.pnot` keep a polynomial whose monomials are strictly increasing lists,
in strictly increasing lexicographic order, in that normal form, so that two such polynomials
of the same function are equal lists and a kernel reduction can compare them; the soundness
lemmas (`Cslib.Digital.Anf.eval_pxor`, `Cslib.Digital.Anf.eval_pmul`) do not depend on the normal
form. `Cslib.Digital.Anf.subst` substitutes polynomials for variables
(`Cslib.Digital.Anf.eval_subst`). These are in `CslibFrontier.Languages.Digital.AnfPoly`.

**Cones of a netlist** (`Cslib.Digital.Netlist.passA`). One pass over the gates of a netlist
computes, for the gates marked by an action list, a polynomial whose variables are signal
numbers: an operand that is a gate already passed and stored gives its polynomial, the previous
gate gives its polynomial directly, and any other operand is a variable, unless the tree the pass
starts from holds a polynomial for it (a constant for a control signal of a known value, or a
known function of other signals). The values of the variables are the signals of one cycle,
possibly faulty (`Cslib.Digital.Netlist.faultySignals`), so a variable is always sound; a gate's
polynomial is sound when no fault touches the gates passed and the starting trees are sound
(`Cslib.Digital.Netlist.passA_sound`). Faults before the pass are allowed: they are in the values
of the variables. A **cut** gate's polynomial, with the cut gates before it substituted
(`Cslib.Digital.Anf.subst`), is stored apart, and the gates after it read it as a
variable: a cut keeps polynomials small where a gate-level expansion would not be, at the product
of two large intermediate polynomials that cancel later.

The polynomials are kept in a complete binary tree (`Cslib.Digital.Anf.VTree`) addressed by the
bits of the signal number; reading and writing are defined with the recursor, for kernel
reduction.

## Main results

* `Cslib.Digital.Anf.eval_pxor`, `Cslib.Digital.Anf.eval_pmul`, `Cslib.Digital.Anf.eval_subst`.
* `Cslib.Digital.Netlist.getD_faultySignals_gate`: a gate's value in one faulty cycle.
* `Cslib.Digital.Netlist.passA_sound`: the polynomials of a pass are the signals' values.
-/

@[expose] public section

namespace Cslib.Digital.Anf

/-! ### Complete binary trees of values -/

/-- **A complete binary tree of values**, addressed least significant bit first: the value at
address `a` of `node t₀ t₁` is in `t₀` if `a` is even and in `t₁` if it is odd, at address
`a / 2`. -/
inductive VTree (α : Type*) where
  /-- A value. -/
  | leaf (v : α)
  /-- The even and the odd addresses. -/
  | node (t₀ t₁ : VTree α)

namespace VTree

variable {α : Type*}

/-- The value at address `a`. -/
noncomputable def get (t : VTree α) : ℕ → α :=
  VTree.rec (motive := fun _ => ℕ → α) (fun v _ => v)
    (fun _ _ g₀ g₁ a => cond (Nat.beq (a &&& 1) 0) (g₀ (a >>> 1)) (g₁ (a >>> 1))) t

/-- The tree with the value `v` at address `a`. -/
noncomputable def set (t : VTree α) : ℕ → α → VTree α :=
  VTree.rec (motive := fun _ => ℕ → α → VTree α) (fun _ _ v => leaf v)
    (fun t₀ t₁ s₀ s₁ a v =>
      cond (Nat.beq (a &&& 1) 0) (node (s₀ (a >>> 1) v) t₁) (node t₀ (s₁ (a >>> 1) v))) t

/-- The complete tree of depth `d` holding `v` everywhere. -/
def full (v : α) : ℕ → VTree α
  | 0 => leaf v
  | d + 1 => node (full v d) (full v d)

/-- The tree is complete of depth `d`. -/
def Complete : ℕ → VTree α → Prop
  | 0, leaf _ => True
  | d + 1, node t₀ t₁ => Complete d t₀ ∧ Complete d t₁
  | _, _ => False

@[simp] theorem get_leaf (v : α) (a : ℕ) : (leaf v).get a = v := rfl

@[simp] theorem set_leaf (w : α) (a : ℕ) (v : α) : (leaf w).set a v = leaf v := rfl

theorem get_node (t₀ t₁ : VTree α) (a : ℕ) :
    (node t₀ t₁).get a = if a % 2 = 0 then t₀.get (a / 2) else t₁.get (a / 2) := by
  change cond (Nat.beq (a &&& 1) 0) (t₀.get (a >>> 1)) (t₁.get (a >>> 1)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_one]
  by_cases h : a % 2 = 0 <;> simp [h]

theorem set_node (t₀ t₁ : VTree α) (a : ℕ) (v : α) :
    (node t₀ t₁).set a v =
      if a % 2 = 0 then node (t₀.set (a / 2) v) t₁ else node t₀ (t₁.set (a / 2) v) := by
  change cond (Nat.beq (a &&& 1) 0) (node (t₀.set (a >>> 1) v) t₁)
    (node t₀ (t₁.set (a >>> 1) v)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_one]
  by_cases h : a % 2 = 0 <;> simp [h]

theorem get_full (v : α) : ∀ (d a : ℕ), (full v d).get a = v
  | 0, _ => rfl
  | d + 1, a => by rw [full, get_node]; split_ifs <;> exact get_full v d _

theorem complete_full (v : α) : ∀ d, Complete d (full v d)
  | 0 => trivial
  | d + 1 => ⟨complete_full v d, complete_full v d⟩

theorem complete_set : ∀ (d : ℕ) (t : VTree α) (a : ℕ) (v : α), Complete d t →
    Complete d (t.set a v)
  | 0, leaf _, _, _, _ => trivial
  | d + 1, node t₀ t₁, a, v, ⟨h₀, h₁⟩ => by
    rw [set_node]
    split_ifs
    · exact ⟨complete_set d t₀ _ _ h₀, h₁⟩
    · exact ⟨h₀, complete_set d t₁ _ _ h₁⟩

/-- **Reading after writing**, at addresses below `2 ^ d` of a complete tree of depth `d`. -/
theorem get_set : ∀ (d : ℕ) (t : VTree α) (a b : ℕ) (v : α), Complete d t → a < 2 ^ d →
    b < 2 ^ d → (t.set a v).get b = if a = b then v else t.get b
  | 0, leaf _, a, b, v, _, ha, hb => by
    have : a = b := by simp at ha hb; omega
    simp [this]
  | d + 1, node t₀ t₁, a, b, v, ⟨h₀, h₁⟩, ha, hb => by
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

end VTree

/-- The polynomial stored at `v` in a tree of depth `d`, or the variable `v`. -/
noncomputable def lookupP (d : ℕ) (T : VTree (Option Poly)) (v : ℕ) : Poly :=
  cond (Nat.blt v (2 ^ d)) ((T.get v).getD (var v)) (var v)

/-- A tree of depth `d` **holds sound polynomials** for the assignment `ρ`. -/
def Sound (d : ℕ) (ρ : ℕ → Bool) (T : VTree (Option Poly)) : Prop :=
  VTree.Complete d T ∧ ∀ v < 2 ^ d, ∀ p, T.get v = some p → Poly.eval ρ p = ρ v

theorem sound_full (d : ℕ) (ρ : ℕ → Bool) : Sound d ρ (VTree.full none d) :=
  ⟨VTree.complete_full _ d, fun v _ p h => by simp [VTree.get_full] at h⟩

theorem Sound.set {d : ℕ} {ρ : ℕ → Bool} {T : VTree (Option Poly)} (h : Sound d ρ T) {w : ℕ}
    (hw : w < 2 ^ d) {p : Poly} (hp : Poly.eval ρ p = ρ w) : Sound d ρ (T.set w (some p)) := by
  refine ⟨VTree.complete_set d T w _ h.1, fun v hv q hq => ?_⟩
  rw [VTree.get_set d T w v _ h.1 hw hv] at hq
  split_ifs at hq with hwv
  · cases hq; rw [← hwv]; exact hp
  · exact h.2 v hv q hq

theorem eval_lookupP {d : ℕ} {ρ : ℕ → Bool} {T : VTree (Option Poly)} (h : Sound d ρ T) (v : ℕ) :
    Poly.eval ρ (lookupP d T v) = ρ v := by
  unfold lookupP
  cases hb : Nat.blt v (2 ^ d)
  · simp
  · have hv : v < 2 ^ d := (by simpa [Nat.blt_eq] using hb)
    simp only [Bool.cond_true]
    rcases hg : T.get v with _ | p
    · simp
    · exact h.2 v hv p hg

end Cslib.Digital.Anf

namespace Cslib.Digital.Netlist

open Cslib.Circuits Cslib.Digital.Anf

/-! ### One gate's value -/

/-- **The value of a gate** in one faulty cycle: the gate's operation on the values of its
operands, which are earlier signals, passed through the fault map `m` of the gate. -/
theorem getD_faultySignals_gate (N : Netlist) (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) {j : ℕ} {g : Op × List ℕ} (hg : N.gates[j]? = some g)
    (hargs : ∀ a ∈ g.2, a < N.inputs + N.regs + j) :
    (N.faultySignals m u x).getD (N.inputs + N.regs + j) false =
      m (N.inputs + N.regs + j)
        (interpretation g.1
          (fun a => g.2[a.val]?.elim false ((N.faultySignals m u x).getD · false))) := by
  have hj : j < N.gates.length := (List.getElem?_eq_some_iff.1 hg).1
  have hdrop : N.gates.drop j = g :: N.gates.drop (j + 1) := by
    rw [← List.getElem_cons_drop hj, (List.getElem?_eq_some_iff.1 hg).2]
  have hsplit : N.gates = N.gates.take j ++ g :: N.gates.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j N.gates, hdrop]
  set E' := (N.gates.take j).foldl (faultyGate m)
    (List.ofFn (fun i => m i (u i)) ++ List.ofFn fun i => m (N.inputs + i) (x i)) with hE'
  have hlen : E'.length = N.inputs + N.regs + j := by
    rw [hE', length_foldl_faultyGate, List.length_take]; simp; omega
  have hsig : N.faultySignals m u x =
      (N.gates.drop (j + 1)).foldl (faultyGate m) (faultyGate m E' g) := by
    unfold faultySignals
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
    rfl
  have hlen' : (faultyGate m E' g).length = N.inputs + N.regs + j + 1 := by
    simp [faultyGate, hlen]
  have hE : ∀ a < E'.length, (N.faultySignals m u x).getD a false = E'.getD a false := by
    intro a ha
    rw [hsig, getD_foldl_faultyGate_of_lt m _ _ (by omega), faultyGate,
      List.getD_append _ _ _ _ ha]
  have hval : (N.faultySignals m u x).getD (N.inputs + N.regs + j) false =
      m (N.inputs + N.regs + j)
        (interpretation g.1 (fun a => g.2[a.val]?.elim false (E'.getD · false))) := by
    rw [hsig, getD_foldl_faultyGate_of_lt m _ _ (by omega), faultyGate,
      List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  rw [hval]
  congr 2
  funext a
  rcases ha : g.2[a.val]? with _ | w
  · rfl
  · simp only [Option.elim]
    rw [hE w (by rw [hlen]; exact hargs w (List.mem_of_getElem? ha))]

/-! ### The pass -/

/-- An operand of the gate numbered `n`: the previous gate's polynomial `prev` for signal
`n - 1`, otherwise the stored polynomial or the variable. -/
noncomputable def opndA (d n : ℕ) (prev : Poly) (T : VTree (Option Poly)) (w : ℕ) : Poly :=
  cond (Nat.beq (w + 1) n) prev (lookupP d T w)

/-- A gate's polynomial from its operands' (none for a lookup table or a wrong arity). -/
def gateP : Op → List Poly → Option Poly
  | .not, [a] => some (pnot a)
  | .and, [a, b] => some (pmul a b)
  | .or, [a, b] => some (por a b)
  | .xor, [a, b] => some (pxor a b)
  | .xnor, [a, b] => some (pnot (pxor a b))
  | _, _ => none

/-- A gate's polynomial if its operands are earlier signals. -/
noncomputable def gateA (d n : ℕ) (prev : Poly) (T : VTree (Option Poly)) (g : Op × List ℕ) :
    Option Poly :=
  cond (g.2.all (Nat.blt · n)) (gateP g.1 (g.2.map (opndA d n prev T))) none

/-- **The pass** over the gates `gs`, the first being signal `n`, with one action per gate:
`0` skip, `1` evaluate and store in `T`, `2` evaluate for the next gate only, `3` cut: store
the polynomial, with the cuts before substituted, in `D`. `prev` is the polynomial of signal
`n - 1`. Defined with the recursor of lists, for kernel reduction. -/
noncomputable def passA (d : ℕ) (gs : List (Op × List ℕ)) :
    List ℕ → ℕ → Poly → VTree (Option Poly) → VTree (Option Poly) →
      VTree (Option Poly) × VTree (Option Poly) :=
  List.rec (motive := fun _ => List ℕ → ℕ → Poly → VTree (Option Poly) →
      VTree (Option Poly) → VTree (Option Poly) × VTree (Option Poly))
    (fun _ _ _ T D => (T, D))
    (fun g _ ih acts n prev T D =>
      cond (Nat.beq (acts.headD 0) 0) (ih acts.tail (n + 1) (lookupP d T n) T D)
        (match gateA d n prev T g with
          | none => ih acts.tail (n + 1) (lookupP d T n) T D
          | some p =>
            cond (Nat.beq (acts.headD 0) 3)
              (ih acts.tail (n + 1) (lookupP d T n) T (D.set n (some (subst (lookupP d D) p))))
              (cond (Nat.beq (acts.headD 0) 1) (ih acts.tail (n + 1) p (T.set n (some p)) D)
                (ih acts.tail (n + 1) p T D)))) gs

theorem eval_gateP (ρ : ℕ → Bool) (f : ℕ → Poly) {args : List ℕ}
    (hf : ∀ w ∈ args, Poly.eval ρ (f w) = ρ w) :
    ∀ (op : Op) (p : Poly), gateP op (args.map f) = some p →
      Poly.eval ρ p = interpretation op (fun a => args[a.val]?.elim false ρ) := by
  intro op p h
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩ <;> cases op <;>
    simp only [gateP, List.map_nil, List.map_cons, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;>
    simp_all [interpretation]

/-- **One gate's polynomial is sound**: when the gate's operands are earlier signals, the
polynomial `gateA` gives it has the gate's value in one cycle, if the fault map leaves the gate
unchanged, the tree `T` is sound and `prev` is the value of the signal before the gate. -/
theorem eval_gateA (N : Netlist) {d : ℕ} (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) {j : ℕ} {g : Op × List ℕ} (hg : N.gates[j]? = some g)
    (hm : m (N.inputs + N.regs + j) = id) {prev : Poly} {T : VTree (Option Poly)}
    (hT : Sound d (fun w => (N.faultySignals m u x).getD w false) T)
    (hprev : ∀ w, w + 1 = N.inputs + N.regs + j →
      Poly.eval (fun w => (N.faultySignals m u x).getD w false) prev =
        (N.faultySignals m u x).getD w false)
    {p : Poly} (hp : gateA d (N.inputs + N.regs + j) prev T g = some p) :
    Poly.eval (fun w => (N.faultySignals m u x).getD w false) p =
      (N.faultySignals m u x).getD (N.inputs + N.regs + j) false := by
  unfold gateA at hp
  cases hall : g.2.all (Nat.blt · (N.inputs + N.regs + j))
  · rw [hall, Bool.cond_false] at hp
    cases hp
  rw [hall, Bool.cond_true] at hp
  have hargs : ∀ a ∈ g.2, a < N.inputs + N.regs + j := fun a ha => by
    simpa [Nat.blt_eq] using List.all_eq_true.1 hall a ha
  have hop : ∀ w ∈ g.2, Poly.eval (fun w => (N.faultySignals m u x).getD w false)
      (opndA d (N.inputs + N.regs + j) prev T w) = (N.faultySignals m u x).getD w false := by
    intro w _
    unfold opndA
    cases hb : Nat.beq (w + 1) (N.inputs + N.regs + j)
    · exact eval_lookupP hT w
    · exact hprev w (Nat.eq_of_beq_eq_true hb)
  rw [eval_gateP _ _ hop g.1 p hp, getD_faultySignals_gate N m u x hg hargs, hm, id]

/-- **The pass is sound**: with the values of the signals of one cycle under the fault map `m`,
every stored polynomial (of a gate evaluated, and of a cut gate) has the value of its signal, if
`m` leaves the gates the pass evaluates unchanged, the trees start sound and `prev` is the value of
the signal before the first gate (when there is one). -/
theorem passA_sound (N : Netlist) {d : ℕ} (hd : N.signalCount ≤ 2 ^ d) (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) :
    ∀ (gs : List (Op × List ℕ)) (j : ℕ) (acts : List ℕ) (prev : Poly)
      (T D : VTree (Option Poly)), N.gates.drop j = gs →
      (∀ i < gs.length, acts.getD i 0 ≠ 0 → m (N.inputs + N.regs + j + i) = id) →
      Sound d (fun w => (N.faultySignals m u x).getD w false) T →
      Sound d (fun w => (N.faultySignals m u x).getD w false) D →
      (∀ w, w + 1 = N.inputs + N.regs + j →
        Poly.eval (fun w => (N.faultySignals m u x).getD w false) prev =
          (N.faultySignals m u x).getD w false) →
      Sound d (fun w => (N.faultySignals m u x).getD w false)
          (passA d gs acts (N.inputs + N.regs + j) prev T D).1 ∧
        Sound d (fun w => (N.faultySignals m u x).getD w false)
          (passA d gs acts (N.inputs + N.regs + j) prev T D).2 := by
  set ρ := fun w => (N.faultySignals m u x).getD w false with hρ
  intro gs
  induction gs with
  | nil =>
    intro j acts prev T D _ _ hT hD _
    exact ⟨hT, hD⟩
  | cons g gs ih =>
    intro j acts prev T D hdrop hF hT hD hprev
    have hg : N.gates[j]? = some g := by
      rw [← List.head?_drop, hdrop]
      rfl
    have hj : j < N.gates.length := (List.getElem?_eq_some_iff.1 hg).1
    have hn : N.inputs + N.regs + j < 2 ^ d := by
      unfold signalCount at hd
      omega
    have hrest : N.gates.drop (j + 1) = gs := by
      rw [← List.drop_drop, hdrop]
      rfl
    have hF' : ∀ i < gs.length, acts.tail.getD i 0 ≠ 0 →
        m (N.inputs + N.regs + (j + 1) + i) = id := fun i hi ha => by
      rw [show N.inputs + N.regs + (j + 1) + i = N.inputs + N.regs + j + (i + 1) by omega]
      refine hF (i + 1) (by rw [List.length_cons]; omega) ?_
      cases acts
      · exact ha
      · exact ha
    have ih' := fun prev T D => ih (j + 1) acts.tail prev T D hrest hF'
    rw [show N.inputs + N.regs + (j + 1) = N.inputs + N.regs + j + 1 by omega] at ih'
    have hnext : ∀ p, Poly.eval ρ p = ρ (N.inputs + N.regs + j) →
        ∀ w, w + 1 = N.inputs + N.regs + j + 1 →
          Poly.eval ρ p = (N.faultySignals m u x).getD w false := by
      intro p hp w hw
      rw [hp, show w = N.inputs + N.regs + j by omega]
    have hlook := hnext _ (eval_lookupP hT (N.inputs + N.regs + j))
    change Sound d ρ (passA d (g :: gs) acts _ prev T D).1 ∧
      Sound d ρ (passA d (g :: gs) acts _ prev T D).2
    unfold passA
    simp only
    cases ha : Nat.beq (acts.headD 0) 0
    · simp only [Bool.cond_false]
      rcases hga : gateA d (N.inputs + N.regs + j) prev T g with _ | p
      · exact ih' _ T D hT hD hlook
      · have h0 : acts.getD 0 0 ≠ 0 := by
          rw [show acts.getD 0 0 = acts.headD 0 by cases acts <;> rfl]
          exact Nat.ne_of_beq_eq_false ha
        have hp : Poly.eval ρ p = ρ (N.inputs + N.regs + j) :=
          eval_gateA N m u x hg (hF 0 (by simp) h0) hT hprev hga
        simp only
        cases Nat.beq (acts.headD 0) 3
        · simp only [Bool.cond_false]
          cases Nat.beq (acts.headD 0) 1
          · exact ih' _ T D hT hD (hnext p hp)
          · exact ih' _ _ D (hT.set hn hp) hD (hnext p hp)
        · simp only [Bool.cond_true]
          refine ih' _ T _ hT (hD.set hn ?_) hlook
          rw [eval_subst, ← hp]
          congr 1
          funext v
          exact eval_lookupP hD v
    · exact ih' _ T D hT hD hlook

/-! ### Example -/

/-- A small netlist with inputs `a, b, c` (signals `0, 1, 2`) and the gates
`a ⊕ b` (signal `3`), `(a ⊕ b) c` (signal `4`) and `(a ⊕ b) c ⊕ a` (signal `5`): the pass
computes the polynomial `a + a c + b c` for signal `5`. -/
private example :
    (passA 3 [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])] [1, 1, 1] 3 (Anf.var 2)
      (VTree.full none 3) (VTree.full none 3)).1.get 5 = some [[0], [0, 2], [1, 2]] := by
  decide +kernel

/-- **A client of the pass**: in every cycle in which no fault touches the gates, signal `5` of
the netlist above is `a + a c + b c`, whatever faults hit its inputs. -/
private example (m : ℕ → Bool → Bool) (hm : ∀ i, 3 ≤ i → m i = id)
    (u : BitString 3) (x : BitString 0) :
    Poly.eval (fun w =>
      ((Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]).faultySignals
        m u x).getD w false) [[0], [0, 2], [1, 2]] =
      ((Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]).faultySignals
        m u x).getD 5 false := by
  have h := (passA_sound (Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])])
    (d := 3) (by decide) m u x _ 0 [1, 1, 1] (Anf.var 2) (VTree.full none 3) (VTree.full none 3)
    rfl (fun i _ _ => hm _ (by simp [Netlist.regs])) (sound_full _ _) (sound_full _ _)
    (fun w hw => by
      change w + 1 = 3 + 0 + 0 at hw
      obtain rfl : w = 2 := by omega
      exact eval_var _ _)).1
  exact h.2 5 (by norm_num) _ (by decide +kernel)

end Cslib.Digital.Netlist
