/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time stack machines

A stack machine state is a command stack paired with a value stack, and one step rewrites the
state. `StackBounds` bounds both stack depths and every entry. A step bound reduces to the
command on top (`StackBounds.step`); `StackBounds.pushCmds`, `StackBounds.applyTop`,
`StackBounds.unVal` and `StackBounds.binVal` handle the usual kinds of step. Running blocks of
commands that each append to the list on top of the value stack appends their concatenation
(`stackRun_flatMap`).

If every step raises the depth bounds and the entry bounds by polynomial amounts, then a run of a
unary number of steps, read off at the top of the value stack, is polynomial-time
(`boundedStackRun_polyTime`). `stackRun_polyTime` specializes this to runs of three steps per
token over a token list, starting from one command. A step whose commands form a sum is
polynomial-time if each kind of command is handled in polynomial time (`sumStackStep_polyTime`).

Main's explicit-stack evaluator `Cslib.Algorithms.StackRecursion.Scheme` bounds a run through a
derivation of its root (`Cslib.Algorithms.StackRecursion.Scheme.certificate_le`). The runs here must
be polynomial-time on every input, including token lists that encode no tree, so
`boundedStackRun_polyTime` instead bounds the clocked run by a one-step invariant.

## Main definitions

* `Turing.MultiTapeTM.encStackPair`: the encoding of a `(commands, values)` state.
* `Turing.MultiTapeTM.StackBounds`: depth and entry bounds of a state.

## Main results

* `Turing.MultiTapeTM.StackBounds.step`: a one-step bound from the command on top.
* `Turing.MultiTapeTM.StackBounds.val_headD_iterate`: the bound on the top value after `k` steps.
* `Turing.MultiTapeTM.headD_iterate_of_run`: a run that halts with one value keeps it.
* `Turing.MultiTapeTM.stackRun_flatMap`: the step count of a run of command blocks.
* `Turing.MultiTapeTM.ComputableInPolyTime.boundedStackRun_polyTime`,
  `Turing.MultiTapeTM.ComputableInPolyTime.stackRun_polyTime`: bounded runs are polynomial-time.
* `Turing.MultiTapeTM.ComputableInPolyTime.sumStackStep_polyTime`: a step is polynomial-time if
  each kind of command on top is.
-/

public section

namespace Turing.MultiTapeTM

/-- Encoding of a `(commands, values)` stack-machine state. -/
abbrev encStackPair {Cmd Val : Type*} (encCmd : Cmd ↪ List Bool) (encVal : Val ↪ List Bool) :
    List Cmd × List Val ↪ List Bool :=
  encProd (encList encCmd) (encList encVal)

/-- A state has at most `C` commands and `V` values, every command satisfies `cmd` and every
value satisfies `val`. -/
abbrev StackBounds {Cmd Val : Type*} (C V : ℕ) (cmd : Cmd → Prop) (val : Val → Prop)
    (st : List Cmd × List Val) : Prop :=
  st.1.length ≤ C ∧ st.2.length ≤ V ∧ (∀ c ∈ st.1, cmd c) ∧ (∀ v ∈ st.2, val v)

namespace StackBounds

/-- To bound one step it suffices to handle the command on top. The remaining commands and values
already satisfy the enlarged bounds, including after a pop or a push of one admissible value. The
empty command stack is stationary. -/
theorem step {Cmd Val : Type*} {C V C' : ℕ} {cmd cmd' : Cmd → Prop} {val val' : Val → Prop}
    {st : List Cmd × List Val} {step : List Cmd × List Val → List Cmd × List Val}
    (h : StackBounds C V cmd val st) (room : C ≤ C')
    (hc : ∀ c, cmd c → cmd' c) (hv : ∀ v, val v → val' v)
    (idle : ∀ vs, step ([], vs) = ([], vs))
    (run : ∀ c (rest : List Cmd) (vs : List Val), cmd c → rest.length + 1 ≤ C → vs.length ≤ V →
      (∀ d ∈ rest, cmd' d) → (∀ v ∈ vs, val v) → (∀ v ∈ vs, val' v) →
      StackBounds C' (V + 1) cmd' val' (rest, vs) →
      (∀ v, val' v → StackBounds C' (V + 1) cmd' val' (rest, v :: vs)) →
      StackBounds C' (V + 1) cmd' val' (step (c :: rest, vs))) :
    StackBounds C' (V + 1) cmd' val' (step st) := by
  rcases st with ⟨cs, vs⟩
  obtain ⟨hC, hV, hcs, hvs⟩ := h
  have hvs' : ∀ v ∈ vs, val' v := fun v h => hv v (hvs v h)
  cases cs with
  | nil =>
    rw [idle]
    exact ⟨Nat.zero_le _, hV.trans (Nat.le_succ _), by simp, hvs'⟩
  | cons c rest =>
    obtain ⟨hcmd, htail⟩ := List.forall_mem_cons.mp hcs
    have hrest : ∀ d ∈ rest, cmd' d := fun d h => hc d (htail d h)
    have hlen := (Nat.le_succ rest.length).trans (hC.trans room)
    refine run c rest vs hcmd hC hV hrest hvs hvs' ?_ ?_
    · exact ⟨hlen, hV.trans (Nat.le_succ _), hrest, hvs'⟩
    · exact fun v h => ⟨hlen, Nat.succ_le_succ hV, hrest, List.forall_mem_cons.mpr ⟨h, hvs'⟩⟩

/-- Pushing admissible commands onto `rest` keeps the value stack. -/
theorem pushCmds {Cmd Val : Type*} {C C' V : ℕ} {cmd' : Cmd → Prop} {val' : Val → Prop}
    {cmds rest : List Cmd} {vs : List Val}
    (hC : rest.length + 1 ≤ C) (hroom : C + cmds.length ≤ C' + 1) (hV : vs.length ≤ V)
    (hcmds : ∀ c ∈ cmds, cmd' c) (hrest : ∀ d ∈ rest, cmd' d) (hvs' : ∀ v ∈ vs, val' v) :
    StackBounds C' (V + 1) cmd' val' (cmds ++ rest, vs) :=
  ⟨by rw [List.length_append]; omega, hV.trans (Nat.le_succ _),
    List.forall_mem_append.mpr ⟨hcmds, hrest⟩, hvs'⟩

/-- Popping the top value `v`, if any, and pushing the command `mk v` onto `rest`. -/
theorem applyTop {Cmd Val : Type*} {C C' V : ℕ} {cmd' : Cmd → Prop}
    {val val' : Val → Prop} {rest : List Cmd} {vs : List Val} (mk : Val → Cmd)
    (step : List Val → List Cmd × List Val)
    (hC : rest.length + 1 ≤ C) (hroom : C ≤ C') (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, cmd' d) (hvs : ∀ v ∈ vs, val v) (hvs' : ∀ v ∈ vs, val' v)
    (hmk : ∀ v, val v → cmd' (mk v))
    (hstep : ∀ l, step l = List.casesOn l (rest, []) fun v l' => (mk v :: rest, l') :=
      by rintro (_ | _) <;> rfl) :
    StackBounds C' (V + 1) cmd' val' (step vs) := by
  rw [hstep]
  cases vs with
  | nil => exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  | cons v vs' =>
    rw [List.length_cons] at hV
    exact ⟨by dsimp only; simp only [List.length_cons]; omega, by dsimp only; omega,
      List.forall_mem_cons.mpr ⟨hmk v (hvs v List.mem_cons_self), hrest⟩,
      (List.forall_mem_cons.mp hvs').2⟩

/-- Applying `f` to the top value, if any. With no value the step only pops the command. -/
theorem unVal {Cmd Val : Type*} {C C' V : ℕ} {cmd' : Cmd → Prop}
    {val val' : Val → Prop} {rest : List Cmd} {vs : List Val} (f : Val → Val)
    (step : List Val → List Cmd × List Val)
    (hC : rest.length + 1 ≤ C) (hroom : C ≤ C') (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, cmd' d) (hvs : ∀ v ∈ vs, val v) (hvs' : ∀ v ∈ vs, val' v)
    (hf : ∀ v, val v → val' (f v))
    (hstep : ∀ l, step l = List.casesOn l (rest, []) fun v l' => (rest, f v :: l') :=
      by rintro (_ | _) <;> rfl) :
    StackBounds C' (V + 1) cmd' val' (step vs) := by
  rw [hstep]
  cases vs with
  | nil => exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  | cons v vs' =>
    rw [List.length_cons] at hV
    exact ⟨by dsimp only; omega, by dsimp only; simp only [List.length_cons]; omega, hrest,
      List.forall_mem_cons.mpr ⟨hf v (hvs v List.mem_cons_self), (List.forall_mem_cons.mp hvs').2⟩⟩

/-- Combining the top two values by `f`. With fewer than two values the step only pops the
command. -/
theorem binVal {Cmd Val : Type*} {C C' V : ℕ} {cmd' : Cmd → Prop}
    {val val' : Val → Prop} {rest : List Cmd} {vs : List Val} (f : Val → Val → Val)
    (step : List Val → List Cmd × List Val)
    (hC : rest.length + 1 ≤ C) (hroom : C ≤ C') (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, cmd' d) (hvs : ∀ v ∈ vs, val v) (hvs' : ∀ v ∈ vs, val' v)
    (hf : ∀ a b, val a → val b → val' (f a b))
    (hstep : ∀ l, step l = List.casesOn l (rest, []) (fun b l1 =>
      List.casesOn l1 (rest, [b]) fun a l' => (rest, f a b :: l')) :=
      by rintro (_ | ⟨_, _ | _⟩) <;> rfl) :
    StackBounds C' (V + 1) cmd' val' (step vs) := by
  rw [hstep]
  rcases vs with _ | ⟨b, _ | ⟨a, vs'⟩⟩
  · exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  · exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  · simp only [List.length_cons] at hV
    simp only [List.forall_mem_cons] at hvs hvs'
    exact ⟨by dsimp only; omega, by dsimp only; simp only [List.length_cons]; omega, hrest,
      List.forall_mem_cons.mpr ⟨hf a b hvs.2.1 hvs.1, hvs'.2.2⟩⟩

/-- Start from the single command `start` with bounds `p` and `b`. If each step raises the value
bound by `M`, the top value after `k` steps, or `fallback` if there is none, satisfies `val` at
`b + k * M`. -/
theorem val_headD_iterate {Cmd Val : Type*} (cmd : ℕ → ℕ → Cmd → Prop) (val : ℕ → Val → Prop)
    (step : List Cmd × List Val → List Cmd × List Val) (growth L M : ℕ)
    {start : Cmd} {p b : ℕ} (init : cmd p b start)
    (preserve : ∀ {C V P B st}, StackBounds C V (cmd P B) (val B) st →
      StackBounds (C + growth) (V + 1) (cmd (P + L) (B + M)) (val (B + M)) (step st))
    (k : ℕ) (fallback : Val) (hfb : ∀ B, val B fallback) :
    val (b + k * M) ((step^[k] ([start], [])).2.headD fallback) := by
  have hiter : StackBounds (1 + growth * k) k (cmd (p + k * L) (b + k * M))
      (val (b + k * M)) (step^[k] ([start], [])) := by
    induction k with
    | zero => simp [StackBounds, init]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simpa only [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc] using preserve ih
  cases hv : (step^[k] ([start], [])).2 with
  | nil => exact hfb _
  | cons v vs => exact hiter.2.2.2 v (by simp [hv])

end StackBounds

/-- A stack run that halts within `b` steps with one value leaves that value on top after any
`bound ≥ b` steps. -/
theorem headD_iterate_of_run {Cmd Val : Type*} (step : List Cmd × List Val → List Cmd × List Val)
    {start : Cmd} {res d : Val} {b bound : ℕ}
    (hrun : ∃ s ≤ b, step^[s] ([start], []) = ([], [res])) (hb : b ≤ bound)
    (hfix : step ([], [res]) = ([], [res])) :
    ((step^[bound] ([start], [])).2).headD d = res := by
  obtain ⟨s, hs, h⟩ := hrun
  rw [← Nat.sub_add_cancel (hs.trans hb), Function.iterate_add_apply, h,
    Function.iterate_fixed hfix]
  rfl

/-- Run the command blocks `mkCmd a`, for `a ∈ xs` in order, on a value stack with the list `acc` on
top. If each block appends `val a` to the top list within `cost` steps whenever the result has at
most `cap` entries, then the blocks append `xs.flatMap val` within `xs.length * cost` steps. -/
theorem stackRun_flatMap {Cmd α β : Type*}
    (step : List Cmd × List (List β) → List Cmd × List (List β)) (cap : ℕ)
    (xs : List α) (mkCmd : α → List Cmd) (val : α → List β) (cost : ℕ)
    (hstep : ∀ a ∈ xs, ∀ (cs : List Cmd) (acc : List β) (vs : List (List β)),
      (acc ++ val a).length ≤ cap →
      ∃ s ≤ cost, step^[s] (mkCmd a ++ cs, acc :: vs) = (cs, (acc ++ val a) :: vs))
    (cs : List Cmd) (acc : List β) (vs : List (List β))
    (hcap : (acc ++ xs.flatMap val).length ≤ cap) :
    ∃ s ≤ xs.length * cost,
      step^[s] (xs.flatMap mkCmd ++ cs, acc :: vs) = (cs, (acc ++ xs.flatMap val) :: vs) := by
  induction xs generalizing acc with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a tl ih =>
    rw [List.flatMap_cons, List.append_assoc]
    have hcap1 : (acc ++ val a).length ≤ cap := by
      simp only [List.length_append, List.flatMap_cons] at hcap ⊢
      omega
    obtain ⟨s1, hs1, hr1⟩ := hstep a List.mem_cons_self (tl.flatMap mkCmd ++ cs) acc vs hcap1
    obtain ⟨s2, hs2, hr2⟩ := ih (fun b hb => hstep b (List.mem_cons_of_mem a hb)) (acc ++ val a)
      (by simpa only [List.append_assoc, List.flatMap_cons] using hcap)
    refine ⟨s2 + s1, ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · rw [Function.iterate_add_apply, hr1, hr2, List.flatMap_cons, List.append_assoc]

/-- Bound the encoding of a state by the stack depths and the encoded widths of the entries. -/
theorem length_encStacks_le {Cmd Val : Type} (encCmd : Cmd ↪ List Bool)
    (encVal : Val ↪ List Bool) (st : List Cmd × List Val) {C V P B : ℕ}
    (hC : st.1.length ≤ C) (hV : st.2.length ≤ V)
    (hc : ∀ c ∈ st.1, (encCmd c).length ≤ P) (hv : ∀ v ∈ st.2, (encVal v).length ≤ B) :
    (encStackPair encCmd encVal st).length ≤
      2 * (C * (2 * P + 1)) + V * (2 * B + 1) + 1 := by
  have hcs := length_encList_le encCmd st.1 hc
  have hvs := length_encList_le encVal st.2 hv
  rw [length_encProd, Nat.add_right_comm _ 1]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (hcs.trans (Nat.mul_le_mul_right _ hC)))
      (hvs.trans (Nat.mul_le_mul_right _ hV))) 1

/-- The bound in `length_encStacks_le` is polynomial when the depths and widths are. -/
theorem polyBounded_encStacks {α : Type*} {size C V P B : α → ℕ}
    (hC : PolyBounded size C) (hV : PolyBounded size V)
    (hP : PolyBounded size P) (hB : PolyBounded size B) :
    PolyBounded size fun x => 2 * (C x * (2 * P x + 1)) + V x * (2 * B x + 1) + 1 := by
  growth_poly

namespace ComputableInPolyTime

/-- Run `steps q` steps from the single command `start q` and read the top value, or `fallback`.
This is polynomial-time if the step count is unary and each step raises the command depth bound
by `growth q` and the position and value bounds by `L q` and `M q`, all polynomial in the input.
Commands are encoded in length linear in both bounds, and values linear in the value bound with
coefficients `valWidth q` and `valOverhead q` polynomial in the input. -/
theorem boundedStackRun_polyTime {α Par Cmd Val : Type} {encIn : α ↪ List Bool}
    {encPar : Par ↪ List Bool} {encCmd : Cmd ↪ List Bool} {encVal : Val ↪ List Bool}
    {par : α → Par} {steps : α → ℕ} {start : α → Cmd}
    (step : Par → List Cmd × List Val → List Cmd × List Val)
    (hpar : ComputableInPolyTime par encIn encPar)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encCmd)
    (advance : ComputableInPolyTime (fun q : Par × List Cmd × List Val => step q.1 q.2)
      (encProd encPar (encStackPair encCmd encVal)) (encStackPair encCmd encVal))
    (cmd : α → ℕ → ℕ → Cmd → Prop) (val : α → ℕ → Val → Prop)
    (fallback : Val) (cmdWidth : ℕ) {growth valWidth valOverhead p b L M extra : α → ℕ}
    (hg : PolyBounded (fun q => (encIn q).length) growth)
    (hw : PolyBounded (fun q => (encIn q).length) valWidth)
    (ho : PolyBounded (fun q => (encIn q).length) valOverhead)
    (hp : PolyBounded (fun q => (encIn q).length) p)
    (hb : PolyBounded (fun q => (encIn q).length) b)
    (hL : PolyBounded (fun q => (encIn q).length) L)
    (hM : PolyBounded (fun q => (encIn q).length) M)
    (he : PolyBounded (fun q => (encIn q).length) extra)
    (init : ∀ q, cmd q (p q) (b q) (start q))
    (length : ∀ q {P B c}, cmd q P B c → (encCmd c).length ≤ 2 * P + cmdWidth * B + extra q)
    (valLength : ∀ q {B v}, val q B v → (encVal v).length ≤ valWidth q * B + valOverhead q)
    (preserve : ∀ q {C V P B st},
      StackBounds C V (cmd q P B) (val q B) st →
      StackBounds (C + growth q) (V + 1) (cmd q (P + L q) (B + M q))
        (val q (B + M q)) (step (par q) st)) :
    ComputableInPolyTime
      (fun q => (((step (par q))^[steps q] ([start q], [])).2).headD fallback)
      encIn encVal := by
  have hinit := (cons' hstart (const [])).prod (const (encOut := encList encVal) [])
  have hT := hsteps.polyBounded
  have hP := hp.add (hT.mul hL)
  have hB := hb.add (hT.mul hM)
  have hiter := (iterateWith_spec (step := step) hpar hsteps hinit advance
    (fun q s st =>
      let B := b q + s * M q
      StackBounds (1 + growth q * s) s (cmd q (p q + s * L q) B) (val q B) st)
    (fun q => by simp [StackBounds, init])
    (fun q s st _ hok => by
      simpa only [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc] using preserve q hok)
    (polyBounded_encStacks (.add (.const 1) (.mul hg hT)) hT
      (.add (.add (.mul (.const 2) hP) (.mul (.const cmdWidth) hB)) he)
      (.add (.mul hw hB) ho))
    (fun q s st hs hok => by
      have hpos := Nat.add_le_add_left (Nat.mul_le_mul_right (L q) hs) (p q)
      have hval := Nat.add_le_add_left (Nat.mul_le_mul_right (M q) hs) (b q)
      have hC := hok.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (growth q) hs) 1)
      refine length_encStacks_le encCmd encVal st hC (hok.2.1.trans hs) ?_ ?_
      · intro c hc
        exact (length q (hok.2.2.1 c hc)).trans (Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left _ hpos) (Nat.mul_le_mul_left _ hval)) _)
      · intro v hv
        exact (valLength q (hok.2.2.2 v hv)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hval) _))).1
  exact (headD (encA := encVal) (encL := encList encVal) fallback).comp (snd' hiter)

/-- Runs of three steps per token over a token list, started from the command `eval pos j`, are
polynomial-time in the tokens, the unary start position `pos` and the binary input `j`. A step
raises the command depth bound by `growth`, the position bound by the padded token length `L`,
and the value bound by `cost L`. -/
theorem stackRun_polyTime {Tok Cmd Val : Type} (encTok : Tok ↪ List Bool)
    (encCmd : Cmd ↪ List Bool) (encVal : Val ↪ List Bool) (fallback : Val)
    (eval : ℕ → ℕ → Cmd) (step : List Tok → List Cmd × List Val → List Cmd × List Val)
    (cmd : ℕ → ℕ → Cmd → Prop) (val : ℕ → Val → Prop) (growth padding overhead : ℕ)
    (cost : ℕ → ℕ) (hcost : PolyBounded id cost)
    (init : ∀ p j : ℕ, cmd p j.size (eval p j))
    (cmdLength : ∀ {P B c}, cmd P B c → (encCmd c).length ≤ 2 * P + B + overhead)
    (valLength : ∀ {B v}, val B v → (encVal v).length ≤ B + 2)
    (preserve : ∀ toks {C V P B st}, StackBounds C V (cmd P B) (val B) st →
      let L := (encList encTok toks).length + padding
      let M := cost L
      StackBounds (C + growth) (V + 1) (cmd (P + L) (B + M)) (val (B + M)) (step toks st))
    (mk : ComputableInPolyTime (fun q : ℕ × ℕ => eval q.1 q.2) (encProd encUnary encNat) encCmd)
    (advance : ComputableInPolyTime (fun q : List Tok × List Cmd × List Val => step q.1 q.2)
      (encProd (encList encTok) (encStackPair encCmd encVal)) (encStackPair encCmd encVal)) :
    ComputableInPolyTime (fun q : (List Tok × ℕ) × ℕ =>
      (((step q.1.1)^[3 * q.1.1.length] ([eval q.1.2 q.2], [])).2).headD fallback)
      (encProd (encProd (encList encTok) encUnary) encNat) encVal := by
  have htoks : ComputableInPolyTime (fun q : (List Tok × ℕ) × ℕ => q.1.1)
      (encProd (encProd (encList encTok) encUnary) encNat) (encList encTok) :=
    (fst _ _).comp (fst _ _)
  have hpos : ComputableInPolyTime (fun q : (List Tok × ℕ) × ℕ => q.1.2)
      (encProd (encProd (encList encTok) encUnary) encNat) encUnary :=
    (snd _ _).comp (fst _ _)
  have hj := snd (encProd (encList encTok) encUnary) encNat
  have hsteps := unary_mul.comp ((const 3).prod ((length_list encTok).comp htoks))
  have hL := htoks.polyBounded_length.add (.const padding)
  have hjsize : PolyBounded (fun q => (encProd (encProd (encList encTok) encUnary) encNat
      q).length) (fun q => q.2.size) := by
    simpa only [length_encNat_eq_size] using hj.polyBounded_length
  refine boundedStackRun_polyTime step htoks hsteps (mk.comp (hpos.prod hj)) advance
    (fun _ => cmd) (fun _ => val) fallback 1 (.const growth) (.const 1) (.const 2)
    hpos.polyBounded hjsize hL (hcost.comp hL) (.const overhead) (fun q => init q.1.2 q.2) ?_ ?_
    (fun q => preserve q.1.1)
  · intro _ P B c hc
    simpa only [one_mul] using cmdLength hc
  · intro _ B v hv
    simpa only [one_mul] using valLength hv

/-- A step on states whose commands lie in a sum `C₁ ⊕ C₂` is polynomial-time if it idles on an
empty command stack and is polynomial-time on states with a `.inl` command and with a `.inr`
command on top, as a function of the parameter, the remaining commands, the values and the
command on top. -/
theorem sumStackStep_polyTime {Par C₁ C₂ Val : Type} {encPar : Par ↪ List Bool}
    {enc₁ : C₁ ↪ List Bool} {enc₂ : C₂ ↪ List Bool} {encVal : Val ↪ List Bool}
    (step : Par → List (C₁ ⊕ C₂) × List Val → List (C₁ ⊕ C₂) × List Val)
    (idle : ∀ p vs, step p ([], vs) = ([], vs))
    (hl : ComputableInPolyTime (fun q : (Par × List (C₁ ⊕ C₂) × List Val) × C₁ =>
        step q.1.1 (.inl q.2 :: q.1.2.1, q.1.2.2))
      (encProd (encProd encPar (encStackPair (encSum enc₁ enc₂) encVal)) enc₁)
      (encStackPair (encSum enc₁ enc₂) encVal))
    (hr : ComputableInPolyTime (fun q : (Par × List (C₁ ⊕ C₂) × List Val) × C₂ =>
        step q.1.1 (.inr q.2 :: q.1.2.1, q.1.2.2))
      (encProd (encProd encPar (encStackPair (encSum enc₁ enc₂) encVal)) enc₂)
      (encStackPair (encSum enc₁ enc₂) encVal)) :
    ComputableInPolyTime (fun q : Par × List (C₁ ⊕ C₂) × List Val => step q.1 q.2)
      (encProd encPar (encStackPair (encSum enc₁ enc₂) encVal))
      (encStackPair (encSum enc₁ enc₂) encVal) := by
  refine (optionElimWithInput (encB := encSum enc₁ enc₂)
    (encC := encStackPair (encSum enc₁ enc₂) encVal)
    (value := fun q : Par × List (C₁ ⊕ C₂) × List Val => q.2.1.head?)
    (fallback := fun q => ([], q.2.2)) (body := fun q c => step q.1 (c :: q.2.1.tail, q.2.2))
    (by polytime) (by polytime) ?_).of_enc_eq fun ⟨_, cs, _⟩ => by cases cs <;> simp [idle]
  have hpop : ComputableInPolyTime
      (fun p : (Par × List (C₁ ⊕ C₂) × List Val) × (C₁ ⊕ C₂) => (p.1.1, p.1.2.1.tail, p.1.2.2))
      (encProd (encProd encPar (encStackPair (encSum enc₁ enc₂) encVal)) (encSum enc₁ enc₂))
      (encProd encPar (encStackPair (encSum enc₁ enc₂) encVal)) := by
    polytime
  exact (sumElimWithInput (value := fun p => p.2)
    (left := fun p c => step p.1.1 (.inl c :: p.1.2.1.tail, p.1.2.2))
    (right := fun p c => step p.1.1 (.inr c :: p.1.2.1.tail, p.1.2.2)) (snd _ _)
    (hl.comp ((hpop.comp (fst _ _)).prod (snd _ _)))
    (hr.comp ((hpop.comp (fst _ _)).prod (snd _ _)))).of_enc_eq fun ⟨_, c⟩ => by
    cases c <;> rfl

end ComputableInPolyTime

end Turing.MultiTapeTM
