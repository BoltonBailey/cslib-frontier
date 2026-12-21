/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.GroupProgram.GroupScript
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.MoveIdentity
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.PlayMoves
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.GroupProgram.Executions
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.DSteps
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.ListPrograms
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Typed
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Tactic.CircuitBound

/-!
# The program GROUP and its running time at a group script

This file defines the script-level semantics of the evaluator `GROUP` of [AnthropicVPVNP2026]
(`instructionSem`, `scriptSem`, `Instruction.Valid`, `groupState`), proves that a single formula of
the tree machine computes the semantics of every valid script (`exists_formula_scriptSem`), and
bounds the resulting time `groupTime` at `groupScript` (`putCost_le`, `groupTime_le`) in terms of
`cellCount`, `roleUnitCount`, and base-party unit counts.

## Main definitions

* `instructionSem`, `scriptSem`, `Instruction.Valid`, `groupState`: instruction and script
  semantics, validity, and machine state for GROUP.
* `groupTime`, `cellCount`, `roleUnitCount`: script running time, group cell count, and role unit
  count.

## Main results

* `exists_formula_scriptSem`: one formula computes the semantics of every valid script.
* `putCost_le`: bound on the cost of writing units at lists of keys.
* `groupTime_le`: bound on the time of GROUP at the script of a group.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the evaluator described in the
proof of Theorem J.3 (pp. 53–54). Ported from the source modules `Nc.Grp.GroupProg`,
`Nc.Grp.Script`, and `Nc.Grp.GrpTime`.
-/

/-! ## The program GROUP -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

variable {A : Type} [CommRing A] {θ : List Bool → A}
variable {Γ S Q : Type} [Fintype Γ] [Fintype S] [DecidableEq S] [Fintype Q] {c : ℕ}

variable (θ) in
/-- What an instruction does with a trie, for `T` steps of the automaton `mu`, the code `cb` of the
letters, the list `kinds` of roles of laws and units of `ub` bits. A comparison keeps the trie,
with the weight `1`, if the contents agree and rejects otherwise; a block with state numbers that
are not below the number of states, and a role with a number that is not below the length of
`kinds`, reject. -/
@[expose] noncomputable def instructionSem (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) (kinds : List (Σ L : Cut.Law A, L.Role)) (T ub : ℕ) :
    Instruction → Tree → List (A × Tree)
  | .block q q' B, t => if h : q < Fintype.card Q ∧ q' < Fintype.card Q then
      (simSem θ mu cb T ⟨q, h.1⟩ ⟨q', h.2⟩).weightedBind fun o => packSem A (separator cb) ub B o t
    else []
  | .input part B, t => packSem A (separator cb) ub B (inputOutputs (S := S) part) t
  | .agree k k', t => if tget k t = tget k' t then [(1, t)] else []
  | .fixed k w, t => if tget k t = ofBits w then [(1, t)] else []
  | .role j tt slots keys, t => match kinds[j]? with
    | some z => roleSem θ z.1 z.2 ub (fun k => (tget k t).path) tt slots keys t
    | none => []

variable (θ) in
/-- What a script does with a trie: its instructions one after the other. -/
noncomputable def scriptSem (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) (kinds : List (Σ L : Cut.Law A, L.Role)) (T ub : ℕ)
    (l : List Instruction) (t : Tree) : List (A × Tree) :=
  l.weightedFoldl (instructionSem θ mu cb kinds T ub) t

section Equations

variable (mu : Tape.Letter S Unit Γ → Matrix Q Q A) (cb : Option Γ → Fin c → Bool)
  (kinds : List (Σ L : Cut.Law A, L.Role)) (T ub : ℕ)

@[simp] theorem scriptSem_nil (t : Tree) : scriptSem θ mu cb kinds T ub [] t = [(1, t)] := by
  simp only [scriptSem, List.weightedFoldl_nil]

@[simp] theorem scriptSem_cons (i : Instruction) (l : List Instruction) (t : Tree) :
    scriptSem θ mu cb kinds T ub (i :: l) t =
      (instructionSem θ mu cb kinds T ub i t).weightedBind (scriptSem θ mu cb kinds T ub l) :=
  List.weightedFoldl_cons _ _ _ _

end Equations

/-- The conditions on an instruction under which GROUP computes its semantics: the state numbers
of a block are below the number of states, the codes of the letters of an input part have at most
`c` bits, and the number of a role is that of a role in `kinds` with as many slots as are given. -/
@[expose] def Instruction.Valid (Q : Type) [Fintype Q] (c : ℕ)
    (kinds : List (Σ L : Cut.Law A, L.Role)) : Instruction → Prop
  | .block q q' _ => q < Fintype.card Q ∧ q' < Fintype.card Q
  | .input part _ => ∀ a ∈ part, a.length ≤ c
  | .agree _ _ => True
  | .fixed _ _ => True
  | .role j _ slots _ => ∃ z, kinds[j]? = some z ∧ slots.length = (slotList z.1 z.2).length

/-- The state of GROUP: the numbers `T` and `ub` and the trie. -/
@[expose] def groupState (T ub : ℕ) (t : Tree) : Tree := .cons (num T) (.cons (num ub) t)

/-! ### The program -/

private theorem StoreBound.of_mem_instructionSem {mu : Tape.Letter S Unit Γ → Matrix Q Q A}
    {cb : Option Γ → Fin c → Bool} {kinds : List (Σ L : Cut.Law A, L.Role)} {T ub : ℕ}
    {i : Instruction} {t : Tree} {q : A × Tree} (h : StoreBound ub t)
    (hq : q ∈ instructionSem θ mu cb kinds T ub i t) : StoreBound ub q.2 := by
  cases i with
  | block q₁ q₂ B =>
    simp only [instructionSem] at hq
    split_ifs at hq
    · obtain ⟨a, -, r, hr, rfl⟩ := List.mem_weightedBind_iff.1 hq
      exact h.of_mem_packSem (q := r) hr
    · exact absurd hq List.not_mem_nil
  | input part B => exact h.of_mem_packSem hq
  | agree _ _ | fixed _ _ =>
    simp only [instructionSem] at hq
    split_ifs at hq
    exacts [List.mem_singleton.1 hq ▸ h, absurd hq List.not_mem_nil]
  | role j tt slots keys =>
    simp only [instructionSem, roleSem] at hq
    split at hq
    · split_ifs at hq
      · obtain ⟨_, -, _, hr, rfl⟩ := List.mem_weightedBind_iff.1 hq
        obtain ⟨_, ht', rfl⟩ := List.mem_map.1 hr
        exact h.of_mem_putStrings ht'
      · exact absurd hq List.not_mem_nil
    · exact absurd hq List.not_mem_nil

private theorem mul_add_le {a b K X : ℕ} (hX : 1 ≤ X) (h : a + b ≤ K) : a * X + b ≤ K * X :=
  calc a * X + b ≤ a * X + b * X := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hX) _
    _ = (a + b) * X := (Nat.add_mul _ _ _).symm
    _ ≤ K * X := Nat.mul_le_mul_right _ h

/-- A bounded entry of a trie, and its comparison with another tree. -/
private theorem compare_gives {pf v : Fm} {x t o : Tree} {ub cv : ℕ} {k : List Bool}
    (ht : StoreBound ub t) (hp : Gives θ pf x (ofBits k) 4)
    (htf : Gives θ (.tl (.tl (.tl .id))) x t 4)
    (hv : Gives θ v x o cv) :
    Gives θ (eqF (getF pf (.tl (.tl (.tl .id)))) v) x (bit (decide (tget k t = o)))
      (cv + 30 * k.length + 240 * ub + 100) := by
  have e := eqF_gives (getF_gives hp htf) hv
  simp only [path_ofBits, len_ofBits] at e
  refine e.mono ?_
  have := (ht.tget k).2
  have := le_of_eq_of_le (congrArg Tree.size (ht.tget k).1) (size_ofBits _)
  omega

/-- A check: the trie is kept if the comparison `C` holds, and the run fails otherwise. -/
private theorem ite_check_does {P : Prop} [Decidable P] {C G : Fm} {x t : Tree} {c d : ℕ}
    (e : Gives θ C x (bit (decide P)) c) (hG : Gives θ G x t d) :
    Does θ (.ite C G .fail) x (if P then [((1 : A), t)] else []) (c + d + 1) := by
  split_ifs with h
  · exact (Does.ite_true e (by simp [h, bit, one]) hG).mono (by omega)
  · simp only [h, decide_false, bit] at e
    exact (Does.ite_false e (Does.fail x)).mono (by omega)

/-- **One instruction.** -/
private theorem exists_formula_instruction (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) (kinds : List (Σ L : Cut.Law A, L.Role)) :
    ∃ F κ, ∀ (T ub : ℕ) (i : Instruction) (t : Tree), i.Valid Q c kinds → StoreBound ub t →
      Does θ F (.cons i.enc (groupState T ub t))
        ((instructionSem θ mu cb kinds T ub i t).map (Prod.map id (groupState T ub)))
        (κ * i.cost T ub) := by
  obtain ⟨FB, κb, hFB⟩ := exists_formula_block (A := A) (θ := θ) mu cb
  obtain ⟨FI, κi, hFI⟩ := exists_formula_input (A := A) (θ := θ) (S := S) (Γ := Γ) cb
  choose FR κr hFR using fun z : (Σ L : Cut.Law A, L.Role) =>
    exists_formula_roleSem (θ := θ) z.1 z.2
  obtain ⟨K, hK⟩ : ∃ K, K = κb + κi + (kinds.map κr).sum +
    (kinds.length + 5) * (kinds.length + 10) + 400 := ⟨_, rfl⟩
  let fs : List Fm :=
    lett (.cons (.cons (.hd (.tl .id)) (.hd (.tl (.hd .id)))) (.cons (.hd (.tl (.tl .id)))
      (.cons (.tl (.tl (.tl .id))) (.tl (.tl (.hd .id)))))) FB ::
    lett (.cons (.hd (.tl (.hd .id))) (.cons (.hd (.tl (.tl .id))) (.cons (.tl (.tl (.tl .id)))
      (.tl (.tl (.hd .id)))))) FI ::
    .ite (eqF (getF (.hd (.tl (.hd .id))) (.tl (.tl (.tl .id)))) (getF (.tl (.tl (.hd .id)))
      (.tl (.tl (.tl .id))))) (.tl (.tl (.tl .id))) .fail ::
    .ite (eqF (getF (.hd (.tl (.hd .id))) (.tl (.tl (.tl .id)))) (.tl (.tl (.hd .id))))
      (.tl (.tl (.tl .id))) .fail ::
    kinds.map fun z =>
      lett (.cons (.hd (.tl (.tl .id))) (.cons (.tl (.tl (.tl .id))) (.tl (.hd .id)))) (FR z)
  refine ⟨.cons (.hd (.tl .id)) (.cons (.hd (.tl (.tl .id))) (switchF (.hd (.hd .id)) fs)),
    K + 10, fun T ub i t hi ht => ?_⟩
  have hc1 : 1 ≤ i.cost T ub := by
    cases i <;> simp only [Instruction.cost, Body.cost] <;> omega
  have h400 : 400 ≤ K := by omega
  set x := Tree.cons i.enc (groupState T ub t)
  have hx : Gives θ .id x x 1 := Gives.id x
  suffices h : Does θ (switchF (.hd (.hd .id)) fs) x (instructionSem θ mu cb kinds T ub i t)
      (K * i.cost T ub) by
    refine ((Does.cons hx.tl.hd (Does.cons hx.tl.tl.hd h)).of_eq ?_).mono ?_
    · simp [groupState, Function.comp_def, x]
    · rw [Nat.add_mul]; omega
  cases i with
  | block q q' B =>
    obtain ⟨hq, hq'⟩ := hi
    have hB : 1 ≤ B.cost ub := by simp only [Body.cost]; omega
    refine ((switchF_does (j := 0) hx.hd.hd rfl (Does.of_gives ((hx.tl.hd.cons hx.hd.tl.hd).cons
      (hx.tl.tl.hd.cons (hx.tl.tl.tl.cons hx.hd.tl.tl))) (hFB T ub q q' hq hq' B t))).of_eq
      (by simp [instructionSem, hq, hq'])).mono ?_
    simp only [Instruction.cost]
    exact le_trans (by omega) (mul_add_le (a := κb) (b := 40) (by omega) (by omega))
  | input part B =>
    have hB : 1 ≤ B.cost ub := by simp only [Body.cost]; omega
    refine (switchF_does (j := 1) hx.hd.hd rfl (Does.of_gives (hx.hd.tl.hd.cons
      (hx.tl.tl.hd.cons (hx.tl.tl.tl.cons hx.hd.tl.tl))) (hFI ub part B t hi))).mono ?_
    simp only [Instruction.cost]
    exact le_trans (by omega) (mul_add_le (a := κi) (b := 40) (by omega) (by omega))
  | agree k k' =>
    have g := getF_gives (θ := θ) (p := ofBits k') (t := t) hx.hd.tl.tl hx.tl.tl.tl
    rw [path_ofBits, len_ofBits] at g
    exact (switchF_does (j := 2) hx.hd.hd rfl
      (ite_check_does (compare_gives ht hx.hd.tl.hd hx.tl.tl.tl g) hx.tl.tl.tl)).mono
      (le_trans (by simp only [Instruction.cost]; omega) (Nat.mul_le_mul_right _ h400))
  | fixed k w =>
    exact (switchF_does (j := 3) hx.hd.hd rfl
      (ite_check_does (compare_gives ht hx.hd.tl.hd hx.tl.tl.tl hx.hd.tl.tl)
        hx.tl.tl.tl)).mono
      (le_trans (by simp only [Instruction.cost]; omega) (Nat.mul_le_mul_right _ h400))
  | role j tt slots keys =>
    obtain ⟨z, hz, hsl⟩ := hi
    have hj : j < kinds.length := (List.getElem?_eq_some_iff.1 hz).1
    have hf : fs[4 + j]? = some (lett (.cons (.hd (.tl (.tl .id))) (.cons (.tl (.tl (.tl .id)))
        (.tl (.hd .id)))) (FR z)) := by
      simp [fs, Nat.add_comm 4 j, hz]
    refine ((switchF_does hx.hd.hd hf (Does.of_gives (hx.tl.tl.hd.cons (hx.tl.tl.tl.cons
      hx.hd.tl)) (hFR z ub tt slots keys t ht hsl))).of_eq (by simp [instructionSem, hz])).mono ?_
    simp only [Instruction.cost]
    have h1 := Nat.mul_le_mul (by omega : 4 + j + 1 ≤ kinds.length + 5)
      (by omega : 1 + 1 + 1 + (4 + j) + 1 ≤ kinds.length + 10)
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := κr) (List.mem_of_getElem? hz))
    exact le_trans (by omega) (mul_add_le (a := κr z)
      (b := (kinds.length + 5) * (kinds.length + 10) + 20) (by omega) (by omega))

/-- The unary number of a binary one, most significant bit first. -/
private def unF (b : Fm) : Fm := foldF (.ite (.hd .id) (.cons (.quote .nil)
  (appF (.tl .id) (.tl .id))) (appF (.tl .id) (.tl .id))) (.quote .nil) b

private theorem unF_gives {b : Fm} {x : Tree} {w : List Bool} {c : ℕ}
    (h : Gives θ b x (ofBits w) c) : Gives θ (unF b) x (num (BitString.binaryValue w))
      (c + w.length * (62 * BitString.binaryValue w + 120) + 30) := by
  have le_foldl (ys : List Bool) : ∀ a, a ≤ ys.foldl (fun a b => 2 * a + b.toNat) a := by
    induction ys with
    | nil => exact fun _ => le_rfl
    | cons b _ ih => exact fun a => (ih (2 * a + b.toNat)).trans' (by omega)
  refine (foldF_gives_enc (θ := θ) (encE := bit) (xs := w) (enc := num) (s₀ := 0)
    (g := fun b a => 2 * a + b.toNat) (d := fun _ => 62 * BitString.binaryValue w + 90)
    (step := .ite (.hd .id) (.cons (.quote .nil) (appF (.tl .id) (.tl .id)))
      (appF (.tl .id) (.tl .id)))
    (Inv := fun ys a => ys.foldl (fun a b => 2 * a + b.toNat) a = BitString.binaryValue w)
    (Gives.quote _ _) (listT_ofBits w ▸ h) (fun b ys a _ hinv => by
      have ha : a ≤ BitString.binaryValue w := hinv ▸ le_foldl (b :: ys) a
      have g : Gives θ (.tl .id) (.cons (bit b) (num a)) (listT (List.replicate a .nil)) 2 :=
        num_eq_listT_replicate a ▸ (Gives.id _).tl
      have hg := appF_gives g g
      rw [← List.replicate_add, ← num_eq_listT_replicate, List.length_replicate, ← two_mul] at hg
      refine ⟨?_, hinv⟩
      cases b
      · exact (Gives.ite_false (Gives.id _).hd hg).mono (by omega)
      · exact (Gives.ite_true (Gives.id _).hd (by simp [bit, one])
          ((Gives.quote .nil _).cons hg)).mono (by omega)) rfl).mono ?_
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  nlinarith

/-- **The program GROUP.** For an automaton `mu`, a code `cb` of the letters and a list `kinds` of
roles of laws, one formula computes, at every script whose instructions are valid, the semantics of
the script from the empty trie, at a cost linear in the costs of the instructions and in the
binary numbers `T` and `ub` times their lengths. -/
theorem exists_formula_scriptSem (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) (kinds : List (Σ L : Cut.Law A, L.Role)) :
    ∃ F κ, ∀ (bT bub : List Bool) (l : List Instruction), (∀ i ∈ l, i.Valid Q c kinds) →
      Does θ F (scriptEnc bT bub l)
        ((scriptSem θ mu cb kinds (BitString.binaryValue bT) (BitString.binaryValue bub) l
          .nil).map
          (Prod.map id (groupState (BitString.binaryValue bT) (BitString.binaryValue bub))))
        (κ * ((bT.length + 1) * (BitString.binaryValue bT + 1) +
          (bub.length + 1) * (BitString.binaryValue bub + 1) +
          (l.map (Instruction.cost (BitString.binaryValue bT) (BitString.binaryValue bub))).sum +
          l.length)) := by
  obtain ⟨F, κ, hF⟩ := exists_formula_instruction (θ := θ) mu cb kinds
  refine ⟨foldF F (.cons (unF (.hd (.hd .id))) (.cons (unF (.tl (.hd .id))) (.quote .nil)))
    (.tl .id), κ + 300, fun bT bub l hl => ?_⟩
  set T := BitString.binaryValue bT with hT
  set ub := BitString.binaryValue bub with hub
  refine (foldF_does_enc (θ := θ) (encE := Instruction.enc) (xs := l) (enc := groupState T ub)
    (s₀ := .nil) (f := instructionSem θ mu cb kinds T ub) (Inv := fun _ t => StoreBound ub t)
    (d := fun i => κ * i.cost T ub) ((unF_gives (Gives.id (scriptEnc bT bub l)).hd.hd).cons
      ((unF_gives (Gives.id _).hd.tl).cons (Gives.quote .nil _))) (Gives.id _).tl
    (fun i _ t hi ht => ⟨hF T ub i t (hl i hi) ht, fun _ hq => ht.of_mem_instructionSem hq⟩)
    (StoreBound.nil ub)).mono ?_
  rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul,
    Nat.add_mul, ← hT, ← hub]
  have p1 : bT.length * (62 * T + 120) ≤ 120 * ((bT.length + 1) * (T + 1)) := by nlinarith
  have p2 : bub.length * (62 * ub + 120) ≤ 120 * ((bub.length + 1) * (ub + 1)) := by nlinarith
  have p3 : 1 ≤ (bT.length + 1) * (T + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have q := Nat.mul_le_mul_left κ ((Nat.le_add_left (l.map (Instruction.cost T ub)).sum
    ((bT.length + 1) * (T + 1) + (bub.length + 1) * (ub + 1))).trans
      (Nat.le_add_right _ l.length))
  omega

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## The time of GROUP at the script of a group -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cut Finset
open Cslib.ForMathlib.List (sum_map_filterMap_le)

/-- The time of GROUP at the script `l` with the binary numbers `bT` and `bub`: the cost of
reading the two numbers and the costs of the instructions, plus one for every instruction. -/
@[expose] def groupTime (bT bub : List Bool) (l : List Instruction) : ℕ :=
  (bT.length + 1) * (BitString.binaryValue bT + 1) +
    (bub.length + 1) * (BitString.binaryValue bub + 1) +
    (l.map (Instruction.cost (BitString.binaryValue bT) (BitString.binaryValue bub))).sum + l.length

/-- **The cost of writing units at lists of keys**, if the keys have at most `Lc` bits: at most
`ub + Lc + 1` for every key and `1` for every list. -/
theorem putCost_le {ub Lc : ℕ} {kss : List (List (List Bool))}
    (h : ∀ ks ∈ kss, ∀ k ∈ ks, k.length ≤ Lc) :
    putCost ub kss ≤ (kss.map List.length).sum * (ub + Lc + 1) + kss.length := by
  induction kss with
  | nil => simp [putCost]
  | cons ks kss ih =>
    have := ih fun ks' h' => h ks' (List.mem_cons_of_mem _ h')
    have := h ks List.mem_cons_self
    rw [putCost, List.map_cons, List.sum_cons, ← putCost]
    circuit_bound [List.map_cons, List.sum_cons, List.length_cons]

@[circuit_bound] private theorem putCost_ofFn_map_le {α : Type*} {n ub Lc : ℕ}
    {f : Fin n → List α} {g : Fin n → α → List Bool} (h : ∀ b a, (g b a).length ≤ Lc) :
    putCost ub (List.ofFn fun b => (f b).map (g b)) ≤
      (∑ b, (f b).length) * (ub + Lc + 1) + n := by
  simpa [List.sum_ofFn] using putCost_le (ub := ub) (Lc := Lc)
    (kss := List.ofFn fun b => (f b).map (g b)) (by simp [h])

@[circuit_bound] private theorem putCost_map_map_le {α β : Type*} {l : List α}
    {f : α → List β} {g : α → β → List Bool} {ub Lc : ℕ} (h : ∀ a b, (g a b).length ≤ Lc) :
    putCost ub (l.map fun a => (f a).map (g a)) ≤
      (l.map fun a => (f a).length).sum * (ub + Lc + 1) + l.length := by
  simpa [List.map_map, Function.comp_def] using putCost_le (ub := ub) (Lc := Lc)
    (kss := l.map fun a => (f a).map (g a)) (by simp [h])

section Counts

variable {F : Type*} [CommSemiring F] {A' E K U0 U1 : ℕ} {G : Type*} [DecidableEq G]
  {M : Moves F (K + K + A') E}

/-- The number of cells of the group `g`: for every party of the group, the number of units seen
in the end that it holds. -/
@[expose] def cellCount (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.Channel → Fin U1)
    (grp : Fin (K + K + A') → G) (g : G) : ℕ :=
  ∑ a with grp a = g, #{u ∈ Plan.seenAt n o E | Play.Holds (UnitId.holder M.channelParty) a u}

/-- The number of units that the roles of the group `g` read: for every role, the number of units
of its move once, and once more for every slot of the role. -/
@[expose] def roleUnitCount (P : Plan M U0 U1) (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1))
    (o : M.Channel → Fin U1) (grp : Fin (K + K + A') → G) (g : G) : ℕ :=
  ∑ r with grp (M.roleParty r) = g, (1 + Fintype.card ((M.law r.1).SlotAt r.2)) * P.count n o r.1

variable {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)} {o : M.Channel → Fin U1}
  {grp : Fin (K + K + A') → G} {g : G}

private theorem card_groupCells : #(groupCells n o grp g) = cellCount n o grp g := by
  rw [card_eq_sum_card_fiberwise (f := Cell.party) (t := univ.filter fun a => grp a = g)
    fun c hc => mem_filter.2 ⟨mem_univ _, (mem_groupCells.1 hc).1⟩]
  refine sum_congr rfl fun a ha => card_nbij' Cell.unit (fun u => ⟨a, u⟩)
    (fun c hc => ?_) (fun u hu => ?_) (fun c hc => (Finset.mem_filter.1 hc).2 ▸ rfl)
    fun _ _ => rfl
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_groupCells] at hc ⊢
    exact ⟨hc.1.2.1, hc.2 ▸ hc.1.2.2⟩
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_groupCells] at hu ⊢
    exact ⟨⟨(mem_filter.1 ha).2, hu⟩, trivial⟩

end Counts

section Time

variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype S]
  {A' E K U0 U1 ub c T Lc X : ℕ} {G : Type} [DecidableEq G] {M : Moves F (K + K + A') E}
  {qn : Q → ℕ} {cb : Option Γ → Fin c → Bool} {P : Plan M U0 U1} {q : Fin (K + 1) → Q}
  {x : Fin K → List Γ} {ρ : Option S → Fin (K + K) → RowData (K + K)}
  {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)} {o : M.Channel → Fin U1}
  {grp : Fin (K + K + A') → G} {g : G} {key : Cell M U0 U1 → List Bool}
  {dkey : Fin (K + K) × Fin U0 → List Bool} {tg : M.Role → ℕ}

/-- The time of the instructions of a base party. -/
private theorem cost_baseInstructions (hx : ∀ κ, (x κ).length ≤ T)
    (hk : ∀ c, (key c).length ≤ Lc) (hd : ∀ c, (dkey c).length ≤ Lc)
    (hS : Fintype.card (Option S) ≤ X) (hA : K + K ≤ X) (p : Fin (K + K)) :
    ((baseInstructions qn cb q x ρ n key dkey p).map fun i => i.cost T ub + 1).sum ≤
      T + X * X + 3 * X + 2 + 3 * (∑ b, ((n p b : ℕ) + n b p)) * (ub + Lc + 1) := by
  have : Fintype.card (Option S) * (K + K) ≤ X * X := Nat.mul_le_mul hS hA
  have : (n p p : ℕ) * (Lc + Lc + ub + 1 + 1) ≤ (∑ b, (n p b : ℕ)) * (2 * (ub + Lc + 1)) :=
    Nat.mul_le_mul (single_le_sum (f := fun b => (n p b : ℕ)) (fun _ _ => Nat.zero_le _)
      (mem_univ p)) (by omega)
  rw [sum_add_distrib]
  induction p using Fin.addCases <;>
    circuit_bound [baseInstructions, baseBody, Body.cost, Instruction.cost, tapes, max_self,
      Fin.addCases_left, Fin.addCases_right, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_apply, List.length_reverse, List.length_ofFn, List.length_map,
      length_indicesBelow, Finset.length_toList, Finset.card_univ]

/-- The time of the instruction of a role. -/
private theorem cost_roleInstruction {cap : ℕ} (hP : P.Ok cap) (hk : ∀ c, (key c).length ≤ Lc)
    (hsl : ∀ r : M.Role, Fintype.card ((M.law r.1).SlotAt r.2) ≤ X)
    (hcn : ∀ r : M.Role, Fintype.card ((M.law r.1).ChannelAt r.2) ≤ X) (r : M.Role) :
    (roleInstruction P n o key tg r).cost T ub ≤
      ((1 + Fintype.card ((M.law r.1).SlotAt r.2)) * P.count n o r.1 +
        ∑ ν : (M.law r.1).ChannelAt r.2, ((o ⟨r.1, ν.val⟩ : ℕ) + 1)) *
        (ub + Lc + 1) + 2 * X + 1 := by
  have hids (e : (M.law r.1).SlotAt r.2) : (P.ids n o ⟨r.1, e.val⟩).length ≤ P.count n o r.1 :=
    (Plan.length_ids (P := P) (n := n) (o := o) (z := ⟨r.1, e.val⟩)).trans_le
      (hP.card_given_le n o ⟨r.1, e.val⟩)
  have := hsl r; have := hcn r
  circuit_bound [roleInstruction, Instruction.cost, slotList, channelList, ← List.map_reverse,
    List.length_reverse, length_indicesBelow, Fin.val_succ, Finset.sum_map_toList,
    Finset.length_toList, card_univ, Finset.sum_const, smul_eq_mul]

omit [Fintype S] in
/-- The new units of the channels of the roles of a group, at their parties, are cells of the
group. -/
private theorem sum_channels_le :
    ∑ r with grp (M.roleParty r) = g, ∑ ν : (M.law r.1).ChannelAt r.2, ((o ⟨r.1, ν.val⟩ : ℕ) + 1) ≤
      cellCount n o grp g := by
  rw [← card_groupCells]
  have e (r : M.Role) : ∑ ν : (M.law r.1).ChannelAt r.2, ((o ⟨r.1, ν.val⟩ : ℕ) + 1) =
      #(univ.sigma fun ν : (M.law r.1).ChannelAt r.2 => Iic (o ⟨r.1, ν.val⟩)) := by
    simp [card_sigma]
  simp only [e, ← card_sigma]
  refine card_le_card_of_injOn (fun z => ⟨M.roleParty z.1, .new ⟨z.1.1, z.2.1.val⟩ z.2.2⟩)
    (fun z hz => ?_) ?_
  · simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, coe_Iic, Set.mem_Iic] at hz
    exact roleCells_subset_groupCells _ ((mem_roleCells hz.1).2 ⟨z.2.1, z.2.2, hz.2, rfl⟩)
  · rintro ⟨⟨x, p⟩, ν, k⟩ - ⟨⟨x', p'⟩, ν', k'⟩ - h
    simp only [Cell.mk.injEq, UnitId.new.injEq, Sigma.mk.injEq] at h
    obtain ⟨h1, ⟨rfl, h2⟩, rfl⟩ := h
    obtain rfl : p = p' := M.party_injective x h1
    obtain rfl : ν = ν' := Subtype.ext (eq_of_heq h2)
    rfl

omit [Fintype S] in
/-- The time of the instructions of the end: they compare at most the cells of the group. -/
private theorem cost_endInstructions (hk : ∀ c, (key c).length ≤ Lc)
    (b : UnitId (K + K) U0 M.Channel U1 → UnitContent ub) :
    ((endInstructions P n o grp g key b).map fun i => i.cost T ub + 1).sum ≤
      cellCount n o grp g * (2 * (ub + Lc + 1)) := by
  refine (sum_map_filterMap_le (D := fun u =>
    if grp (UnitId.holder M.channelParty u false) = g ∨
      grp (UnitId.holder M.channelParty u true) = g then 2 * (ub + Lc + 1) else 0)
    (fun u i h => ?_) _).trans ?_
  · have := hk ⟨UnitId.holder M.channelParty u false, u⟩
    have := hk ⟨UnitId.holder M.channelParty u true, u⟩
    have := (b u).length_bits_le
    have hD : grp (UnitId.holder M.channelParty u false) = g ∨
        grp (UnitId.holder M.channelParty u true) = g := by
      split_ifs at h <;> tauto
    rw [ite_eq_left hD]
    split_ifs at h <;> cases h <;> simp only [Instruction.cost] <;> omega
  rw [UnitId.list, ← List.sum_toFinset _ ((nodup_toList _).filter _), ← card_groupCells, sum_ite,
    sum_const_zero,
    add_zero, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ (card_le_card_of_injOn (fun u =>
    ⟨if grp (UnitId.holder M.channelParty u false) = g then UnitId.holder M.channelParty u false
      else UnitId.holder M.channelParty u true, u⟩) (fun u hu => ?_) fun u _ u' _ h => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_filter, mem_toList,
      mem_univ, true_and, decide_eq_true_eq] at hu
    rw [Finset.mem_coe, mem_groupCells]
    dsimp only
    refine ⟨by split_ifs <;> tauto, (Plan.mem_cur.1 hu.1).1, ?_⟩
    split_ifs
    exacts [Play.holds_end _ u false, Play.holds_end _ u true]
  · exact congrArg Cell.unit h

/-- **The time of GROUP at the script of a group.** If `T` and `ub` have binary words `bT` and
`bub` of at most `Lc` bits, all keys have at most `Lc` bits, the group has at most `ι` base
parties, each with at most `lh` units at the beginning, at most `ev` cells and at most `pd` units
read by its roles, and `X` bounds the numbers of tapes, parties, roles and of the slots and the
channels of a role, then the time of GROUP at the script is at most
`(Lc + 1) * (T + ub + 2) + ι * T + 3 * (ev + pd + ι * lh) * (ub + Lc + 1) + 10 * X ^ 3`. -/
theorem groupTime_le {cap ι lh ev pd : ℕ} {bT bub : List Bool}
    (hT : BitString.binaryValue bT = T) (hub : BitString.binaryValue bub = ub)
    (hlT : bT.length ≤ Lc) (hlub : bub.length ≤ Lc) (hP : P.Ok cap) (hx : ∀ κ, (x κ).length ≤ T)
    (hk : ∀ c, (key c).length ≤ Lc) (hd : ∀ c, (dkey c).length ≤ Lc)
    (hS : Fintype.card (Option S) ≤ X) (hA : K + K ≤ X) (hR : Fintype.card M.Role ≤ X)
    (hsl : ∀ r : M.Role, Fintype.card ((M.law r.1).SlotAt r.2) ≤ X)
    (hcn : ∀ r : M.Role, Fintype.card ((M.law r.1).ChannelAt r.2) ≤ X)
    (hι : (baseParties grp g).length ≤ ι) (hιX : ι ≤ X)
    (hlh : ∀ p, grp (Fin.castAdd A' p) = g → ∑ b, ((n p b : ℕ) + n b p) ≤ lh)
    (hev : cellCount n o grp g ≤ ev) (hpd : roleUnitCount P n o grp g ≤ pd)
    (b : UnitId (K + K) U0 M.Channel U1 → UnitContent ub) :
    groupTime bT bub (groupScript qn cb P q x ρ n o grp g key dkey tg b) ≤
      (Lc + 1) * (T + ub + 2) + ι * T + 3 * (ev + pd + ι * lh) * (ub + Lc + 1) + 10 * X ^ 3 := by
  have hX : 1 ≤ X := le_trans Fintype.card_pos hS
  have hsum (l : List Instruction) : (l.map (Instruction.cost T ub)).sum + l.length =
      (l.map fun i => i.cost T ub + 1).sum := by simp [List.sum_map_add]
  rw [groupTime, hT, hub, add_assoc, hsum, groupScript, List.map_append, List.map_append,
    List.sum_append, List.sum_append, List.sum_map_flatMap, List.map_map]
  have hGf : (groupRoles grp g M).toFinset = univ.filter fun r => grp (M.roleParty r) = g :=
    Finset.ext fun r => by simp [mem_groupRoles]
  rw [← List.sum_toFinset _ (nodup_groupRoles grp g M), hGf]
  simp only [Function.comp_def]
  have : ∀ p ∈ baseParties grp g,
      ((baseInstructions qn cb q x ρ n key dkey p).map fun i => i.cost T ub + 1).sum ≤
        T + X * X + 3 * X + 2 + 3 * lh * (ub + Lc + 1) := fun p hp =>
    (cost_baseInstructions (qn := qn) (cb := cb) (q := q) (ρ := ρ) (n := n) (T := T) (ub := ub)
      hx hk hd hS hA p).trans (by have := hlh p (mem_baseParties.1 hp); gcongr)
  have := cost_roleInstruction (T := T) (ub := ub) (P := P) (n := n) (o := o) (key := key)
    (tg := tg) hP hk hsl hcn
  have := cost_endInstructions (T := T) (P := P) (n := n) (o := o) (grp := grp) (g := g) hk b
  have hch := sum_channels_le (n := n) (o := o) (grp := grp) (g := g)
  simp only [sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul] at hch
  have hrc : #(univ.filter fun r => grp (M.roleParty r) = g) ≤ X := (card_le_univ _).trans hR
  have hX2 : X ≤ X * X := Nat.le_mul_of_pos_left _ hX
  have hX3 : X * X ≤ X ^ 3 := by nlinarith
  have := Nat.mul_le_mul_right (T + X * X + 3 * X + 2 + 3 * lh * (ub + Lc + 1)) hι
  have := Nat.mul_le_mul_right (X * X + 3 * X + 2) hιX
  unfold roleUnitCount at hpd
  generalize ub + Lc + 1 = W at *
  circuit_bound [sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul]

end Time

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end
