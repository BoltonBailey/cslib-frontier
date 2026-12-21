/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.GroupProgram.GroupScript
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.MoveIdentity
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.AccSize
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Guess
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.FilterMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Tactic.CircuitBound

/-!
# The size of the script of a group

A unit that the dealing program of [AnthropicVPVNP2026] cuts between two groups lies in a group
`g` with exactly one of its holders (`OneIn`). The script of the group `g` (`groupScript`) is
small: its size is at most `200 * X ^ 3 * Lc`, where `X` bounds the numbers of parties, tapes,
units, roles, slots, channels, states and units of a move and `Lc` the lengths of the keys and of
the binary numbers, plus the codes of the letters of the input parts of the group and the bits of
the units cut with one holder in the group (`size_scriptEnc_le`).

## Main definitions

* `OneIn`: exactly one of the two holders of a unit is in a group.

## Main results

* `oneIn_iff`: `OneIn` without `Xor`.
* `size_scriptEnc_le`: the size of the script of a group.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the scripts in the proof of
Theorem J.3 (p. 54: a script has `(s/k + M/k)Λ` input symbols, the bits of the cut packets, and
`v^O(1)` names and instructions). Ported from the source modules `Nc.Dl.SizeScript` and
`Nc.Plus.Interface` (`OneIn`).
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Dealing

open Finset Interpreter Interpreter.Tree Cut GroupProgram
open Cslib.ForMathlib.List (sum_map_filterMap_le)

/-- Exactly one of the two holders `h u false`, `h u true` of the unit `u` is in the group `g`. -/
@[expose] def OneIn {U A G : Type*} (h : U → Bool → A) (grp : A → G) (g : G) (u : U) : Prop :=
  Xor (grp (h u false) = g) (grp (h u true) = g)

instance {U A G : Type*} [DecidableEq G] (h : U → Bool → A) (grp : A → G) (g : G) (u : U) :
    Decidable (OneIn h grp g u) :=
  inferInstanceAs (Decidable (Xor _ _))

/-- Exactly one holder of `u` is in `g` if and only if not both or neither of them are. -/
theorem oneIn_iff {U A G : Type*} {h : U → Bool → A} {grp : A → G} {g : G} {u : U} :
    OneIn h grp g u ↔ ¬(grp (h u false) = g ↔ grp (h u true) = g) :=
  xor_iff_not_iff _ _

variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype S] [DecidableEq S]
  {A' E K U0 U1 ub c X Lc : ℕ} {G : Type} [DecidableEq G] {M : Moves F (K + K + A') E}
  {qn : Q → ℕ} {cb : Option Γ → Fin c → Bool} {P : Plan M U0 U1} {q : Fin (K + 1) → Q}
  {x : Fin K → List Γ} {ρ : Option S → Fin (K + K) → RowData (K + K)}
  {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)} {o : M.Channel → Fin U1}
  {grp : Fin (K + K + A') → G} {g : G} {key : Cell M U0 U1 → List Bool}
  {dkey : Fin (K + K) × Fin U0 → List Bool} {tg : M.Role → ℕ}

omit [DecidableEq S] in
private theorem size_baseBody_le (hK : K + K ≤ X) (hU0 : U0 ≤ X) (hS : Fintype.card (Option S) ≤ X)
    (hk : ∀ c, (key c).length ≤ Lc) (hd : ∀ c, (dkey c).length ≤ Lc) (p : Fin (K + K)) :
    (baseBody ρ n key dkey p).enc.size ≤ X * X * (8 * Lc + 10) + 6 * X + 5 := by
  have hflags : (listT ((baseBody ρ n key dkey p).flags.map fun l => listT (l.map num))).size ≤
      X * (X * 6 + 2) + 1 := by
    have hrow : ∀ s : Option S,
        (listT ((List.ofFn fun b => rowFlag (ρ s p) b).reverse.map num)).size ≤ X * 6 + 1 := by
      intro s
      have hrf : ∀ k ∈ (List.ofFn fun b => rowFlag (ρ s p) b).reverse, (num k).size ≤ 5 := by
        simp only [List.mem_reverse, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
        intro b; have : rowFlag (ρ s p) b ≤ 2 := by unfold rowFlag; split_ifs <;> omega
        circuit_bound
      circuit_bound [List.length_reverse, List.length_ofFn]
    circuit_bound [baseBody, List.map_map, Function.comp_apply, tapes, Finset.length_toList,
      Finset.card_univ]
  have hm (m : Fin (U0 + 1)) : (indicesBelow m).length ≤ X := by
    simpa using (Nat.lt_succ_iff.1 m.isLt).trans hU0
  have h1 : (keysEnc (baseBody ρ n key dkey p).writeKeys).size ≤
      X * (X * (4 * Lc + 2) + 2) + 1 := by
    have : (List.ofFn fun b => (indicesBelow (n p b)).map fun k =>
        key ⟨Fin.castAdd A' p, .init p b k⟩).length ≤ X := by simpa using hK
    circuit_bound [baseBody, keysEnc, wordsEnc, List.map_map, Function.comp_apply]
  have h2 : (keysEnc (baseBody ρ n key dkey p).readKeys).size ≤
      X * (X * (4 * Lc + 2) + 2) + 1 := by
    have : (List.ofFn fun b => (indicesBelow (n b p)).map fun k =>
        if b = p then dkey (p, k) else key ⟨Fin.castAdd A' p, .init b p k⟩).length ≤ X := by
      simpa using hK
    circuit_bound [baseBody, keysEnc, wordsEnc, List.map_map, Function.comp_apply]
  circuit_bound [Body.enc, Tree.size]

omit [DecidableEq S] in
/-- **The size of the script of a group.** If `X` bounds the numbers of the base parties, the
tapes, the units, the roles and the slots and channels of a role, the units at the beginning
and of a channel, the numbers of the states and of the roles of laws, and the units of a move, and
`Lc` bounds the lengths of the keys and of the binary numbers `bT`, `bub`, then the script of the
group `g` has size at most `200 * X ^ 3 * Lc`, plus `4 * c + 2` for every letter of an input part
of the group and `4 * ub` for every current unit with exactly one holder in the group. -/
theorem size_scriptEnc_le (hX : 1 ≤ X) (hLc : 1 ≤ Lc) (hK : K + K ≤ X) (hU0 : U0 ≤ X)
    (hU1 : U1 ≤ X) (hS : Fintype.card (Option S) ≤ X)
    (hU : Fintype.card (UnitId (K + K) U0 M.Channel U1) ≤ X) (hR : Fintype.card M.Role ≤ X)
    (hsl : ∀ r : M.Role, Fintype.card ((M.law r.1).SlotAt r.2) ≤ X)
    (hcn : ∀ r : M.Role, Fintype.card ((M.law r.1).ChannelAt r.2) ≤ X)
    (hk : ∀ c, (key c).length ≤ Lc) (hd : ∀ c, (dkey c).length ≤ Lc) (hqn : ∀ a, qn a ≤ X)
    (htg : ∀ r, tg r ≤ X) (hcount : ∀ y, P.count n o y ≤ X) {bT bub : List Bool}
    (hbT : bT.length ≤ Lc) (hbub : bub.length ≤ Lc)
    (b : UnitId (K + K) U0 M.Channel U1 → UnitContent ub) :
    (scriptEnc bT bub (groupScript qn cb P q x ρ n o grp g key dkey tg b)).size ≤
      200 * X ^ 3 * Lc +
        (∑ κ with grp (Fin.castAdd A' (Fin.natAdd K κ)) = g, (x κ).length) * (4 * c + 2) +
        ((P.cur n o E).filter (OneIn (UnitId.holder M.channelParty) grp g)).card * (4 * ub) := by
  classical
  -- the base parties
  let plen : Fin (K + K) → ℕ := Fin.addCases (fun _ => 0) fun κ => (x κ).length
  have hbase (p : Fin (K + K)) : ((baseInstructions qn cb q x ρ n key dkey p).map
      fun i => i.enc.size + 1).sum ≤
        X * X * (8 * Lc + 10) + 10 * X + 12 + X * (8 * Lc + 10) + plen p * (4 * c + 2) := by
    have hB := size_baseBody_le (ρ := ρ) (n := n) hK hU0 hS hk hd p
    have hagree : (((indicesBelow (n p p)).map fun k => Instruction.agree
        (key ⟨Fin.castAdd A' p, .init p p k⟩) (dkey (p, k))).map fun i => i.enc.size + 1).sum ≤
          X * (8 * Lc + 10) := by
      have : (indicesBelow (n p p)).length ≤ X := by simpa using (n p p).is_le.trans hU0
      circuit_bound [List.map_map, Function.comp_apply, Instruction.enc, Tree.size]
    rw [baseInstructions, List.map_cons, List.sum_cons]
    induction p using Fin.addCases with
    | left κ =>
      have := hqn (q κ.castSucc); have := hqn (q κ.succ)
      circuit_bound [Fin.addCases_left, plen, Instruction.enc, Tree.size]
    | right κ =>
      have hlen : ∀ w ∈ ((x κ).map (letterCode cb)).reverse, w.length ≤ c := by
        simp [letterCode]
      circuit_bound [Fin.addCases_right, plen, Instruction.enc, Tree.size, wordsEnc,
        List.length_reverse, List.length_map]
  have hplen : ((baseParties grp g).map plen).sum =
      ∑ κ with grp (Fin.castAdd A' (Fin.natAdd K κ)) = g, (x κ).length := by
    rw [baseParties_eq_filter, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _),
      List.toFinset_filter, List.toFinset_finRange, sum_filter, sum_filter, Fin.sum_univ_add]
    simp [-Fin.natAdd_eq_addNat]
  have h1 : (((baseParties grp g).flatMap (baseInstructions qn cb q x ρ n key dkey)).map
      fun i => i.enc.size + 1).sum ≤ X * (X * X * (8 * Lc + 10) + 10 * X + 12 + X * (8 * Lc + 10)) +
        (∑ κ with grp (Fin.castAdd A' (Fin.natAdd K κ)) = g, (x κ).length) * (4 * c + 2) := by
    have hl : (baseParties grp g).length ≤ X := by
      rw [baseParties_eq_filter]
      exact (List.length_filter_le _ _).trans (by simpa using hK)
    rw [List.sum_map_flatMap, ← hplen]
    refine (List.sum_le_sum fun p _ => hbase p).trans ?_
    rw [List.sum_map_add, List.sum_map_mul_right, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _
  -- the roles
  have h2 : ((groupRoles grp g M).map fun r => (roleInstruction P n o key tg r).enc.size + 1).sum ≤
      X * (X * X * (8 * Lc + 4) + 8 * X + 16) := by
    have hgr : (groupRoles grp g M).length ≤ X := (nodup_groupRoles grp g M).length_le_card.trans hR
    have hrole : ∀ r : M.Role,
        (roleInstruction P n o key tg r).enc.size + 1 ≤ X * X * (8 * Lc + 4) + 8 * X + 16 := by
      intro r
      have hids : ∀ e : (M.law r.1).SlotAt r.2, (P.ids n o ⟨r.1, e.val⟩).length ≤ X := fun e => by
        simpa [Plan.ids] using (List.length_filter_le _ _).trans (by simpa [UnitId.list] using hU)
      have hidx : ∀ ν : (M.law r.1).ChannelAt r.2,
          (indicesBelow (o ⟨r.1, ν.val⟩).succ).length ≤ X :=
        fun ν => by simpa using Nat.succ_le_of_lt ((o ⟨r.1, ν.val⟩).isLt.trans_le hU1)
      have := hsl r; have := hcn r; have := htg r; have := hcount r.1
      circuit_bound [roleInstruction, Instruction.enc, Tree.size, keysEnc, wordsEnc,
        ← List.map_reverse, List.map_map, Function.comp_apply, List.length_reverse, slotList,
        channelList, Finset.length_toList, Finset.card_univ]
    refine (Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun r _ => hrole r).trans ?_
    exact Nat.mul_le_mul_right _ hgr
  -- the end
  have h3 : ((endInstructions P n o grp g key b).map fun i => i.enc.size + 1).sum ≤
      X * (8 * Lc + 12) +
        ((P.cur n o E).filter (OneIn (UnitId.holder M.channelParty) grp g)).card * (4 * ub) := by
    rw [endInstructions]
    refine (sum_map_filterMap_le (D := fun u => 8 * Lc + 12 +
      if OneIn (UnitId.holder M.channelParty) grp g u then 4 * ub else 0) (fun u i hi => ?_)
      _).trans ?_
    · have := UnitContent.length_bits_le (b u)
      by_cases h0 : grp (UnitId.holder M.channelParty u false) = g <;>
        by_cases h1 : grp (UnitId.holder M.channelParty u true) = g <;>
        simp only [h0, h1, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hi <;>
        subst hi <;> circuit_bound [OneIn, h0, h1, Instruction.enc, Tree.size]
    · rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
      refine Nat.add_le_add (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans
        (by simpa [UnitId.list] using hU))) (le_of_eq ?_)
      rw [UnitId.list, ← List.sum_toFinset _ ((nodup_toList _).filter _), List.toFinset_filter,
        toList_toFinset, sum_ite_const_zero, smul_eq_mul, filter_filter]
      congr 2
      ext u
      simp
  have hX3 : X * (X * X * (8 * Lc + 10) + 10 * X + 12 + X * (8 * Lc + 10)) +
      X * (X * X * (8 * Lc + 4) + 8 * X + 16) + X * (8 * Lc + 12) + 8 * Lc + 6 ≤
        200 * X ^ 3 * Lc := by
    have a1 : X ≤ X ^ 2 := Nat.le_self_pow two_ne_zero X
    have a2 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX (by decide)
    nlinarith [Nat.mul_le_mul_right Lc a1, Nat.mul_le_mul_right Lc a2]
  circuit_bound [scriptEnc, groupScript, Tree.size, size_listT, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

end Cslib.Circuits.Arithmetic.Separation.Dealing
