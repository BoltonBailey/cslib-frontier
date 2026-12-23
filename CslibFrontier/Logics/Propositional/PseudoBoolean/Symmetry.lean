/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
public import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance

/-!
# Certified symmetry breaking by dominance

The main application of dominance-based strengthening in VeriPB [Bogaerts, Gocht, McCreesh and
Nordström][BogaertsGochtMcCreeshNordstrom2023] is symmetry breaking: for a symmetry `π` of a
formula `F`, the *lex-leader constraint* `z ⪯_lex z↾π` over a list `z` of variables can be added
without losing a solution (§4.1 of arXiv:2203.12275v3, eq. (20), the constraint `C_LL`), and the
`dom` rule (§3.6, Definition 13, conditions (10a) and (10b); Proposition 14 shows that it keeps
a configuration valid) certifies the addition against the lexicographic order. This file builds
that proof, for every `z` and every list of symmetries, and proves that the checker
`Cslib.Logic.PL.VeriPB.checkRed` accepts it.
Locators are to arXiv:2203.12275v3, the full version of the JAIR article.

**The order** (`Cslib.Logic.PL.VeriPB.lexOrder`). The lexicographic order on `n` bits is the
single constraint `∑ᵢ 2^{n-i} (vᵢ - uᵢ) ≥ 0` (`Cslib.Logic.PL.VeriPB.lexConstr`; §3.7, eq. (14)),
without auxiliary variables. Its coefficients are exponential in `n`, which §4.3 discusses; the
checker's arithmetic is exact, and the kernel cost of the checks below grows with the size of
these numbers. Its transitivity proof sums the two premises and the negated goal; its reflexivity
proof observes that the negated goal is a contradiction. `def_order` accepts both for every `n`
(`Cslib.Logic.PL.VeriPB.defCheck_lexOrder`), and the order is `≤` on lists of bits, compared
lexicographically (`Cslib.Logic.PL.VeriPB.lexOrder_le_iff`). The proof works with the slack
`∑ aᵢ ℓᵢ - d` of a constraint (`Cslib.Logic.PL.PBConstr.slack`): a sum of constraints whose
slacks add up to a negative number at every assignment is a contradiction after normalization
(`Cslib.Logic.PL.PBConstr.isContradiction_add`).

**The lex-leader step** (`Cslib.Logic.PL.VeriPB.lexLeaderStep`). A symmetry is a map `π` of
variables to literals (`Cslib.Logic.PL.VeriPB.Witness.ofLits`), and the constraint added is
`z ⪯_lex z↾π` (`Cslib.Logic.PL.VeriPB.lexLeader`), with the order loaded over `z`. The
subproof refutes the two order goals by one addition each, and the core goals `D|π` are found in
the database. So the step is accepted when `π` maps every core constraint to one of the
database, does not raise the objective, and leaves the preserved variables alone
(`Cslib.Logic.PL.VeriPB.domCheck_lexLeader`). Nothing requires `π` to be a permutation: a map
sending the formula into itself (`Cslib.Logic.PL.VeriPB.MapsInto`) suffices. The steps for
several symmetries `π₁, …, πₖ` under one order are each checked against the database so far,
which still contains the core (`Cslib.Logic.PL.VeriPB.runTop_lexLeaderSteps`); §4.1 notes that
the constraints of several symmetries under the same order "will not interfere". The whole prefix
`def_order`, `load_order`, `dom`, … is accepted from the input formula
(`Cslib.Logic.PL.VeriPB.runTop_symmetryBreaking`).

**The optimum** (`Cslib.Logic.PL.VeriPB.exists_lexLeader_le`). For symmetries that do not raise
the objective, every solution of `F` gives a solution of `F` and of all the lex-leader
constraints of no larger objective value. It is proved through the checker's invariants for the
accepted prefix, which rest on `Cslib.Logic.PL.VeriPB.SatObjPo.dom`. The paper's proof system
keeps an optimal solution (§3, opening; §3.9) and §4 applies it to symmetries of decision
problems; we found no sentence stating this consequence for symmetric objectives (§6.4 notes
that the objective of max clique is unchanged by a vertex swap, so that `f↾ω ≤ f` is trivial),
and the theorem here proves it.

## Main definitions

* `Cslib.Logic.PL.VeriPB.lexOrder`, `Cslib.Logic.PL.VeriPB.lexTransProof`,
  `Cslib.Logic.PL.VeriPB.lexReflProof`: the lexicographic order and its proofs.
* `Cslib.Logic.PL.VeriPB.lexLeader`, `Cslib.Logic.PL.VeriPB.lexLeaderStep`,
  `Cslib.Logic.PL.VeriPB.symmetryBreaking`: the lex-leader constraint, its `dom` step, and the
  proof prefix breaking a list of symmetries.

## Main results

* `Cslib.Logic.PL.VeriPB.defCheck_lexOrder`, `Cslib.Logic.PL.VeriPB.lexOrder_le_iff`.
* `Cslib.Logic.PL.VeriPB.domCheck_lexLeader`, `Cslib.Logic.PL.VeriPB.runTop_lexLeaderSteps`,
  `Cslib.Logic.PL.VeriPB.runTop_symmetryBreaking`: acceptance.
* `Cslib.Logic.PL.VeriPB.exists_lexLeader_le`: the optimum is preserved.
-/

public section

namespace Cslib.Logic.PL

open Std.Internal.Sat (Literal)

namespace VeriPB

open PBConstr
open Cslib.BitString (binaryValue binaryValue_cons binaryValue_lt_iff_lt binaryValue_lt_two_pow
  binaryValue_replicate_true binaryValue_replicate_false)

/-- `Cslib.BitString.binaryValue_le_iff_le` for Mathlib's linear order on `List Bool`, the order
of this file. That lemma states `≤` with core's instance `List.instLE`, which is not
definitionally Mathlib's `List.LE'`; the strict orders agree, so this goes through
`Cslib.BitString.binaryValue_lt_iff_lt`. -/
private theorem binaryValue_le_iff_le {x y : List Bool} (h : x.length = y.length) :
    binaryValue x ≤ binaryValue y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, binaryValue_lt_iff_lt h.symm]

/-- The word of ones has the largest binary value of its length. -/
private theorem binaryValue_le_of_forall_true {x y : List Bool} (h : x.length = y.length)
    (hy : ∀ b ∈ y, b = true) : binaryValue x ≤ binaryValue y := by
  have h1 := binaryValue_replicate_true y.length
  have h2 := h ▸ binaryValue_lt_two_pow x
  rw [← List.eq_replicate_iff.2 ⟨rfl, hy⟩] at h1
  omega

/-! ### The lexicographic constraint -/

/-- The terms `2^{n-i} ¬aᵢ + 2^{n-i} bᵢ` of `Cslib.Logic.PL.VeriPB.lexConstr`, for `i` from `1`
to `n`. -/
@[expose] def lexTerms : List (Literal ℕ) → List (Literal ℕ) → List (ℕ × Literal ℕ)
  | a :: as, b :: bs =>
    (2 ^ as.length, Std.Internal.Sat.Literal.negate a) :: (2 ^ as.length, b) :: lexTerms as bs
  | _, _ => []

/-- **The lexicographic constraint** `a ⪯_lex b` on literals `a₁ … aₙ` and `b₁ … bₙ`, the single
constraint `∑ᵢ 2^{n-i} (bᵢ - aᵢ) ≥ 0` of eq. (14) of Bogaerts, Gocht, McCreesh and Nordström,
written with the negated literals `¬aᵢ = 1 - aᵢ` as `∑ᵢ 2^{n-i} ¬aᵢ + 2^{n-i} bᵢ ≥ 2ⁿ - 1`. -/
@[expose] def lexConstr (as bs : List (Literal ℕ)) : PBConstr := ⟨lexTerms as bs, 2 ^ as.length - 1⟩

private theorem lhs_lexTerms (σ : ℕ → Bool) :
    ∀ {as bs : List (Literal ℕ)}, as.length = bs.length →
      (lhs σ (lexTerms as bs) : ℤ) + binaryValue (as.map (Literal.eval σ)) =
        2 ^ as.length - 1 + binaryValue (bs.map (Literal.eval σ))
  | [], [], _ => by simp [lexTerms, binaryValue]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := lhs_lexTerms σ h
    have hna : Literal.eval σ (Std.Internal.Sat.Literal.negate a) = !Literal.eval σ a := by
      obtain ⟨v, p⟩ := a
      cases p <;> simp [Literal.eval, Std.Internal.Sat.Literal.negate]
    simp only [lexTerms, lhs_cons, List.map_cons, binaryValue_cons, List.length_map,
      List.length_cons, ← h, termVal, hna, pow_succ] at ih ⊢
    cases Literal.eval σ a <;> cases Literal.eval σ b <;> simp at * <;> lia

/-- **The slack of the lexicographic constraint** is the difference of the binary values. -/
theorem slack_lexConstr {as bs : List (Literal ℕ)} (h : as.length = bs.length) (σ : ℕ → Bool) :
    (lexConstr as bs).slack σ =
      binaryValue (bs.map (Literal.eval σ)) - binaryValue (as.map (Literal.eval σ)) := by
  have := lhs_lexTerms σ h
  simp only [PBConstr.slack_def, lexConstr, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  lia

private theorem mem_lexTerms : ∀ {as bs : List (Literal ℕ)} {t : ℕ × Literal ℕ},
    t ∈ lexTerms as bs → termVar t ∈ as.map (·.1) ∨ termVar t ∈ bs.map (·.1)
  | a :: as, b :: bs, t, h => by
    simp only [lexTerms, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact .inl (by simp [Std.Internal.Sat.Literal.negate, termVar])
    · exact .inr (by simp [termVar])
    · exact (mem_lexTerms h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | [], _, _, h | _ :: _, [], _, h => by simp [lexTerms] at h

/-! ### The lexicographic order -/

/-- The positive literals of the variables `xs`. -/
@[expose] def posLits (xs : List ℕ) : List (Literal ℕ) := xs.map fun x => (x, true)

theorem map_eval_posLits (σ : ℕ → Bool) (xs : List ℕ) :
    (posLits xs).map (Literal.eval σ) = xs.map σ := by
  simp [posLits, Literal.eval, Function.comp_def]

/-- **The lexicographic order on `n` bits** as a VeriPB order (§5.3): the left variables `u` are
`0 … n-1`, the right variables `v` are `n … 2n-1`, there are no auxiliary variables and no
specification, and the definition is the single constraint `u ⪯_lex v`
(`Cslib.Logic.PL.VeriPB.lexConstr`), with coefficients up to `2^{n-1}`. It relates `x ⪯ y`
exactly when `x ≤ y` lexicographically (`Cslib.Logic.PL.VeriPB.lexOrder_le_iff`). -/
@[expose] def lexOrder (n : ℕ) : Order :=
  ⟨List.range n, List.range' n n, [], [],
    [lexConstr (posLits (List.range n)) (posLits (List.range' n n))]⟩

/-- The fresh right variables `w = 2n … 3n-1` of the transitivity proof of `lexOrder n`. -/
@[expose] def lexTransVars (n : ℕ) : TransVars := ⟨List.range' (2 * n) n, [], []⟩

/-- The transitivity proof of `lexOrder n`: the premises `O⪯(u, v)` and `O⪯(v, w)` are `1` and
`2`, the negated goal `#1`, `¬O⪯(u, w)`, is `3`, and the sum `1 + 2 + 3`, numbered `4`, is a
contradiction, as the slacks `v - u`, `w - v` and at most `u - w - 1` add up to at most `-1`. -/
@[expose] def lexTransProof : OrderProof :=
  ⟨[.goal (.hash 1) [.pol [.id 1, .id 2, .add, .id 3, .add]] 4], none⟩

/-- The reflexivity proof of `lexOrder n`, numbered after the transitivity proof: the negated
goal `¬O⪯(u, u)`, numbered `5`, is itself a contradiction. (The checker would also accept an
empty proof, `O⪯(u, u)` being trivially true after normalization; this explicit one is what
VeriPB 3.0.2 accepts, as for the order `lex4` of the fixtures.) -/
@[expose] def lexReflProof : OrderProof := ⟨[.goal (.hash 1) [] 5], none⟩

private theorem lexOrder_nodup (n : ℕ) : (lexOrder n).vars.Nodup := by
  simp only [lexOrder, Order.vars, List.append_nil, List.nodup_append, List.nodup_range,
    List.mem_range, List.mem_range'_1, true_and]
  grind

/-- A witness whose values are all literals moves no constant into the degree. -/
private theorem substTerm_snd {ω : Witness} (hω : ∀ e ∈ ω, ∃ l, e.2 = .lit l)
    (t : ℕ × Literal ℕ) : (Witness.substTerm ω t).2 = 0 := by
  unfold Witness.substTerm
  cases hf : ω.find (termVar t) with
  | none => rfl
  | some w =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨l, hl⟩ := hω e (List.mem_of_find?_eq_some he)
    simp [hl]

/-- **The slack of a constraint under a witness of literals** is its slack at `σ ∘ ω`. -/
theorem slack_substC {ω : Witness} (hω : ∀ e ∈ ω, ∃ l, e.2 = .lit l) (c : PBConstr)
    (σ : ℕ → Bool) : (Witness.substC ω c).slack σ = c.slack (Witness.apply σ ω) := by
  have := Witness.lhs_apply σ ω c.terms
  simp only [PBConstr.slack_def, Witness.substC, substTerm_snd hω, List.map_const',
    List.sum_replicate_nat, Nat.mul_zero, Nat.sub_zero] at this ⊢
  omega

/-- The substitution of an order's variables by literals is a witness of literals. -/
private theorem subst_lits {O : Order} {a b r : List WVal} (ha : ∀ w ∈ a, ∃ l, w = .lit l)
    (hb : ∀ w ∈ b, ∃ l, w = .lit l) (hr : ∀ w ∈ r, ∃ l, w = .lit l) :
    ∀ e ∈ O.subst a b r, ∃ l, e.2 = .lit l := fun e he => by
  simp only [Order.subst, List.mem_append] at he
  rcases he with he | he | he
  exacts [ha _ (List.of_mem_zip he).2, hb _ (List.of_mem_zip he).2, hr _ (List.of_mem_zip he).2]

/-- Under the substitution of `u` by `a` and `v` by `b`, the left and the right variables take
the values of `a` and `b`. -/
private theorem map_apply_subst {O : Order} (hnd : O.vars.Nodup) {a b r : List WVal}
    (ha : a.length = O.left.length) (hb : b.length = O.right.length) (σ : ℕ → Bool) :
    O.left.map (Witness.apply σ (O.subst a b r)) = a.map (WVal.eval σ) ∧
      O.right.map (Witness.apply σ (O.subst a b r)) = b.map (WVal.eval σ) := by
  simp only [Order.vars, List.nodup_append] at hnd
  obtain ⟨⟨hl, hr, hlr⟩, -, -⟩ := hnd
  rw [Order.subst, Witness.apply_zip_append]
  refine ⟨map_assignOn hl (by simp [ha]) _, ?_⟩
  rw [map_assignOn_of_disjoint (fun j hj hjl => hlr _ hjl _ hj rfl), Witness.apply_zip_append]
  exact map_assignOn hr (by simp [hb]) _

/-- **The slack of an instantiated lexicographic order**: with `u` replaced by the literals `a`
and `v` by the literals `b`, the definition of `lexOrder n` has slack `b - a` in binary. -/
theorem slack_instC_lexOrder {n : ℕ} {a b : List WVal} (ha : a.length = n) (hb : b.length = n)
    (hal : ∀ w ∈ a, ∃ l, w = .lit l) (hbl : ∀ w ∈ b, ∃ l, w = .lit l) {G : PBConstr}
    (hG : G ∈ (lexOrder n).instC a b []) (σ : ℕ → Bool) :
    G.slack σ = binaryValue (b.map (WVal.eval σ)) - binaryValue (a.map (WVal.eval σ)) := by
  simp only [Order.instC, lexOrder, List.map_cons, List.map_nil, List.mem_singleton] at hG
  subst hG
  obtain ⟨h1, h2⟩ := map_apply_subst (a := a) (b := b) (r := []) (lexOrder_nodup n)
    (by simp [lexOrder, ha]) (by simp [lexOrder, hb]) σ
  rw [slack_substC (subst_lits hal hbl (by simp)), slack_lexConstr (by simp [posLits]),
    map_eval_posLits, map_eval_posLits]
  simp only [lexOrder] at h1 h2
  rw [h1, h2]

private theorem posVals_lits (xs : List ℕ) : ∀ w ∈ posVals xs, ∃ l, w = .lit l := by
  simp [posVals]

/-- The slack `b - a` of an instantiated lexicographic order vanishes somewhere when `a` or `b` is
a list of positive literals: at the assignment making them all true, or all false. -/
private theorem exists_slack_instC_le {n : ℕ} {a b : List WVal} (ha : a.length = n)
    (hb : b.length = n) (hal : ∀ w ∈ a, ∃ l, w = .lit l) (hbl : ∀ w ∈ b, ∃ l, w = .lit l)
    (hpos : (∀ w ∈ a, ∃ x, w = .lit (x, true)) ∨ ∀ w ∈ b, ∃ x, w = .lit (x, true))
    {G : PBConstr} (hG : G ∈ (lexOrder n).instC a b []) : ∃ τ, G.slack τ ≤ 0 := by
  have hval {l : List WVal} {v : Bool} (hl : ∀ w ∈ l, ∃ x, w = .lit (x, true)) :
      ∀ c ∈ l.map (WVal.eval fun _ => v), c = v := fun _ hc =>
    let ⟨w, hw, he⟩ := List.mem_map.1 hc
    let ⟨_, hx⟩ := hl w hw
    he ▸ hx ▸ rfl
  rcases hpos with hpos | hpos
  · refine ⟨fun _ => true, ?_⟩
    rw [slack_instC_lexOrder ha hb hal hbl hG]
    have := binaryValue_le_of_forall_true (x := b.map (WVal.eval fun _ => true)) (by simp [ha, hb])
      (hval hpos)
    omega
  · refine ⟨fun _ => false, ?_⟩
    rw [slack_instC_lexOrder ha hb hal hbl hG, List.eq_replicate_iff.2 ⟨rfl, hval hpos⟩,
      binaryValue_replicate_false]
    omega

/-- **`def_order` accepts the lexicographic order** on `n` bits, for every `n`, with the
transitivity proof `Cslib.Logic.PL.VeriPB.lexTransProof` and the reflexivity proof
`Cslib.Logic.PL.VeriPB.lexReflProof`. -/
theorem defCheck_lexOrder (n : ℕ) :
    (lexOrder n).defCheck [] (lexTransVars n) lexTransProof lexReflProof = true := by
  let u := List.range n
  let v := List.range' n n
  let w := List.range' (2 * n) n
  let inst (a b : List ℕ) : PBConstr :=
    Witness.substC ((lexOrder n).subst (posVals a) (posVals b) [])
    (lexConstr (posLits u) (posLits v))
  have hinst (a b : List ℕ) : (lexOrder n).instC (posVals a) (posVals b) [] = [inst a b] := rfl
  have key {a b : List ℕ} (ha : a.length = n) (hb : b.length = n) (σ : ℕ → Bool) :
      (inst a b).slack σ = binaryValue (b.map σ) - binaryValue (a.map σ) := by
    rw [slack_instC_lexOrder (by simp [posVals, ha]) (by simp [posVals, hb]) (posVals_lits a)
      (posVals_lits b) (hinst a b ▸ List.mem_singleton_self _), map_eval_posVals, map_eval_posVals]
  have kex {a b : List ℕ} (ha : a.length = n) (hb : b.length = n) : ∃ τ, (inst a b).slack τ ≤ 0 :=
    exists_slack_instC_le (by simp [posVals, ha]) (by simp [posVals, hb]) (posVals_lits a)
      (posVals_lits b) (.inl (by simp [posVals])) (hinst a b ▸ List.mem_singleton_self _)
  have ht :
      (((inst u v).normalize.add (inst v w).normalize).add (inst u w).negate).IsContradiction :=
    isContradiction_add fun σ => by
      have := slack_add_le (inst u v).normalize (inst v w).normalize σ
      have := (slack_normalize_le (inst u v) σ).trans_eq
        (key List.length_range (List.length_range' ..) σ)
      have := (slack_normalize_le (inst v w) σ).trans_eq
        (key (List.length_range' ..) (List.length_range' ..) σ)
      have := slack_negate_le (inst u w) σ
      rw [slack_normalize_of_exists (kex List.length_range (List.length_range' ..)),
        key List.length_range (List.length_range' ..)] at this
      omega
  have hr : (inst u u).negate.IsContradiction :=
    isContradiction_negate fun σ => holds_iff_slack.2 <| by
      simp [key (a := u) (b := u) List.length_range List.length_range]
  have hnd : ((lexOrder n).vars ++ w).Nodup := by
    simp only [lexOrder, Order.vars, w, List.append_nil, List.nodup_append, List.nodup_range,
      List.mem_append, List.mem_range, List.mem_range'_1, true_and]
    grind
  have hwf : (lexOrder n).wellFormed = true :=
    Order.wellFormed_iff.2 ⟨by simp [lexOrder], lexOrder_nodup n, fun D hD t ht => by
      simp only [lexOrder, List.nil_append, List.mem_singleton] at hD
      subst hD
      rcases mem_lexTerms ht with h | h <;>
        simp only [posLits, List.map_map, Function.comp_def, List.map_id'] at h <;>
        simp [Order.vars, lexOrder, h]⟩
  simp only [Order.defCheck, Order.transCheck, Order.reflCheck, hashGoalsCheck, lexTransVars,
    List.append_nil, show List.range' (2 * n) n = w from rfl, hnd, hwf,
    show (lexOrder n).left = u from rfl, show (lexOrder n).right = v from rfl,
    show (lexOrder n).aux = [] from rfl,
    show ∀ a b r, (lexOrder n).specC a b r = [] from fun _ _ _ => rfl,
    show posVals [] = [] from rfl, hinst]
  simp [Order.specCheckFrom, lexOrder, lexTransProof, lexReflProof, runGoals, runItem, runSteps,
    runStep, polEval, lookup, initDb, pushAll, hashAt, namesContra, hashGoalsOk, visible, negGoal,
    show w.length = u.length by simp [w, u], ht, hr]

/-- The lexicographic order on `n` bits is a good order. -/
theorem good_lexOrder (n : ℕ) : (lexOrder n).Good :=
  Order.good_of_defCheck (defCheck_lexOrder n)

/-- **The semantics of the lexicographic order**: on vectors of `n` bits, `x ⪯ y` exactly when
`x ≤ y` in the lexicographic order of lists, `false` before `true`. -/
theorem lexOrder_le_iff {n : ℕ} {x y : List Bool} (hx : x.length = n) (hy : y.length = n) :
    (lexOrder n).Le x y ↔ x ≤ y := by
  have hnd := lexOrder_nodup n
  simp only [Order.vars, List.nodup_append] at hnd
  obtain ⟨⟨hl, hr, hlr⟩, -, -⟩ := hnd
  have h1 : (List.range n).map ((lexOrder n).inst x y []) = x :=
    map_assignOn hl (by simp [lexOrder, hx]) _
  have h2 : (List.range' n n).map ((lexOrder n).inst x y []) = y := by
    rw [Order.inst, map_assignOn_of_disjoint (ks := (lexOrder n).left)
      (js := List.range' n n) (fun j hj hjl => hlr _ hjl _ hj rfl)]
    exact map_assignOn hr (by simp [lexOrder, hy]) _
  rw [Order.le_iff]
  simp only [lexOrder, List.length_nil, List.length_eq_zero_iff, exists_eq_left, List.nil_append,
    List.mem_singleton, forall_eq, holds_iff_slack] at h1 h2 ⊢
  rw [slack_lexConstr (by simp [posLits]), map_eval_posLits, map_eval_posLits, h1, h2,
    ← binaryValue_le_iff_le (hx.trans hy.symm)]
  omega

/-! ### Lex-leader constraints by dominance -/

/-- The witness of a map of variables to literals, such as a symmetry `π` given by its
non-identity part: `x ↦ π(x)` for each pair `(x, π(x))`. -/
@[expose] def Witness.ofLits (π : List (ℕ × Literal ℕ)) : Witness := π.map fun e => (e.1, .lit e.2)

/-- The image `ℓ↾ω` of a literal under a witness, when it is a literal; `ℓ` itself otherwise. -/
@[expose] def Witness.litImage (ω : Witness) (l : Literal ℕ) : Literal ℕ :=
  match Witness.litVal ω l with
  | .lit m => m
  | _ => l

private theorem ofLits_lits (π : List (ℕ × Literal ℕ)) :
    ∀ e ∈ Witness.ofLits π, ∃ l, e.2 = .lit l := fun _ he => by
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

private theorem litVal_ofLits (π : List (ℕ × Literal ℕ)) (l : Literal ℕ) :
    Witness.litVal (Witness.ofLits π) l = .lit (Witness.litImage (Witness.ofLits π) l) := by
  unfold Witness.litImage Witness.litVal
  cases hf : (Witness.ofLits π).find l.1 with
  | none => rfl
  | some w =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨m, hm⟩ := ofLits_lits π e (List.mem_of_find?_eq_some he)
    simp [hm]

theorem eval_litImage_ofLits (π : List (ℕ × Literal ℕ)) (σ : ℕ → Bool) (l : Literal ℕ) :
    Literal.eval σ (Witness.litImage (Witness.ofLits π) l) =
      Literal.eval (Witness.apply σ (Witness.ofLits π)) l := by
  rw [← Witness.eval_litVal, litVal_ofLits]
  rfl

/-- The lexicographic order loaded over the variables `xs`, `load_order lex xs`. -/
@[expose] def lexLoaded (xs : List ℕ) : LoadedOrder := ⟨lexOrder xs.length, posLits xs⟩

theorem good_lexLoaded (xs : List ℕ) : (lexLoaded xs).Good :=
  ⟨good_lexOrder _, by simp [lexLoaded, lexOrder, posLits], by simp [lexLoaded, lexOrder]⟩

/-- **The lex-leader constraint** `z ⪯_lex z↾π` of the map `π` of variables to literals, over the
variables `z = xs` (eq. (20) of Bogaerts, Gocht, McCreesh and Nordström, `C_LL`, over the
order's variables), as the single constraint `Cslib.Logic.PL.VeriPB.lexConstr`. -/
@[expose] def lexLeader (xs : List ℕ) (π : List (ℕ × Literal ℕ)) : PBConstr :=
  lexConstr (posLits xs) ((posLits xs).map (Witness.litImage (Witness.ofLits π)))

/-- **The lex-leader constraint holds** exactly when the values of `xs` are lexicographically at
most their values under the symmetry. -/
theorem holds_lexLeader_iff (xs : List ℕ) (π : List (ℕ × Literal ℕ)) (σ : ℕ → Bool) :
    (lexLeader xs π).Holds σ ↔
      xs.map σ ≤ xs.map (Witness.apply σ (Witness.ofLits π)) := by
  rw [holds_iff_slack, lexLeader, slack_lexConstr (by simp), List.map_map,
    Function.comp_def]
  simp only [eval_litImage_ofLits]
  rw [map_eval_posLits, map_eval_posLits, ← binaryValue_le_iff_le (by simp)]
  omega

/-- The subproof of the `dom` step of `Cslib.Logic.PL.VeriPB.lexLeaderStep`, for the next
number `n`. -/
@[expose] def lexLeaderItems (n : ℕ) : List RedItem :=
  [.goal (.hash 1) [.pol [.id n, .id (n + 1), .add]] (n + 2),
    .goal (.hash 2) [.pol [.id n, .id (n + 3), .add]] (n + 4)]

/-- The `dom` step adding the lex-leader constraint of `π`, for the next number `n`: `¬C` is `n`;
`proofgoal #1` refutes the negated order goal `¬O⪯(z↾ω, z)`, numbered `n + 1`, by the sum
`n + (n + 1)`, numbered `n + 2`; `proofgoal #2` refutes `O⪯(z, z↾ω)`, numbered `n + 3`, by the
sum `n + (n + 3)`, numbered `n + 4`; the constraint takes the number `n + 5`. The core goals
`D|ω` are left to the database, where a symmetry finds them. -/
@[expose] def lexLeaderStep (xs : List ℕ) (π : List (ℕ × Literal ℕ)) (n : ℕ) : TopStep :=
  .dom (lexLeader xs π) (Witness.ofLits π) (some (lexLeaderItems n)) none

/-- The `dom` steps adding the lex-leader constraints of `π₁, …, πₖ` in turn, from the next
number `n`; each takes six numbers. -/
@[expose] def lexLeaderSteps (xs : List ℕ) : List (List (ℕ × Literal ℕ)) → ℕ → List TopStep
  | [], _ => []
  | π :: πs, n => lexLeaderStep xs π n :: lexLeaderSteps xs πs (n + 6)

/-- **The symmetry-breaking proof prefix**: define the lexicographic order on `|xs|` bits under
`name`, load it over `xs`, and add the lex-leader constraints of `π₁, …, πₖ` by `dom`, from the
next number `n`. -/
@[expose] def symmetryBreaking (name : String) (xs : List ℕ) (πs : List (List (ℕ × Literal ℕ)))
    (n : ℕ) : List TopStep :=
  .defOrder name (lexOrder xs.length) [] (lexTransVars xs.length) lexTransProof lexReflProof ::
    .loadOrder name (posLits xs) :: lexLeaderSteps xs πs n

/-- **`π` maps the formula `F` into itself**: the image under `π` of every constraint of `F`,
normalized, is a constraint of `F`, normalized, up to the order of terms. For a permutation of
literals compatible with negation, this says that `π` is a (syntactic) symmetry of `F`; it is
what the core goals of the `dom` step need. -/
@[expose] def MapsInto (F : List PBConstr) (π : List (ℕ × Literal ℕ)) : Bool :=
  F.all fun D => F.any fun D' =>
    sameUpToOrder D'.normalize (Witness.substC (Witness.ofLits π) D.normalize).normalize

/-- The constraints added by `Cslib.Logic.PL.VeriPB.lexLeaderSteps` from the number `n`, latest
first, as the database lists them. -/
@[expose] def lexLeaderDb (xs : List ℕ) : List (List (ℕ × Literal ℕ)) → ℕ → List (ℕ × PBConstr)
  | [], _ => []
  | π :: πs, n => lexLeaderDb xs πs (n + 6) ++ [(n + 5, (lexLeader xs π).normalize)]

private theorem mem_lexLeaderDb {xs : List ℕ} :
    ∀ {πs : List (List (ℕ × Literal ℕ))} {n : ℕ} {π : List (ℕ × Literal ℕ)}, π ∈ πs →
      ∃ m, (m, (lexLeader xs π).normalize) ∈ lexLeaderDb xs πs n
  | _ :: _, n, _, .head _ => ⟨n + 5, by simp [lexLeaderDb]⟩
  | _ :: _, n, _, .tail _ h =>
    let ⟨m, hm⟩ := mem_lexLeaderDb (xs := xs) (n := n + 6) h
    ⟨m, by simp [lexLeaderDb, hm]⟩

/-- The two order goals of a lex-leader `dom` step are refuted by summing with `¬C`:
`¬C + ¬O⪯(z↾ω, z)` and `¬C + O⪯(z, z↾ω)` both normalize to contradictions. -/
private theorem lexLeader_refutations (xs : List ℕ) (π : List (ℕ × Literal ℕ)) {G₁ G₂ : PBConstr}
    (hG₁ : (lexLoaded xs).leGoals (Witness.ofLits π) = [G₁])
    (hG₂ : (lexLoaded xs).geGoals (Witness.ofLits π) = [G₂]) :
    ((lexLeader xs π).negate.add G₁.negate).IsContradiction ∧
      ((lexLeader xs π).negate.add G₂.normalize).IsContradiction := by
  set ω := Witness.ofLits π
  set C := lexLeader xs π
  have hlv : ∀ w ∈ (posLits xs).map (Witness.litVal ω), ∃ l, w = .lit l := fun _ hw =>
    let ⟨l, _, h⟩ := List.mem_map.1 hw
    ⟨_, h ▸ litVal_ofLits π l⟩
  have hl : ∀ w ∈ (posLits xs).map WVal.lit, ∃ l, w = .lit l := fun _ hw =>
    let ⟨l, _, h⟩ := List.mem_map.1 hw
    ⟨l, h.symm⟩
  have hpos : ∀ w ∈ (posLits xs).map WVal.lit, ∃ x, w = .lit (x, true) := by simp [posLits]
  have hm1 : G₁ ∈ (lexOrder xs.length).instC ((posLits xs).map (Witness.litVal ω))
      ((posLits xs).map WVal.lit) [] :=
    show G₁ ∈ (lexLoaded xs).leGoals ω from hG₁.symm ▸ List.mem_singleton_self _
  have hm2 : G₂ ∈ (lexOrder xs.length).instC ((posLits xs).map WVal.lit)
      ((posLits xs).map (Witness.litVal ω)) [] :=
    show G₂ ∈ (lexLoaded xs).geGoals ω from hG₂.symm ▸ List.mem_singleton_self _
  have h12 (σ : ℕ → Bool) : C.slack σ = -G₁.slack σ ∧ C.slack σ = G₂.slack σ := by
    have hC := slack_lexConstr (as := posLits xs) (bs := (posLits xs).map (Witness.litImage ω))
      (by simp) σ
    rw [List.map_map,
      show Literal.eval σ ∘ Witness.litImage ω = Literal.eval (Witness.apply σ ω) from
        funext (eval_litImage_ofLits π σ)] at hC
    rw [show C.slack σ = _ from hC,
      slack_instC_lexOrder (by simp [posLits]) (by simp [posLits]) hlv hl hm1,
      slack_instC_lexOrder (by simp [posLits]) (by simp [posLits]) hl hlv hm2,
      LoadedOrder.map_eval_lit, LoadedOrder.map_eval_litVal]
    omega
  have hG₂ex := exists_slack_instC_le (by simp [posLits]) (by simp [posLits]) hl hlv (.inl hpos) hm2
  have hCex : ∃ τ, C.slack τ ≤ 0 := hG₂ex.imp fun τ h => (h12 τ).2 ▸ h
  have hG₁ex := exists_slack_instC_le (by simp [posLits]) (by simp [posLits]) hlv hl (.inr hpos) hm1
  refine ⟨isContradiction_add fun σ => ?_, isContradiction_add fun σ => ?_⟩
  · have := slack_negate_le C σ
    have := slack_negate_le G₁ σ
    rw [slack_normalize_of_exists hCex, slack_normalize_of_exists hG₁ex, (h12 σ).1] at *
    omega
  · have := slack_negate_le C σ
    have := slack_normalize_le G₂ σ
    rw [slack_normalize_of_exists hCex, (h12 σ).2] at *
    omega

/-- **The `dom` check accepts the lex-leader constraint** of `π` under the lexicographic order
loaded over `xs`, whatever `xs` and `π`, provided `π` leaves the preserved variables alone, does
not raise the objective, and maps every core constraint to a constraint of the database (up to
normalization and the order of terms). -/
theorem domCheck_lexLeader {pres : Option (List ℕ)} {obj : Option Objective} {xs : List ℕ}
    {π : List (ℕ × Literal ℕ)} {db core : List (ℕ × PBConstr)} {n : ℕ}
    (hpres : presFree pres (Witness.ofLits π) = true)
    (hobj : ∀ f ∈ obj, ∀ σ, f.eval (Witness.apply σ (Witness.ofLits π)) ≤ f.eval σ)
    (hcore : ∀ e ∈ core, ∃ e' ∈ db,
      sameUpToOrder e'.2 (Witness.substC (Witness.ofLits π) e.2).normalize = true) :
    domCheck pres obj (lexLoaded xs) db core n (lexLeader xs π) (Witness.ofLits π)
      (lexLeaderItems n) none = some (n + 5) := by
  set ω := Witness.ofLits π
  set C := lexLeader xs π
  obtain ⟨G₁, hG₁⟩ : ∃ G, (lexLoaded xs).leGoals ω = [G] := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G, (lexLoaded xs).geGoals ω = [G] := ⟨_, rfl⟩
  obtain ⟨hc₁, hc₂⟩ := lexLeader_refutations xs π hG₁ hG₂
  have hfresh : (lexLoaded xs).fresh (db ++ core) obj C ω = true := by
    simp only [LoadedOrder.fresh, lexLoaded, lexOrder, Order.avoids, LoadedOrder.imageAvoids,
      List.contains_nil, Bool.not_false, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true]
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩, fun _ _ _ _ => trivial⟩,
      fun e _ => by split <;> rfl⟩
  have h3 : (n + 1 + 1 + 1 == n) = false := beq_eq_false_iff_ne.2 (by omega)
  have hok : domOk obj (lexLoaded xs) db core ω C ((n, C.negate) :: db)
      [(none, [G₂.normalize]), (none, [G₁.negate])] none = true := by
    simp only [domOk, visible, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil,
      hG₁, hG₂, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, substCovered,
      Option.all_eq_true, List.all_eq_true]
    refine ⟨⟨by simp, by simp [goalCovered, objuCovered, negGoal]⟩,
      fun f hf => by simp [goalCovered, objuCovered, normalize_degree_eq_zero fun σ =>
        (holds_objGoal σ f ω).2 (hobj f hf σ)],
      fun e he => by
        simp only [goalCovered, objuCovered, Bool.or_eq_true, List.any_eq_true]
        exact .inr (.inl (.inl (.inr (hcore e he))))⟩
  simp only [domCheck, hpres, hfresh, Bool.and_self, ↓reduceIte, lexLeaderItems, domHashPremises,
    hG₁, hG₂, runGoals, runItem, hashAt, pushAll, runSteps, runStep, polEval, lookup, negGoal,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ]
  simp [C, namesContra, lookup, hc₁, hc₂, h3, hok]

/-- **One lex-leader step is accepted** in a state with the lexicographic order loaded over `xs`:
it adds the lex-leader constraint of `π` under the number `n + 5`, for the next number `n`. -/
theorem stepTop_lexLeaderStep {F : List PBConstr} {obj : Option Objective} {s : State}
    {xs : List ℕ} {π : List (ℕ × Literal ℕ)} (hord : s.order = some (lexLoaded xs))
    (hpres : presFree s.pres (Witness.ofLits π) = true)
    (hobj : ∀ f ∈ s.obj, ∀ σ, f.eval (Witness.apply σ (Witness.ofLits π)) ≤ f.eval σ)
    (hcore : ∀ e ∈ s.core, ∃ e' ∈ s.db,
      sameUpToOrder e'.2 (Witness.substC (Witness.ofLits π) e.2).normalize = true) :
    stepTop F obj s (lexLeaderStep xs π s.next) =
      some (s.addStrengthened (s.next + 5) (lexLeader xs π)) := by
  simp only [stepTop, lexLeaderStep, hord, Option.getD_some,
    domCheck_lexLeader hpres hobj hcore, Option.isSome_some, ite_true]

/-- **Several lex-leader steps are accepted**, each checked against the database so far: from a
state with the lexicographic order loaded over `xs`, outside strengthening-to-core mode, the
steps for `π₁, …, πₖ` add their lex-leader constraints to the database, numbered
`n + 5, n + 11, …`, and change nothing else but the next number. -/
theorem runTop_lexLeaderSteps {F : List PBConstr} {obj : Option Objective} {xs : List ℕ} :
    ∀ {πs : List (List (ℕ × Literal ℕ))} {s : State}, s.order = some (lexLoaded xs) →
      s.tcb = false → (∀ π ∈ πs, presFree s.pres (Witness.ofLits π) = true) →
      (∀ π ∈ πs, ∀ f ∈ s.obj, ∀ σ, f.eval (Witness.apply σ (Witness.ofLits π)) ≤ f.eval σ) →
      (∀ π ∈ πs, ∀ e ∈ s.core, ∃ e' ∈ s.db,
        sameUpToOrder e'.2 (Witness.substC (Witness.ofLits π) e.2).normalize = true) →
      runTop F obj s (lexLeaderSteps xs πs s.next) =
        some { s with db := lexLeaderDb xs πs s.next ++ s.db, next := s.next + 6 * πs.length }
  | [], s, _, _, _, _, _ => by simp [lexLeaderSteps, lexLeaderDb, runTop_nil]
  | π :: πs, s, hord, htcb, hpres, hobj, hcore => by
    rw [lexLeaderSteps, runTop_cons,
      stepTop_lexLeaderStep hord (hpres π List.mem_cons_self) (hobj π List.mem_cons_self)
        (hcore π List.mem_cons_self), Option.bind_some]
    simp only [State.addStrengthened, htcb, Bool.false_eq_true, ↓reduceIte]
    rw [show s.next + 6 = s.next + 5 + 1 from rfl,
      runTop_lexLeaderSteps
        (s := { s with
          db := (s.next + 5, (lexLeader xs π).normalize) :: s.db,
          next := s.next + 5 + 1, tcb := false }) hord rfl
        (fun π' h' => hpres π' (List.mem_cons_of_mem _ h'))
        (fun π' h' => hobj π' (List.mem_cons_of_mem _ h'))
        (fun π' h' e he =>
          let ⟨e', he', h⟩ := hcore π' (List.mem_cons_of_mem _ h') e he
          ⟨e', List.mem_cons_of_mem _ he', h⟩)]
    simp only [lexLeaderDb, List.append_assoc, List.singleton_append, List.length_cons]
    congr 2
    omega

private theorem exists_initDb_of_mem {F : List PBConstr} {D : PBConstr} (hD : D ∈ F) :
    ∃ e ∈ initDb F, e.2 = D.normalize := by
  obtain ⟨⟨D', i⟩, hi, rfl⟩ := List.mem_map.1 (List.zipIdx_map_fst (i := 0) (l := F) ▸ hD)
  exact ⟨(i + 1, D'.normalize), List.mem_map_of_mem hi, rfl⟩

private theorem exists_of_mem_initDb {F : List PBConstr} {e : ℕ × PBConstr}
    (he : e ∈ initDb F) : ∃ D ∈ F, e.2 = D.normalize := by
  obtain ⟨⟨D, i⟩, hD, rfl⟩ := List.mem_map.1 he
  exact ⟨D, List.fst_mem_of_mem_zipIdx hD, rfl⟩

/-- The state after the symmetry-breaking prefix: the order defined and loaded, the lex-leader
constraints added. -/
@[expose] def symmetryBreakingState (F : List PBConstr) (obj : Option Objective)
    (pres : Option (List ℕ)) (name : String) (xs : List ℕ)
    (πs : List (List (ℕ × Literal ℕ))) : State :=
  { State.init F obj pres with
    db := lexLeaderDb xs πs (F.length + 1) ++ initDb F,
    next := F.length + 1 + 6 * πs.length,
    orders := [(name, lexOrder xs.length)], order := some (lexLoaded xs),
    orderName := some name }

/-- **The checker accepts the symmetry-breaking prefix** for symmetries `π₁, …, πₖ` of the
formula `F` that leave the preserved variables alone and do not raise the objective: it defines
and loads the lexicographic order over `xs` and adds the lex-leader constraint of every `πᵢ` by
`dom`. -/
theorem runTop_symmetryBreaking {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {name : String} {xs : List ℕ} {πs : List (List (ℕ × Literal ℕ))}
    (hsym : ∀ π ∈ πs, MapsInto F π = true)
    (hpres : ∀ π ∈ πs, presFree pres (Witness.ofLits π) = true)
    (hobj : ∀ π ∈ πs, ∀ f ∈ obj, ∀ σ, f.eval (Witness.apply σ (Witness.ofLits π)) ≤ f.eval σ) :
    runTop F obj (State.init F obj pres) (symmetryBreaking name xs πs (F.length + 1)) =
      some (symmetryBreakingState F obj pres name xs πs) := by
  have hcore : ∀ π ∈ πs, ∀ e ∈ initDb F, ∃ e' ∈ initDb F,
      sameUpToOrder e'.2 (Witness.substC (Witness.ofLits π) e.2).normalize = true := by
    intro π hπ e he
    obtain ⟨D, hD, he2⟩ := exists_of_mem_initDb he
    obtain ⟨D', hD', hs⟩ := List.any_eq_true.1 (List.all_eq_true.1 (hsym π hπ) D hD)
    obtain ⟨e', he', he'2⟩ := exists_initDb_of_mem hD'
    exact ⟨e', he', he'2 ▸ he2 ▸ hs⟩
  rw [symmetryBreaking, runTop_cons,
    show stepTop F obj (State.init F obj pres) _ =
      some { State.init F obj pres with orders := [(name, lexOrder xs.length)] } by
      simp [stepTop, defCheck_lexOrder, State.init],
    Option.bind_some, runTop_cons,
    show stepTop F obj _ _ = some { State.init F obj pres with
        orders := [(name, lexOrder xs.length)], core := initDb F, order := some (lexLoaded xs),
        orderName := some name } by
      simp [stepTop, posLits, lexOrder, lexLoaded, State.init],
    Option.bind_some]
  exact runTop_lexLeaderSteps rfl rfl hpres hobj hcore

/-- **Symmetry breaking preserves the optimum**: for symmetries `π₁, …, πₖ` of `F` that do not
raise the objective, every solution `σ` of `F` gives a solution of `F` and of all the lex-leader
constraints whose objective value is at most that of `σ`. It is proved through the checker: the
symmetry-breaking prefix is accepted (`Cslib.Logic.PL.VeriPB.runTop_symmetryBreaking`), and the
lower-bound invariant of the accepted run (`Cslib.Logic.PL.VeriPB.InjInv.reaches`), which rests
on `Cslib.Logic.PL.VeriPB.SatObjPo.dom` for each `dom` step, gives the solution. -/
theorem exists_lexLeader_le {F : List PBConstr} {obj : Option Objective} {xs : List ℕ}
    {πs : List (List (ℕ × Literal ℕ))} (hsym : ∀ π ∈ πs, MapsInto F π = true)
    (hobj : ∀ π ∈ πs, ∀ f ∈ obj, ∀ σ, f.eval (Witness.apply σ (Witness.ofLits π)) ≤ f.eval σ)
    {σ : ℕ → Bool} (hσ : ∀ c ∈ F, c.Holds σ) :
    ∃ τ, (∀ c ∈ F, c.Holds τ) ∧ (∀ π ∈ πs, (lexLeader xs π).Holds τ) ∧
      objValue obj τ ≤ objValue obj σ := by
  obtain ⟨-, hinj⟩ := invariants_of_runTop (runTop_symmetryBreaking (pres := none)
    (name := "lex") (xs := xs) hsym (fun _ _ => rfl) hobj)
  rcases reaches_iff.1 (hinj.reaches hσ) with ⟨τ, hτ, hle⟩ | ⟨d, hd, -⟩
  · refine ⟨τ, holds_of_allHold_initDb fun e he => hτ e (List.mem_append_right _ he),
      fun π hπ => ?_, hle⟩
    obtain ⟨m, hm⟩ := mem_lexLeaderDb (n := F.length + 1) hπ
    exact (holds_normalize _ _).1 (hτ _ (List.mem_append_left _ hm))
  · simp [symmetryBreakingState, State.init] at hd

end VeriPB

end Cslib.Logic.PL

end
