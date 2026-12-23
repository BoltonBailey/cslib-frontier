/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.VeriPB

/-!
# Witnesses and orders for VeriPB redundance and dominance

Witness substitutions (`Cslib.Logic.PL.VeriPB.Witness`), preorder definitions
(`Cslib.Logic.PL.VeriPB.Order`), and loaded orders (`Cslib.Logic.PL.VeriPB.LoadedOrder`) for the
VeriPB 3.0 kernel-proof checker (`CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance`).

## Main definitions

* `Cslib.Logic.PL.VeriPB.WVal`, `Cslib.Logic.PL.VeriPB.Witness`: witness substitutions.
* `Cslib.Logic.PL.VeriPB.Order`, `Cslib.Logic.PL.VeriPB.Order.Good`: orders defined by `def_order`.
* `Cslib.Logic.PL.VeriPB.LoadedOrder`, `Cslib.Logic.PL.VeriPB.LoadedOrder.Good`: loaded orders.

## Main results

* `Cslib.Logic.PL.VeriPB.Witness.holds_substC`: satisfaction of a substituted constraint.
* `Cslib.Logic.PL.VeriPB.Order.holds_specC`, `Cslib.Logic.PL.VeriPB.Order.holds_instC`:
  semantics of instantiated order specifications and definitions.
* `Cslib.Logic.PL.VeriPB.LoadedOrder.isPreorder`,
  `Cslib.Logic.PL.VeriPB.LoadedOrder.le_apply_of_holds`:
  preorder properties and order-goal soundness.
-/

public section

namespace Cslib.Logic.PL

namespace VeriPB

open PBConstr

/-! ### Witnesses -/

/-- The value a witness gives a variable. -/
inductive WVal where
  /-- The constant `0`. -/
  | zero
  /-- The constant `1`. -/
  | one
  /-- A literal. -/
  | lit (l : Literal ℕ)
  deriving @[expose] DecidableEq, Repr

/-- A witness: a substitution of variables by `0`, `1` or literals, as a list of pairs; a
variable not listed is left alone. -/
abbrev Witness := List (ℕ × WVal)

namespace Witness

/-- The value the witness gives `v`, if any. -/
@[expose] def find (ω : Witness) (v : ℕ) : Option WVal := (ω.find? (·.1 == v)).map (·.2)

/-- The assignment `σ ∘ ω`: the value of `v` under `ω`, evaluated in `σ`. -/
@[expose] def apply (σ : ℕ → Bool) (ω : Witness) (v : ℕ) : Bool :=
  match ω.find v with
  | none => σ v
  | some .zero => false
  | some .one => true
  | some (.lit l) => Literal.eval σ l

/-- A term under the witness: the terms it becomes and the constant it contributes. -/
@[expose] def substTerm (ω : Witness) (t : ℕ × Literal ℕ) : List (ℕ × Literal ℕ) × ℕ :=
  match ω.find (termVar t) with
  | none => ([t], 0)
  | some .zero => ([], if termPos t then 0 else t.1)
  | some .one => ([], if termPos t then t.1 else 0)
  | some (.lit l) => ([(t.1, if termPos t then l else Std.Internal.Sat.Literal.negate l)], 0)

/-- **The constraint `D|ω`**: every term under the witness, constants moved into the degree. -/
@[expose] def substC (ω : Witness) (c : PBConstr) : PBConstr :=
  ⟨c.terms.flatMap fun t => (substTerm ω t).1,
    c.degree - (c.terms.map fun t => (substTerm ω t).2).sum⟩

theorem not_beq_eq_beq_not (x y : Bool) : (!x == y) = (x == !y) := by
  cases x <;> cases y <;> rfl

theorem termVal_apply (σ : ℕ → Bool) (ω : Witness) (t : ℕ × Literal ℕ) :
    termVal (apply σ ω) t = lhs σ (substTerm ω t).1 + (substTerm ω t).2 := by
  rcases t with ⟨a, v, b⟩
  rcases hf : ω.find v with _ | (_ | _ | l) <;> cases b <;>
    simp [substTerm, termVal, apply, Literal.eval, Std.Internal.Sat.Literal.negate, hf,
      not_beq_eq_beq_not]

theorem lhs_apply (σ : ℕ → Bool) (ω : Witness) (ts : List (ℕ × Literal ℕ)) :
    lhs (apply σ ω) ts = lhs σ (ts.flatMap fun t => (substTerm ω t).1) +
      (ts.map fun t => (substTerm ω t).2).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => grind [lhs_cons, termVal_apply, lhs_append]

/-- **Substitution and composition**: `σ` satisfies `D|ω` exactly when `σ ∘ ω` satisfies `D`. -/
theorem holds_substC (σ : ℕ → Bool) (ω : Witness) (c : PBConstr) :
    (substC ω c).Holds σ ↔ c.Holds (apply σ ω) := by
  grind [Holds, substC, lhs_apply]

/-- Every literal of `c` that the witness touches is set true by it. -/
@[expose] def touchedTrue (ω : Witness) (c : PBConstr) : Bool :=
  c.terms.all fun t =>
    match ω.find (termVar t) with
    | none => true
    | some .zero => !termPos t
    | some .one => termPos t
    | some (.lit _) => false

/-- If the witness sets every literal it touches true, it can only raise the left-hand side. -/
theorem Holds.apply_of_touchedTrue {σ : ℕ → Bool} {ω : Witness} {c : PBConstr}
    (h : touchedTrue ω c = true) (hc : c.Holds σ) : c.Holds (apply σ ω) := by
  suffices lhs σ c.terms ≤ lhs (apply σ ω) c.terms from hc.trans this
  simp only [touchedTrue, List.all_eq_true] at h
  generalize c.terms = ts at h ⊢
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hterm : termVal σ t ≤ termVal (apply σ ω) t := by
      rcases t with ⟨a, v, b⟩
      have ht := h (a, v, b) List.mem_cons_self
      rcases hf : ω.find v with _ | (_ | _ | l) <;> cases b <;> cases hσ : σ v <;>
        simp_all [termVal, apply, Literal.eval]
    grind [lhs_cons]

end Witness

/-! ### Orders -/

/-- The value of a witness entry under `σ`. -/
@[expose] def WVal.eval (σ : ℕ → Bool) : WVal → Bool
  | .zero => false
  | .one => true
  | .lit l => Literal.eval σ l

/-- The assignment `d` with the variables `ks` given the values `bs`, the first occurrence of a
variable counting; variables past the end of `bs` keep their value under `d`. -/
@[expose] def assignOn : List ℕ → List Bool → (ℕ → Bool) → ℕ → Bool
  | k :: ks, b :: bs, d, j => if j = k then b else assignOn ks bs d j
  | _, _, d, j => d j

theorem assignOn_of_not_mem {ks : List ℕ} {j : ℕ} (h : j ∉ ks) (bs : List Bool)
    (d : ℕ → Bool) : assignOn ks bs d j = d j := by
  fun_induction assignOn ks bs d j <;> grind

private theorem assignOn_congr {ks : List ℕ} {bs : List Bool} {j : ℕ} (h : j ∈ ks)
    (hl : ks.length ≤ bs.length) (d d' : ℕ → Bool) : assignOn ks bs d j = assignOn ks bs d' j := by
  induction ks generalizing bs with
  | nil => simp at h
  | cons k ks ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs => grind [assignOn]

theorem map_assignOn_of_disjoint {ks js : List ℕ} (h : ∀ j ∈ js, j ∉ ks) (bs : List Bool)
    (d : ℕ → Bool) : js.map (assignOn ks bs d) = js.map d :=
  List.map_congr_left fun j hj => assignOn_of_not_mem (h j hj) bs d

theorem map_assignOn {ks : List ℕ} {bs : List Bool} (hn : ks.Nodup)
    (hl : ks.length = bs.length) (d : ℕ → Bool) : ks.map (assignOn ks bs d) = bs := by
  induction ks generalizing bs with
  | nil => cases bs <;> simp_all
  | cons k ks ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at hl
    · simp only [List.nodup_cons] at hn
      simp only [List.map_cons, assignOn, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.map_congr_left (g := assignOn ks bs d)
          fun j hj => by simp [show j ≠ k from fun e => hn.1 (e ▸ hj)],
        ih hn.2 (by grind)]

namespace Witness

theorem apply_eq (σ : ℕ → Bool) (ω : Witness) (v : ℕ) :
    apply σ ω v = ((ω.find v).map (WVal.eval σ)).getD (σ v) := by
  rcases h : ω.find v with _ | (_ | _ | _) <;> simp [apply, h, WVal.eval]

theorem apply_nil (σ : ℕ → Bool) : apply σ [] = σ :=
  funext fun _ => rfl

/-- A witness that starts with the pairs of `ks` and `vs` gives the variables `ks` the values of
`vs`. -/
theorem apply_zip_append (σ : ℕ → Bool) (ks : List ℕ) (vs : List WVal) (ω : Witness) :
    apply σ (ks.zip vs ++ ω) = assignOn ks (vs.map (WVal.eval σ)) (apply σ ω) := by
  funext j
  induction ks generalizing vs with
  | nil => simp [assignOn]
  | cons k ks ih =>
    cases vs with
    | nil => simp [assignOn]
    | cons w vs => grind [assignOn, apply_eq, find]

/-- The literal `l↾ω`: `l` under the witness. -/
@[expose] def litVal (ω : Witness) (l : Literal ℕ) : WVal :=
  match ω.find l.1 with
  | none => .lit l
  | some .zero => if l.2 then .zero else .one
  | some .one => if l.2 then .one else .zero
  | some (.lit m) => .lit (if l.2 then m else Std.Internal.Sat.Literal.negate m)

theorem eval_litVal (σ : ℕ → Bool) (ω : Witness) (l : Literal ℕ) :
    (litVal ω l).eval σ = Literal.eval (apply σ ω) l := by
  rcases l with ⟨v, b⟩
  rcases h : ω.find v with _ | (_ | _ | ⟨u, c⟩) <;> cases b <;>
    simp [litVal, Literal.eval, apply_eq, h, WVal.eval, Std.Internal.Sat.Literal.negate,
      not_beq_eq_beq_not]

end Witness

/-- The positive literals of the variables `xs`, as witness values. -/
@[expose] def posVals (xs : List ℕ) : List WVal := xs.map fun x => .lit (x, true)

theorem map_eval_posVals (σ : ℕ → Bool) (xs : List ℕ) :
    (posVals xs).map (WVal.eval σ) = xs.map σ := by
  simp [posVals, Function.comp_def, WVal.eval, Literal.eval]

/-- A variable listed in `ks` gets the value of `f` under `assignOn ks (ks.map f)`. -/
theorem assignOn_map_self {ks : List ℕ} {j : ℕ} (h : j ∈ ks) (f d : ℕ → Bool) :
    assignOn ks (ks.map f) d j = f j := by
  induction ks with
  | nil => simp at h
  | cons k ks ih => grind [assignOn]

/-- **Deciding `∃ ρ, |ρ| = n ∧ p ρ`** over lists of booleans, by trying the lists of length `n`. -/
@[expose] def decExistsBools (p : List Bool → Prop) [DecidablePred p] :
    (n : ℕ) → Decidable (∃ ρ : List Bool, ρ.length = n ∧ p ρ)
  | 0 => decidable_of_iff (p [])
    ⟨fun h => ⟨[], rfl, h⟩, fun ⟨ρ, hρ, h⟩ => List.length_eq_zero_iff.1 hρ ▸ h⟩
  | n + 1 =>
    haveI := decExistsBools (fun ρ => p (false :: ρ) ∨ p (true :: ρ)) n
    decidable_of_iff (∃ ρ : List Bool, ρ.length = n ∧ (p (false :: ρ) ∨ p (true :: ρ)))
      ⟨fun ⟨ρ, hρ, h⟩ => h.elim (fun h => ⟨_, by simp [hρ], h⟩) fun h => ⟨_, by simp [hρ], h⟩,
        fun ⟨ρ, hρ, h⟩ => by
          match ρ, hρ with
          | false :: ρ, hρ => exact ⟨ρ, by simpa using hρ, .inl h⟩
          | true :: ρ, hρ => exact ⟨ρ, by simpa using hρ, .inr h⟩⟩

/-- **An order** `O⪯(u, v, a)` defined by `def_order` (§5.3): the left variables `u`, the right
variables `v`, the auxiliary variables `a`, the constraints of its specification `S⪯(u, v, a)`
and those of its definition `O⪯(u, v, a)`. It relates `x ⪯ y`
(`Cslib.Logic.PL.VeriPB.Order.Le`) when, for some values of `a`, the specification and the
definition hold with `u` taking the values `x` and `v` the values `y` (§5.4). An order without
auxiliary variables has an empty specification, and then `x ⪯ y` when the definition holds. -/
structure Order where
  /-- The left variables `u`. -/
  left : List ℕ
  /-- The right variables `v`. -/
  right : List ℕ
  /-- The auxiliary variables `a`. -/
  aux : List ℕ
  /-- The constraints `S⪯(u, v, a)` of the specification. -/
  spec : List PBConstr
  /-- The constraints `O⪯(u, v, a)` of the definition. -/
  defn : List PBConstr
  deriving @[expose] DecidableEq, Repr

namespace Order

/-- The variables `u`, `v` and `a`. -/
@[expose] def vars (O : Order) : List ℕ := O.left ++ O.right ++ O.aux

/-- The assignment giving `u` the values `x`, `v` the values `y`, `a` the values `ρ`, and every
other variable `false`. -/
@[expose] def inst (O : Order) (x y ρ : List Bool) : ℕ → Bool :=
  assignOn O.left x (assignOn O.right y (assignOn O.aux ρ fun _ => false))

/-- **The relation of an order on value vectors** (§5.4): `x ⪯ y` when some values `ρ` of the
auxiliary variables satisfy `S⪯(x, y, ρ) ∧ O⪯(x, y, ρ)`, that is, every constraint of the
specification and of the definition holds with `u` taking the values `x`, `v` the values `y` and
`a` the values `ρ`. -/
def Le (O : Order) (x y : List Bool) : Prop :=
  ∃ ρ : List Bool, ρ.length = O.aux.length ∧ ∀ D ∈ O.spec ++ O.defn, D.Holds (O.inst x y ρ)

theorem le_iff (O : Order) (x y : List Bool) :
    O.Le x y ↔ ∃ ρ : List Bool, ρ.length = O.aux.length ∧
      ∀ D ∈ O.spec ++ O.defn, D.Holds (O.inst x y ρ) := by rfl

instance (O : Order) (x y : List Bool) : Decidable (O.Le x y) :=
  @decidable_of_iff' _ _ (O.le_iff x y)
    (decExistsBools (fun ρ => ∀ D ∈ O.spec ++ O.defn, D.Holds (O.inst x y ρ)) O.aux.length)

/-- The syntactic conditions of CakePB's `check_good_aord`: `u` and `v` have the same length,
`u`, `v` and `a` are distinct variables, and the specification and the definition use no
others. -/
@[expose] def wellFormed (O : Order) : Bool :=
  O.left.length == O.right.length && decide O.vars.Nodup &&
    (O.spec ++ O.defn).all fun D => D.terms.all fun t => O.vars.contains (termVar t)

/-- The substitution of `u` by the values `a`, of `v` by `b`, and of the auxiliary variables by
`r`. -/
@[expose] def subst (O : Order) (a b r : List WVal) : Witness :=
  O.left.zip a ++ (O.right.zip b ++ O.aux.zip r)

/-- The specification instantiated with `u` replaced by `a`, `v` by `b` and the auxiliary
variables by `r`, such as `S⪯(z↾ω, z, a)` (`Cslib.Logic.PL.VeriPB.Order.holds_specC`). -/
@[expose] def specC (O : Order) (a b r : List WVal) : List PBConstr :=
  O.spec.map (Witness.substC (O.subst a b r))

/-- The definition instantiated with `u` replaced by `a`, `v` by `b` and the auxiliary variables
by `r`, such as `O⪯(z↾ω, z, a)` (`Cslib.Logic.PL.VeriPB.Order.holds_instC`). -/
@[expose] def instC (O : Order) (a b r : List WVal) : List PBConstr :=
  O.defn.map (Witness.substC (O.subst a b r))

/-- **A good order**: well formed, a specification (CakePB's `is_spec`: for all values of `u`
and `v`, some values of `a` satisfy it), and reflexive and transitive on the vectors as long as
`u`. `def_order` checks this (`Cslib.Logic.PL.VeriPB.Order.good_of_defCheck`). -/
structure Good (O : Order) : Prop where
  /-- The order is well formed. -/
  wf : O.wellFormed = true
  /-- The specification is satisfiable for all left and right values. -/
  spec : ∀ x y : List Bool, ∃ ρ : List Bool, ρ.length = O.aux.length ∧
    ∀ S ∈ O.spec, S.Holds (O.inst x y ρ)
  /-- The order is reflexive on vectors of length `O.left.length`. -/
  refl : ∀ x : List Bool, x.length = O.left.length → O.Le x x
  /-- The order is transitive on vectors of length `O.left.length`. -/
  trans : ∀ x y w : List Bool, x.length = O.left.length → y.length = O.left.length →
    w.length = O.left.length → O.Le x y → O.Le y w → O.Le x w

theorem wellFormed_iff {O : Order} : O.wellFormed = true ↔ O.left.length = O.right.length ∧
    O.vars.Nodup ∧ ∀ D ∈ O.spec ++ O.defn, ∀ t ∈ D.terms, termVar t ∈ O.vars := by
  simp only [wellFormed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, and_assoc]

/-- The auxiliary variables of a good order are distinct. -/
theorem Good.aux_nodup {O : Order} (h : O.Good) : O.aux.Nodup :=
  (List.nodup_append.1 (wellFormed_iff.1 h.wf).2.1).2.1

private theorem holds_subst {O : Order} (hwf : O.wellFormed = true) {a b r : List WVal}
    (ha : a.length = O.left.length) (hb : b.length = O.right.length)
    (hr : r.length = O.aux.length) (σ : ℕ → Bool) {D : PBConstr} (hD : D ∈ O.spec ++ O.defn) :
    (Witness.substC (O.subst a b r) D).Holds σ ↔
      D.Holds (O.inst (a.map (WVal.eval σ)) (b.map (WVal.eval σ)) (r.map (WVal.eval σ))) := by
  rw [Witness.holds_substC, subst, Witness.apply_zip_append, Witness.apply_zip_append,
    ← List.append_nil (O.aux.zip r), Witness.apply_zip_append, Witness.apply_nil]
  refine holds_congr fun t ht => ?_
  have hv := (wellFormed_iff.1 hwf).2.2 D hD t ht
  simp only [vars, List.mem_append] at hv
  unfold inst
  by_cases hl : termVar t ∈ O.left
  · exact assignOn_congr hl (by simp [ha]) _ _
  rw [assignOn_of_not_mem hl, assignOn_of_not_mem hl]
  by_cases hr' : termVar t ∈ O.right
  · exact assignOn_congr hr' (by simp [hb]) _ _
  rw [assignOn_of_not_mem hr', assignOn_of_not_mem hr']
  exact assignOn_congr (by grind) (by simp [hr]) _ _

/-- **Instantiating constraints of a well-formed order** agrees with evaluating `O.inst` at the
evaluated witness values. -/
private theorem holds_map_subst {O : Order} (hwf : O.wellFormed = true) {cs : List PBConstr}
    (hcs : ∀ D ∈ cs, D ∈ O.spec ++ O.defn) {a b r : List WVal}
    (ha : a.length = O.left.length) (hb : b.length = O.right.length)
    (hr : r.length = O.aux.length) (σ : ℕ → Bool) :
    (∀ G ∈ cs.map (Witness.substC (O.subst a b r)), G.Holds σ) ↔ ∀ D ∈ cs,
      D.Holds (O.inst (a.map (WVal.eval σ)) (b.map (WVal.eval σ)) (r.map (WVal.eval σ))) := by
  simp only [List.forall_mem_map]
  exact forall₂_congr fun D hD => holds_subst hwf ha hb hr σ (hcs D hD)

/-- **An instantiated specification** holds at `σ` exactly when the specification holds at the
values of `a`, `b` and `r` under `σ`. -/
theorem holds_specC {O : Order} (hwf : O.wellFormed = true) {a b r : List WVal}
    (ha : a.length = O.left.length) (hb : b.length = O.right.length)
    (hr : r.length = O.aux.length) (σ : ℕ → Bool) :
    (∀ G ∈ O.specC a b r, G.Holds σ) ↔ ∀ S ∈ O.spec,
      S.Holds (O.inst (a.map (WVal.eval σ)) (b.map (WVal.eval σ)) (r.map (WVal.eval σ))) :=
  holds_map_subst hwf (fun _ h => List.mem_append_left _ h) ha hb hr σ

/-- **An instantiated definition** holds at `σ` exactly when the definition holds at the values
of `a`, `b` and `r` under `σ`. -/
theorem holds_instC {O : Order} (hwf : O.wellFormed = true) {a b r : List WVal}
    (ha : a.length = O.left.length) (hb : b.length = O.right.length)
    (hr : r.length = O.aux.length) (σ : ℕ → Bool) :
    (∀ G ∈ O.instC a b r, G.Holds σ) ↔ ∀ D ∈ O.defn,
      D.Holds (O.inst (a.map (WVal.eval σ)) (b.map (WVal.eval σ)) (r.map (WVal.eval σ))) :=
  holds_map_subst hwf (fun _ h => List.mem_append_right _ h) ha hb hr σ

/-- The auxiliary variables do not occur in `c`. -/
@[expose] def avoids (O : Order) (c : PBConstr) : Bool :=
  c.terms.all fun t => !O.aux.contains (termVar t)

/-- A constraint without auxiliary variables does not see their values. -/
theorem holds_iff_of_avoids {O : Order} {c : PBConstr} (h : O.avoids c = true)
    {σ σ' : ℕ → Bool} (hag : ∀ v ∉ O.aux, σ' v = σ v) : c.Holds σ' ↔ c.Holds σ :=
  holds_congr fun t ht => hag _ (by simpa using List.all_eq_true.1 h t ht)

end Order

/-- **A loaded order** (`load_order`, §5.3): an order with the literals `z` it is applied to. It
relates the assignments `α ⪯ β` when `z↾α ⪯ z↾β` (§5.4). -/
structure LoadedOrder where
  /-- The order. -/
  order : Order
  /-- The literals `z`. -/
  lits : List (Literal ℕ)
  deriving @[expose] DecidableEq, Repr

namespace LoadedOrder

/-- The values `z↾σ` of the literals. -/
def vals (L : LoadedOrder) (σ : ℕ → Bool) : List Bool := L.lits.map (Literal.eval σ)

theorem vals_eq (L : LoadedOrder) (σ : ℕ → Bool) : L.vals σ = L.lits.map (Literal.eval σ) := by rfl

/-- **The relation of a loaded order on assignments**: `σ ⪯ τ` when `z↾σ ⪯ z↾τ`. -/
def Le (L : LoadedOrder) (σ τ : ℕ → Bool) : Prop := L.order.Le (L.vals σ) (L.vals τ)

theorem le_iff (L : LoadedOrder) (σ τ : ℕ → Bool) :
    L.Le σ τ ↔ L.order.Le (L.vals σ) (L.vals τ) := by rfl

/-- A good order loaded over as many literals as it has left variables, none of them on an
auxiliary variable, as CakePB's `guard_ord_t` requires. -/
structure Good (L : LoadedOrder) : Prop where
  /-- The underlying order is good. -/
  order : L.order.Good
  /-- The number of literals matches the order's arity. -/
  length : L.lits.length = L.order.left.length
  /-- None of the literals uses an auxiliary variable. -/
  lits_aux : ∀ l ∈ L.lits, l.1 ∉ L.order.aux

/-- The order goals `O⪯(z↾ω, z, a)` of `red` and `dom` (§5.4). With `S⪯(z↾ω, z, a)` they give
`σ ∘ ω ⪯ σ` (`Cslib.Logic.PL.VeriPB.LoadedOrder.le_apply_of_holds`). -/
@[expose] def leGoals (L : LoadedOrder) (ω : Witness) : List PBConstr :=
  L.order.instC (L.lits.map (Witness.litVal ω)) (L.lits.map .lit) (posVals L.order.aux)

/-- The specification `S⪯(z↾ω, z, a)`, the premises of the scope `scope leq` (§5.4). -/
@[expose] def leSpec (L : LoadedOrder) (ω : Witness) : List PBConstr :=
  L.order.specC (L.lits.map (Witness.litVal ω)) (L.lits.map .lit) (posVals L.order.aux)

/-- The constraints `O⪯(z, z↾ω, a)` that goal `#N + 1` of `dom` refutes (§5.4.2). -/
@[expose] def geGoals (L : LoadedOrder) (ω : Witness) : List PBConstr :=
  L.order.instC (L.lits.map .lit) (L.lits.map (Witness.litVal ω)) (posVals L.order.aux)

/-- The specification `S⪯(z, z↾ω, a)`, the premises of the scope `scope geq` (§5.4.2). -/
@[expose] def geSpec (L : LoadedOrder) (ω : Witness) : List PBConstr :=
  L.order.specC (L.lits.map .lit) (L.lits.map (Witness.litVal ω)) (posVals L.order.aux)

/-- The witness leaves the variables of `z` alone (§5.5.1, item 1c). -/
@[expose] def untouched (L : LoadedOrder) (ω : Witness) : Bool :=
  L.lits.all fun l => (ω.find l.1).isNone

theorem Good.le_refl {L : LoadedOrder} (hL : L.Good) (σ : ℕ → Bool) : L.Le σ σ :=
  hL.order.refl _ (by simp [vals, hL.length])

theorem Good.le_trans {L : LoadedOrder} (hL : L.Good) {σ τ ρ : ℕ → Bool} (h₁ : L.Le σ τ)
    (h₂ : L.Le τ ρ) : L.Le σ ρ :=
  hL.order.trans _ _ _ (by simp [vals, hL.length]) (by simp [vals, hL.length])
    (by simp [vals, hL.length]) h₁ h₂

/-- **A good loaded order is a preorder** on assignments. -/
theorem isPreorder {L : LoadedOrder} (hL : L.Good) : IsPreorder (ℕ → Bool) L.Le where
  refl := hL.le_refl
  trans _ _ _ := hL.le_trans

theorem map_eval_lit (σ : ℕ → Bool) (ls : List (Literal ℕ)) :
    (ls.map WVal.lit).map (WVal.eval σ) = ls.map (Literal.eval σ) := by
  simp [Function.comp_def, WVal.eval]

theorem map_eval_litVal (σ : ℕ → Bool) (ω : Witness) (ls : List (Literal ℕ)) :
    (ls.map (Witness.litVal ω)).map (WVal.eval σ) = ls.map (Literal.eval (Witness.apply σ ω)) := by
  simp [Function.comp_def, Witness.eval_litVal]

/-- **The order goals** with their specification give `σ ∘ ω ⪯ σ`, the values of the auxiliary
variables at `σ` witnessing it. -/
theorem le_apply_of_holds {L : LoadedOrder} (hL : L.Good) {ω : Witness} {σ : ℕ → Bool}
    (hs : ∀ G ∈ L.leSpec ω, G.Holds σ) (hg : ∀ G ∈ L.leGoals ω, G.Holds σ) :
    L.Le (Witness.apply σ ω) σ := by
  refine ⟨L.order.aux.map σ, by simp, ?_⟩
  have h := (Order.holds_map_subst (a := L.lits.map (Witness.litVal ω)) (b := L.lits.map .lit)
    (r := posVals L.order.aux) hL.order.wf (fun _ h => h) (by simp [hL.length])
    (by simp [hL.length, (Order.wellFormed_iff.1 hL.order.wf).1]) (by simp [posVals]) σ).1
    (List.map_append ▸ List.forall_mem_append.2 ⟨hs, hg⟩)
  simpa only [map_eval_lit, map_eval_litVal, map_eval_posVals, ← vals_eq] using h

/-- The witness gives no variable a literal on an auxiliary variable of the order (part of
CakePB's `fresh_aux`). -/
@[expose] def imageAvoids (L : LoadedOrder) (ω : Witness) : Bool :=
  ω.all fun e => match e.2 with
    | .lit l => !L.order.aux.contains l.1
    | _ => true

/-- Off the auxiliary variables, `σ ∘ ω` depends only on `σ` off them, if `ω` gives no variable
a literal on them. -/
theorem apply_agree {L : LoadedOrder} {ω : Witness} (hω : L.imageAvoids ω = true)
    {σ σ' : ℕ → Bool} (hag : ∀ v ∉ L.order.aux, σ' v = σ v) (v : ℕ) (hv : v ∉ L.order.aux) :
    Witness.apply σ' ω v = Witness.apply σ ω v := by
  simp only [Witness.apply_eq, Witness.find]
  cases hf : ω.find? (·.1 == v) with
  | none => simp [hag v hv]
  | some e =>
    have he := List.all_eq_true.1 hω e (List.mem_of_find?_eq_some hf)
    cases he2 : e.2 with
    | zero | one => simp [he2, WVal.eval]
    | lit l => simp [he2, WVal.eval, Literal.eval, hag l.1 (by simpa [he2] using he)]

theorem vals_agree {L : LoadedOrder} (hL : L.Good) {σ σ' : ℕ → Bool}
    (hag : ∀ v ∉ L.order.aux, σ' v = σ v) : L.vals σ' = L.vals σ :=
  List.map_congr_left fun l hl => by simp [Literal.eval, hag _ (hL.lits_aux l hl)]

theorem vals_apply_agree {L : LoadedOrder} (hL : L.Good) {ω : Witness}
    (hω : L.imageAvoids ω = true) {σ σ' : ℕ → Bool} (hag : ∀ v ∉ L.order.aux, σ' v = σ v) :
    L.vals (Witness.apply σ' ω) = L.vals (Witness.apply σ ω) :=
  vals_agree hL (apply_agree hω hag)

/-- **The specification of the order goals is satisfiable**: some values of the auxiliary
variables, given to `σ`, satisfy `S⪯(z↾ω, z, a)`. -/
theorem exists_leSpec {L : LoadedOrder} (hL : L.Good) {ω : Witness}
    (hω : L.imageAvoids ω = true) (σ : ℕ → Bool) :
    ∃ ρ : List Bool, ρ.length = L.order.aux.length ∧
      ∀ G ∈ L.leSpec ω, G.Holds (assignOn L.order.aux ρ σ) := by
  obtain ⟨ρ, hρ, hS⟩ := hL.order.spec (L.vals (Witness.apply σ ω)) (L.vals σ)
  have hag : ∀ v ∉ L.order.aux, assignOn L.order.aux ρ σ v = σ v :=
    fun v hv => assignOn_of_not_mem hv ρ σ
  refine ⟨ρ, hρ, (Order.holds_specC hL.order.wf (by simp [hL.length])
    (by simp [hL.length, (Order.wellFormed_iff.1 hL.order.wf).1]) (by simp [posVals]) _).2 ?_⟩
  simpa only [map_eval_lit, map_eval_litVal, map_eval_posVals, ← vals_eq,
    vals_apply_agree hL hω hag, vals_agree hL hag, map_assignOn hL.order.aux_nodup hρ.symm]
    using hS

/-- **The negated order goal, semantically**: if `σ ⪯ σ ∘ ω`, some values of the auxiliary
variables, given to `σ`, satisfy `S⪯(z, z↾ω, a)` and `O⪯(z, z↾ω, a)`. -/
theorem exists_ge_of_le {L : LoadedOrder} (hL : L.Good) {ω : Witness}
    (hω : L.imageAvoids ω = true) {σ : ℕ → Bool} (h : L.Le σ (Witness.apply σ ω)) :
    ∃ ρ : List Bool, ρ.length = L.order.aux.length ∧
      ∀ G ∈ L.geSpec ω ++ L.geGoals ω, G.Holds (assignOn L.order.aux ρ σ) := by
  obtain ⟨ρ, hρ, hSO⟩ := h
  have hag : ∀ v ∉ L.order.aux, assignOn L.order.aux ρ σ v = σ v :=
    fun v hv => assignOn_of_not_mem hv ρ σ
  refine ⟨ρ, hρ, ?_⟩
  rw [geSpec, geGoals, Order.specC, Order.instC, ← List.map_append,
    Order.holds_map_subst hL.order.wf (fun _ h => h) (by simp [hL.length])
      (by simp [hL.length, (Order.wellFormed_iff.1 hL.order.wf).1]) (by simp [posVals])]
  simpa only [map_eval_lit, map_eval_litVal, map_eval_posVals, ← vals_eq,
    vals_apply_agree hL hω hag, vals_agree hL hag, map_assignOn hL.order.aux_nodup hρ.symm]
    using hSO

theorem vals_apply_of_untouched {L : LoadedOrder} {ω : Witness} (h : L.untouched ω = true)
    (σ : ℕ → Bool) : L.vals (Witness.apply σ ω) = L.vals σ :=
  List.map_congr_left fun l hl => by
    simp [Literal.eval, Witness.apply_eq, Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h l hl)]

end LoadedOrder

end VeriPB

end Cslib.Logic.PL

end
