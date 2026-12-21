/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.TermEncoding
public import CslibFrontier.Computability.Complexity.Problems.TermGraphQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# A finite system of equations for a shared term graph

Use one fresh variable per vertex. The equation for a function row mentions each
argument by its vertex number, even if its expansion would be exponentially large.
The selected equality and all the row equations fit under a common function symbol.

## Main definitions

* `equations` records the selected equality and one definition per row.
* `symbolCode` numbers the symbols for a table with arbitrary bit strings as names.

## Main results

* `equations_unifiable_iff` shows that solving the system checks acyclicity of
  the entire table and finite unifiability of the two selected terms.
* `equations_logSpace` and `symbolTag_logSpace` bound the cost of writing the
  equation and recognizing its variables and function arities.
-/

public section

open Cslib.TermRewriting FirstOrder
open Cslib.ForMathlib.Relation (acyclic_of_rank)

namespace Cslib.Complexity.TermGraphUnification

variable {S : Type*} [Inhabited S]

private def rowTerm (G : TermGraph S) (x : ℕ) : (TermGraph.language S).Term (S ⊕ ℕ) :=
  if (G.row x).isVar then .var (.inl (G.row x).name)
  else .func (l := G.arity x) (G.row x).name fun i => .var (.inr (G.child x i))

-- Both columns start with a selected vertex. The remaining slots compare
-- each row variable to its definition, in table order.
private def column (G : TermGraph S) (x : ℕ) (right : Bool) :
    (TermGraph.language S).Term (S ⊕ ℕ) :=
  .func (l := G.rows.length + 1) (default : S)
    (Fin.cons (.var (.inr x)) fun i => if right then rowTerm G i else .var (.inr i.val))

/-- A single equation over the same ranked alphabet, with original variables on
the left of the sum and fresh vertex variables on the right. -/
def equations (G : TermGraph S) (u v : ℕ) : UnificationInstance (TermGraph.language S) (S ⊕ ℕ) :=
  ⟨column G u false, column G v true⟩

variable {G : TermGraph S} {u v : ℕ}

private theorem isUnifier_iff {β : Type*} (τ : S ⊕ ℕ → (TermGraph.language S).Term β) :
    IsUnifier τ (equations G u v).lhs (equations G u v).rhs ↔
      τ (.inr u) = τ (.inr v) ∧
      ∀ x < G.rows.length, τ (.inr x) = (rowTerm G x).subst τ := by
  have inj {n : ℕ} (f : (TermGraph.language S).Functions n) :
      Function.Injective (@Language.Term.func (TermGraph.language S) β n f) :=
    fun _ _ h => eq_of_heq (Language.Term.func.inj h).2.2
  simp only [IsUnifier, equations, column, Language.Term.subst, Bool.false_eq_true, ↓reduceIte]
  rw [(inj (n := G.rows.length + 1) (default : S)).eq_iff, funext_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Language.Term.subst, Fin.forall_iff]

-- Check all rows, even in disconnected components. Every function has a
-- strictly larger finite value than each argument.
private theorem acyclic_of_rows {β : Type*} (h : G.WellFormed)
    (τ : S ⊕ ℕ → (TermGraph.language S).Term β)
    (rows : ∀ x < G.rows.length, τ (.inr x) = (rowTerm G x).subst τ) :
    Relation.Acyclic G.Edge := by
  have rev : Relation.Acyclic (flip G.Edge) := by
    apply acyclic_of_rank (f := fun i => termSize (τ (.inr i)))
    rintro _ x ⟨hx, i, hi, rfl⟩
    have nf := h.func_of_slot hx hi
    rw [rows x hx, rowTerm, ite_eq_right (by simp [nf])]
    apply termSize_lt_of_mem_children
    change _ ∈ List.ofFn (fun j : Fin (G.arity x) => τ (.inr (G.child x j)))
    exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
  exact ⟨fun x path => rev.irrefl x (Relation.transGen_swap.mpr path)⟩

/-- For locally well-formed rows, finite solutions exist exactly when the graph is
acyclic and the selected terms unify. Only this specification unfolds the input. -/
theorem equations_unifiable_iff (h : G.WellFormed) (hu : u < G.rows.length)
    (hv : v < G.rows.length) :
    equations G u v ∈ Unifiable (TermGraph.language S) (S ⊕ ℕ) ↔
      ∃ H : G.Valid, ⟨H.term u, H.term v⟩ ∈ Unifiable (TermGraph.language S) S := by
  constructor
  · rintro ⟨τ, eq⟩
    obtain ⟨roots, rows⟩ := (isUnifier_iff τ).mp eq
    let H : G.Valid := ⟨h, acyclic_of_rows h τ rows⟩
    let σ := fun a => τ (.inl a)
    have value (x : ℕ) (hx : x < G.rows.length) : (H.term x).subst σ = τ (.inr x) := by
      induction x, hx using H.induction with
      | step y hy ih =>
        rw [H.term_eq hy, rows y hy, rowTerm]
        split
        · rfl
        · simp only [Language.Term.subst]
          congr 1
          exact funext fun i => ih i i.isLt
    exact ⟨H, mem_unifiable_of_isUnifier (σ := σ)
      ((value u hu).trans (roots.trans (value v hv).symm))⟩
  · rintro ⟨H, σ, eq⟩
    let τ := Sum.elim σ (fun i => (H.term i).subst σ)
    apply mem_unifiable_of_isUnifier (σ := τ)
    refine (isUnifier_iff τ).mpr ⟨eq, fun x hx => ?_⟩
    change (H.term x).subst σ = _
    rw [H.term_eq hx, rowTerm]
    split <;> rfl

-- The selected vertex is a constant. The self-loop on the other row
-- still makes the whole system insoluble.
attribute [local instance] Nat.decidableBallLT in
private example :
    let G : TermGraph (List Bool) := ⟨[⟨false, [], []⟩, ⟨false, [], [1]⟩]⟩
    equations G 0 0 ∉ Unifiable (TermGraph.language (List Bool)) (List Bool ⊕ ℕ) := by
  intro G
  have wf : G.WellFormed := by
    unfold G
    constructor <;> decide
  intro h
  obtain ⟨H, _⟩ := (equations_unifiable_iff wf (by decide) (by decide)).mp h
  exact H.acyclic.irrefl 1 (.single ⟨by decide, 0, by decide, rfl⟩)

/-! ### Numbering the larger alphabet -/

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInLogSpace
open TermGraphQuery

-- A final true bit keeps even a name ending in zeroes intact.
private def number (tag : ℕ) (payload : List Bool) : ℕ :=
  ofBits (encProd encNat encBits (tag, payload) ++ [true])

private theorem number_bits (tag : ℕ) (w : List Bool) :
    encNat (number tag w) = encProd encNat encBits (tag, w) ++ [true] :=
  bits_ofBits_append_true _

private def payload :
    (List Bool ⊕ ℕ) ⊕ (Σ n, (TermGraph.language (List Bool)).Functions n) → List Bool
  | .inl v => Cslib.Encoding.encSum encBits encNat v
  | .inr ⟨_, name⟩ => name

/-- A symbol number frames the binary tag (zero for variables, arity plus one for
functions), then the name, then a final true bit. A variable's name has a leading
bit distinguishing original names from binary vertex numbers. -/
def symbolCode : (List Bool ⊕ ℕ) ⊕ (Σ n, (TermGraph.language (List Bool)).Functions n) ↪ ℕ where
  toFun s := number (Unification.symbolTag s) (payload s)
  inj' := by
    intro x y h
    have e := congrArg encNat h
    simp only [number_bits, List.append_cancel_right_eq, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq] at e
    rcases x with x | ⟨n, x⟩ <;> rcases y with y | ⟨m, y⟩ <;>
      simp only [Unification.symbolTag, payload, EmbeddingLike.apply_eq_iff_eq, Nat.add_left_inj,
        Nat.succ_ne_zero, Nat.zero_ne_add_one, true_and, false_and] at e
    · rw [e]
    · obtain ⟨rfl, rfl⟩ := e
      rfl

/-- The first frame contains all the solver needs to distinguish variables
and read function arities. -/
theorem symbolTag_logSpace :
    ComputableInLogSpace Unification.symbolTag (Unification.encSymbol symbolCode) encNat := by
  refine of_undelimit fun s => ?_
  -- Rewrite the symbol number before reducing its bits. Unfolding the composite
  -- encoding with `change` makes elaboration traverse the binary computation.
  have eq : symbolCode s = number (Unification.symbolTag s) (payload s) := rfl
  rw [Unification.encSymbol, Function.Embedding.trans_apply, eq, number_bits, encProd_apply,
    List.append_assoc, Cslib.Encoding.undelimit_delimit_append]

section Space

variable {α : Type} {e : α ↪ List Bool} {tag i : α → ℕ} {w : α → List Bool}

private theorem number_logSpace (ht : ComputableInLogSpace tag e encUnary)
    (hw : ComputableInLogSpace w e encBits) :
    ComputableInLogSpace (fun a => number (tag a) (w a)) e encNat :=
  (((ht.unaryToBinary.pair hw).encoding_comp).bitsAppend (.const [true])).congr fun a =>
    number_bits (tag a) (w a)

@[local fun_prop]
private theorem ref_logSpace (hi : ComputableInLogSpace i e encUnary) :
    ComputableInLogSpace (fun a => symbolCode (.inl (.inr (i a)))) e encNat := by
  have h : ComputableInLogSpace (fun n : ℕ => Sum.inr n) encNat
      (Cslib.Encoding.encSum encBits encNat) :=
    .of_cons_true fun _ => rfl
  exact number_logSpace (.const 0) (h.comp' hi.unaryToBinary).encoding_comp

attribute [local fun_prop] child_logSpace

private theorem rowTerm_logSpace {g : α → TermGraph (List Bool)}
    (hg : ComputableInLogSpace g e encGraph) (hi : ComputableInLogSpace i e encUnary) :
    ComputableInLogSpace (fun a => Unification.termCode symbolCode (rowTerm (g a) (i a))) e
      (encList encNat) := by
  have hr := row_logSpace hg hi
  have name := encRow_name_logSpace.comp' hr
  have ar := arity_logSpace hg hi
  have args := ar.map_range
    (f := fun z => symbolCode (.inl (.inr ((g z.1).child (i z.1) z.2)))) (by fun_prop)
  have v := number_logSpace (.const 0) ((ComputableInLogSpace.const [false]).bitsAppend name)
  have f := number_logSpace (ar.unaryAdd (.const 1)) name
  refine ((encRow_isVar_logSpace.comp' hr).ite (listSingleton.comp' v) (f.listCons args)).congr
    fun a => ?_
  apply congrArg (encList encNat)
  simp only [rowTerm, Unification.termCode]
  split
  · rfl
  · simp only [Language.Term.listEncode, List.map_cons, ← List.map_eq_flatMap,
      ← List.map_coe_finRange_eq_range, List.map_map]
    rfl

-- The leading symbol records n + 1 arguments, so its tag is n + 2.
private theorem column_logSpace {x : Instance → ℕ}
    (hx : ComputableInLogSpace x encInstance encUnary) (right : Bool) :
    ComputableInLogSpace (fun p => column p.graph (x p) right) encInstance
      (Unification.encTerm symbolCode) := by
  have count := size_logSpace encInstance_graph_logSpace
  have body : ComputableInLogSpace
      (fun z : Instance × ℕ => Unification.termCode symbolCode
        (if right then rowTerm z.1.graph z.2 else .var (.inr z.2)))
      (encProd encInstance encUnary) (encList encNat) := by
    cases right
    · exact listSingleton.comp' (ref_logSpace (snd encInstance encUnary))
    · exact rowTerm_logSpace (encInstance_graph_logSpace.comp' (fst encInstance encUnary))
        (snd encInstance encUnary)
  have top := number_logSpace (count.unaryAdd (.const 2)) (.const [])
  have rows := count.flatMap_range_of_logSpace body
  refine (top.listCons ((ref_logSpace hx).listCons rows)).congr fun p => ?_
  apply congrArg (encList encNat)
  simp only [column, Unification.termCode, Language.Term.listEncode, List.finRange_succ,
    List.flatMap_cons, Fin.cons_zero, Fin.cons_succ, List.flatMap_map, List.map_cons,
    List.singleton_append, List.map_flatMap]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  rfl

end Space

/-- Write the equation directly from the table in deterministic logspace,
including when the table is malformed. -/
theorem equations_logSpace :
    ComputableInLogSpace (fun p : Instance => equations p.graph p.lhs p.rhs) encInstance
      (encUnificationInstance _ _ symbolCode) :=
  (ComputableInLogSpace.pair (column_logSpace encInstance_lhs_logSpace false)
    (column_logSpace encInstance_rhs_logSpace true)).congr fun _ => rfl

end Cslib.Complexity.TermGraphUnification
