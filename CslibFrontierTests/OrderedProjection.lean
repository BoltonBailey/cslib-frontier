/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Projection
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reduction
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.DomainInterpretation
import CslibFrontier.Logics.FirstOrder.Ordered.Projection
import CslibFrontier.Logics.FirstOrder.Ordered.QFNumeric.Tuple
import CslibFrontier.Tactic.FirstOrder
import Mathlib.ModelTheory.Graph
import Mathlib.Tactic.FinCases

/-! # Ordered domain-interpretation reductions, projections, and projection composition tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.OrderedProjection

open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered

private instance : Fact (2 ≤ 2) := ⟨le_rfl⟩
private instance : Fact (2 ≤ 3) := ⟨by decide⟩

private def zeroElt {L : Language} (M : Ordered.Structure L) : Fin M.size :=
  ⟨0, by have := M.size_ge_two; lia⟩

private def oneElt {L : Language} (M : Ordered.Structure L) : Fin M.size :=
  ⟨1, M.size_ge_two⟩

private def graphVocabulary : Vocabulary Language.graph where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, .adj⟩
      invFun := fun _ => 0
      left_inv := fun i => Subsingleton.elim _ i
      right_inv := fun ⟨_, .adj⟩ => rfl }

/-! ### Restricted-domain FO reduction with a numeric certificate and non-admissible check -/

section DomainReduction

private noncomputable def edge (s t : (language Language.graph).Term Empty) :
    (language Language.graph).Sentence :=
  Relations.formula₂ (Sum.inl adj : (language Language.graph).Relations 2) s t

private noncomputable def edgeZeroMax : Query Language.graph :=
  {N | (edge (zero _) (max _)).Realize N}

private noncomputable def edgeMaxZero : Query Language.graph :=
  {N | (edge (max _) (zero _)).Realize N}

private theorem realize_edge (N : Structure Language.graph)
    (s t : (language Language.graph).Term Empty) :
    (edge s t).Realize N ↔ RelMap adj ![s.realize (default : Empty → N), t.realize default] := by
  rw [edge, Sentence.Realize]
  exact Formula.realize_rel₂.trans Iff.rfl

private noncomputable def reverse : DomainInterpretation Language.graph Language.graph 2 where
  domain := Term.equal (.var 0) (zero _)
  rel
    | graphRel.adj => (LHom.sumInl : Language.graph →ᴸ language Language.graph).onFormula
        (Relations.formula₂ adj (.var (1, 1)) (.var (0, 1)))

private theorem exists_unrank_reverse {M : Structure Language.graph} :
    ∃ h : reverse.card M = M.size, ∀ i, reverse.unrank M i = ![zeroElt M, Fin.cast h i] := by
  refine DomainInterpretation.unrank_eq_of_strictMono (fun y => ![zeroElt M, y]) ?_ ?_ ?_
  · intro y
    change (Term.equal (.var 0) (zero _) : (language Language.graph).Formula (Fin 2)).Realize _
    simp only [Formula.realize_equal, Term.realize_var]
    exact Fin.ext rfl
  · intro x hx
    change (Term.equal (.var 0) (zero _) : (language Language.graph).Formula (Fin 2)).Realize x
      at hx
    simp only [Formula.realize_equal, Term.realize_var] at hx
    refine ⟨x 1, funext fun i => ?_⟩
    fin_cases i
    · exact (Fin.ext (congrArg Fin.val hx)).symm
    · rfl
  · intro y y' h
    simpa [lexRank_apply, Fin.sum_univ_two, zeroElt] using h

private theorem card_reverse (M : Structure Language.graph) : reverse.card M = M.size :=
  exists_unrank_reverse.1

private theorem unrank_reverse_one {M : Structure Language.graph} (i : Fin (reverse.card M)) :
    reverse.unrank M i 1 = Fin.cast (card_reverse M) i := by
  rw [exists_unrank_reverse.2 i]; rfl

private theorem admissible_reverse : reverse.Admissible :=
  fun M => (card_reverse M).symm ▸ M.size_ge_two

private noncomputable def reverseCertificate : reverse.Certificate where
  le := le _ (.var (0, 1)) (.var (1, 1))
  bit := bit _ (.var (0, 1)) (.var (1, 1))
  const c := Term.equal (.var 1)
    (match c with | .zero => zero _ | .one => one _ | .max => max _)
  realize_le M v := by
    simp only [Ordered.realize_le, Term.realize_var, unrank_reverse_one]
    exact Fin.cast_le_cast _
  realize_bit M v := by
    simp only [Ordered.realize_bit, Term.realize_var, unrank_reverse_one, Fin.val_cast]
  realize_const M c i := by
    simp only [Formula.realize_equal, Term.realize_var, unrank_reverse_one, Fin.ext_iff,
      Fin.val_cast]
    cases c
    · exact Iff.rfl
    · exact Iff.rfl
    · change i.val = M.size - 1 ↔ i.val = reverse.card M - 1
      have := card_reverse M
      constructor <;> intro h <;> lia

private theorem relMap_map_reverse {M : Structure Language.graph}
    (x : Fin 2 → reverse.map admissible_reverse M) :
    RelMap adj x ↔
      RelMap adj ![Fin.cast (card_reverse M) (x 1), Fin.cast (card_reverse M) (x 0)] := by
  change ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onFormula
    (Relations.formula₂ adj (Term.var ((1 : Fin 2), (1 : Fin 2))) (Term.var (0, 1)))).Realize
    (fun p : Fin 2 × Fin 2 => reverse.unrank M (x p.1) p.2) ↔ _
  rw [realize_inputFormula, Formula.realize_rel₂]
  simp only [Term.realize_var]
  exact iff_of_eq (congrArg (RelMap adj) (funext fun i => by
    fin_cases i <;> exact unrank_reverse_one _))

/-- Reversing edges reduces `edgeMaxZero` to `edgeZeroMax` via a restricted-domain certificate. -/
example : Reduces edgeMaxZero edgeZeroMax := by
  refine Reduces.of_interpretation admissible_reverse reverseCertificate fun M => ?_
  change (edge (max _) (zero _)).Realize M ↔
    (edge (zero _) (max _)).Realize (reverse.map admissible_reverse M)
  rw [realize_edge, realize_edge, relMap_map_reverse]
  have := card_reverse M
  refine iff_of_eq (congrArg (RelMap adj) (funext fun i => ?_))
  fin_cases i
  · exact Fin.ext (by change M.size - 1 = reverse.card M - 1; rw [this])
  · exact Fin.ext rfl

private noncomputable def onlyMax : DomainInterpretation Language.graph Language.graph 1 where
  domain := Term.equal (.var 0) (max _)
  rel _ := ⊥

private theorem card_onlyMax (M : Structure Language.graph) : onlyMax.card M = 1 := by
  refine (DomainInterpretation.unrank_eq_of_strictMono (I := onlyMax) (M := M)
    (fun _ _ => (max Language.graph).realize (default : Empty → Fin M.size)) ?_ ?_ ?_).1
  · exact fun _ => rfl
  · intro x hx
    refine ⟨0, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact hx.symm
  · intro i j h
    exact absurd h (by simp [Subsingleton.elim i j])

/-- A 1-element domain is not admissible and its encoded image never decodes. -/
example (a : EncodedStructure) :
    ¬onlyMax.Admissible ∧
    decode? graphVocabulary (onlyMax.encodedMap graphVocabulary graphVocabulary a) = none := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h ⟨2, le_refl _, ⟨fun _ => isEmptyElim ‹_›, fun _ _ => False⟩⟩
    rw [card_onlyMax] at this
    lia
  · by_cases h : graphVocabulary.WellFormed a ∧ 2 ≤ a.card
    · refine decode?_of_not_admissible _ fun h' => ?_
      have := h'.2
      rw [onlyMax.card_encodedMap _ _ h.1 h.2, card_onlyMax] at this
      lia
    · refine decode?_of_not_admissible _ fun h' => h ?_
      exact (onlyMax.wellFormed_encodedMap_iff _ _).mp h'.1

end DomainReduction

/-! ### Off-diagonal complement, edge copy, nullary copy, and conjunction non-projection -/

private def complementTree : ProjectionFormula qfNumericLanguage Language.graph (Fin 2 × Fin 1) :=
  .branch (Term.equal (.var (0, 0)) (.var (1, 0))) (.leaf (.const false))
    (.leaf (.rel Language.adj (fun i => (i, 0)) true))

private noncomputable def complement : FullTupleInterpretation Language.graph Language.graph 1 :=
  FullTupleInterpretation.ofQFProjection (L' := Language.graph) fun
    | graphRel.adj => complementTree

private theorem isQFProjection_complement : complement.IsQFProjection := by
  refine FullTupleInterpretation.isQFProjection_ofQFProjection _ fun R => ?_
  cases R
  exact .branch (BoundedFormula.IsAtomic.equal _ _).isQF (ProjectionFormula.isQF_leaf _)
    (ProjectionFormula.isQF_leaf _)

private theorem realize_complement {n : ℕ} [Fact (2 ≤ n)] [Language.graph.Structure (Fin n)]
    (x : Fin 2 × Fin 1 → Fin n) :
    (complement.rel Language.adj).Realize x ↔
      x (0, 0) ≠ x (1, 0) ∧ ¬RelMap Language.adj fun i => x (i, 0) := by
  rw [complement, FullTupleInterpretation.realize_rel_ofQFProjection]
  simp only [Language.adj, complementTree, ProjectionFormula.select]
  split_ifs with h
  · simp only [Formula.realize_equal, Term.realize_var] at h
    simp [h, InputLiteral.realize_const]
  · simp only [Formula.realize_equal, Term.realize_var] at h
    exact (InputLiteral.realize_rel_true _ _ _).trans ⟨fun h' => ⟨h, h'⟩, And.right⟩

@[instance_reducible]
private def graphStructure (n : ℕ) (E : Fin n → Fin n → Prop) :
    Language.graph.Structure (Fin n) where
  RelMap | .adj, x => E (x 0) (x 1)

private theorem relMap_graphStructure {n : ℕ} {E : Fin n → Fin n → Prop} (x : Fin 2 → Fin n) :
    RelMap (self := graphStructure n E) Language.adj x ↔ E (x 0) (x 1) := Iff.rfl

private def graphOn (n : ℕ) (hn : 2 ≤ n) (E : Fin n → Fin n → Prop) :
    Ordered.Structure Language.graph :=
  ⟨n, hn, graphStructure n E⟩

private theorem relMap_graphOn {n : ℕ} {hn : 2 ≤ n} {E : Fin n → Fin n → Prop}
    (x : Fin 2 → Fin (graphOn n hn E).size) : RelMap Language.adj x ↔ E (x 0) (x 1) := Iff.rfl

private abbrev edge12 : Ordered.Structure Language.graph :=
  graphOn 3 (by decide) fun a b => a = 1 ∧ b = 2

private abbrev noEdges : Ordered.Structure Language.graph :=
  graphOn 3 (by decide) fun _ _ => False

private abbrev edge01 : Ordered.Structure Language.graph :=
  graphOn 2 le_rfl fun a b => a = 0 ∧ b = 1

/-- Off-diagonal complement evaluated on `Fin 3` and `Fin 2`. -/
example :
    (letI := graphStructure 3 fun a b => a = 1 ∧ b = 2
     ¬(complement.rel Language.adj).Realize (fun p => (![1, 2] : Fin 2 → Fin 3) p.1) ∧
      (complement.rel Language.adj).Realize (fun p => (![2, 1] : Fin 2 → Fin 3) p.1) ∧
      ¬(complement.rel Language.adj).Realize (fun _ => (1 : Fin 3))) ∧
    (letI := graphStructure 2 fun a b => a = 0 ∧ b = 1
     ¬(complement.rel Language.adj).Realize (fun p => (![0, 1] : Fin 2 → Fin 2) p.1) ∧
      (complement.rel Language.adj).Realize (fun p => (![1, 0] : Fin 2 → Fin 2) p.1)) := by
  refine ⟨?_, ?_⟩
  · let := graphStructure 3 fun a b => a = 1 ∧ b = 2
    rw [realize_complement, realize_complement, realize_complement, relMap_graphStructure,
      relMap_graphStructure, relMap_graphStructure]
    decide
  · let := graphStructure 2 fun a b => a = 0 ∧ b = 1
    rw [realize_complement, realize_complement, relMap_graphStructure, relMap_graphStructure]
    decide

private inductive URel : ℕ → Type where
  | u : URel 1

private def unary : Language := ⟨fun _ => Empty, URel⟩
  deriving IsRelational

private abbrev uRel : unary.Relations 1 := .u

private noncomputable def copy : FullTupleInterpretation Language.graph unary 2 :=
  FullTupleInterpretation.ofProjection (L' := unary) fun
    | URel.u => .leaf (.rel Language.adj (fun i => (0, i)) false)

private theorem isProjection_copy : copy.IsProjection :=
  FullTupleInterpretation.isProjection_ofProjection _

private noncomputable abbrev copyMap :
    Ordered.Structure Language.graph → Ordered.Structure unary :=
  copy.toDomainInterpretation.map (copy.admissible_toDomainInterpretation two_pos)

private noncomputable def pairElt (M : Ordered.Structure Language.graph) (a b : Fin M.size) :
    copyMap M :=
  Fin.cast (FullTupleInterpretation.card_toDomainInterpretation M).symm (lexEquiv ![a, b])

private theorem relMap_copyMap (M : Ordered.Structure Language.graph) (a b : Fin M.size) :
    RelMap (M := copyMap M) uRel ![pairElt M a b] ↔ RelMap Language.adj ![a, b] := by
  rw [FullTupleInterpretation.relMap_map_toDomainInterpretation two_pos]
  change (copy.rel uRel).Realize _ ↔ _
  rw [copy, FullTupleInterpretation.realize_rel_ofProjection]
  change RelMap Language.adj _ ↔ _
  refine iff_of_eq (congrArg (RelMap Language.adj) (funext fun i => ?_))
  change lexEquiv.symm (Fin.cast (FullTupleInterpretation.card_toDomainInterpretation M)
    (Fin.cast (FullTupleInterpretation.card_toDomainInterpretation M).symm
      (lexEquiv ![a, b]))) i = ![a, b] i
  rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]

/-- Copy of edges onto pairs at lexicographic rank `5` (`![1, 2]`) on `Fin 3` and on `Fin 2`. -/
example :
    (pairElt edge12 ⟨1, by decide⟩ ⟨2, by decide⟩).val = 5 ∧
    RelMap (M := copyMap edge12) uRel ![pairElt edge12 ⟨1, by decide⟩ ⟨2, by decide⟩] ∧
    ¬RelMap (M := copyMap noEdges) uRel ![pairElt noEdges ⟨1, by decide⟩ ⟨2, by decide⟩] ∧
    RelMap (M := copyMap edge01) uRel ![pairElt edge01 ⟨0, by decide⟩ ⟨1, by decide⟩] ∧
    ¬RelMap (M := copyMap edge01) uRel ![pairElt edge01 ⟨1, by decide⟩ ⟨0, by decide⟩] := by
  refine ⟨by change lexRank (![1, 2] : Fin 2 → Fin 3) = 5; simp [lexRank_apply, Fin.sum_univ_two],
    ?_, ?_, ?_, ?_⟩
  · rw [relMap_copyMap, relMap_graphOn]; exact ⟨rfl, rfl⟩
  · rw [relMap_copyMap, relMap_graphOn]; exact id
  · rw [relMap_copyMap, relMap_graphOn]; exact ⟨rfl, rfl⟩
  · rw [relMap_copyMap, relMap_graphOn]
    exact fun h => absurd (congrArg Fin.val h.1) (by decide)

private inductive PRel : ℕ → Type where
  | p : PRel 0

private def nullary : Language := ⟨fun _ => Empty, PRel⟩
  deriving IsRelational

private abbrev pRel : nullary.Relations 0 := .p

private noncomputable def nullaryCopy (k : ℕ) : FullTupleInterpretation nullary nullary k :=
  FullTupleInterpretation.ofQFProjection (L' := nullary) fun
    | PRel.p => .leaf (.rel pRel Fin.elim0 false)

private theorem isQFProjection_nullaryCopy (k : ℕ) : (nullaryCopy k).IsQFProjection := by
  refine FullTupleInterpretation.isQFProjection_ofQFProjection _ fun R => ?_
  cases R; exact ProjectionFormula.isQF_leaf _

private def nullaryOn (b : Prop) : Ordered.Structure nullary :=
  ⟨2, le_rfl, { RelMap := fun | .p, _ => b }⟩

private noncomputable abbrev nullaryMap : Ordered.Structure nullary → Ordered.Structure nullary :=
  (nullaryCopy 1).toDomainInterpretation.map
    ((nullaryCopy 1).admissible_toDomainInterpretation one_pos)

private theorem relMap_nullaryMap (b : Prop) (x : Fin 0 → nullaryMap (nullaryOn b)) :
    RelMap pRel x ↔ b := by
  rw [FullTupleInterpretation.relMap_map_toDomainInterpretation one_pos]
  change ((nullaryCopy 1).rel pRel).Realize _ ↔ _
  rw [nullaryCopy, FullTupleInterpretation.realize_rel_ofQFProjection]
  exact Iff.rfl

/-- Nullary relation copy and dimension-0 non-admissibility. -/
example :
    RelMap (M := nullaryMap (nullaryOn True)) pRel ![] ∧
    ¬RelMap (M := nullaryMap (nullaryOn False)) pRel ![] ∧
    (nullaryCopy 0).IsQFProjection ∧
    ¬(nullaryCopy 0).toDomainInterpretation.Admissible :=
  ⟨(relMap_nullaryMap True _).mpr trivial,
    (relMap_nullaryMap False _).mp,
    isQFProjection_nullaryCopy 0,
    FullTupleInterpretation.not_admissible_toDomainInterpretation_zero _⟩

private inductive PQRel : ℕ → Type where
  | p : PQRel 1
  | q : PQRel 1

private def pq : Language := ⟨fun _ => Empty, PQRel⟩
  deriving IsRelational

private abbrev pqP : pq.Relations 1 := .p
private abbrev pqQ : pq.Relations 1 := .q

private noncomputable def conjFormula : (language pq).Formula (Fin 1 × Fin 1) :=
  (LHom.sumInl : pq →ᴸ language pq).onFormula
    (Relations.formula₁ pqP (.var (0, 0)) ⊓ Relations.formula₁ pqQ (.var (0, 0)))

private noncomputable def conj : FullTupleInterpretation pq unary 1 where
  rel | URel.u => conjFormula

@[instance_reducible]
private def pqStructure (a b : Bool) : pq.Structure (Fin 2) where
  RelMap
    | .p, _ => a = true
    | .q, _ => b = true

private def pqOn (a b : Bool) : Ordered.Structure pq := ⟨2, le_rfl, pqStructure a b⟩

private noncomputable abbrev conjMap : Ordered.Structure pq → Ordered.Structure unary :=
  conj.toDomainInterpretation.map (conj.admissible_toDomainInterpretation one_pos)

private theorem relMap_conjMap (a b : Bool) (y : Fin 1 → conjMap (pqOn a b)) :
    RelMap (M := conjMap (pqOn a b)) uRel y ↔ a = true ∧ b = true := by
  rw [FullTupleInterpretation.relMap_map_toDomainInterpretation one_pos]
  change conjFormula.Realize (M := Fin (pqOn a b).size) _ ↔ _
  rw [conjFormula, realize_inputFormula, Formula.realize_inf, Formula.realize_rel₁,
    Formula.realize_rel₁]
  exact Iff.rfl

private theorem relMap_of_eq {L : Language} {M N : Ordered.Structure L} (h : M = N) {r : ℕ}
    (R : L.Relations r) (x : Fin r → N) :
    RelMap R (Fin.cast (congrArg Ordered.Structure.size h).symm ∘ x) ↔ RelMap R x := by
  subst h; exact Iff.rfl

/-- `P(x) ∧ Q(x)` is quantifier-free yet not a projection map. -/
example : (conj.rel uRel).IsQF ∧ ¬IsProjectionMap conjMap := by
  refine ⟨by change BoundedFormula.IsQF ((LHom.sumInl : pq →ᴸ language pq).onFormula _); fo_qf, ?_⟩
  rintro ⟨k, J, hk, hJ, heq⟩
  have hpos : 0 < 2 ^ k := pow_pos two_pos k
  let x₀ : Fin 1 × Fin k → Fin 2 := fun p => lexEquiv.symm (⟨0, hpos⟩ : Fin (2 ^ k)) p.2
  obtain ⟨l, hl⟩ := hJ.exists_literal uRel x₀
  have key (a b : Bool) :
      letI := pqStructure a b
      l.Realize x₀ ↔ a = true ∧ b = true := by
    let := pqStructure a b
    let M := pqOn a b
    let y : Fin 1 → J.toDomainInterpretation.map
        (J.admissible_toDomainInterpretation hk) M :=
      fun _ => Fin.cast (FullTupleInterpretation.card_toDomainInterpretation M).symm ⟨0, hpos⟩
    rw [← hl, ← relMap_conjMap a b
        (Fin.cast (congrArg Ordered.Structure.size (congrFun heq M)).symm ∘ y),
      relMap_of_eq (congrFun heq M) uRel y,
      FullTupleInterpretation.relMap_map_toDomainInterpretation hk]
    exact Iff.rfl
  cases l with
  | const c =>
    have h₀ := key false false
    have h₁ := key true true
    simp only [InputLiteral.Realize, Bool.false_eq_true, and_self, iff_false, iff_true] at h₀ h₁
    exact h₀ h₁
  | rel R args neg =>
    cases R <;> cases neg <;>
      have h₀ := key false true <;> have h₁ := key true false <;> have h₂ := key true true <;>
      simp [InputLiteral.Realize, RelMap] at h₀ h₁ h₂

/-! ### `QFNumeric.onFullTuple`, projection composition, and projection reductions -/

private theorem lexRank_pair3 (a b : Fin 3) :
    lexRank (![a, b] : Fin 2 → Fin 3) = 3 * a.val + b.val := by
  rw [lexRank_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.rev, Fin.val_zero, Fin.val_one]
  lia

/-- Guard-vocabulary `succ` and `QFNumeric.onFullTuple 2` carry/boundary checks on `Fin 3`. -/
example (y : Fin 2 → Fin 3) :
    let σ : qfNumericLanguage.Formula (Fin 2) := QFNumeric.succ (.var 0) (.var 1)
    Formula.Realize (toNumeric σ) (![1, 2] : Fin 2 → Fin 3) ∧
    ¬Formula.Realize (toNumeric σ) (![2, 0] : Fin 2 → Fin 3) ∧
    (QFNumeric.onFullTuple 2 σ).IsQF ∧
    (QFNumeric.onFullTuple 2 σ).Realize
      (fun p => (![![0, 2], ![1, 0] ] : Fin 2 → Fin 2 → Fin 3) p.1 p.2) ∧
    ¬(QFNumeric.onFullTuple 2 σ).Realize
      (fun p => (![![0, 1], ![1, 0] ] : Fin 2 → Fin 2 → Fin 3) p.1 p.2) ∧
    ¬(QFNumeric.onFullTuple 2 σ).Realize
      (fun p => (![![2, 2], y] : Fin 2 → Fin 2 → Fin 3) p.1 p.2) := by
  have hqf : (QFNumeric.succ (.var 0) (.var 1) : qfNumericLanguage.Formula (Fin 2)).IsQF :=
    (QFNumeric.isAtomic_succ _ _).isQF
  let : Fact (2 ≤ 3 ^ 2) := ⟨by decide⟩
  refine ⟨by
      simp only [realize_toNumeric_formula, QFNumeric.realize_succ, Term.realize_var]
      decide,
    by
      simp only [realize_toNumeric_formula, QFNumeric.realize_succ, Term.realize_var]
      decide,
    QFNumeric.isQF_onFullTuple hqf, ?_, ?_, ?_⟩
  · rw [QFNumeric.realize_onFullTuple hqf _ two_pos, QFNumeric.realize_succ]
    simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    change lexRank (![0, 2] : Fin 2 → Fin 3) + 1 = lexRank (![1, 0] : Fin 2 → Fin 3)
    rw [lexRank_pair3, lexRank_pair3]
    decide
  · rw [QFNumeric.realize_onFullTuple hqf _ two_pos, QFNumeric.realize_succ]
    simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ¬(lexRank (![0, 1] : Fin 2 → Fin 3) + 1 = lexRank (![1, 0] : Fin 2 → Fin 3))
    rw [lexRank_pair3, lexRank_pair3]
    decide
  · rw [QFNumeric.realize_onFullTuple hqf _ two_pos, QFNumeric.realize_succ]
    simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ¬(lexRank (![2, 2] : Fin 2 → Fin 3) + 1 = lexRank y)
    rw [lexRank_pair3]
    have hy := lexRank_lt y
    dsimp only [Fin.val_two]
    lia

/-- `QFNumeric.onFullTuple 2` checks for `≤`, `0`, and `max` on `Fin 3`. -/
example :
    let φle : qfNumericLanguage.Formula (Fin 2) := QFNumeric.le (.var 0) (.var 1)
    let φzero : qfNumericLanguage.Formula (Fin 1) := Term.equal (.var 0) QFNumeric.zero
    let φmax : qfNumericLanguage.Formula (Fin 1) := Term.equal (.var 0) QFNumeric.max
    (QFNumeric.onFullTuple 2 φle).Realize
      (fun p => (![![0, 2], ![1, 0] ] : Fin 2 → Fin 2 → Fin 3) p.1 p.2) ∧
    ¬(QFNumeric.onFullTuple 2 φle).Realize
      (fun p => (![![1, 0], ![0, 2] ] : Fin 2 → Fin 2 → Fin 3) p.1 p.2) ∧
    (QFNumeric.onFullTuple 2 φzero).Realize (fun p => (![0, 0] : Fin 2 → Fin 3) p.2) ∧
    ¬(QFNumeric.onFullTuple 2 φzero).Realize (fun p => (![0, 1] : Fin 2 → Fin 3) p.2) ∧
    (QFNumeric.onFullTuple 2 φmax).Realize (fun p => (![2, 2] : Fin 2 → Fin 3) p.2) ∧
    ¬(QFNumeric.onFullTuple 2 φmax).Realize (fun p => (![2, 1] : Fin 2 → Fin 3) p.2) := by
  have hle : (QFNumeric.le (.var 0) (.var 1) : qfNumericLanguage.Formula (Fin 2)).IsQF :=
    (QFNumeric.isAtomic_le _ _).isQF
  have hzero : (Term.equal (.var 0) QFNumeric.zero : qfNumericLanguage.Formula (Fin 1)).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have hmax : (Term.equal (.var 0) QFNumeric.max : qfNumericLanguage.Formula (Fin 1)).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  let : Fact (2 ≤ 3 ^ 2) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [QFNumeric.realize_onFullTuple hle _ two_pos, QFNumeric.realize_le]
    simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.le_def]
    change lexRank (![0, 2] : Fin 2 → Fin 3) ≤ lexRank (![1, 0] : Fin 2 → Fin 3)
    rw [lexRank_pair3, lexRank_pair3]
    decide
  · rw [QFNumeric.realize_onFullTuple hle _ two_pos, QFNumeric.realize_le]
    simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.le_def]
    change ¬(lexRank (![1, 0] : Fin 2 → Fin 3) ≤ lexRank (![0, 2] : Fin 2 → Fin 3))
    rw [lexRank_pair3, lexRank_pair3]
    decide
  · rw [QFNumeric.realize_onFullTuple hzero (fun _ => (![0, 0] : Fin 2 → Fin 3)) two_pos,
      Formula.realize_equal, Fin.ext_iff, QFNumeric.realize_zero_val]
    change lexRank (![0, 0] : Fin 2 → Fin 3) = 0
    rw [lexRank_pair3]
    decide
  · rw [QFNumeric.realize_onFullTuple hzero (fun _ => (![0, 1] : Fin 2 → Fin 3)) two_pos,
      Formula.realize_equal, Fin.ext_iff, QFNumeric.realize_zero_val]
    change ¬(lexRank (![0, 1] : Fin 2 → Fin 3) = 0)
    rw [lexRank_pair3]
    decide
  · rw [QFNumeric.realize_onFullTuple hmax (fun _ => (![2, 2] : Fin 2 → Fin 3)) two_pos,
      Formula.realize_equal, Fin.ext_iff, QFNumeric.realize_max_val]
    change lexRank (![2, 2] : Fin 2 → Fin 3) = 3 ^ 2 - 1
    rw [lexRank_pair3]
    decide
  · rw [QFNumeric.realize_onFullTuple hmax (fun _ => (![2, 1] : Fin 2 → Fin 3)) two_pos,
      Formula.realize_equal, Fin.ext_iff, QFNumeric.realize_max_val]
    change ¬(lexRank (![2, 1] : Fin 2 → Fin 3) = 3 ^ 2 - 1)
    rw [lexRank_pair3]
    decide

private noncomputable def copyQF : FullTupleInterpretation Language.graph unary 2 :=
  FullTupleInterpretation.ofQFProjection (L' := unary) fun
    | URel.u => .leaf (.rel Language.adj (fun i => (0, i)) false)

private theorem isQFProjection_copyQF : copyQF.IsQFProjection := by
  refine FullTupleInterpretation.isQFProjection_ofQFProjection _ fun R => ?_
  cases R; exact ProjectionFormula.isQF_leaf _

private def succFilterTree : ProjectionFormula qfNumericLanguage unary (Fin 2 × Fin 1) :=
  .branch (QFNumeric.succ (.var (0, 0)) (.var (1, 0)))
    (.leaf (.rel uRel (fun _ => (1, 0)) false))
    (.leaf (.const false))

private noncomputable def succFilter : FullTupleInterpretation unary Language.graph 1 :=
  FullTupleInterpretation.ofQFProjection (L' := Language.graph) fun
    | graphRel.adj => succFilterTree

private theorem isQFProjection_succFilter : succFilter.IsQFProjection := by
  refine FullTupleInterpretation.isQFProjection_ofQFProjection _ fun R => ?_
  cases R
  exact .branch (QFNumeric.isAtomic_succ _ _).isQF (ProjectionFormula.isQF_leaf _)
    (ProjectionFormula.isQF_leaf _)

private theorem realize_succFilter {n : ℕ} [Fact (2 ≤ n)] [unary.Structure (Fin n)]
    (x : Fin 2 × Fin 1 → Fin n) :
    (succFilter.rel Language.adj).Realize x ↔
      (x (0, 0)).val + 1 = (x (1, 0)).val ∧ RelMap uRel (fun _ => x (1, 0)) := by
  rw [succFilter, FullTupleInterpretation.realize_rel_ofQFProjection]
  simp only [succFilterTree, ProjectionFormula.select]
  split_ifs with h
  · simp only [QFNumeric.realize_succ, Term.realize_var] at h
    exact (InputLiteral.realize_rel_false _ _ _).trans ⟨fun h' => ⟨h, h'⟩, And.right⟩
  · simp only [QFNumeric.realize_succ, Term.realize_var] at h
    simp only [InputLiteral.realize_const, Bool.false_eq_true, false_iff, not_and]
    exact fun h' => False.elim (h h')

/-- Composing `succFilter` with `copyQF` evaluates carry successor on `Fin 3`. -/
example :
    ∃ K : FullTupleInterpretation Language.graph Language.graph (1 * 2), K.IsQFProjection ∧
      (letI := graphStructure 3 (fun a b => (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 0))
       (K.rel Language.adj).Realize
         (fun ⟨a, m⟩ => (![![0, 2], ![1, 0] ] : Fin 2 → Fin 2 → Fin 3) a
           (finProdFinEquiv.symm m).2) ∧
       ¬(K.rel Language.adj).Realize
         (fun ⟨a, m⟩ => (![![0, 1], ![1, 0] ] : Fin 2 → Fin 2 → Fin 3) a
           (finProdFinEquiv.symm m).2) ∧
       ¬(K.rel Language.adj).Realize
         (fun ⟨a, m⟩ => (![![2, 2], ![0, 0] ] : Fin 2 → Fin 2 → Fin 3) a
           (finProdFinEquiv.symm m).2)) := by
  obtain ⟨K, hK, hKrel⟩ := FullTupleInterpretation.IsQFProjection.comp
    isQFProjection_succFilter two_pos isQFProjection_copyQF
  have hspec : ∀ (E : Fin 3 → Fin 3 → Prop) (x y : Fin 2 → Fin 3),
      letI := graphStructure 3 E
      (K.rel Language.adj).Realize
        (fun ⟨a, m⟩ => (![x, y] : Fin 2 → Fin 2 → Fin 3) a (finProdFinEquiv.symm m).2) ↔
        lexRank x + 1 = lexRank y ∧ E (y 0) (y 1) := by
    intro E x y
    let := graphStructure 3 E
    let v : Fin 2 → Fin 1 → Fin 2 → Fin 3 := fun a _ i => (![x, y] : Fin 2 → Fin 2 → Fin 3) a i
    have hv : (fun (⟨a, m⟩ : Fin 2 × Fin (1 * 2)) =>
        (![x, y] : Fin 2 → Fin 2 → Fin 3) a (finProdFinEquiv.symm m).2) =
        fun p => flattenTuple (v p.1) p.2 := by funext ⟨a, m⟩; rfl
    rw [hKrel, hv, succFilter.realize_comp_rel copyQF two_pos Language.adj v]
    let := copyQF.inputStructure (n := 3)
    let : Fact (2 ≤ 3 ^ 2) := ⟨by decide⟩
    rw [realize_succFilter]
    have hrel : RelMap uRel (fun _ : Fin 1 => lexEquiv (v 1 0)) ↔ E (y 0) (y 1) := by
      change (copyQF.rel uRel).Realize
        (fun p : Fin 1 × Fin 2 => lexEquiv.symm (lexEquiv (v 1 0)) p.2) ↔ _
      simp only [Equiv.symm_apply_apply]
      rw [copyQF, FullTupleInterpretation.realize_rel_ofQFProjection]
      exact Iff.rfl
    rw [hrel]
    exact Iff.rfl
  refine ⟨K, hK, ?_⟩
  let E : Fin 3 → Fin 3 → Prop := fun a b => (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 0)
  have hcarry := hspec E ![0, 2] ![1, 0]
  have hgap := hspec E ![0, 1] ![1, 0]
  have hmax := hspec E ![2, 2] ![0, 0]
  let := graphStructure 3 E
  rw [hcarry, hgap, hmax, lexRank_pair3, lexRank_pair3, lexRank_pair3, lexRank_pair3,
    lexRank_pair3]
  decide

private noncomputable abbrev complementMap :
    Ordered.Structure Language.graph → Ordered.Structure Language.graph :=
  complement.toDomainInterpretation.map (complement.admissible_toDomainInterpretation one_pos)

private theorem size_complementMap (M : Ordered.Structure Language.graph) :
    (complementMap M).size = M.size :=
  (FullTupleInterpretation.card_toDomainInterpretation M).trans (pow_one M.size)

private theorem relMap_complementMap (M : Ordered.Structure Language.graph) (a b : Fin M.size) :
    RelMap (M := complementMap M) Language.adj
      ![Fin.cast (size_complementMap M).symm a, Fin.cast (size_complementMap M).symm b] ↔
      a ≠ b ∧ ¬RelMap Language.adj ![a, b] := by
  let hc : (complementMap M).size = M.size ^ 1 :=
    FullTupleInterpretation.card_toDomainInterpretation M
  refine (complement.relMap_map_toDomainInterpretation one_pos Language.adj _).trans ?_
  change (complement.rel Language.adj).Realize
    (fun p => lexEquiv.symm (Fin.cast hc
      (![Fin.cast (size_complementMap M).symm a,
         Fin.cast (size_complementMap M).symm b] p.1)) p.2) ↔ _
  rw [realize_complement]
  have hcoord (i : Fin 2) :
      lexEquiv.symm (Fin.cast hc
        (![Fin.cast (size_complementMap M).symm a,
           Fin.cast (size_complementMap M).symm b] i)) 0 = (![a, b] : Fin 2 → Fin M.size) i := by
    apply Fin.ext
    rw [lexEquiv_symm_apply_val]
    simp only [Fin.rev, Fin.val_zero, zero_add, tsub_self, pow_zero, Nat.div_one, Fin.val_cast]
    fin_cases i
    · exact Nat.mod_eq_of_lt a.isLt
    · exact Nat.mod_eq_of_lt b.isLt
  rw [hcoord 0, hcoord 1]
  refine and_congr Iff.rfl (not_congr (iff_of_eq (congrArg (RelMap Language.adj) ?_)))
  funext i; exact hcoord i

/-- Double off-diagonal complement erases diagonal loops on `Fin 3`. -/
example :
    ∃ K : FullTupleInterpretation Language.graph Language.graph 1, K.IsProjection ∧
      (letI := graphStructure 3 (fun a b => (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 1))
       (K.rel Language.adj).Realize (fun p => (![1, 2] : Fin 2 → Fin 3) p.1) ∧
       ¬(K.rel Language.adj).Realize (fun p => (![2, 1] : Fin 2 → Fin 3) p.1) ∧
       ¬(K.rel Language.adj).Realize (fun _ => (1 : Fin 3))) := by
  obtain ⟨K, hK, hKrel⟩ := FullTupleInterpretation.IsProjection.comp
    isQFProjection_complement.isProjection one_pos isQFProjection_complement.isProjection
  have hspec : ∀ {n : ℕ} [Fact (2 ≤ n)] (E : Fin n → Fin n → Prop) (a b : Fin n),
      letI := graphStructure n E
      (K.rel Language.adj).Realize (fun p => (![a, b] : Fin 2 → Fin n) p.1) ↔ a ≠ b ∧ E a b := by
    intro n _ E a b
    let := graphStructure n E
    let v : Fin 2 → Fin 1 → Fin 1 → Fin n := fun i _ _ => (![a, b] : Fin 2 → Fin n) i
    have hv : (fun p : Fin 2 × Fin (1 * 1) => (![a, b] : Fin 2 → Fin n) p.1) =
        fun p => flattenTuple (v p.1) p.2 := by
      funext ⟨i, _⟩
      rfl
    rw [hKrel, hv, complement.realize_comp_rel complement one_pos Language.adj v]
    let := complement.inputStructure (n := n)
    let : Fact (2 ≤ n ^ 1) := ⟨FullTupleInterpretation.two_le_pow (n := n) one_pos⟩
    rw [realize_complement]
    have hlex (i : Fin 2) :
        lexEquiv (v i 0) = Fin.cast (pow_one n).symm ((![a, b] : Fin 2 → Fin n) i) := by
      apply Fin.ext
      change lexRank (v i 0) = ((![a, b] : Fin 2 → Fin n) i).val
      rw [lexRank_apply, Fin.sum_univ_one]
      simp only [v, Fin.rev, Fin.val_zero, zero_add, tsub_self, pow_zero, mul_one]
    have hneq : (lexEquiv (v 0 0) ≠ lexEquiv (v 1 0)) ↔ a ≠ b := by
      rw [hlex 0, hlex 1]
      exact ⟨fun h hab => h (congrArg _ hab), fun h h' => h (Fin.cast_injective _ h')⟩
    have hadj : RelMap Language.adj (fun i : Fin 2 => lexEquiv (v i 0)) ↔ (a ≠ b ∧ ¬E a b) := by
      change (complement.rel Language.adj).Realize
        (fun p : Fin 2 × Fin 1 => lexEquiv.symm (lexEquiv (v p.1 0)) p.2) ↔ _
      simp only [Equiv.symm_apply_apply]
      rw [realize_complement, relMap_graphStructure]
      rfl
    rw [hneq, hadj]
    by_cases hab : a = b
    · simp only [hab, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
    · simp only [hab, ne_eq, not_false_eq_true, true_and, Classical.not_not]
  refine ⟨K, hK, ?_⟩
  let E : Fin 3 → Fin 3 → Prop := fun a b => (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 1)
  have h12 := hspec E 1 2
  have h21 := hspec E 2 1
  have h11 := hspec E 1 1
  have hdiag : (fun _ : Fin 2 × Fin 1 => (1 : Fin 3)) =
      (fun p => (![1, 1] : Fin 2 → Fin 3) p.1) := by
    funext ⟨i, _⟩
    fin_cases i <;> rfl
  let := graphStructure 3 E
  exact ⟨h12.mpr (by decide), mt h21.mp (by decide), by
    rw [hdiag]
    exact mt h11.mp (by decide)⟩

/-- `copyMap ∘ complementMap` evaluates at rank `5` (`![1, 2]`) and diagonal rank `0`. -/
example :
    let a12 (M : Ordered.Structure Language.graph) (hM : M.size = 3) :
        (copyMap ∘ complementMap) M :=
      pairElt (complementMap M)
        (Fin.cast (size_complementMap M).symm ⟨1, by lia⟩)
        (Fin.cast (size_complementMap M).symm ⟨2, by lia⟩)
    let a00 : (copyMap ∘ complementMap) noEdges :=
      pairElt (complementMap noEdges)
        (Fin.cast (size_complementMap noEdges).symm ⟨0, by decide⟩)
        (Fin.cast (size_complementMap noEdges).symm ⟨0, by decide⟩)
    (a12 edge12 rfl).val = 5 ∧
    ¬RelMap (M := (copyMap ∘ complementMap) edge12) uRel ![a12 edge12 rfl] ∧
    RelMap (M := (copyMap ∘ complementMap) noEdges) uRel ![a12 noEdges rfl] ∧
    ¬RelMap (M := (copyMap ∘ complementMap) noEdges) uRel ![a00] := by
  dsimp only [Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change lexRank ![Fin.cast (size_complementMap edge12).symm ⟨1, by decide⟩,
      Fin.cast (size_complementMap edge12).symm ⟨2, by decide⟩] = 5
    rw [lexRank_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_cast, size_complementMap,
      Fin.rev, Fin.val_zero, Fin.val_one]
    decide
  · rw [relMap_copyMap, relMap_complementMap, relMap_graphOn]
    dsimp only [edge12, graphOn]
    decide
  · rw [relMap_copyMap, relMap_complementMap, relMap_graphOn]
    dsimp only [noEdges, graphOn]
    decide
  · rw [relMap_copyMap, relMap_complementMap, relMap_graphOn]
    dsimp only [noEdges, graphOn]
    decide

private def hasEdge01 : Query Language.graph :=
  {M | RelMap Language.adj ![zeroElt M, oneElt M]}

private def missingEdge01 : Query Language.graph :=
  {M | ¬RelMap Language.adj ![zeroElt M, oneElt M]}

private def hasPair01 : Query unary :=
  {M | RelMap uRel ![oneElt M]}

private noncomputable abbrev copyQFMap :
    Ordered.Structure Language.graph → Ordered.Structure unary :=
  copyQF.toDomainInterpretation.map (copyQF.admissible_toDomainInterpretation two_pos)

private noncomputable abbrev succFilterMap :
    Ordered.Structure unary → Ordered.Structure Language.graph :=
  succFilter.toDomainInterpretation.map (succFilter.admissible_toDomainInterpretation one_pos)

/-- Concrete membership witnesses separating `hasEdge01` and `missingEdge01`. -/
example : edge01 ∈ hasEdge01 ∧ edge12 ∈ missingEdge01 := by
  refine ⟨?_, ?_⟩
  · change RelMap Language.adj ![zeroElt edge01, oneElt edge01]
    rw [relMap_graphOn]
    dsimp only [edge01, graphOn, zeroElt, oneElt]
    decide
  · change ¬RelMap Language.adj ![zeroElt edge12, oneElt edge12]
    rw [relMap_graphOn]
    dsimp only [edge12, graphOn, zeroElt, oneElt]
    decide

/-- Concrete `≤_qfp` chain `missingEdge01 ≤_qfp hasEdge01 ≤_qfp hasPair01`. -/
example :
    QFProjectionReduces missingEdge01 hasEdge01 ∧
    QFProjectionReduces missingEdge01 hasPair01 := by
  have h₁ : QFProjectionReduces missingEdge01 hasEdge01 := by
    refine QFProjectionReduces.of_qfProjection isQFProjection_complement one_pos fun M => ?_
    change ¬RelMap Language.adj ![zeroElt M, oneElt M] ↔
      RelMap (M := complementMap M) Language.adj
        ![zeroElt (complementMap M), oneElt (complementMap M)]
    have hz : zeroElt (complementMap M) = Fin.cast (size_complementMap M).symm (zeroElt M) :=
      Fin.ext rfl
    have ho : oneElt (complementMap M) = Fin.cast (size_complementMap M).symm (oneElt M) :=
      Fin.ext rfl
    rw [hz, ho, relMap_complementMap]
    have hne : zeroElt M ≠ oneElt M := fun h => by
      have hval := congrArg Fin.val h
      simp only [zeroElt, oneElt] at hval
      lia
    exact ⟨fun h => ⟨hne, h⟩, And.right⟩
  have h₂ : QFProjectionReduces hasEdge01 hasPair01 := by
    refine QFProjectionReduces.of_qfProjection isQFProjection_copyQF two_pos fun M => ?_
    change RelMap Language.adj ![zeroElt M, oneElt M] ↔
      RelMap (M := copyQFMap M) uRel ![oneElt (copyQFMap M)]
    let hc : (copyQFMap M).size = M.size ^ 2 :=
      FullTupleInterpretation.card_toDomainInterpretation M
    refine Iff.symm ((copyQF.relMap_map_toDomainInterpretation two_pos uRel _).trans ?_)
    change (copyQF.rel uRel).Realize
      (fun p => lexEquiv.symm (Fin.cast hc (![oneElt (copyQFMap M)] p.1)) p.2) ↔ _
    rw [copyQF, FullTupleInterpretation.realize_rel_ofQFProjection]
    change RelMap Language.adj
      (fun i => lexEquiv.symm (Fin.cast hc (![oneElt (copyQFMap M)] 0)) i) ↔ _
    have hpair : lexEquiv ![zeroElt M, oneElt M] = Fin.cast hc (oneElt (copyQFMap M)) := by
      apply Fin.ext
      change lexRank ![zeroElt M, oneElt M] = 1
      rw [lexRank_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zeroElt, oneElt, zero_mul, zero_add,
        Fin.rev, Fin.val_one, tsub_self, pow_zero, mul_one]
    simp only [Matrix.cons_val_zero, ← hpair, Equiv.symm_apply_apply]
  exact ⟨h₁, h₁.trans h₂⟩

/-- Concrete `≤_qfp` reduction `hasPair01 ≤_qfp hasEdge01` back across vocabularies. -/
example : QFProjectionReduces hasPair01 hasEdge01 := by
  refine QFProjectionReduces.of_qfProjection isQFProjection_succFilter one_pos fun M => ?_
  change RelMap uRel ![oneElt M] ↔
    RelMap (M := succFilterMap M) Language.adj
      ![zeroElt (succFilterMap M), oneElt (succFilterMap M)]
  let hc : (succFilterMap M).size = M.size ^ 1 :=
    FullTupleInterpretation.card_toDomainInterpretation M
  refine Iff.symm ((succFilter.relMap_map_toDomainInterpretation one_pos Language.adj _).trans ?_)
  change (succFilter.rel Language.adj).Realize
    (fun p => lexEquiv.symm (Fin.cast hc
      (![zeroElt (succFilterMap M), oneElt (succFilterMap M)] p.1)) p.2) ↔ _
  rw [realize_succFilter]
  have hz : lexEquiv.symm (Fin.cast hc (zeroElt (succFilterMap M))) 0 = zeroElt M := by
    apply Fin.ext
    rw [lexEquiv_symm_apply_val]
    simp only [Fin.rev, Fin.val_zero, zero_add, tsub_self, pow_zero, Nat.div_one, Fin.val_cast,
      zeroElt]
    exact Nat.zero_mod _
  have ho : lexEquiv.symm (Fin.cast hc (oneElt (succFilterMap M))) 0 = oneElt M := by
    apply Fin.ext
    rw [lexEquiv_symm_apply_val]
    simp only [Fin.rev, Fin.val_zero, zero_add, tsub_self, pow_zero, Nat.div_one, Fin.val_cast,
      oneElt]
    exact Nat.mod_eq_of_lt M.size_ge_two
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hz, ho]
  refine ⟨fun ⟨_, hu⟩ => ?_, fun hu => ⟨rfl, ?_⟩⟩
  · refine (iff_of_eq (congrArg (RelMap uRel) (funext fun i => ?_))).mp hu
    fin_cases i
    rfl
  · refine (iff_of_eq (congrArg (RelMap uRel) (funext fun i => ?_))).mpr hu
    fin_cases i
    rfl

end CslibFrontierTests.OrderedProjection
