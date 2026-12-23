/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Basic
public import Mathlib.ModelTheory.Satisfiability
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Unified Multi-Variable and Single-Variable KPT & Universal Herbrand Theorems

This module proves the Krajíček–Pudlák–Takeuti (1991, Lemma 2) Witnessing Theorem for arbitrary
universal first-order theories via a cumulative-stage Herbrand compactness argument, and derives
its finite-tuple, parameter-free, single-variable, and Universal Herbrand corollaries (including
`closeEx` and guarded existential forms).

## Main results

- `Cslib.Logic.FO.kpt_multivar_semantic_iff`, `Cslib.Logic.FO.kpt_multivar_iff`,
  `Cslib.Logic.FO.kpt_fin_iff`, `Cslib.Logic.FO.kpt_closed_exists_forall_iff`,
  `Cslib.Logic.FO.kpt_witnessing_iff`: bidirectional KPT Witnessing Theorems for arbitrary
  universal first-order theories.
- `Cslib.Logic.FO.herbrand_multivar_iff`, `Cslib.Logic.FO.herbrand_fin_iff`,
  `Cslib.Logic.FO.herbrand_universal_exists`, `Cslib.Logic.FO.herbrand_closeEx_iff`,
  `Cslib.Logic.FO.herbrand_guarded_universal_exists`: bidirectional Universal Herbrand Theorems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Logic.FO

open FirstOrder Language

private def MVCum (L : Language.{0, 0}) (α β γ : Type) : ℕ → Type
  | 0 => α
  | n + 1 => MVCum L α β γ n ⊕ ((β → L.Term (MVCum L α β γ n)) × γ)

private abbrev MVProposal (L : Language.{0, 0}) (α β γ : Type) : Type :=
  Σ n : ℕ, (β → L.Term (MVCum L α β γ n))

private abbrev MVConst (L : Language.{0, 0}) (α β γ : Type) : Type :=
  α ⊕ (MVProposal L α β γ × γ)

private def mvkptCumToConst {L : Language.{0, 0}} {α β γ : Type} :
    ∀ {n : ℕ}, MVCum L α β γ n → MVConst L α β γ
  | 0, a => Sum.inl a
  | _ + 1, Sum.inl x => mvkptCumToConst x
  | n + 1, Sum.inr pg => Sum.inr (⟨n, pg.fst⟩, pg.snd)

private def mvkptConstStage {L : Language.{0, 0}} {α β γ : Type} :
    MVConst L α β γ → ℕ
  | Sum.inl _ => 0
  | Sum.inr (p, _) => p.fst + 1

private lemma mvkpt_cumToConst_stage_le {L : Language.{0, 0}} {α β γ : Type} :
    ∀ {n : ℕ} (x : MVCum L α β γ n), mvkptConstStage (mvkptCumToConst x) ≤ n
  | 0, _ => le_refl 0
  | _ + 1, Sum.inl x => Nat.le_succ_of_le (mvkpt_cumToConst_stage_le x)
  | n + 1, Sum.inr _ => le_refl (n + 1)

private def mvkptLiftCumAdd {L : Language.{0, 0}} {α β γ : Type} (k : ℕ) :
    ∀ (d : ℕ), MVCum L α β γ k → MVCum L α β γ (k + d)
  | 0, x => x
  | d + 1, x => Sum.inl (mvkptLiftCumAdd k d x)

private lemma mvkpt_cumToConst_liftCumAdd {L : Language.{0, 0}} {α β γ : Type} (k : ℕ) :
    ∀ (d : ℕ) (x : MVCum L α β γ k),
      mvkptCumToConst (mvkptLiftCumAdd k d x) = mvkptCumToConst x
  | 0, _ => rfl
  | d + 1, x => mvkpt_cumToConst_liftCumAdd k d x

private lemma mvkpt_cumToConst_cast {L : Language.{0, 0}} {α β γ : Type} {a b : ℕ}
    (h : a = b) (x : MVCum L α β γ a) :
    mvkptCumToConst (cast (congrArg (MVCum L α β γ) h) x) = mvkptCumToConst x := by
  subst h
  rfl

private def mvkptConstToBaseCum {L : Language.{0, 0}} {α β γ : Type} :
    (c : MVConst L α β γ) → MVCum L α β γ (mvkptConstStage c)
  | Sum.inl a => a
  | Sum.inr (⟨_, f⟩, g) => Sum.inr (f, g)

private lemma mvkpt_cumToConst_base {L : Language.{0, 0}} {α β γ : Type}
    (c : MVConst L α β γ) :
    mvkptCumToConst (mvkptConstToBaseCum c) = c := by
  rcases c with a | ⟨⟨n, f⟩, g⟩ <;> rfl

private def mvkptConstToCum {L : Language.{0, 0}} {α β γ : Type} (M : ℕ)
    (c : MVConst L α β γ) (hc : mvkptConstStage c ≤ M) : MVCum L α β γ M :=
  cast (congrArg (MVCum L α β γ) (Nat.add_sub_cancel' hc))
    (mvkptLiftCumAdd (mvkptConstStage c) (M - mvkptConstStage c) (mvkptConstToBaseCum c))

private lemma mvkpt_cumToConst_constToCum {L : Language.{0, 0}} {α β γ : Type} (M : ℕ)
    (c : MVConst L α β γ) (hc : mvkptConstStage c ≤ M) :
    mvkptCumToConst (mvkptConstToCum M c hc) = c := by
  unfold mvkptConstToCum
  rw [mvkpt_cumToConst_cast (Nat.add_sub_cancel' hc), mvkpt_cumToConst_liftCumAdd,
    mvkpt_cumToConst_base]

private def mvkptPropTerm {L : Language.{0, 0}} {α β γ : Type}
    (p : MVProposal L α β γ) (b : β) : L.Term (MVConst L α β γ) :=
  (p.snd b).relabel mvkptCumToConst

private lemma mvkpt_mem_varFinset_relabel {L : Language.{0, 0}} {δ ε : Type}
    [DecidableEq ε] (g : δ → ε) (t : L.Term δ) (e : ε)
    (he : e ∈ (t.relabel g).varFinset) : ∃ d : δ, g d = e := by
  induction t with
  | var d =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_singleton] at he
    exact ⟨d, he.symm⟩
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at he
    rcases he with ⟨i, hi⟩
    exact ih i hi

private def mvkptConstProp {L : Language.{0, 0}} {α β γ : Type} :
    MVConst L α β γ → Finset (MVProposal L α β γ)
  | Sum.inl _ => ∅
  | Sum.inr (q, _) => {q}

private noncomputable def mvkptPropDeps {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (p : MVProposal L α β γ) : Finset (MVProposal L α β γ) :=
  Finset.univ.biUnion (fun b : β => (mvkptPropTerm p b).varFinset.biUnion mvkptConstProp)

private lemma mvkpt_propDeps_stage_lt {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    {p q : MVProposal L α β γ} (hq : q ∈ mvkptPropDeps p) : q.fst < p.fst := by
  rcases Finset.mem_biUnion.mp hq with ⟨b, _, hqb⟩
  rcases Finset.mem_biUnion.mp hqb with ⟨c, hcb, hqc⟩
  rcases c with a | ⟨r, g⟩
  · simp only [mvkptConstProp, Finset.notMem_empty] at hqc
  · simp only [mvkptConstProp, Finset.mem_singleton] at hqc
    subst hqc
    rcases mvkpt_mem_varFinset_relabel mvkptCumToConst (p.snd b) (Sum.inr (q, g)) hcb with
      ⟨x, hx⟩
    have hle := mvkpt_cumToConst_stage_le x
    rw [hx] at hle
    exact Nat.lt_of_succ_le hle

private noncomputable def mvkptCloseStep {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) : Finset (MVProposal L α β γ) :=
  S ∪ S.biUnion mvkptPropDeps

private lemma mvkpt_subset_closeStep_iterate {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) : ∀ r : ℕ, S ⊆ mvkptCloseStep^[r] S
  | 0 => Finset.Subset.refl S
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact (mvkpt_subset_closeStep_iterate S r).trans Finset.subset_union_left

private lemma mvkpt_closeStep_stage_bound {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) :
    ∀ (r : ℕ) (p : MVProposal L α β γ),
      p ∈ mvkptCloseStep^[r + 1] S → p ∉ mvkptCloseStep^[r] S →
      p.fst + r + 1 ≤ S.sup Sigma.fst
  | 0, p, hp1, hp0 => by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hp1 hp0
    rcases Finset.mem_union.mp hp1 with h | h
    · exact absurd h hp0
    · rcases Finset.mem_biUnion.mp h with ⟨a, haS, hpa⟩
      have := mvkpt_propDeps_stage_lt hpa
      have := Finset.le_sup (f := Sigma.fst) haS
      omega
  | r + 1, p, hp1, hp0 => by
    rw [Function.iterate_succ_apply'] at hp1
    rcases Finset.mem_union.mp hp1 with h | h
    · exact absurd h hp0
    · rcases Finset.mem_biUnion.mp h with ⟨a, ha1, hpa⟩
      have ha0 : a ∉ mvkptCloseStep^[r] S := fun hmem =>
        hp0 (Function.iterate_succ_apply' .. ▸
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, hmem, hpa⟩))
      have := mvkpt_closeStep_stage_bound S r a ha1 ha0
      have := mvkpt_propDeps_stage_lt hpa
      omega

private lemma mvkpt_closeStep_closed {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) {p q : MVProposal L α β γ}
    (hp : p ∈ mvkptCloseStep^[S.sup Sigma.fst] S) (hq : q ∈ mvkptPropDeps p) :
    q ∈ mvkptCloseStep^[S.sup Sigma.fst] S := by
  by_contra hnot
  have hq1 : q ∈ mvkptCloseStep^[S.sup Sigma.fst + 1] S :=
    Function.iterate_succ_apply' .. ▸
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩)
  have := mvkpt_closeStep_stage_bound S (S.sup Sigma.fst) q hq1 hnot
  omega

private def mvkptConstTerm {L : Language.{0, 0}} {α β γ : Type}
    (t : L.Term (MVConst L α β γ)) : L[[MVConst L α β γ]].Term Empty :=
  ((L.lhomWithConstants (MVConst L α β γ)).onTerm t).subst (fun c => (L.con c).term)

private lemma mvkpt_realize_constTerm {L : Language.{0, 0}} {α β γ : Type} {M : Type}
    [L.Structure M] [L[[MVConst L α β γ]].Structure M]
    [(L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M]
    (t : L.Term (MVConst L α β γ)) (v : Empty → M) :
    (mvkptConstTerm t).realize v = t.realize (fun c => (L.con c : M)) := by
  simp only [mvkptConstTerm, Term.realize_subst, Term.realize_constants]
  exact LHom.realize_onTerm (L.lhomWithConstants (MVConst L α β γ)) t (fun c => (L.con c : M))

private def mvkptInstSent {L : Language.{0, 0}} {α β γ : Type}
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (p : MVProposal L α β γ) :
    L[[MVConst L α β γ]].Sentence :=
  ((L.lhomWithConstants (MVConst L α β γ)).onFormula φ).subst
    (Sum.elim
      (Sum.elim (fun a : α => mvkptConstTerm (Term.var (Sum.inl a)))
        (fun b : β => mvkptConstTerm (mvkptPropTerm p b)))
      (fun g : γ => mvkptConstTerm (Term.var (Sum.inr (p, g)))))

private lemma mvkpt_realize_instSent {L : Language.{0, 0}} {α β γ : Type} {M : Type}
    [L.Structure M] [L[[MVConst L α β γ]].Structure M]
    [(L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (p : MVProposal L α β γ) :
    M ⊨ mvkptInstSent φ p ↔
      φ.Realize (Sum.elim
        (Sum.elim (fun a : α => (L.con (Sum.inl a : MVConst L α β γ) : M))
          (fun b : β => (mvkptPropTerm p b).realize (fun c => (L.con c : M))))
        (fun g : γ => (L.con (Sum.inr (p, g) : MVConst L α β γ) : M))) := by
  fo_simp [Sentence.Realize, mvkptInstSent]
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext a
  rcases a with (a0 | b) | g
  · exact mvkpt_realize_constTerm (Term.var (Sum.inl a0)) _
  · exact mvkpt_realize_constTerm (mvkptPropTerm p b) _
  · exact mvkpt_realize_constTerm (Term.var (Sum.inr (p, g))) _

private def mvkptWitnessAxiom {L : Language.{0, 0}} {α β γ : Type}
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (p : MVProposal L α β γ) :
    L[[MVConst L α β γ]].Sentence :=
  (mvkptInstSent φ p).not

private def mvkptExtendedTheory {L : Language.{0, 0}} {α β γ : Type}
    (T : L.Theory) (φ : L.Formula ((α ⊕ β) ⊕ γ)) : L[[MVConst L α β γ]].Theory :=
  (L.lhomWithConstants (MVConst L α β γ)).onTheory T ∪
    Set.range (fun p : MVProposal L α β γ => mvkptWitnessAxiom φ p)

private lemma mvkpt_extendedTheory_unsat
    (L : Language.{0, 0}) {α β γ : Type} [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF)
    (hAll : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
      φ.Realize (Sum.elim (Sum.elim x y) z)) :
    ¬ (mvkptExtendedTheory T φ).IsSatisfiable := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rintro ⟨M⟩
  let _ : L.Structure M := (L.lhomWithConstants (MVConst L α β γ)).reduct M
  have _ : (L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants (MVConst L α β γ)) M
  have hMext : (M : Type) ⊨ mvkptExtendedTheory T φ := M.is_model
  have _ : (M : Type) ⊨ T :=
    (LHom.onTheory_model _ T).mp (Theory.Model.mono hMext Set.subset_union_left)
  let cVal : MVConst L α β γ → M := fun c => (L.con c : M)
  let S : L.Substructure M := Substructure.closure L (Set.range cVal)
  have _ : Nonempty S := by
    let t0' : L.Term ↥(Set.range cVal) :=
      (Classical.choice hTerm).relabel fun a => ⟨cVal (Sum.inl a), Sum.inl a, rfl⟩
    exact ⟨⟨t0'.realize Subtype.val,
      (Substructure.mem_closure_iff_exists_term (L := L) (s := Set.range cVal)).mpr ⟨t0', rfl⟩⟩⟩
  have _ : (S : Type) ⊨ T := Theory.IsUniversal.models_of_embedding S.subtype
  let xS : α → S := fun a => ⟨cVal (Sum.inl a), Substructure.subset_closure ⟨Sum.inl a, rfl⟩⟩
  rcases hAll (Theory.ModelType.of T S) xS with ⟨yS, hyS⟩
  let yElem : β → S := yS
  have hyTermEx (b : β) : ∃ t : L.Term (MVConst L α β γ), t.realize cVal = (yElem b).val := by
    rcases (Substructure.mem_closure_iff_exists_term (L := L) (s := Set.range cVal)).mp
      (yElem b).property with ⟨t0, ht0⟩
    refine ⟨t0.relabel (fun a => Classical.choose a.property), ?_⟩
    have hcomp : cVal ∘ (fun a : ↥(Set.range cVal) => Classical.choose a.property) = Subtype.val :=
      funext fun a => Classical.choose_spec a.property
    rw [Term.realize_relabel, hcomp, ht0]
  let tFam : β → L.Term (MVConst L α β γ) := fun b => Classical.choose (hyTermEx b)
  let allVars : Finset (MVConst L α β γ) := Finset.univ.biUnion fun b => (tFam b).varFinset
  let Mmax : ℕ := allVars.sup mvkptConstStage
  let pNew : MVProposal L α β γ := ⟨Mmax, fun b => (tFam b).restrictVar fun c =>
    mvkptConstToCum Mmax c.val
      (Finset.le_sup (f := mvkptConstStage)
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, c.property⟩))⟩
  have hpNewTerm (b : β) : (mvkptPropTerm pNew b).realize cVal = (yElem b).val := by
    have hres : (pNew.snd b).realize (cVal ∘ mvkptCumToConst) = (tFam b).realize cVal :=
      Term.realize_restrictVar cVal fun c =>
        congrArg cVal (mvkpt_cumToConst_constToCum Mmax c.val _)
    exact (Term.realize_relabel ..).trans (hres.trans (Classical.choose_spec (hyTermEx b)))
  let zS : γ → S := fun g =>
    ⟨cVal (Sum.inr (pNew, g)), Substructure.subset_closure ⟨Sum.inr (pNew, g), rfl⟩⟩
  have hphiM : φ.Realize (Sum.elim
      (Sum.elim (fun a => cVal (Sum.inl a)) (fun b => (mvkptPropTerm pNew b).realize cVal))
      (fun g => cVal (Sum.inr (pNew, g)))) := by
    have hemb := (hφ.realize_embedding S.subtype
      (v := Sum.elim (Sum.elim xS yElem) zS) (xs := Fin.elim0)).mpr (hyS zS)
    have hxs : (S.subtype ∘ (Fin.elim0 : Fin 0 → S)) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hxs] at hemb
    change φ.Realize _ at hemb
    convert hemb using 1
    funext a
    rcases a with (a0 | b) | g
    · rfl
    · exact hpNewTerm b
    · rfl
  have hNotInst : ¬ (M : Type) ⊨ mvkptInstSent φ pNew :=
    (Sentence.realize_not M).mp
      ((Theory.model_iff _).mp hMext _ (Set.mem_union_right _ ⟨pNew, rfl⟩))
  exact hNotInst ((mvkpt_realize_instSent φ pNew).mpr hphiM)

private lemma mvkpt_semantic_forward
    (L : Language.{0, 0}) {α β γ : Type} [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF)
    (hAll : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
      φ.Realize (Sum.elim (Sum.elim x y) z)) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))),
      ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M) (zs : Fin k → γ → M),
        ∃ i : Fin k,
          φ.Realize (Sum.elim
            (Sum.elim x (fun b => (ts i b).realize
              (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
            (zs i)) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  have hNotFinSat : ¬ (mvkptExtendedTheory T φ).IsFinitelySatisfiable := fun h =>
    mvkpt_extendedTheory_unsat L hTerm T φ hφ hAll
      ((Theory.isSatisfiable_iff_isFinitelySatisfiable (T := mvkptExtendedTheory T φ)).mpr h)
  rcases not_forall.mp hNotFinSat with ⟨T0, hT0⟩
  rcases Classical.not_imp.mp hT0 with ⟨hT0sub, hT0unsat⟩
  let T0wit := T0.filter (fun ψ => ψ ∉ (L.lhomWithConstants (MVConst L α β γ)).onTheory T)
  have hT0wit_ex : ∀ ψ ∈ T0wit, ∃ p : MVProposal L α β γ, mvkptWitnessAxiom φ p = ψ :=
    fun _ hψ => (hT0sub (Finset.mem_filter.mp hψ).1).resolve_left (Finset.mem_filter.mp hψ).2
  let S0 : Finset (MVProposal L α β γ) := insert ⟨0, fun _ => Classical.choice hTerm⟩
    (T0wit.attach.image fun s => Classical.choose (hT0wit_ex s.val s.property))
  let G := mvkptCloseStep^[S0.sup Sigma.fst] S0
  let l := G.toList.mergeSort (fun a b => decide (a.fst ≤ b.fst))
  have hlMem (p : MVProposal L α β γ) : p ∈ l ↔ p ∈ G :=
    (List.mergeSort_perm G.toList _).mem_iff.trans Finset.mem_toList
  have hlPairwise : l.Pairwise (fun a b => a.fst ≤ b.fst) :=
    (List.pairwise_mergeSort (le := fun a b : MVProposal L α β γ => decide (a.fst ≤ b.fst))
      (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => Bool.or_eq_true _ _ |>.mpr
        (by simpa only [decide_eq_true_eq] using le_total a.fst b.fst))
      G.toList).imp fun h => of_decide_eq_true h
  have hkPos : 1 ≤ l.length := Nat.succ_le_of_lt (List.length_pos_of_mem ((hlMem _).mpr
    (mvkpt_subset_closeStep_iterate S0 (S0.sup Sigma.fst) (Finset.mem_insert_self _ _))))
  have hStageLtIdx (i j : Fin l.length) (hlt : l[j.val].fst < l[i.val].fst) : j.val < i.val := by
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt'
    · exact Nat.lt_irrefl _ (Fin.ext heq ▸ hlt)
    · exact absurd (List.pairwise_iff_getElem.mp hlPairwise i.val j.val i.isLt j.isLt hlt')
        (Nat.not_le_of_lt hlt)
  have hDepInG (i : Fin l.length) (b : β) (q : MVProposal L α β γ) (g : γ)
      (hqMem : Sum.inr (q, g) ∈ (mvkptPropTerm l[i.val] b).varFinset) :
      q ∈ G ∧ q.fst < l[i.val].fst :=
    have hqDep : q ∈ mvkptPropDeps l[i.val] := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
      Finset.mem_biUnion.mpr ⟨Sum.inr (q, g), hqMem, Finset.mem_singleton_self q⟩⟩
    ⟨mvkpt_closeStep_closed S0 ((hlMem _).mp (List.getElem_mem i.isLt)) hqDep,
      mvkpt_propDeps_stage_lt hqDep⟩
  let ts : ∀ i : Fin l.length, β → L.Term (α ⊕ (Fin i.val × γ)) := fun i b =>
    (mvkptPropTerm l[i.val] b).restrictVar fun c => match hce : c.val with
      | Sum.inl a => Sum.inl a
      | Sum.inr (q, g) =>
        have hq := hDepInG i b q g (hce ▸ c.property)
        have hltLen := List.idxOf_lt_length_of_mem ((hlMem q).mpr hq.1)
        Sum.inr (⟨l.idxOf q,
          hStageLtIdx i ⟨_, hltLen⟩ ((List.getElem_idxOf hltLen).symm ▸ hq.2)⟩, g)
  refine ⟨l.length, hkPos, ts, fun M x zs => by_contra fun hNone => ?_⟩
  push Not at hNone
  let cVal : MVConst L α β γ → M
    | Sum.inl a => x a
    | Sum.inr (q, g) =>
      if hq : q ∈ l then zs ⟨l.idxOf q, List.idxOf_lt_length_of_mem hq⟩ g else Classical.arbitrary M
  let _ : (constantsOn (MVConst L α β γ)).Structure M := constantsOn.structure cVal
  let _ : L[[MVConst L α β γ]].Structure M := L.withConstantsStructure (MVConst L α β γ)
  have _ : (L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M :=
    L.withConstants_expansion (MVConst L α β γ)
  have _ : (M : Type) ⊨ (T0 : L[[MVConst L α β γ]].Theory) := ⟨fun ψ hψ => by
    by_cases hInT : ψ ∈ (L.lhomWithConstants (MVConst L α β γ)).onTheory T
    · exact (Theory.model_iff _).mp ((LHom.onTheory_model _ T).mpr M.is_model) ψ hInT
    · have hψWit : ψ ∈ T0wit := Finset.mem_filter.mpr ⟨hψ, hInT⟩
      let p0 := Classical.choose (hT0wit_ex ψ hψWit)
      have hpInL : p0 ∈ l := (hlMem _).mpr (mvkpt_subset_closeStep_iterate S0 (S0.sup Sigma.fst)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨ψ, hψWit⟩, Finset.mem_attach _ _, rfl⟩)))
      let idx : Fin l.length := ⟨l.idxOf p0, List.idxOf_lt_length_of_mem hpInL⟩
      rw [← Classical.choose_spec (hT0wit_ex ψ hψWit), mvkptWitnessAxiom,
        Sentence.realize_not, mvkpt_realize_instSent]
      convert hNone idx using 2
      funext a
      rcases a with (a0 | b) | g
      · rfl
      · change (mvkptPropTerm p0 b).realize cVal = _
        rw [← List.getElem_idxOf idx.isLt]
        exact (Term.realize_restrictVar cVal fun ⟨c, hc⟩ => match c, hc with
          | Sum.inl _, _ => rfl
          | Sum.inr (q, g1), hc => by
            have hqL : q ∈ l := (hlMem q).mpr (hDepInG idx b q g1 hc).1
            simp only [Sum.elim_inr, cVal, hqL, ↓reduceDIte]).symm
      · change cVal (Sum.inr (p0, g)) = zs idx g
        simp only [cVal, hpInL, ↓reduceDIte]
        rfl⟩
  exact hT0unsat ⟨Theory.ModelType.of (T0 : L[[MVConst L α β γ]].Theory) M⟩

private lemma mvkpt_semantic_backward
    (L : Language.{0, 0}) {α β γ : Type}
    (T : L.Theory) (φ : L.Formula ((α ⊕ β) ⊕ γ))
    (k : ℕ) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ)))
    (hDisj : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M) (zs : Fin k → γ → M),
      ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim x (fun b => (ts i b).realize
            (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
          (zs i))) :
    ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
      φ.Realize (Sum.elim (Sum.elim x y) z) := by
  classical
  intro M x
  by_contra hNoY
  push Not at hNoY
  let pick : ∀ (n : ℕ), n ≤ k → Fin n → γ → M := fun n =>
    Nat.recOn n (fun _ => Fin.elim0) fun m ih hm =>
      let prev := ih (Nat.le_of_succ_le hm)
      Fin.snoc prev (Classical.choose (hNoY fun b =>
        (ts ⟨m, hm⟩ b).realize (Sum.elim x fun p : Fin m × γ => prev p.fst p.snd)))
  have hpick_lt : ∀ (n : ℕ) (hn : n ≤ k) (j : ℕ) (hj : j < n),
      pick n hn ⟨j, hj⟩ =
        pick (j + 1) (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hj hn))
          ⟨j, Nat.lt_succ_self j⟩ := by
    intro n
    induction n with
    | zero => exact fun _ _ hj => absurd hj (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (Fin.snoc_castSucc _ _ ⟨j, hlt⟩).trans (ih (Nat.le_of_succ_le hm) j hlt)
      · rfl
  rcases hDisj M x (pick k (le_refl k)) with ⟨i, hi⟩
  have hprev : (fun p : Fin i.val × γ =>
        pick k (le_refl k) ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd) =
      (fun p : Fin i.val × γ => pick i.val (Nat.le_of_lt i.isLt) p.fst p.snd) := by
    funext p
    rw [hpick_lt k (le_refl k) p.fst.val (lt_trans p.fst.isLt i.isLt),
      hpick_lt i.val (Nat.le_of_lt i.isLt) p.fst.val p.fst.isLt]
  have hzi : pick k (le_refl k) i = Classical.choose (hNoY fun b => (ts i b).realize
      (Sum.elim x fun p : Fin i.val × γ => pick i.val (Nat.le_of_lt i.isLt) p.fst p.snd)) := by
    rw [hpick_lt k (le_refl k) i.val i.isLt]
    exact Fin.snoc_last _ _
  have hspec := Classical.choose_spec (hNoY fun b => (ts i b).realize
    (Sum.elim x fun p : Fin i.val × γ => pick i.val (Nat.le_of_lt i.isLt) p.fst p.snd))
  rw [← hzi] at hspec
  rw [hprev] at hi
  exact hspec hi

/-- Semantic multi-variable Krajíček–Pudlák–Takeuti (1991, Lemma 2) Witnessing Theorem for
arbitrary types `α, γ`, finite `β`, and `Nonempty (L.Term α)`. -/
theorem kpt_multivar_semantic_iff
    (L : Language.{0, 0}) {α β γ : Type} [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF) :
    (∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
        φ.Realize (Sum.elim (Sum.elim x y) z)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))),
        ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M) (zs : Fin k → γ → M),
          ∃ i : Fin k,
            φ.Realize (Sum.elim
              (Sum.elim x (fun b => (ts i b).realize
                (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
              (zs i)) :=
  ⟨mvkpt_semantic_forward L hTerm T φ hφ, fun ⟨k, _, ts, hDisj⟩ =>
    mvkpt_semantic_backward L T φ k ts hDisj⟩

/-- **Multi-Variable KPT (1991) Witnessing Theorem**: for any universal theory `T`, finite variable
types `α, β, γ` with `Nonempty (L.Term α)`, and quantifier-free `φ : L.Formula ((α ⊕ β) ⊕ γ)`,
`T ⊨ᵇ ∀ x ∃ y ∀ z, φ(x, y, z)` iff there exist `k ≥ 1` and round-by-round term tuples `ts` such
that `T ⊨ᵇ mvKptDisjunction φ ts`. -/
theorem kpt_multivar_iff
    (L : Language.{0, 0}) {α β γ : Type} [Finite α] [Finite β] [Finite γ]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll α (Formula.iExs β (Formula.iAlls γ φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvKptDisjunction φ ts) := by
  simp only [Theory.models_sentence_iff]
  fo_simp
  simpa only [exists_prop] using kpt_multivar_semantic_iff L hTerm T φ hφ

/-- **Finite-Tuple KPT (1991) Witnessing Theorem** for `∀ (x : Fin m) ∃ (y : Fin n) ∀ (z : Fin p)`
whenever `1 ≤ m`. -/
theorem kpt_fin_iff
    (L : Language.{0, 0}) {m n p : ℕ} (hm : 1 ≤ m)
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Fin m ⊕ Fin n) ⊕ Fin p)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll (Fin m) (Formula.iExs (Fin n) (Formula.iAlls (Fin p) φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k)
        (ts : ∀ i : Fin k, Fin n → L.Term (Fin m ⊕ (Fin i.val × Fin p))),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvKptDisjunction φ ts) :=
  kpt_multivar_iff L ⟨Term.var ⟨0, hm⟩⟩ T φ hφ

/-- **Parameter-Free Closed `∃ y⃗ ∀ z⃗` KPT Witnessing Theorem** over any language containing at
least one constant symbol `c : L.Constants`. -/
theorem kpt_closed_exists_forall_iff
    (L : Language.{0, 0}) (c : L.Constants) {β γ : Type} [Finite β] [Finite γ]
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Empty ⊕ β) ⊕ γ)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Empty (Formula.iExs β (Formula.iAlls γ φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (Empty ⊕ (Fin i.val × γ))),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvKptDisjunction φ ts) :=
  kpt_multivar_iff L ⟨c.term⟩ T φ hφ

/-- **Krajíček–Pudlák–Takeuti (1991) KPT Witnessing Theorem**: for any universal first-order theory
`T` and quantifier-free formula `φ(x, y, z)`, `T ⊨ᵇ ∀ x ∃ y ∀ z, φ(x, y, z)` iff there exist
`k ≥ 1` and adaptive terms `t_i(x, z₀, …, z_{i-1})` such that `T ⊨ᵇ kptDisjunction φ ts`. -/
theorem kpt_witnessing_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (kptDisjunction φ ts) := by
  rw [kpt_multivar_iff L ⟨Term.var ()⟩ T φ hφ]
  simp only [Theory.models_sentence_iff]
  fo_simp
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i => (ts i ()).relabel (Sum.map id Prod.fst), fun M x zs => ?_⟩
    rcases hts M (fun _ => x) (fun i _ => zs i) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    convert hi using 1
    funext a
    rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩
    · rfl
    · simp only [Term.realize_relabel, Sum.elim_inl, Sum.elim_inr]
      congr 1
      funext p
      rcases p with ⟨⟩ | ⟨j, ⟨⟩⟩ <;> rfl
    · rfl
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i _ => (ts i).relabel (Sum.map id (fun j => (j, ()))), fun M x zs => ?_⟩
    rcases hts M (x ()) (fun i => zs i ()) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    convert hi using 1
    funext a
    rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩
    · rfl
    · simp only [Term.realize_relabel, Sum.elim_inl, Sum.elim_inr]
      congr 1
      funext p
      rcases p with ⟨⟩ | j <;> rfl
    · rfl

/-- **Multi-Variable Universal Herbrand Theorem** derived directly as the `γ = Empty` specialization
of `kpt_multivar_semantic_iff`. -/
theorem herbrand_multivar_iff
    (L : Language.{0, 0}) {α β : Type} [Finite α] [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll α (Formula.iExs β φ)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → β → L.Term α),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvHerbrandDisjunction φ ts) := by
  let φ' : L.Formula ((α ⊕ β) ⊕ Empty) := φ.relabel Sum.inl
  have hLHS : Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β φ)) ↔
      ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : Empty → M,
        φ'.Realize (Sum.elim (Sum.elim x y) z) := by
    simp only [Theory.models_sentence_iff]
    fo_simp [φ']
  rw [hLHS, kpt_multivar_semantic_iff L hTerm T φ' (hφ.relabel _)]
  simp only [Theory.models_sentence_iff]
  fo_simp [φ']
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i b => (ts i b).relabel (Sum.elim id fun p => p.snd.elim), fun M x => ?_⟩
    rcases hts M x with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    convert hi using 1
    funext a
    rcases a with a0 | b
    · rfl
    · simp only [Term.realize_relabel, Sum.elim_inr]
      congr 1
      funext p
      rcases p with a1 | ⟨_, e⟩
      · rfl
      · exact e.elim
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i b => (ts i b).relabel Sum.inl, fun M x => ?_⟩
    rcases hts M x with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    convert hi using 1
    funext a
    rcases a with a0 | b
    · rfl
    · simp only [Term.realize_relabel, Sum.elim_inr]
      rfl

/-- **Finite-Tuple Universal Herbrand Theorem** for `∀ (x : Fin m) ∃ (y : Fin n), φ(x, y)`
whenever `1 ≤ m`. -/
theorem herbrand_fin_iff
    (L : Language.{0, 0}) {m n : ℕ} (hm : 1 ≤ m)
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula (Fin m ⊕ Fin n)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll (Fin m) (Formula.iExs (Fin n) φ)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → Fin n → L.Term (Fin m)),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvHerbrandDisjunction φ ts) :=
  herbrand_multivar_iff L ⟨Term.var ⟨0, hm⟩⟩ T φ hφ

/-- **Herbrand's Theorem for Universal First-Order Theories**: for any universal theory `T` and
quantifier-free formula `φ(x, y)`, `T ⊨ᵇ ∀ x ∃ y, φ(x, y)` iff there exist `k ≥ 1` terms
`ts : Fin k → L.Term Unit` such that `T ⊨ᵇ herbrandDisjunction φ ts`. -/
theorem herbrand_universal_exists
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula (Unit ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Unit (Formula.iExs Unit φ)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → L.Term Unit),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (herbrandDisjunction φ ts) := by
  rw [herbrand_multivar_iff L ⟨Term.var ()⟩ T φ hφ]
  simp only [Theory.models_sentence_iff]
  fo_simp
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i => ts i (), fun M x => ?_⟩
    rcases hts M (fun _ => x) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    convert hi using 1
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i _ => ts i, fun M x => ?_⟩
    rcases hts M (x ()) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hx : x = fun _ : Unit => x () := funext fun u => congrArg x (Subsingleton.elim u ())
    rw [hx]
    exact hi

/-- **Existential-Sentence Universal Herbrand Theorem (`closeEx`)**: over a universal theory `T` in
a language with at least one closed term, `T ⊨ᵇ closeEx β φ` holds iff a nonempty finite
disjunction of closed-term instances `φ(ts i)` is valid over `T`. -/
theorem herbrand_closeEx_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (β : Type) [Finite β] [Nonempty (L.Term Empty)]
    (φ : L.Formula β) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeEx β φ) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → β → L.Term Empty),
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (Formula.iSup fun i : Fin k => φ.subst (ts i)) := by
  have hiff : Theory.ModelsBoundedFormula.{0, 0, 0} T (closeEx β φ) ↔
      Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Empty (Formula.iExs β (φ.relabel Sum.inr))) := by
    simp only [Theory.models_sentence_iff]
    fo_simp
  rw [hiff, herbrand_multivar_iff L ‹Nonempty (L.Term Empty)› T (φ.relabel Sum.inr) (hφ.relabel _)]
  simp only [Theory.models_sentence_iff]
  fo_simp
  fo_simp [Sentence.Realize]

/-- **Guarded Universal Herbrand Theorem**: over a universal theory `T`, for a quantifier-free
guard `χ : L.Formula α` and matrix `φ : L.Formula (α ⊕ β)`, `T ⊨ᵇ ∀ x, χ(x) → ∃ y, φ(x, y)`
holds iff there exist `k ≥ 1` term tuples `ts` such that
`T ⊨ᵇ ∀ x, χ(x) → ⋁_{i < k} φ(x, ts i x)`. -/
theorem herbrand_guarded_universal_exists
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (α β : Type) [Finite α] [Finite β] [Nonempty (L.Term α)]
    (χ : L.Formula α) (hχ : χ.IsQF)
    (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll α (χ.imp (Formula.iExs β φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → β → L.Term α),
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll α
            (χ.imp (Formula.iSup fun i : Fin k => φ.subst (Sum.elim Term.var (ts i))))) := by
  let ψ : L.Formula (α ⊕ β) := (χ.relabel Sum.inl).imp φ
  have hiff :
      Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (χ.imp (Formula.iExs β φ))) ↔
        Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β ψ)) := by
    simp only [Theory.models_sentence_iff]
    fo_simp [ψ]
    refine forall_congr' fun M => forall_congr' fun v => ⟨fun h => ?_, fun ⟨y, hy⟩ hv => ⟨y, hy hv⟩⟩
    by_cases hv : χ.Realize v
    · rcases h hv with ⟨y, hy⟩
      exact ⟨y, fun _ => hy⟩
    · exact ⟨fun _ => Classical.arbitrary M, fun h' => False.elim (hv h')⟩
  rw [hiff, herbrand_multivar_iff L ‹Nonempty (L.Term α)› T ψ ((hχ.relabel _).imp hφ)]
  simp only [Theory.models_sentence_iff]
  fo_simp [ψ]
  have hfun (M : T.ModelType.{0, 0, 0}) (v : α → M) (k : ℕ) (ts : Fin k → β → L.Term α)
      (i : Fin k) :
      (fun a : α ⊕ β => (Sum.elim Term.var (ts i) a).realize v) =
        Sum.elim v (fun b => (ts i b).realize v) := by
    funext a
    rcases a with a0 | b <;> rfl
  simp only [hfun]
  refine exists_congr fun k => and_congr_right fun hk => exists_congr fun ts =>
    forall_congr' fun M => forall_congr' fun v => ⟨fun ⟨i, hi⟩ hv => ⟨i, hi hv⟩, fun h => ?_⟩
  by_cases hv : χ.Realize v
  · rcases h hv with ⟨i, hi⟩
    exact ⟨i, fun _ => hi⟩
  · exact ⟨⟨0, hk⟩, fun h' => False.elim (hv h')⟩

end Cslib.Logic.FO
