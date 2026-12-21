/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint.Tuple
public import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
public import CslibFrontier.Logics.FirstOrder.Ordered.LeastFixedPoint
import Mathlib.Data.Fintype.Powerset

/-!
# First-order logic with partial fixed points

FO(PFP) extends first-order logic with an unrestricted, possibly non-monotone fixed-point operator
on the shared `Operator.Formula` syntax. An arity-`k` binder introduces one `k`-ary relation
variable and `k` bound elements, matching `LFP.shape`, but with **no positivity constraint**
[Vardi1982], [AbiteboulVianu1995], [Immerman1999].

Given an arbitrary relation transformer `F : Set (Fin k → M) → Set (Fin k → M)`, we iterate from
the empty relation `∅`: if some stage `t` reaches a fixed point `F^[t + 1] ∅ = F^[t] ∅`, the
partial fixed point `pfpVal F` is that unique fixed point `F^[t] ∅`; otherwise (if the sequence
oscillates indefinitely without stabilizing), `pfpVal F = ∅`.

On a finite universe `M` of size `n`, there are `2 ^ (n ^ k)` candidate `k`-ary relations, so by
pigeonhole any stabilizing sequence reaches its fixed point strictly before stage `2 ^ (n ^ k)`
and stays fixed at stage `2 ^ (n ^ k)` (`iterate_two_pow_eq_interpretation`). Every monotone
least-fixed-point formula agrees with its partial fixed point on finite structures
(`LFPDefinable.pfpDefinable`), and full-tuple interpretations pull back FO(PFP) sentences
preserving truth (`FullTupleInterpretation.realize_onPFPSentence`).

## Main definitions

* `Cslib.Logic.FO.PFP.policy`, `Formula`, `pfp`, `pfpVal`, `interpretation`, `step`:
  unrestricted policy, syntax (reusing `LFP.shape`), and partial fixed-point semantics.
* `Cslib.Logic.FO.Ordered.PFPDefinable`: ordered queries definable by one FO(PFP) sentence.
* `Cslib.Logic.FO.Ordered.FullTupleInterpretation.onPFPSentence`: tuple pullback of FO(PFP)
  sentences.

## Main results

* `Cslib.Logic.FO.PFP.pfpVal_eq_of_fix`, `pfpVal_eq_empty_of_forall_ne`: fixed-point and
  non-stabilization characterizations of `pfpVal`.
* `Cslib.Logic.FO.PFP.exists_fix_lt_two_pow`, `pfpVal_eq_ite_iterate`,
  `iterate_two_pow_eq_interpretation`: finite powerset pigeonhole bound at stage
  `2 ^ (Fintype.card M ^ k)`.
* `Cslib.Logic.FO.PFP.realize_pfp`: `@[fo_realize]` partial-fixed-point semantics.
* `Cslib.Logic.FO.PFP.realize_lfp_eq_pfp`, `Cslib.Logic.FO.Ordered.LFPDefinable.pfpDefinable`:
  on finite structures, every FO(LFP) formula agrees with its FO(PFP) semantics.
* `Cslib.Logic.FO.PFP.realize_onFormula`, `FullTupleInterpretation.realize_onPFPSentence`:
  full-tuple pullback preserves FO(PFP) truth.
* `Cslib.Logic.FO.Ordered.PFPDefinable.compl`: FO(PFP) definability is closed under complement.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999]
* [M. Y. Vardi, *The Complexity of Relational Query Languages*][Vardi1982]
* [S. Abiteboul and V. Vianu, *Computing with First-Order Logic*][AbiteboulVianu1995]
-/

public section

universe u v w z t

open FirstOrder Language

namespace Cslib.Logic.FO.PFP

/-- Partial fixed points have arbitrary variance and impose no positivity restriction, reusing
`LFP.shape`. -/
@[expose] def policy : Operator.Policy LFP.shape where
  variance _ _ := .arbitrary
  positive _ _ {_} _ := false

/-- Unrestricted FO(PFP) syntax on the shared operator framework (reusing `LFP.shape`). -/
abbrev Formula (L : Language.{u, v}) (Γ : List ℕ) (α : Type w) :=
  Operator.Formula L LFP.shape Γ α

/-- Apply a partial-fixed-point binder to a tuple of terms. -/
@[expose] def pfp {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : Formula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α) : Formula L Γ α :=
  .op k (fun _ => body) args

/-! ### Partial fixed-point operator `pfpVal` and finite pigeonhole bound -/

/-- Partial fixed point of an arbitrary relation transformer `F`: returns the unique fixed point
reached by iterating `F` from `∅`, or `∅` if no stage stabilizes. -/
@[expose] def pfpVal {α : Type z} (F : Set α → Set α) : Set α :=
  {x | ∃ t : ℕ, F^[t + 1] ∅ = F^[t] ∅ ∧ x ∈ F^[t] ∅}

private theorem iterate_eq_of_fix {α : Type z} {F : α → α} {x₀ : α} {t : ℕ}
    (hfix : F^[t + 1] x₀ = F^[t] x₀) : ∀ m ≥ t, F^[m] x₀ = F^[t] x₀ := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply,
    Function.iterate_fixed (by rwa [← Function.iterate_succ_apply' F])]

/-- Once any stage `t` is a fixed point of `F`, `pfpVal F` equals `F^[t] ∅`. -/
theorem pfpVal_eq_of_fix {α : Type z} {F : Set α → Set α} {t : ℕ}
    (hfix : F^[t + 1] ∅ = F^[t] ∅) : pfpVal F = F^[t] ∅ := by
  ext x
  simp only [pfpVal, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t', ht', hx⟩
    have hM1 : F^[max t t'] ∅ = F^[t] ∅ := iterate_eq_of_fix hfix (max t t') (le_max_left t t')
    have hM2 : F^[max t t'] ∅ = F^[t'] ∅ := iterate_eq_of_fix ht' (max t t') (le_max_right t t')
    rwa [← hM1, hM2]
  · intro hx
    exact ⟨t, hfix, hx⟩

/-- If `F` never stabilizes from `∅`, then `pfpVal F = ∅`. -/
theorem pfpVal_eq_empty_of_forall_ne {α : Type z} {F : Set α → Set α}
    (hne : ∀ t : ℕ, F^[t + 1] ∅ ≠ F^[t] ∅) : pfpVal F = ∅ := by
  ext x
  simp only [pfpVal, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, ht, -⟩
  exact hne t ht

/-- On a finite type `α`, if `F` stabilizes at any stage then it stabilizes strictly before
`2 ^ Fintype.card α`. -/
theorem exists_fix_lt_two_pow {α : Type z} [Fintype α] {F : Set α → Set α}
    (h : ∃ t : ℕ, F^[t + 1] ∅ = F^[t] ∅) :
    ∃ t < 2 ^ Fintype.card α, F^[t + 1] ∅ = F^[t] ∅ := by
  classical
  let t₀ := Nat.find h
  have ht₀ : F^[t₀ + 1] ∅ = F^[t₀] ∅ := Nat.find_spec h
  have hinj : Function.Injective (fun i : Fin (t₀ + 1) => F^[i.val] ∅) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hperiod : ∀ m, F^[i.val + m] ∅ = F^[j.val + m] ∅ := by
      intro m
      induction m with
      | zero => simpa using hij
      | succ m ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih]
    set p := j.val - i.val
    have hp : 1 ≤ p := by omega
    have hj_le : j.val ≤ t₀ := Nat.lt_succ_iff.mp j.isLt
    have hprev_eq : F^[t₀ - p] ∅ = F^[t₀] ∅ := by
      have hm := hperiod (t₀ - j.val)
      rw [show i.val + (t₀ - j.val) = t₀ - p by omega,
        show j.val + (t₀ - j.val) = t₀ by omega] at hm
      exact hm
    have hprev_fix : F^[t₀ - p + 1] ∅ = F^[t₀ - p] ∅ := by
      rw [Function.iterate_succ_apply', hprev_eq, ← Function.iterate_succ_apply' F, ht₀]
    exact Nat.find_min h (by omega : t₀ - p < t₀) hprev_fix
  have hcard : t₀ + 1 ≤ Fintype.card (Set α) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hset : Fintype.card (Set α) = 2 ^ Fintype.card α := by
    rw [Fintype.card_set]
  exact ⟨t₀, by omega, ht₀⟩

/-- **Finite powerset pigeonhole characterization of `pfpVal`**: on a finite type `α`,
`pfpVal F` equals `F^[2 ^ Fintype.card α] ∅` when that stage is fixed by `F`, and `∅` otherwise. -/
theorem pfpVal_eq_ite_iterate {α : Type z} [Fintype α] (F : Set α → Set α) :
    pfpVal F =
      if F (F^[2 ^ Fintype.card α] ∅) = F^[2 ^ Fintype.card α] ∅ then
        F^[2 ^ Fintype.card α] ∅
      else ∅ := by
  classical
  by_cases h : ∃ t : ℕ, F^[t + 1] ∅ = F^[t] ∅
  · obtain ⟨t, hlt, hfix⟩ := exists_fix_lt_two_pow h
    have hM : F^[2 ^ Fintype.card α] ∅ = F^[t] ∅ :=
      iterate_eq_of_fix hfix (2 ^ Fintype.card α) hlt.le
    have hfixM : F (F^[2 ^ Fintype.card α] ∅) = F^[2 ^ Fintype.card α] ∅ := by
      rw [hM, ← Function.iterate_succ_apply' F, hfix]
    rw [ite_eq_left hfixM, hM, pfpVal_eq_of_fix hfix]
  · have hne : ∀ t, F^[t + 1] ∅ ≠ F^[t] ∅ := fun t ht => h ⟨t, ht⟩
    have hneM : F (F^[2 ^ Fintype.card α] ∅) ≠ F^[2 ^ Fintype.card α] ∅ := by
      rw [← Function.iterate_succ_apply' F]
      exact hne (2 ^ Fintype.card α)
    rw [ite_eq_right hneM, pfpVal_eq_empty_of_forall_ne hne]

/-- Every monotone operator on a finite type reaches its least fixed point as its partial fixed
point. -/
theorem pfpVal_eq_lfp {α : Type z} [Finite α] (F : Set α →o Set α) :
    pfpVal F = F.lfp := by
  let _ := Fintype.ofFinite α
  have hit : F^[Fintype.card α] ∅ = F.lfp := by
    simpa only [Set.bot_eq_empty] using F.iterate_card_bot_eq_lfp
  have hfix : F^[Fintype.card α + 1] ∅ = F^[Fintype.card α] ∅ := by
    rw [Function.iterate_succ_apply', hit, F.map_lfp]
  rw [pfpVal_eq_of_fix hfix, hit]

/-- Transport `pfpVal` along a bijection between element types. -/
theorem pfpVal_equiv {α : Type z} {β : Type t} (e : α ≃ β) (F : Set α → Set α) (G : Set β → Set β)
    (h : ∀ R, F (e ⁻¹' R) = e ⁻¹' (G R)) :
    pfpVal F = e ⁻¹' (pfpVal G) := by
  have hiter : ∀ m, F^[m] ∅ = e ⁻¹' (G^[m] ∅) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]
  have hpre_inj : ∀ S₁ S₂ : Set β, e ⁻¹' S₁ = e ⁻¹' S₂ ↔ S₁ = S₂ := fun S₁ S₂ =>
    ⟨fun heq => Set.ext fun y => by
      have := Set.ext_iff.mp heq (e.symm y)
      simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using this,
     fun heq => by rw [heq]⟩
  ext x
  simp only [pfpVal, Set.mem_preimage, Set.mem_ofPred_eq]
  refine exists_congr fun m => ?_
  rw [hiter (m + 1), hiter m, hpre_inj]
  rfl

/-! ### Operator interpretation, semantics, and unrestricted well-formedness -/

/-- Partial fixed-point interpretation on the shared `Operator.Interpretation` interface. -/
@[expose] def interpretation {M : Type z} : Operator.Interpretation LFP.shape M :=
  fun _k F xs => xs ∈ pfpVal fun R =>
    {ys | F (0 : Fin 1) (ScopedEnv.cons R ScopedEnv.empty) ys}

/-- PFP interpretation respects `policy.variance` (equivalent bodies produce identical fixed
points). -/
theorem interpretation_respects {M : Type z} :
    (interpretation (M := M)).Respects policy.variance := by
  intro _k F G h xs hx
  have hF : (fun R => {ys | F (0 : Fin 1) (ScopedEnv.cons R ScopedEnv.empty) ys}) =
      (fun R => {ys | G (0 : Fin 1) (ScopedEnv.cons R ScopedEnv.empty) ys}) := by
    funext R
    ext ys
    exact h 0 (ScopedEnv.cons R ScopedEnv.empty) ys
  simpa only [interpretation, hF] using hx

/-- Every FO(PFP) formula is well-formed under `PFP.policy` (no positivity restriction). -/
@[simp] theorem wellFormed_eq_true {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    (φ : Formula L Γ α) : φ.wellFormed policy = true := by
  induction φ with
  | ofFO _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => simp [Operator.Formula.wellFormed, ih₁, ih₂]
  | ex _ ih => exact ih
  | @op Γ' _ k body _ ih =>
    simp only [Operator.Formula.wellFormed, decide_eq_true_eq, Fin.forall_fin_one]
    have hmark : @Operator.Marking.inner Γ' [k] (policy.positive k (0 : Fin 1)) =
        (fun {_} _ => false) := by
      funext _ r
      cases r <;> rfl
    rw [hmark]
    exact ⟨ih 0, Operator.Formula.checkPolarity_false policy.variance (body 0) true⟩

variable {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
variable {M : Type z} [L.Structure M]

/-- The (possibly non-monotone) relation transformer induced by a PFP body. -/
@[expose] def step (body : Formula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) (R : Set (Fin k → M)) : Set (Fin k → M) :=
  {xs | body.Realize interpretation (ScopedEnv.cons R ρ) (Sum.elim v xs)}

/-- Standard partial-fixed-point realization semantics. -/
@[fo_realize]
theorem realize_pfp (body : Formula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (pfp body args).Realize interpretation ρ v ↔
      (fun i => (args i).realize v) ∈ pfpVal (step body ρ v) := by
  simp only [pfp, Operator.Formula.Realize, interpretation,
    ScopedEnv.append_cons, ScopedEnv.append_empty]
  rfl

/-- **Finite powerset pigeonhole bound for FO(PFP)**: on a finite structure `M`, any `k`-ary
partial fixed point is determined by stage `2 ^ (Fintype.card M ^ k)`. -/
theorem iterate_two_pow_eq_interpretation [Fintype M]
    (body : Formula L (k :: Γ) (α ⊕ Fin k)) (ρ : Operator.RelEnv Γ M) (v : α → M) :
    pfpVal (step body ρ v) =
      if step body ρ v ((step body ρ v)^[2 ^ (Fintype.card M ^ k)] ∅) =
          (step body ρ v)^[2 ^ (Fintype.card M ^ k)] ∅ then
        (step body ρ v)^[2 ^ (Fintype.card M ^ k)] ∅
      else ∅ := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    pfpVal_eq_ite_iterate (step body ρ v)

/-! ### Embedding FO(LFP) into FO(PFP) on finite structures -/

/-- On every finite structure, any checked FO(LFP) formula has the exact same truth value under
`PFP.interpretation` as under `LFP.interpretation`. -/
theorem realize_lfp_eq_pfp [Finite M] {Γ : List ℕ} {α : Type w}
    (φ : LFP.RawFormula L Γ α) (hwf : φ.wellFormed LFP.policy = true)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    φ.Realize LFP.interpretation ρ v ↔ φ.Realize PFP.interpretation ρ v :=
  LFP.realize_eq_of_agrees_lfp PFP.interpretation
    (fun F xs => by simp only [PFP.interpretation, ScopedEnv.cons_here, Set.ofPred_mem_eq,
      pfpVal_eq_lfp])
    φ hwf ρ v

/-! ### Full-tuple pullback for FO(PFP) (reusing `LFP.Tuple.onFormula`) -/

section TuplePullback

open Operator.Tuple

/-- Full-tuple pullback (`LFP.Tuple.onFormula`) preserves FO(PFP) truth for arbitrary scoped
relation environments, including arbitrary non-monotone nested fixed points. -/
theorem realize_onFormula {L L' : Language} {d : ℕ} {M N : Type}
    [L.Structure M] [L'.Structure N]
    (f : FOMap L L' d) (e : (Fin d → M) ≃ N)
    (hf : ∀ {α : Type} (φ : L'.Formula α) (v : α × Fin d → M),
      (f φ).Realize v ↔ φ.Realize (fun a => e (fun i => v (a, i))))
    {Γ : List ℕ} {α : Type} (φ : Formula L' Γ α) :
    ∀ (ρs : Operator.RelEnv (Γ.map (· * d)) M) (ρt : Operator.RelEnv Γ N),
      (∀ {k} (r : Operator.RelVar Γ k) xs,
        xs ∈ ρs (r.scale d) ↔ blockEquiv e k xs ∈ ρt r) →
      ∀ v : α × Fin d → M,
        (LFP.Tuple.onFormula f φ).Realize interpretation ρs v ↔
          φ.Realize interpretation ρt (fun a => e (fun i => v (a, i))) := by
  induction φ with
  | ofFO φ => exact fun _ _ _ v => hf φ v
  | rel r args =>
    exact fun ρs ρt hρ v => realize_applyTerms_rel f e hf _ _ r args ρs ρt (hρ r) v
  | neg _ ih => exact fun ρs ρt hρ v => not_congr (ih ρs ρt hρ v)
  | conj _ _ ihφ ihψ => exact fun ρs ρt hρ v => and_congr (ihφ ρs ρt hρ v) (ihψ ρs ρt hρ v)
  | ex _ ih => exact fun ρs ρt hρ v => realize_exBlock e _ _ ρs v _ (ih ρs ρt hρ)
  | @op Γ' α' k body args ih =>
    intro ρs ρt hρ v
    let vt : α' → N := fun a => e (fun i => v (a, i))
    let ea := blockEquiv e k
    let xs := ea.symm (fun i => (args i).realize vt)
    let b : Formula L ((k * d) :: Γ'.map (· * d))
        (((α' × Fin d) ⊕ Fin (k * d)) ⊕ Fin (k * d)) :=
      ((LFP.Tuple.onFormula f (body 0)).relabel scopeMap).relabel (Sum.map Sum.inl id)
    change (applyTerms f args (pfp b (fun i => .var (.inr i)))).Realize
      interpretation ρs v ↔ (pfp (body 0) args).Realize interpretation ρt vt
    rw [realize_applyTerms f e hf, realize_pfp, realize_pfp]
    have heq := pfpVal_equiv ea
      (step b ρs (Sum.elim v xs))
      (step (body 0) ρt vt)
      (fun R => Set.ext fun ys => by
        simp only [step, Set.mem_preimage, Set.mem_ofPred_eq, b, Operator.Formula.realize_relabel]
        rw [ih 0 (ScopedEnv.cons (ea ⁻¹' R) ρs) (ScopedEnv.cons R ρt)
          fun {_} r zs => by cases r with | here => rfl | there r => exact hρ r zs]
        exact iff_of_eq (congrArg _ (funext fun a => by cases a <;> rfl)))
    have hxs : (fun i => (Term.var (Sum.inr i) : L.Term ((α' × Fin d) ⊕ Fin (k * d))).realize
        (Sum.elim v xs)) = xs := rfl
    rw [hxs, heq]
    simp only [Set.mem_preimage, xs, Equiv.apply_symm_apply]

end TuplePullback

end Cslib.Logic.FO.PFP

/-! ### Ordered FO(PFP) definability and full-tuple pullback -/

namespace Cslib.Logic.FO.Ordered

/-- One FO(PFP) sentence defines the ordered query uniformly over all canonical ordered
structures. -/
@[expose] def PFPDefinable {L : Language} (K : Query L) : Prop :=
  ∃ φ : PFP.Formula (language L) [] Empty,
    ∀ M : Structure L, M ∈ K ↔
      φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim

/-- Every ordered FO(LFP)-definable query is FO(PFP)-definable (on finite structures, every
monotone least fixed point stabilizes and equals its partial fixed point). -/
theorem LFPDefinable.pfpDefinable {L : Language} {K : Query L} (hK : LFPDefinable K) :
    PFPDefinable K := by
  obtain ⟨φ, hφ⟩ := hK
  refine ⟨φ.val, fun M => (hφ M).trans ?_⟩
  exact PFP.realize_lfp_eq_pfp φ.val φ.property ScopedEnv.empty Empty.elim

/-- FO(PFP) definability is closed under complement. -/
theorem PFPDefinable.compl {L : Language} {K : Query L} (hK : PFPDefinable K) :
    PFPDefinable Kᶜ :=
  let ⟨φ, hφ⟩ := hK
  ⟨.neg φ, fun M => not_congr (hφ M)⟩

namespace FullTupleInterpretation

variable {L L' : Language} [L'.IsRelational] {k : ℕ}
  (I : FullTupleInterpretation L L' k)

/-- Pull back an FO(PFP) sentence along a full-tuple interpretation, reusing
`LFP.Tuple.onFormula`. -/
noncomputable def onPFPSentence (φ : PFP.Formula (language L') [] Empty) :
    PFP.Formula (language L) [] Empty :=
  (LFP.Tuple.onFormula I.onFormula φ).relabel Prod.fst

/-- The FO(PFP) sentence pullback preserves truth on the canonical lexicographically ranked
power universe `Fin (n ^ k)`. -/
theorem realize_onPFPSentence {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)] (hk : 0 < k)
    (φ : PFP.Formula (language L') [] Empty) :
    (I.onPFPSentence φ).Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim ↔
      letI := I.inputStructure (n := n)
      letI : Fact (2 ≤ n ^ k) := ⟨two_le_pow (n := n) hk⟩
      φ.Realize (M := Fin (n ^ k)) PFP.interpretation ScopedEnv.empty Empty.elim := by
  let _ := I.inputStructure (n := n)
  let _ : Fact (2 ≤ n ^ k) := ⟨two_le_pow (n := n) hk⟩
  rw [onPFPSentence, Operator.Formula.realize_relabel,
    PFP.realize_onFormula I.onFormula lexEquiv
      (fun ψ v => I.realize_onFormula hk ψ (fun a i => v (a, i))) φ
      ScopedEnv.empty ScopedEnv.empty (fun {_} r => nomatch r)]
  exact iff_of_eq (congrArg (φ.Realize PFP.interpretation ScopedEnv.empty) (Subsingleton.elim _ _))

end FullTupleInterpretation

end Cslib.Logic.FO.Ordered
