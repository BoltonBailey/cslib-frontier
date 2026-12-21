/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Operator.Definability
public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Logics.FirstOrder.Operator.Relabel
import Mathlib.Data.Set.Card

/-!
# First-order logic with inflationary fixed points and Gurevich–Shelah (`FO(IFP) = FO(LFP)`)

FO(IFP) extends first-order logic with an unrestricted, possibly non-monotone inflationary
fixed-point operator on the shared `Operator.Formula` syntax. An arity-`k` binder binds one
`k`-ary relation variable and `k` first-order variables (reusing `LFP.shape` and the unrestricted
`PFP.policy`), with no positivity constraint.

Given a relation transformer `F : Set (Fin k → M) → Set (Fin k → M)`, the inflationary iteration
starts at `stage F 0 = ∅` and sets `stage F (m + 1) = stage F m ∪ F (stage F m)`. The total
semantics `ifpVal F = ⋃ m : ℕ, stage F m` stabilizes by stage `Fintype.card M ^ k` on every finite
structure (`stage_card_eq_ifpVal`, `iterate_card_pow_eq_ifpVal`), where it agrees with the partial
fixed point `PFP.pfpVal (inflate F)` and, for monotone `F`, with `OrderHom.lfp`. (Note: on
infinite structures, `ifpVal` captures the `ω`-stage union rather than the transfinite closure
ordinal; the classical Gurevich–Shelah theorem applies to finite structures where stabilization
occurs at or before stage `n ^ k`.)

## Main definitions

* `Cslib.Logic.FO.IFP.policy`, `Formula`, `ifp`, `inflate`, `stage`, `ifpVal`, `interpretation`,
  `step`: syntax (reusing `LFP.shape` and `PFP.policy`) and inflationary fixed-point semantics.
* `Cslib.Logic.FO.IFP.toLFP`: bottom-up syntax translation from arbitrary nested `IFP.Formula` to
  checked `LFP.Formula` via the Gurevich–Shelah stage-comparison construction.
* `Cslib.Logic.FO.Ordered.IFPDefinable`: ordered queries definable by one FO(IFP) sentence.

## Main results

* `Cslib.Logic.FO.IFP.stage_mono`, `Cslib.Logic.FO.IFP.stage_card_eq_ifpVal`,
  `Cslib.Logic.FO.IFP.iterate_card_pow_eq_ifpVal`: monotonicity and `n ^ k` finite stabilization.
* `Cslib.Logic.FO.IFP.ifpVal_eq_pfpVal_inflate`, `Cslib.Logic.FO.IFP.ifpVal_eq_lfp`: equivalence
  with `PFP` of the inflated operator and with `OrderHom.lfp` for monotone operators on finite
  types.
* `Cslib.Logic.FO.IFP.definable_ifp`: unrestricted synthesis rule on `Operator.Definable`.
* `Cslib.Logic.FO.IFP.realize_lfp_eq_ifp`: every checked `FO(LFP)` formula agrees with its `IFP`
  interpretation on every finite structure (`FO(LFP) ⊆ FO(IFP)`).
* `Cslib.Logic.FO.IFP.realize_toLFP`, `Cslib.Logic.FO.IFP.exists_lfp_iff_ifp`: the
  **Gurevich–Shelah theorem (`FO(IFP) = FO(LFP)` on finite structures)** [GurevichShelah1986],
  proved via the dual-argument positive stage-comparison reduction packed into a single
  `(2k + 1)`-ary positive least fixed point on `|M| ≥ 2` and direct `F ∅` evaluation on
  `|M| ≤ 1`.
* `Cslib.Logic.FO.Ordered.ifpDefinable_iff_lfpDefinable`: Gurevich–Shelah equivalence
  `FO(IFP) = FO(LFP)` on canonically ordered finite structures.
* `Cslib.Logic.FO.Ordered.IFPDefinable.compl`: FO(IFP) definability is closed under complement.

## References

* [Y. Gurevich and S. Shelah, *Fixed-Point Extensions of First-Order Logic*][GurevichShelah1986].
* [N. Immerman, *Descriptive Complexity*][Immerman1999].
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004].
-/

public section

universe u v w z t

open FirstOrder Language

namespace Cslib.Logic.FO.IFP

/-- Inflationary fixed points have arbitrary variance and impose no positivity restriction,
reusing `PFP.policy` on `LFP.shape`. -/
abbrev policy : Operator.Policy LFP.shape :=
  PFP.policy

/-- Unrestricted FO(IFP) syntax on the shared operator framework (reusing `LFP.shape`). -/
abbrev Formula (L : Language.{u, v}) (Γ : List ℕ) (α : Type w) :=
  Operator.Formula L LFP.shape Γ α

/-- Apply an inflationary-fixed-point binder to a tuple of terms. -/
@[expose] def ifp {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : Formula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α) : Formula L Γ α :=
  .op k (fun _ => body) args

/-! ### Inflationary operator `ifpVal` and finite stabilization at `n ^ k` -/

/-- One inflationary step `R ↦ R ∪ F R`. -/
@[expose] def inflate {α : Type z} (F : Set α → Set α) (R : Set α) : Set α :=
  R ∪ F R

/-- The `m`-th inflationary stage starting from `∅`. -/
@[expose] def stage {α : Type z} (F : Set α → Set α) (m : ℕ) : Set α :=
  (inflate F)^[m] ∅

/-- Union of all finite inflationary stages from `∅`. On every finite type `α`, this equals the
exact stabilized fixed point reached by stage `Fintype.card α`. -/
@[expose] def ifpVal {α : Type z} (F : Set α → Set α) : Set α :=
  ⋃ m : ℕ, stage F m

@[simp] theorem stage_zero {α : Type z} (F : Set α → Set α) : stage F 0 = ∅ := rfl

theorem stage_succ {α : Type z} (F : Set α → Set α) (m : ℕ) :
    stage F (m + 1) = stage F m ∪ F (stage F m) :=
  Function.iterate_succ_apply' (inflate F) m ∅

@[simp] theorem stage_one {α : Type z} (F : Set α → Set α) : stage F 1 = F ∅ := by
  rw [stage_succ, stage_zero, Set.empty_union]

theorem mem_ifpVal {α : Type z} {F : Set α → Set α} {x : α} :
    x ∈ ifpVal F ↔ ∃ m : ℕ, x ∈ stage F m :=
  Set.mem_iUnion

theorem subset_stage_succ {α : Type z} (F : Set α → Set α) (m : ℕ) :
    stage F m ⊆ stage F (m + 1) := by
  rw [stage_succ]
  exact Set.subset_union_left

/-- Inflationary stages grow monotonically in the stage index (even for non-monotone `F`). -/
theorem stage_mono {α : Type z} (F : Set α → Set α) : Monotone (stage F) :=
  monotone_nat_of_le_succ (subset_stage_succ F)

theorem stage_subset_ifpVal {α : Type z} (F : Set α → Set α) (m : ℕ) :
    stage F m ⊆ ifpVal F :=
  Set.subset_iUnion (stage F) m

/-- Once a stage is fixed by `inflate F`, all later stages coincide with it. -/
theorem stage_eq_of_fix {α : Type z} {F : Set α → Set α} {m : ℕ}
    (hfix : stage F (m + 1) = stage F m) : ∀ n ≥ m, stage F n = stage F m := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [stage, Nat.add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed (by rwa [← Function.iterate_succ_apply' (inflate F)]) d

/-- Once a stage is fixed, it equals `ifpVal F`. -/
theorem ifpVal_eq_of_fix {α : Type z} {F : Set α → Set α} {m : ℕ}
    (hfix : stage F (m + 1) = stage F m) : ifpVal F = stage F m := by
  refine Set.Subset.antisymm ?_ (stage_subset_ifpVal F m)
  intro x hx
  obtain ⟨n, hn⟩ := mem_ifpVal.mp hx
  rcases le_total n m with hle | hle
  · exact stage_mono F hle hn
  · rwa [stage_eq_of_fix hfix n hle] at hn

/-- On a finite type `α`, the inflationary sequence stabilizes by stage `Fintype.card α`. -/
theorem stage_card_fix {α : Type z} [Fintype α] (F : Set α → Set α) :
    stage F (Fintype.card α + 1) = stage F (Fintype.card α) := by
  have hgrowth (n : ℕ) : stage F (n + 1) = stage F n ∨ n ≤ (stage F n).ncard := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with hfixed | hcard
      · exact Or.inl (by rw [stage_succ, hfixed, ← stage_succ, hfixed])
      · by_cases heq : stage F (n + 1) = stage F n
        · exact Or.inl (by rw [stage_succ, heq, ← stage_succ, heq])
        · have hlt : (stage F n).ncard < (stage F (n + 1)).ncard :=
            Set.ncard_lt_ncard (lt_of_le_of_ne (subset_stage_succ F n) (Ne.symm heq))
          exact Or.inr (by omega)
  rcases hgrowth (Fintype.card α) with hfixed | hcard
  · exact hfixed
  · have huniv : stage F (Fintype.card α) = Set.univ :=
      (Set.eq_univ_iff_ncard (stage F (Fintype.card α))).2 <| le_antisymm
        (Set.ncard_le_card _)
        (by simpa only [Nat.card_eq_fintype_card] using hcard)
    rw [stage_succ, huniv, Set.univ_union]

/-- On a finite type `α`, `stage F (Fintype.card α) = ifpVal F`. -/
theorem stage_card_eq_ifpVal {α : Type z} [Fintype α] (F : Set α → Set α) :
    stage F (Fintype.card α) = ifpVal F :=
  (ifpVal_eq_of_fix (stage_card_fix F)).symm

/-- On a finite type `α`, `ifpVal F` is a fixed point of `inflate F`. -/
theorem inflate_ifpVal {α : Type z} [Finite α] (F : Set α → Set α) :
    inflate F (ifpVal F) = ifpVal F := by
  let _ := Fintype.ofFinite α
  rw [← stage_card_eq_ifpVal F]
  exact (Function.iterate_succ_apply' (inflate F) (Fintype.card α) ∅).symm.trans (stage_card_fix F)

/-- On a finite type `α`, `ifpVal F` agrees with `PFP.pfpVal (inflate F)`. -/
theorem ifpVal_eq_pfpVal_inflate {α : Type z} [Finite α] (F : Set α → Set α) :
    ifpVal F = PFP.pfpVal (inflate F) := by
  let _ := Fintype.ofFinite α
  have hfix : (inflate F)^[Fintype.card α + 1] ∅ = (inflate F)^[Fintype.card α] ∅ :=
    stage_card_fix F
  rw [PFP.pfpVal_eq_of_fix hfix, ← stage, stage_card_eq_ifpVal]

/-- On a subsingleton type (empty or singleton), `ifpVal F` equals `F ∅`. -/
theorem ifpVal_eq_apply_empty_of_subsingleton {α : Type z} [Subsingleton α] (F : Set α → Set α) :
    ifpVal F = F ∅ := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_ifpVal.mp hx
    obtain ⟨m, -, -, hnot, hm₀⟩ :=
      Nat.exists_not_and_succ (P := (x ∈ stage F ·)) (Nat.zero_le n) id hn
    have hempty : stage F m = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
      hnot (Subsingleton.elim y x ▸ hy)
    rw [stage_succ, hempty, Set.empty_union] at hm₀
    exact hm₀
  · intro hx
    exact stage_subset_ifpVal F 1 (by rwa [stage_one])

/-- For a monotone operator, every inflationary stage equals the ordinary iterate from `∅`. -/
theorem stage_eq_iterate_of_monotone {α : Type z} (F : Set α →o Set α) (m : ℕ) :
    stage F m = F^[m] ∅ := by
  have hmono : Monotone fun n => F^[n] ∅ :=
    F.monotone.monotone_iterate_of_le_map (Set.empty_subset _)
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stage_succ, ih, ← Function.iterate_succ_apply' F m ∅,
      Set.union_eq_right.mpr (hmono (Nat.le_succ m))]

/-- On a finite type, the inflationary fixed point of a monotone operator equals its least fixed
point. -/
theorem ifpVal_eq_lfp {α : Type z} [Finite α] (F : Set α →o Set α) :
    ifpVal F = F.lfp := by
  let _ := Fintype.ofFinite α
  rw [← stage_card_eq_ifpVal F, stage_eq_iterate_of_monotone F]
  simpa only [Set.bot_eq_empty] using F.iterate_card_bot_eq_lfp

/-! ### Operator interpretation, semantics, and unrestricted definability -/

/-- Inflationary fixed-point interpretation on the shared `Operator.Interpretation` interface. -/
@[expose] def interpretation {M : Type z} : Operator.Interpretation LFP.shape M :=
  fun _k F xs => xs ∈ ifpVal fun R =>
    {ys | F (0 : Fin 1) (ScopedEnv.cons R ScopedEnv.empty) ys}

/-- IFP interpretation respects `policy.variance` (equivalent bodies yield identical fixed
points). -/
theorem interpretation_respects {M : Type z} :
    (interpretation (M := M)).Respects policy.variance := fun _k F G h xs hx => by
  have hF : (fun R => {ys | F (0 : Fin 1) (ScopedEnv.cons R ScopedEnv.empty) ys}) =
      (fun R => {ys | G (0 : Fin 1) (ScopedEnv.cons R ScopedEnv.empty) ys}) :=
    funext fun R => Set.ext fun ys => h 0 (ScopedEnv.cons R ScopedEnv.empty) ys
  simpa only [interpretation, hF] using hx

variable {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
variable {M : Type z} [L.Structure M]

/-- The (possibly non-monotone) relation transformer induced by an IFP body. -/
@[expose] def step (body : Formula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) (R : Set (Fin k → M)) : Set (Fin k → M) :=
  {xs | body.Realize interpretation (ScopedEnv.cons R ρ) (Sum.elim v xs)}

/-- Standard inflationary-fixed-point realization semantics. -/
@[fo_realize]
theorem realize_ifp (body : Formula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (ifp body args).Realize interpretation ρ v ↔
      (fun i => (args i).realize v) ∈ ifpVal (step body ρ v) := by
  simp only [ifp, Operator.Formula.Realize, interpretation,
    ScopedEnv.append_cons, ScopedEnv.append_empty]
  rfl

/-- On a finite structure `M` of size `n`, every `k`-ary inflationary fixed point stabilizes by
stage `n ^ k`. -/
theorem iterate_card_pow_eq_ifpVal [Fintype M]
    (body : Formula L (k :: Γ) (α ⊕ Fin k)) (ρ : Operator.RelEnv Γ M) (v : α → M) :
    stage (step body ρ v) (Fintype.card M ^ k) = ifpVal (step body ρ v) := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using stage_card_eq_ifpVal (step body ρ v)

/-- Unrestricted synthesis rule for inflationary fixed points on `Operator.Definable`. -/
theorem definable_ifp {ι : Type t} {N : ι → Type z} [∀ i, L.Structure (N i)]
    {ρ : ∀ i, Operator.RelEnv Γ (N i)}
    (F : ∀ i, (α → N i) → Set (Fin k → N i) → Set (Fin k → N i))
    (args : Fin k → L.Term α)
    (hF : Operator.Definable (L := L) policy
      (fun j : (i : ι) × Set (Fin k → N i) => N j.1)
      (fun _ => interpretation) (fun j => ScopedEnv.cons j.2 (ρ j.1))
      (fun j v => (v ∘ Sum.inr) ∈ F j.1 (v ∘ Sum.inl) j.2)) :
    Operator.Definable (L := L) policy N (fun _ => interpretation) ρ
      (fun i v => (fun j => (args j).realize v) ∈ ifpVal (F i v)) := by
  obtain ⟨body, -, hbody⟩ := hF
  refine ⟨ifp body args, PFP.wellFormed_eq_true _, fun i v => ?_⟩
  have hstep : step body (ρ i) v = F i v :=
    funext fun R => Set.ext fun xs => hbody ⟨i, R⟩ (Sum.elim v xs)
  rw [realize_ifp, hstep]

/-! ### Embedding `FO(LFP)` into `FO(IFP)` on finite structures -/

/-- On every finite structure, any checked `FO(LFP)` formula has the exact same truth value under
`IFP.interpretation` as under `LFP.interpretation`. -/
theorem realize_lfp_eq_ifp [Finite M] {Γ : List ℕ} {α : Type w}
    (φ : LFP.RawFormula L Γ α) (hwf : φ.wellFormed LFP.policy = true)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    φ.Realize LFP.interpretation ρ v ↔ φ.Realize IFP.interpretation ρ v :=
  LFP.realize_eq_of_agrees_lfp IFP.interpretation
    (fun F xs => by simp only [IFP.interpretation, ScopedEnv.cons_here, Set.ofPred_mem_eq,
      ifpVal_eq_lfp])
    φ hwf ρ v

/-! ### Gurevich–Shelah (1986): `FO(IFP) ⊆ FO(LFP)` via positive stage comparison -/

section GurevichShelah

/-- Pack a tag element and two `k`-tuples into a `(2k + 1)`-tuple. -/
private def packTag {β : Type*} {k : ℕ} (t : β) (x y : Fin k → β) : Fin (k + k + 1) → β :=
  Fin.cons t (Fin.addCases x y)

private theorem packTag_zero {β : Type*} {k : ℕ} (t : β) (x y : Fin k → β) :
    packTag t x y 0 = t := rfl

private theorem packTag_fst {β : Type*} {k : ℕ} (t : β) (x y : Fin k → β) (i : Fin k) :
    packTag t x y (Fin.castAdd k i).succ = x i := by
  simp only [packTag, Fin.cons_succ, Fin.addCases_left]

private theorem packTag_snd {β : Type*} {k : ℕ} (t : β) (x y : Fin k → β) (i : Fin k) :
    packTag t x y (Fin.natAdd k i).succ = y i := by
  simp only [packTag, Fin.cons_succ, Fin.addCases_right]

private theorem comp_packTag {β γ : Type*} {k : ℕ} (f : β → γ) (t : β) (x y : Fin k → β) :
    (fun p => f (packTag t x y p)) = packTag (f t) (fun i => f (x i)) (fun i => f (y i)) := by
  funext p
  refine Fin.cases rfl (fun q => ?_) p
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · simp only [packTag, Fin.cons_succ, Fin.addCases_left]
  · simp only [packTag, Fin.cons_succ, Fin.addCases_right]

private theorem realize_packTag {L : Language.{u, v}} {α : Type w} {M : Type z}
    [L.Structure M] {k : ℕ} (v : α → M) (t : L.Term α) (x y : Fin k → L.Term α) :
    (fun p => (packTag t x y p).realize v) =
      packTag (t.realize v) (fun i => (x i).realize v) (fun i => (y i).realize v) :=
  comp_packTag (fun s : L.Term α => s.realize v) t x y

private theorem realize_term_equal {L : Language.{u, v}} {α : Type w} {M : Type z}
    [L.Structure M] (s t : L.Term α) (v : α → M) :
    (s.equal t).Realize v ↔ s.realize v = t.realize v := by
  simp

/-- Conjunction asserting pointwise equality of two `k`-tuples of terms. -/
private def eqTuple {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} :
    {k : ℕ} → (Fin k → L.Term α) → (Fin k → L.Term α) → LFP.RawFormula L Γ α
  | 0, _, _ => .ofFO ⊤
  | _ + 1, s, t =>
    .conj (.ofFO ((s 0).equal (t 0))) (eqTuple (fun i => s i.succ) (fun i => t i.succ))

private theorem wellFormed_eqTuple {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} :
    ∀ {k : ℕ} (s t : Fin k → L.Term α), (eqTuple (Γ := Γ) s t).wellFormed LFP.policy = true
  | 0, _, _ => rfl
  | _ + 1, s, t => by
    simp only [eqTuple, Operator.Formula.wellFormed, Bool.true_and]
    exact wellFormed_eqTuple _ _

private theorem realize_eqTuple {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    {M : Type z} [L.Structure M] (ρ : Operator.RelEnv Γ M) (v : α → M) :
    ∀ {k : ℕ} (s t : Fin k → L.Term α),
      (eqTuple s t).Realize LFP.interpretation ρ v ↔ ∀ i, (s i).realize v = (t i).realize v
  | 0, _, _ => by
    simp only [eqTuple, Operator.Formula.realize_ofFO, FirstOrder.Language.Formula.realize_top,
      true_iff]
    intro i; exact i.elim0
  | _ + 1, s, t => by
    simp only [eqTuple, Operator.Formula.realize_conj, Operator.Formula.realize_ofFO,
      realize_term_equal, realize_eqTuple]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Extend a target-tracking relation renaming under one local relation binder. -/
private def liftSplit {k l : ℕ} {Λ Λ' : List ℕ}
    (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k)) :
    ∀ {m}, Operator.RelVar (l :: Λ) m → Operator.RelVar (l :: Λ') m ⊕ PLift (m = k)
  | _, .here => .inl .here
  | _, .there r => (f r).map .there id

private theorem liftSplit_there_eq_inl {k l m : ℕ} {Λ Λ' : List ℕ}
    (f : ∀ {n}, Operator.RelVar Λ n → Operator.RelVar Λ' n ⊕ PLift (n = k))
    {r : Operator.RelVar Λ m} {r' : Operator.RelVar (l :: Λ') m}
    (hr : liftSplit (l := l) f (.there r) = .inl r') :
    ∃ r₀, r' = .there r₀ ∧ f r = .inl r₀ := by
  simp only [liftSplit] at hr
  cases hf : f r with
  | inl r₀ => rw [hf] at hr; simp only [Sum.map_inl, Sum.inl.injEq] at hr; exact ⟨r₀, hr.symm, rfl⟩
  | inr _ => rw [hf] at hr; simp only [Sum.map_inr, reduceCtorEq] at hr

private theorem liftSplit_there_eq_inr {k l : ℕ} {Λ Λ' : List ℕ}
    (f : ∀ {n}, Operator.RelVar Λ n → Operator.RelVar Λ' n ⊕ PLift (n = k))
    {r : Operator.RelVar Λ k} (hr : liftSplit (l := l) f (.there r) = .inr ⟨rfl⟩) :
    f r = .inr ⟨rfl⟩ := by
  simp only [liftSplit] at hr
  cases hf : f r with
  | inl _ => rw [hf] at hr; simp only [Sum.map_inl, reduceCtorEq] at hr
  | inr h => cases h with | up h => rfl

private theorem liftSplit_outer_mark {k l : ℕ} {Λ Λ' : List ℕ}
    (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
    {mark : Operator.Marking Λ} {mark' : Operator.Marking Λ'}
    (hm : ∀ {m} (r : Operator.RelVar Λ m),
      Sum.elim (fun r' => mark' r' = mark r) (fun _ => mark r = false) (f r)) :
    ∀ {m} (r : Operator.RelVar (l :: Λ) m),
      Sum.elim (fun r' => mark'.outer [l] r' = mark.outer [l] r)
        (fun _ => mark.outer [l] r = false) (liftSplit (l := l) f r)
  | _, .here => rfl
  | _, .there r => by
    have hr := hm r
    simp only [liftSplit]
    cases hf : f r with
    | inl r' => rw [hf] at hr; exact hr
    | inr _ => rw [hf] at hr; exact hr

private theorem liftSplit_headMark {k l : ℕ} {Λ Λ' : List ℕ}
    (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k)) :
    ∀ {m} (r : Operator.RelVar (l :: Λ) m),
      Sum.elim (fun r' => LFP.headMark r' = LFP.headMark r)
        (fun _ => LFP.headMark r = false) (liftSplit (l := l) f r)
  | _, .here => rfl
  | _, .there r => by simp only [liftSplit]; cases f r <;> rfl

private theorem liftSplit_append_empty {k l : ℕ} {Λ Λ' : List ℕ} {M : Type z}
    (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
    {ρ : Operator.RelEnv Λ M} {ρ' : Operator.RelEnv Λ' M} (δ : Operator.RelEnv [l] M)
    (hρ : ∀ {m} (r : Operator.RelVar Λ m),
      Sum.elim (fun r' => ρ' r' = ρ r) (fun _ => ρ r = ∅) (f r)) :
    ∀ {m} (r : Operator.RelVar (l :: Λ) m),
      Sum.elim (fun r' => (δ.append ρ') r' = (δ.append ρ) r)
        (fun _ => (δ.append ρ) r = ∅) (liftSplit (l := l) f r)
  | _, .here => rfl
  | _, .there r => by
    have hr := hρ r
    simp only [liftSplit]
    cases hf : f r with
    | inl r' => rw [hf] at hr; exact hr
    | inr _ => rw [hf] at hr; exact hr

/-- Replace the tracked relation variable by `⊥` everywhere in an `LFP` formula. -/
private def mapEmpty {L : Language.{u, v}} {k : ℕ} :
    {Λ Λ' : List ℕ} → {γ : Type w} →
    (∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k)) →
    LFP.RawFormula L Λ γ → LFP.RawFormula L Λ' γ
  | _, _, _, _, .ofFO φ => .ofFO φ
  | _, _, _, f, .rel r ts =>
    match f r with
    | .inl r' => .rel r' ts
    | .inr _ => .ofFO ⊥
  | _, _, _, f, .neg φ => .neg (mapEmpty f φ)
  | _, _, _, f, .conj φ ψ => .conj (mapEmpty f φ) (mapEmpty f ψ)
  | _, _, _, f, .ex φ => .ex (mapEmpty f φ)
  | _, _, _, f, .op l body args =>
    .op l (fun i => mapEmpty (liftSplit (l := l) f) (body i)) args

private theorem checkPolarity_mapEmpty {L : Language.{u, v}} {k : ℕ} :
    ∀ {Λ Λ' : List ℕ} {γ : Type w}
      (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
      (φ : LFP.RawFormula L Λ γ) (s : Bool)
      (mark : Operator.Marking Λ) (mark' : Operator.Marking Λ'),
      (∀ {m} (r : Operator.RelVar Λ m),
        Sum.elim (fun r' => mark' r' = mark r) (fun _ => mark r = false) (f r)) →
      (mapEmpty f φ).checkPolarity LFP.policy.variance s mark' =
        φ.checkPolarity LFP.policy.variance s mark
  | _, _, _, _, .ofFO _, _, _, _, _ => rfl
  | _, _, _, f, .rel r _, _, mark, mark', hm => by
    have hr := hm r
    simp only [mapEmpty]
    cases hf : f r with
    | inl r' =>
      rw [hf] at hr; simp only [Sum.elim_inl] at hr; simp only [Operator.Formula.checkPolarity, hr]
    | inr _ =>
      rw [hf] at hr; simp only [Sum.elim_inr] at hr; simp [Operator.Formula.checkPolarity, hr]
  | _, _, _, f, .neg φ, s, mark, mark', hm =>
    checkPolarity_mapEmpty f φ (!s) mark mark' hm
  | _, _, _, f, .conj φ ψ, s, mark, mark', hm => by
    simp only [mapEmpty, Operator.Formula.checkPolarity,
      checkPolarity_mapEmpty f φ s mark mark' hm,
      checkPolarity_mapEmpty f ψ s mark mark' hm]
  | _, _, _, f, .ex φ, s, mark, mark', hm =>
    checkPolarity_mapEmpty f φ s mark mark' hm
  | _, _, _, f, .op l body _, s, mark, mark', hm => by
    simp only [mapEmpty, Operator.Formula.checkPolarity]
    congr 1; apply propext; refine forall_congr' fun i => ?_
    change (mapEmpty (liftSplit (l := l) f) (body i)).checkPolarity LFP.policy.variance s
        (mark'.outer [l]) = true ↔
      (body i).checkPolarity LFP.policy.variance s (mark.outer [l]) = true
    rw [checkPolarity_mapEmpty (liftSplit (l := l) f) (body i) s
      (mark.outer [l]) (mark'.outer [l]) (fun {_} r => liftSplit_outer_mark (l := l) f hm r)]

private theorem wellFormed_mapEmpty {L : Language.{u, v}} {k : ℕ} :
    ∀ {Λ Λ' : List ℕ} {γ : Type w}
      (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
      (φ : LFP.RawFormula L Λ γ),
      φ.wellFormed LFP.policy = true → (mapEmpty f φ).wellFormed LFP.policy = true
  | _, _, _, _, .ofFO _, _ => rfl
  | _, _, _, f, .rel r _, _ => by simp only [mapEmpty]; cases f r <;> rfl
  | _, _, _, f, .neg φ, h => wellFormed_mapEmpty f φ h
  | _, _, _, f, .conj φ ψ, h => by
    simp only [Operator.Formula.wellFormed, Bool.and_eq_true] at h
    simp only [mapEmpty, Operator.Formula.wellFormed, Bool.and_eq_true]
    exact ⟨wellFormed_mapEmpty f φ h.1, wellFormed_mapEmpty f ψ h.2⟩
  | _, _, _, f, .ex φ, h => wellFormed_mapEmpty f φ h
  | _, _, _, f, .op l body _, h => by
    simp only [mapEmpty, Operator.Formula.wellFormed, decide_eq_true_eq, Fin.forall_fin_one,
      LFP.inner_positive_eq_headMark] at h ⊢
    refine ⟨wellFormed_mapEmpty _ (body 0) h.1, ?_⟩
    rw [checkPolarity_mapEmpty (liftSplit (l := l) f) (body 0) true LFP.headMark LFP.headMark
      (fun {_} r => liftSplit_headMark (l := l) f r)]
    exact h.2

private theorem realize_mapEmpty {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M] :
    ∀ {Λ Λ' : List ℕ} {γ : Type w}
      (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
      (φ : LFP.RawFormula L Λ γ)
      (ρ : Operator.RelEnv Λ M) (ρ' : Operator.RelEnv Λ' M),
      (∀ {m} (r : Operator.RelVar Λ m),
        Sum.elim (fun r' => ρ' r' = ρ r) (fun _ => ρ r = ∅) (f r)) →
      ∀ v : γ → M,
        (mapEmpty f φ).Realize LFP.interpretation ρ' v ↔ φ.Realize LFP.interpretation ρ v
  | _, _, _, _, .ofFO _, _, _, _, _ => Iff.rfl
  | _, _, _, f, .rel r ts, ρ, ρ', hρ, v => by
    have hr := hρ r
    simp only [mapEmpty]
    cases hf : f r with
    | inl r' =>
      rw [hf] at hr; simp only [Sum.elim_inl] at hr; simp only [Operator.Formula.realize_rel, hr]
    | inr _ => rw [hf] at hr; simp only [Sum.elim_inr] at hr; simp [hr]
  | _, _, _, f, .neg φ, ρ, ρ', hρ, v => not_congr (realize_mapEmpty f φ ρ ρ' hρ v)
  | _, _, _, f, .conj φ ψ, ρ, ρ', hρ, v =>
    and_congr (realize_mapEmpty f φ ρ ρ' hρ v) (realize_mapEmpty f ψ ρ ρ' hρ v)
  | _, _, _, f, .ex φ, ρ, ρ', hρ, v =>
    exists_congr fun x => realize_mapEmpty f φ ρ ρ' hρ (Option.elim · x v)
  | _, _, _, f, .op l body args, ρ, ρ', hρ, v => by
    simp only [mapEmpty, Operator.Formula.Realize]
    apply iff_of_eq
    congr 1; funext i δ xs
    exact propext (realize_mapEmpty (liftSplit (l := l) f) (body i) (δ.append ρ) (δ.append ρ')
      (fun {_} r => liftSplit_append_empty f δ hρ r) _)

/-- Dual-argument positive replacement of the tracked `k`-ary relation variable:
* at positive polarity (`sign = true`), replace `r(ts)` by `target(tp, ts, w)` (i.e. `ts ≼ w`);
* at negative polarity (`sign = false`), replace `r(ts)` by `¬ target(tn, w, ts)` (i.e.
  `¬ (w ≺ ts)`).
Both yield positive dependence on `target` in the enclosing polarity while keeping exact semantics
when `{z | (tp, z, w) ∈ target} = R` and `{z | (tn, w, z) ∈ target} = Rᶜ`. -/
private def mapDual {L : Language.{u, v}} {k : ℕ} :
    {Λ Λ' : List ℕ} → {γ : Type w} →
    (∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k)) →
    Operator.RelVar Λ' (k + k + 1) →
    Bool → L.Term γ → L.Term γ → (Fin k → L.Term γ) →
    LFP.RawFormula L Λ γ → LFP.RawFormula L Λ' γ
  | _, _, _, _, _, _, _, _, _, .ofFO φ => .ofFO φ
  | _, _, _, f, target, sign, tp, tn, w, .rel r ts =>
    match f r with
    | .inl r' => .rel r' ts
    | .inr ⟨rfl⟩ =>
      if sign then .rel target (packTag tp ts w)
      else .neg (.rel target (packTag tn w ts))
  | _, _, _, f, target, sign, tp, tn, w, .neg φ =>
    .neg (mapDual f target (!sign) tp tn w φ)
  | _, _, _, f, target, sign, tp, tn, w, .conj φ ψ =>
    .conj (mapDual f target sign tp tn w φ) (mapDual f target sign tp tn w ψ)
  | _, _, _, f, target, sign, tp, tn, w, .ex φ =>
    .ex (mapDual f target sign (tp.relabel some) (tn.relabel some)
      (fun i => (w i).relabel some) φ)
  | _, _, _, f, target, sign, tp, tn, w, .op l body args =>
    .op l (fun i => mapDual (liftSplit (l := l) f) (.there target) sign
      (tp.relabel Sum.inl) (tn.relabel Sum.inl) (fun j => (w j).relabel Sum.inl) (body i)) args

private theorem checkPolarity_mapDual_target {L : Language.{u, v}} {k : ℕ} :
    ∀ {Λ Λ' : List ℕ} {γ : Type w}
      (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
      (target : Operator.RelVar Λ' (k + k + 1))
      (sign : Bool) (tp tn : L.Term γ) (w : Fin k → L.Term γ)
      (φ : LFP.RawFormula L Λ γ) (mark' : Operator.Marking Λ'),
      (∀ {m} (r : Operator.RelVar Λ m) (r' : Operator.RelVar Λ' m),
        f r = .inl r' → mark' r' = false) →
      (mapDual f target sign tp tn w φ).checkPolarity LFP.policy.variance sign mark' = true
  | _, _, _, _, _, _, _, _, _, .ofFO _, _, _ => rfl
  | _, _, _, f, target, sign, tp, tn, w, .rel r ts, mark', hm => by
    simp only [mapDual]
    cases hf : f r with
    | inl r' => simp [Operator.Formula.checkPolarity, hm r r' hf]
    | inr h => cases h with | up h => subst h; cases sign <;> rfl
  | _, _, _, f, target, sign, tp, tn, w, .neg φ, mark', hm =>
    checkPolarity_mapDual_target f target (!sign) tp tn w φ mark' hm
  | _, _, _, f, target, sign, tp, tn, w, .conj φ ψ, mark', hm => by
    simp only [mapDual, Operator.Formula.checkPolarity,
      checkPolarity_mapDual_target f target sign tp tn w φ mark' hm,
      checkPolarity_mapDual_target f target sign tp tn w ψ mark' hm, Bool.and_self]
  | _, _, _, f, target, sign, tp, tn, w, .ex φ, mark', hm =>
    checkPolarity_mapDual_target f target sign _ _ _ φ mark' hm
  | _, _, _, f, target, sign, tp, tn, w, .op l body _, mark', hm => by
    simp only [mapDual, Operator.Formula.checkPolarity, LFP.policy, decide_eq_true_eq]
    intro i
    refine checkPolarity_mapDual_target (liftSplit (l := l) f) (.there target) sign _ _ _
      (body i) (mark'.outer [l]) fun {_} r r' hr => ?_
    cases r with
    | here => simp only [liftSplit, Sum.inl.injEq] at hr; subst hr; rfl
    | there r =>
      obtain ⟨r₀, rfl, hf⟩ := liftSplit_there_eq_inl f hr
      exact hm r r₀ hf

private theorem checkPolarity_mapDual_other {L : Language.{u, v}} {k : ℕ} :
    ∀ {Λ Λ' : List ℕ} {γ : Type w}
      (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
      (target : Operator.RelVar Λ' (k + k + 1))
      (sign : Bool) (tp tn : L.Term γ) (w : Fin k → L.Term γ)
      (φ : LFP.RawFormula L Λ γ) (s : Bool)
      (mark : Operator.Marking Λ) (mark' : Operator.Marking Λ'),
      mark' target = false →
      (∀ {m} (r : Operator.RelVar Λ m),
        Sum.elim (fun r' => mark' r' = mark r) (fun _ => mark r = false) (f r)) →
      (mapDual f target sign tp tn w φ).checkPolarity LFP.policy.variance s mark' =
        φ.checkPolarity LFP.policy.variance s mark
  | _, _, _, _, _, _, _, _, _, .ofFO _, _, _, _, _, _ => rfl
  | _, _, _, f, target, sign, tp, tn, w, .rel r ts, s, mark, mark', ht, hm => by
    have hr := hm r
    simp only [mapDual]
    cases hf : f r with
    | inl r' =>
      rw [hf] at hr; simp only [Sum.elim_inl] at hr; simp only [Operator.Formula.checkPolarity, hr]
    | inr h =>
      rw [hf] at hr; simp only [Sum.elim_inr] at hr
      cases h with | up h => subst h; cases sign <;> simp [Operator.Formula.checkPolarity, ht, hr]
  | _, _, _, f, target, sign, tp, tn, w, .neg φ, s, mark, mark', ht, hm =>
    checkPolarity_mapDual_other f target (!sign) tp tn w φ (!s) mark mark' ht hm
  | _, _, _, f, target, sign, tp, tn, w, .conj φ ψ, s, mark, mark', ht, hm => by
    simp only [mapDual, Operator.Formula.checkPolarity,
      checkPolarity_mapDual_other f target sign tp tn w φ s mark mark' ht hm,
      checkPolarity_mapDual_other f target sign tp tn w ψ s mark mark' ht hm]
  | _, _, _, f, target, sign, tp, tn, w, .ex φ, s, mark, mark', ht, hm =>
    checkPolarity_mapDual_other f target sign _ _ _ φ s mark mark' ht hm
  | _, _, _, f, target, sign, tp, tn, w, .op l body _, s, mark, mark', ht, hm => by
    simp only [mapDual, Operator.Formula.checkPolarity]
    congr 1; apply propext; refine forall_congr' fun i => ?_
    change (mapDual (liftSplit (l := l) f) (.there target) sign _ _ _ (body i)).checkPolarity
        LFP.policy.variance s (mark'.outer [l]) = true ↔
      (body i).checkPolarity LFP.policy.variance s (mark.outer [l]) = true
    rw [checkPolarity_mapDual_other (liftSplit (l := l) f) (.there target) sign _ _ _ (body i) s
      (mark.outer [l]) (mark'.outer [l]) ht (fun {_} r => liftSplit_outer_mark (l := l) f hm r)]

private theorem wellFormed_mapDual {L : Language.{u, v}} {k : ℕ} :
    ∀ {Λ Λ' : List ℕ} {γ : Type w}
      (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
      (target : Operator.RelVar Λ' (k + k + 1))
      (sign : Bool) (tp tn : L.Term γ) (w : Fin k → L.Term γ)
      (φ : LFP.RawFormula L Λ γ),
      φ.wellFormed LFP.policy = true →
      (mapDual f target sign tp tn w φ).wellFormed LFP.policy = true
  | _, _, _, _, _, _, _, _, _, .ofFO _, _ => rfl
  | _, _, _, f, _, sign, _, _, _, .rel r _, _ => by
    simp only [mapDual]
    cases f r with
    | inl _ => rfl
    | inr h => cases h with | up h => subst h; cases sign <;> rfl
  | _, _, _, f, target, sign, tp, tn, w, .neg φ, h =>
    wellFormed_mapDual f target (!sign) tp tn w φ h
  | _, _, _, f, target, sign, tp, tn, w, .conj φ ψ, h => by
    simp only [Operator.Formula.wellFormed, Bool.and_eq_true] at h
    simp only [mapDual, Operator.Formula.wellFormed, Bool.and_eq_true]
    exact ⟨wellFormed_mapDual f target sign tp tn w φ h.1,
      wellFormed_mapDual f target sign tp tn w ψ h.2⟩
  | _, _, _, f, target, sign, tp, tn, w, .ex φ, h =>
    wellFormed_mapDual f target sign _ _ _ φ h
  | _, _, _, f, target, sign, tp, tn, w, .op l body _, h => by
    simp only [mapDual, Operator.Formula.wellFormed, decide_eq_true_eq, Fin.forall_fin_one,
      LFP.inner_positive_eq_headMark] at h ⊢
    refine ⟨wellFormed_mapDual _ _ sign _ _ _ (body 0) h.1, ?_⟩
    rw [checkPolarity_mapDual_other (liftSplit (l := l) f) (.there target) sign _ _ _ (body 0)
      true LFP.headMark LFP.headMark rfl (fun {_} r => liftSplit_headMark (l := l) f r)]
    exact h.2

private theorem realize_mapDual {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M] :
    ∀ {Λ Λ' : List ℕ} {γ : Type w}
      (f : ∀ {m}, Operator.RelVar Λ m → Operator.RelVar Λ' m ⊕ PLift (m = k))
      (target : Operator.RelVar Λ' (k + k + 1))
      (sign : Bool) (tp tn : L.Term γ) (w : Fin k → L.Term γ)
      (φ : LFP.RawFormula L Λ γ)
      (ρ : Operator.RelEnv Λ M) (ρ' : Operator.RelEnv Λ' M)
      (R : Set (Fin k → M)) (v : γ → M)
      (_hρ₁ : ∀ {m} (r : Operator.RelVar Λ m) (r' : Operator.RelVar Λ' m),
        f r = .inl r' → ρ' r' = ρ r)
      (_hρ₂ : ∀ (r : Operator.RelVar Λ k), f r = .inr ⟨rfl⟩ → ρ r = R)
      (_hpos : ∀ z : Fin k → M,
        packTag (tp.realize v) z (fun i => (w i).realize v) ∈ ρ' target ↔ z ∈ R)
      (_hneg : ∀ z : Fin k → M,
        packTag (tn.realize v) (fun i => (w i).realize v) z ∈ ρ' target ↔ z ∉ R),
      (mapDual f target sign tp tn w φ).Realize LFP.interpretation ρ' v ↔
        φ.Realize LFP.interpretation ρ v
  | _, _, _, _, _, _, _, _, _, .ofFO _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _, _, _, f, target, sign, tp, tn, w, .rel r ts, ρ, ρ', R, v, hρ₁, hρ₂, hpos, hneg => by
    simp only [mapDual]
    cases hf : f r with
    | inl r' => simp only [Operator.Formula.realize_rel, hρ₁ r r' hf]
    | inr h =>
      cases h with
      | up h =>
        subst h
        cases sign with
        | true =>
          simp only [↓reduceIte, Operator.Formula.realize_rel,
            comp_packTag (fun t : L.Term _ => t.realize v), hρ₂ r hf]
          exact hpos _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Operator.Formula.realize_neg,
            Operator.Formula.realize_rel,
            comp_packTag (fun t : L.Term _ => t.realize v), hρ₂ r hf]
          exact (not_congr (hneg _)).trans not_not
  | _, _, _, f, target, sign, tp, tn, w, .neg φ, ρ, ρ', R, v, hρ₁, hρ₂, hpos, hneg =>
    not_congr (realize_mapDual f target (!sign) tp tn w φ ρ ρ' R v hρ₁ hρ₂ hpos hneg)
  | _, _, _, f, target, sign, tp, tn, w, .conj φ ψ, ρ, ρ', R, v, hρ₁, hρ₂, hpos, hneg =>
    and_congr (realize_mapDual f target sign tp tn w φ ρ ρ' R v hρ₁ hρ₂ hpos hneg)
      (realize_mapDual f target sign tp tn w ψ ρ ρ' R v hρ₁ hρ₂ hpos hneg)
  | _, _, _, f, target, sign, tp, tn, w, .ex φ, ρ, ρ', R, v, hρ₁, hρ₂, hpos, hneg => by
    refine exists_congr fun x => realize_mapDual f target sign _ _ _ φ ρ ρ' R
      (Option.elim · x v) hρ₁ hρ₂ ?_ ?_
    · intro z
      simpa only [Term.realize_relabel, Function.comp_def, Option.elim_some] using hpos z
    · intro z
      simpa only [Term.realize_relabel, Function.comp_def, Option.elim_some] using hneg z
  | _, _, _, f, target, sign, tp, tn, w, .op l body args, ρ, ρ', R, v, hρ₁, hρ₂, hpos, hneg => by
    simp only [mapDual, Operator.Formula.Realize]
    apply iff_of_eq
    congr 1; funext i δ xs
    refine propext (realize_mapDual (liftSplit (l := l) f) (.there target) sign _ _ _ (body i)
      (δ.append ρ) (δ.append ρ') R (Sum.elim v xs) ?_ ?_ ?_ ?_)
    · intro _ r r' hr
      cases r with
      | here => simp only [liftSplit, Sum.inl.injEq] at hr; subst hr; rfl
      | there r =>
        obtain ⟨r₀, rfl, hf⟩ := liftSplit_there_eq_inl f hr
        exact hρ₁ r r₀ hf
    · intro r hr
      cases r with
      | here => simp only [liftSplit, reduceCtorEq] at hr
      | there r => exact hρ₂ r (liftSplit_there_eq_inr f hr)
    · intro z
      change packTag ((tp.relabel Sum.inl).realize (Sum.elim v xs)) z
          (fun i => ((w i).relabel Sum.inl).realize (Sum.elim v xs)) ∈ ρ' target ↔ z ∈ R
      simpa only [Term.realize_relabel, Function.comp_def, Sum.elim_inl] using hpos z
    · intro z
      change packTag ((tn.relabel Sum.inl).realize (Sum.elim v xs))
          (fun i => ((w i).relabel Sum.inl).realize (Sum.elim v xs)) z ∈ ρ' target ↔ z ∉ R
      simpa only [Term.realize_relabel, Function.comp_def, Sum.elim_inl] using hneg z

/-- Drop the head relation variable into the tracked slot while keeping all outer variables. -/
private def dropHead {k : ℕ} {Γ : List ℕ} :
    ∀ {m}, Operator.RelVar (k :: Γ) m → Operator.RelVar Γ m ⊕ PLift (m = k)
  | _, .here => .inr ⟨rfl⟩
  | _, .there r => .inl r

/-- Send the head relation variable to the tracked slot and shift outer variables under the new
`(2k + 1)`-ary relation binder. -/
private def replaceHead {k : ℕ} {Γ : List ℕ} :
    ∀ {m}, Operator.RelVar (k :: Γ) m → Operator.RelVar ((k + k + 1) :: Γ) m ⊕ PLift (m = k)
  | _, .here => .inr ⟨rfl⟩
  | _, .there r => .inl (.there r)

/-- Dual-replaced stage-comparison subformula `stageCompDual body sign f` evaluating `body` at the
`k`-tuple selected by `f` with `replaceHead` routed positively through tag `a` (`sign = true`) and
tag `b` (`sign = false`). -/
private def stageCompDual {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) (sign : Bool)
    (f : Fin k → Fin (k + k + 1)) :
    LFP.RawFormula L ((k + k + 1) :: Γ) (((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) ⊕ Fin k) :=
  mapDual replaceHead .here sign
    (.var (.inl (.inl (.inr 0)))) (.var (.inl (.inl (.inr 1))))
    (fun i => .var (.inr i))
    (body.relabel (Sum.elim (fun x => .inl (.inl (.inl x))) (fun i => .inl (.inr (f i)))))

/-- Stage-comparison LFP body encoding `x ≼ y` under tag `a` (`.inl (.inr 0)`) and `x ≺ y` under
tag `b` (`.inl (.inr 1)`). -/
private def stageCompBody {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) :
    LFP.RawFormula L ((k + k + 1) :: Γ) ((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) :=
  let ta : L.Term ((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) := .var (.inl (.inr 0))
  let tb : L.Term ((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) := .var (.inl (.inr 1))
  let tag : L.Term ((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) := .var (.inr 0)
  let baseEmpty : LFP.RawFormula L ((k + k + 1) :: Γ) (α ⊕ Fin k) :=
    (mapEmpty dropHead body).weakenRel [k + k + 1]
  let phiEmptyX := baseEmpty.relabel
    (Sum.elim (fun x => .inl (.inl x)) (fun i => .inr (Fin.castAdd k i).succ))
  let phiEmptyY := baseEmpty.relabel
    (Sum.elim (fun x => .inl (.inl x)) (fun i => .inr (Fin.natAdd k i).succ))
  let ta' : L.Term (((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) ⊕ Fin k) := .var (.inl (.inl (.inr 0)))
  let tb' : L.Term (((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) ⊕ Fin k) := .var (.inl (.inl (.inr 1)))
  let wTerm : Fin k → L.Term (((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) ⊕ Fin k) :=
    fun i => .var (.inr i)
  let yTerm' : Fin k → L.Term (((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) ⊕ Fin k) :=
    fun i => .var (.inl (.inr (Fin.natAdd k i).succ))
  let leWW : LFP.RawFormula L ((k + k + 1) :: Γ) (((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) ⊕ Fin k) :=
    .rel .here (packTag ta' wTerm wTerm)
  let ltWY : LFP.RawFormula L ((k + k + 1) :: Γ) (((α ⊕ Fin 2) ⊕ Fin (k + k + 1)) ⊕ Fin k) :=
    .rel .here (packTag tb' wTerm yTerm')
  let phiPosX := stageCompDual body true (fun i => (Fin.castAdd k i).succ)
  let notPhiPosY := Operator.Formula.neg (stageCompDual body false (fun i => (Fin.natAdd k i).succ))
  let stepLe := phiEmptyX.disj ((leWW.conj (ltWY.conj phiPosX)).exs k)
  let stepLt := (phiEmptyX.conj (.neg phiEmptyY)).disj
    ((leWW.conj (ltWY.conj (phiPosX.conj notPhiPosY))).exs k)
  ((Operator.Formula.ofFO (tag.equal ta)).conj stepLe).disj
    ((Operator.Formula.ofFO (tag.equal tb)).conj stepLt)

private theorem checkPolarity_weakenRel_headMark {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    {m : ℕ} (φ : LFP.RawFormula L Γ α) (s : Bool) :
    (φ.weakenRel [m]).checkPolarity LFP.policy.variance s LFP.headMark = true := by
  rw [Operator.Formula.weakenRel, Operator.Formula.checkPolarity_relabelRel]
  have hm : (fun {j} (r : Operator.RelVar Γ j) => LFP.headMark (r.lift [m])) =
      (fun {_} _ => false) := by
    funext _ _; rfl
  rw [hm]
  exact Operator.Formula.checkPolarity_false LFP.policy.variance φ s

private theorem checkPolarity_stageCompDual {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    {k : ℕ} (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) (sign : Bool)
    (f : Fin k → Fin (k + k + 1)) :
    (stageCompDual body sign f).checkPolarity LFP.policy.variance sign LFP.headMark = true :=
  checkPolarity_mapDual_target replaceHead .here sign _ _ _ _ LFP.headMark fun {_} r r' hr => by
    cases r with
    | here => simp only [replaceHead, reduceCtorEq] at hr
    | there r => simp only [replaceHead, Sum.inl.injEq] at hr; subst hr; rfl

private theorem positive_stageCompBody {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) :
    LFP.Positive (stageCompBody body) := by
  unfold LFP.Positive stageCompBody
  have heT := checkPolarity_weakenRel_headMark (m := k + k + 1) (mapEmpty dropHead body) true
  have heF := checkPolarity_weakenRel_headMark (m := k + k + 1) (mapEmpty dropHead body) false
  simp only [Operator.Formula.disj, Operator.Formula.checkPolarity,
    Operator.Formula.checkPolarity_exs, Operator.Formula.checkPolarity_relabel,
    Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_or, heT, heF,
    checkPolarity_stageCompDual]

private theorem wellFormed_stageCompDual {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) (hwf : body.wellFormed LFP.policy = true)
    (sign : Bool) (f : Fin k → Fin (k + k + 1)) :
    (stageCompDual body sign f).wellFormed LFP.policy = true :=
  wellFormed_mapDual _ _ _ _ _ _ _ (by rwa [Operator.Formula.wellFormed_relabel])

private theorem wellFormed_stageCompBody {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (hwf : body.wellFormed LFP.policy = true) :
    (stageCompBody body).wellFormed LFP.policy = true := by
  unfold stageCompBody
  simp only [Operator.Formula.disj, Operator.Formula.wellFormed, Operator.Formula.wellFormed_exs,
    Operator.Formula.wellFormed_relabel, Operator.Formula.wellFormed_weakenRel,
    Bool.and_true, wellFormed_mapEmpty dropHead body hwf,
    wellFormed_stageCompDual body hwf]

/-- Weak stage comparison: `x` enters at or before `y`
(`∃ m, x ∈ stage F (m + 1) ∧ y ∉ stage F m`). -/
private def stageLe {β : Type z} (F : Set β → Set β) (x y : β) : Prop :=
  ∃ m : ℕ, x ∈ stage F (m + 1) ∧ y ∉ stage F m

/-- Strict stage comparison: `x` enters strictly before `y`
(`∃ m, x ∈ stage F (m + 1) ∧ y ∉ stage F (m + 1)`). -/
private def stageLt {β : Type z} (F : Set β → Set β) (x y : β) : Prop :=
  ∃ m : ℕ, x ∈ stage F (m + 1) ∧ y ∉ stage F (m + 1)

/-- Target relation of `stageCompBody`: tag `a` carries `stageLe`, tag `b` carries `stageLt`. -/
private def stageCompTarget {M : Type z} {k : ℕ}
    (F : Set (Fin k → M) → Set (Fin k → M)) (a b : M) : Set (Fin (k + k + 1) → M) :=
  {zs | (zs 0 = a ∧ stageLe F (fun i => zs (Fin.castAdd k i).succ)
          (fun i => zs (Fin.natAdd k i).succ)) ∨
        (zs 0 = b ∧ stageLt F (fun i => zs (Fin.castAdd k i).succ)
          (fun i => zs (Fin.natAdd k i).succ))}

private theorem stageLe_iff_of_first_stage {β : Type z} {F : Set β → Set β} {m : ℕ} {w : β}
    (hw1 : w ∈ stage F (m + 1)) (hw0 : w ∉ stage F m) (z : β) :
    stageLe F z w ↔ z ∈ stage F (m + 1) := by
  constructor
  · rintro ⟨m', hz, hwm'⟩
    have hm' : m' ≤ m := by
      by_contra hlt
      exact hwm' (stage_mono F (by omega : m + 1 ≤ m') hw1)
    exact stage_mono F (Nat.succ_le_succ hm') hz
  · exact fun hz => ⟨m, hz, hw0⟩

private theorem stageLt_iff_of_first_stage {β : Type z} {F : Set β → Set β} {m : ℕ} {w : β}
    (hw1 : w ∈ stage F (m + 1)) (hw0 : w ∉ stage F m) (z : β) :
    stageLt F w z ↔ z ∉ stage F (m + 1) := by
  constructor
  · rintro ⟨m', hwm', hzm'⟩ hz
    have hm' : m ≤ m' := by
      by_contra hlt
      exact hw0 (stage_mono F (by omega : m' + 1 ≤ m) hwm')
    exact hzm' (stage_mono F (Nat.succ_le_succ hm') hz)
  · exact fun hz => ⟨m, hw1, hz⟩

private theorem mem_stageCompTarget_a {M : Type z} {k : ℕ}
    {F : Set (Fin k → M) → Set (Fin k → M)} {a b : M} (hab : a ≠ b) (x y : Fin k → M) :
    packTag a x y ∈ stageCompTarget F a b ↔ stageLe F x y := by
  simp only [stageCompTarget, Set.mem_ofPred_eq, packTag_zero, packTag_fst, packTag_snd, hab,
    true_and, false_and, or_false]

private theorem mem_stageCompTarget_b {M : Type z} {k : ℕ}
    {F : Set (Fin k → M) → Set (Fin k → M)} {a b : M} (hab : a ≠ b) (x y : Fin k → M) :
    packTag b x y ∈ stageCompTarget F a b ↔ stageLt F x y := by
  simp only [stageCompTarget, Set.mem_ofPred_eq, packTag_zero, packTag_fst, packTag_snd, hab.symm,
    true_and, false_and, false_or]

private theorem realize_phiEmpty_stageComp {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) (a b : M)
    (Q : Set (Fin (k + k + 1) → M)) (zs : Fin (k + k + 1) → M) (f : Fin k → Fin (k + k + 1)) :
    (((mapEmpty dropHead body).weakenRel [k + k + 1]).relabel
      (Sum.elim (fun x => .inl (.inl x)) (fun i => .inr (f i)))).Realize
        LFP.interpretation (ScopedEnv.cons Q ρ) (Sum.elim (Sum.elim v ![a, b]) zs) ↔
      (fun i => zs (f i)) ∈ LFP.step body ρ v ∅ := by
  have happ : ScopedEnv.cons (D := fun n => Set (Fin n → M)) Q ρ =
      ScopedEnv.append (D := fun n => Set (Fin n → M)) (ScopedEnv.cons Q ScopedEnv.empty) ρ := by
    simp
  rw [Operator.Formula.realize_relabel, happ,
    Operator.Formula.realize_weakenRel, realize_mapEmpty dropHead body
      (ScopedEnv.cons ∅ ρ) ρ (fun {_} r => by cases r <;> rfl)]
  exact iff_of_eq (congrArg (body.Realize LFP.interpretation (ScopedEnv.cons ∅ ρ))
    (funext fun | .inl _ => rfl | .inr _ => rfl))

private theorem realize_stageCompDual {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) (a b : M)
    (Q : Set (Fin (k + k + 1) → M)) (zs : Fin (k + k + 1) → M) (w : Fin k → M)
    (R : Set (Fin k → M)) (sign : Bool) (f : Fin k → Fin (k + k + 1))
    (hpos : ∀ z, packTag a z w ∈ Q ↔ z ∈ R)
    (hneg : ∀ z, packTag b w z ∈ Q ↔ z ∉ R) :
    (stageCompDual body sign f).Realize
        LFP.interpretation (ScopedEnv.cons Q ρ)
        (Sum.elim (Sum.elim (Sum.elim v ![a, b]) zs) w) ↔
      (fun i => zs (f i)) ∈ LFP.step body ρ v R := by
  refine (realize_mapDual replaceHead .here sign _ _ _ _
    (ScopedEnv.cons R ρ) (ScopedEnv.cons Q ρ) R _
    (fun {_} r r' hr => by
      cases r with
      | here => simp only [replaceHead, reduceCtorEq] at hr
      | there r => simp only [replaceHead, Sum.inl.injEq] at hr; subst hr; rfl)
    (fun r hr => by
      cases r with
      | here => rfl
      | there r => simp only [replaceHead, reduceCtorEq] at hr)
    (by exact hpos) (by exact hneg)).trans ?_
  rw [Operator.Formula.realize_relabel]
  exact iff_of_eq (congrArg (body.Realize LFP.interpretation (ScopedEnv.cons R ρ))
    (funext fun | .inl _ => rfl | .inr _ => rfl))

private theorem realize_stageCompDual_target {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    {k : ℕ} {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) {a b : M} (hab : a ≠ b)
    (zs : Fin (k + k + 1) → M) {m : ℕ} {w : Fin k → M}
    (hw1 : w ∈ stage (LFP.step body ρ v) (m + 1)) (hw0 : w ∉ stage (LFP.step body ρ v) m)
    (sign : Bool) (f : Fin k → Fin (k + k + 1)) :
    (stageCompDual body sign f).Realize LFP.interpretation
        (ScopedEnv.cons (stageCompTarget (LFP.step body ρ v) a b) ρ)
        (Sum.elim (Sum.elim (Sum.elim v ![a, b]) zs) w) ↔
      (fun i => zs (f i)) ∈ LFP.step body ρ v (stage (LFP.step body ρ v) (m + 1)) :=
  realize_stageCompDual body ρ v a b _ zs w _ sign f
    (fun z => (mem_stageCompTarget_a hab z w).trans (stageLe_iff_of_first_stage hw1 hw0 z))
    (fun z => (mem_stageCompTarget_b hab w z).trans (stageLt_iff_of_first_stage hw1 hw0 z))

/-- Soundness of the stage-comparison LFP: `S.lfp ⊆ stageCompTarget F a b`. -/
private theorem stageComp_sound {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) {a b : M} (hab : a ≠ b) :
    (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ (Sum.elim v ![a, b])).lfp ⊆
      stageCompTarget (LFP.step body ρ v) a b := by
  let F := LFP.step body ρ v
  let Pstar := stageCompTarget F a b
  refine OrderHom.lfp_le _ fun zs hzs => ?_
  change (stageCompBody body).Realize LFP.interpretation (ScopedEnv.cons Pstar ρ)
    (Sum.elim (Sum.elim v ![a, b]) zs) at hzs
  simp only [stageCompBody, Operator.Formula.realize_disj, Operator.Formula.realize_conj,
    Operator.Formula.realize_ofFO, Operator.Formula.realize_neg, Operator.Formula.realize_exs,
    Operator.Formula.realize_rel, realize_term_equal, realize_packTag, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, realize_phiEmpty_stageComp] at hzs
  rcases hzs with ⟨ht, hx0 | ⟨w, hww, hwy, hdx⟩⟩ | ⟨ht, ⟨hx0, hy0⟩ | ⟨w, hww, hwy, hdx, hdy⟩⟩
  · exact Or.inl ⟨ht, 0, by rwa [stage_one], fun h => h⟩
  · obtain ⟨m, hw1, hw0⟩ := (mem_stageCompTarget_a hab w w).mp hww
    rw [realize_stageCompDual_target body ρ v hab zs hw1 hw0 true] at hdx
    exact Or.inl ⟨ht, m + 1, by rw [stage_succ]; exact Or.inr hdx,
      (stageLt_iff_of_first_stage hw1 hw0 _).mp ((mem_stageCompTarget_b hab w _).mp hwy)⟩
  · exact Or.inr ⟨ht, 0, by rwa [stage_one], by rwa [stage_one]⟩
  · obtain ⟨m, hw1, hw0⟩ := (mem_stageCompTarget_a hab w w).mp hww
    rw [realize_stageCompDual_target body ρ v hab zs hw1 hw0 true] at hdx
    rw [realize_stageCompDual_target body ρ v hab zs hw1 hw0 false] at hdy
    refine Or.inr ⟨ht, m + 1, by rw [stage_succ]; exact Or.inr hdx, ?_⟩
    rw [stage_succ]
    rintro (h | h)
    · exact (stageLt_iff_of_first_stage hw1 hw0 _).mp ((mem_stageCompTarget_b hab w _).mp hwy) h
    · exact hdy h

private theorem mem_stageComp_lfp_of_realize {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    {k : ℕ} {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) (a b : M) (zs : Fin (k + k + 1) → M)
    {P : Set (Fin (k + k + 1) → M)}
    (hP : P = (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
      (Sum.elim v ![a, b])).lfp)
    (h : (stageCompBody body).Realize LFP.interpretation
      (ScopedEnv.cons P ρ) (Sum.elim (Sum.elim v ![a, b]) zs)) :
    zs ∈ P := by
  subst hP
  exact (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
    (Sum.elim v ![a, b])).map_lfp ▸ h

private theorem stageComp_complete_zero {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) (a b : M) :
    let P := (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
      (Sum.elim v ![a, b])).lfp
    (∀ x y, x ∈ stage (LFP.step body ρ v) 1 → y ∉ stage (LFP.step body ρ v) 0 →
      packTag a x y ∈ P) ∧
    (∀ x y, x ∈ stage (LFP.step body ρ v) 1 → y ∉ stage (LFP.step body ρ v) 1 →
      packTag b x y ∈ P) := by
  constructor
  · intro x y hx _
    rw [stage_one] at hx
    refine mem_stageComp_lfp_of_realize body ρ v a b (packTag a x y) rfl ?_
    simp only [stageCompBody, Operator.Formula.realize_disj, Operator.Formula.realize_conj,
      Operator.Formula.realize_ofFO, realize_term_equal, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, packTag_zero, realize_phiEmpty_stageComp,
      packTag_fst]
    exact Or.inl ⟨trivial, Or.inl hx⟩
  · intro x y hx hy
    rw [stage_one] at hx hy
    refine mem_stageComp_lfp_of_realize body ρ v a b (packTag b x y) rfl ?_
    simp only [stageCompBody, Operator.Formula.realize_disj, Operator.Formula.realize_conj,
      Operator.Formula.realize_ofFO, Operator.Formula.realize_neg, realize_term_equal,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, packTag_zero, realize_phiEmpty_stageComp, packTag_fst, packTag_snd]
    exact Or.inr ⟨trivial, Or.inl ⟨hx, hy⟩⟩

private theorem exists_new_at_prev_stage {β : Type z} {F : Set β → Set β} {m : ℕ} {x : β}
    (hx2 : x ∈ stage F (m + 2)) (hx1 : x ∉ stage F (m + 1)) :
    ∃ w, w ∈ stage F (m + 1) ∧ w ∉ stage F m := by
  by_contra hno
  push Not at hno
  have heq : stage F (m + 1) = stage F m :=
    Set.Subset.antisymm (fun w hw => hno w hw) (subset_stage_succ F m)
  have heq2 : stage F (m + 2) = stage F (m + 1) := by
    rw [stage_succ, heq, ← stage_succ, heq]
  exact hx1 (heq2 ▸ hx2)

private theorem realize_stageCompDual_lfp {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    {k : ℕ} {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) {a b : M} (hab : a ≠ b) {m : ℕ}
    (ih1 : ∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) m →
      packTag a x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
        (Sum.elim v ![a, b])).lfp)
    (ih2 : ∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) (m + 1) →
      packTag b x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
        (Sum.elim v ![a, b])).lfp)
    (zs : Fin (k + k + 1) → M) {w : Fin k → M}
    (hw1 : w ∈ stage (LFP.step body ρ v) (m + 1)) (hw0 : w ∉ stage (LFP.step body ρ v) m)
    (sign : Bool) (f : Fin k → Fin (k + k + 1)) :
    (stageCompDual body sign f).Realize LFP.interpretation
        (ScopedEnv.cons (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
          (Sum.elim v ![a, b])).lfp ρ)
        (Sum.elim (Sum.elim (Sum.elim v ![a, b]) zs) w) ↔
      (fun i => zs (f i)) ∈ LFP.step body ρ v (stage (LFP.step body ρ v) (m + 1)) := by
  have hsound := stageComp_sound body ρ v hab
  exact realize_stageCompDual body ρ v a b _ zs w _ sign f
    (fun z => ⟨fun h => (stageLe_iff_of_first_stage hw1 hw0 z).mp
      ((mem_stageCompTarget_a hab z w).mp (hsound h)), fun hz => ih1 z w hz hw0⟩)
    (fun z => ⟨fun h => (stageLt_iff_of_first_stage hw1 hw0 z).mp
      ((mem_stageCompTarget_b hab w z).mp (hsound h)), fun hz => ih2 w z hw1 hz⟩)

private theorem stageComp_complete_succ_a {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) {a b : M} (hab : a ≠ b) {m : ℕ}
    (ih1 : ∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) m →
      packTag a x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
        (Sum.elim v ![a, b])).lfp)
    (ih2 : ∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) (m + 1) →
      packTag b x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
        (Sum.elim v ![a, b])).lfp)
    {x y : Fin k → M} (hx : x ∈ stage (LFP.step body ρ v) (m + 2))
    (hy : y ∉ stage (LFP.step body ρ v) (m + 1)) :
    packTag a x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
      (Sum.elim v ![a, b])).lfp := by
  by_cases hx1 : x ∈ stage (LFP.step body ρ v) (m + 1)
  · exact ih1 x y hx1 fun h => hy (subset_stage_succ _ m h)
  · obtain ⟨w, hw1, hw0⟩ := exists_new_at_prev_stage hx hx1
    have hxF : x ∈ LFP.step body ρ v (stage (LFP.step body ρ v) (m + 1)) :=
      (stage_succ _ _ ▸ hx).resolve_left hx1
    set P := (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
      (Sum.elim v ![a, b])).lfp
    refine mem_stageComp_lfp_of_realize body ρ v a b (packTag a x y) rfl ?_
    simp only [stageCompBody, Operator.Formula.realize_disj, Operator.Formula.realize_conj,
      Operator.Formula.realize_ofFO, Operator.Formula.realize_exs, Operator.Formula.realize_rel,
      realize_term_equal, realize_packTag, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, packTag_zero]
    refine Or.inl ⟨trivial, Or.inr ⟨w, ih1 w w hw1 hw0, ?_, ?_⟩⟩
    · simpa only [packTag_snd, ScopedEnv.cons_here] using ih2 w y hw1 hy
    · rw [realize_stageCompDual_lfp body ρ v hab ih1 ih2 (packTag a x y) hw1 hw0 true]
      simpa only [packTag_fst] using hxF

private theorem stageComp_complete_succ_b {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) {a b : M} (hab : a ≠ b) {m : ℕ}
    (ih1 : ∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) m →
      packTag a x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
        (Sum.elim v ![a, b])).lfp)
    (ih2 : ∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) (m + 1) →
      packTag b x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
        (Sum.elim v ![a, b])).lfp)
    {x y : Fin k → M} (hx : x ∈ stage (LFP.step body ρ v) (m + 2))
    (hy : y ∉ stage (LFP.step body ρ v) (m + 2)) :
    packTag b x y ∈ (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
      (Sum.elim v ![a, b])).lfp := by
  by_cases hx1 : x ∈ stage (LFP.step body ρ v) (m + 1)
  · exact ih2 x y hx1 fun h => hy (subset_stage_succ _ (m + 1) h)
  · obtain ⟨w, hw1, hw0⟩ := exists_new_at_prev_stage hx hx1
    have hxF : x ∈ LFP.step body ρ v (stage (LFP.step body ρ v) (m + 1)) :=
      (stage_succ _ _ ▸ hx).resolve_left hx1
    have hy1 : y ∉ stage (LFP.step body ρ v) (m + 1) := fun h => hy (subset_stage_succ _ (m + 1) h)
    have hyF : y ∉ LFP.step body ρ v (stage (LFP.step body ρ v) (m + 1)) := fun h =>
      hy (stage_succ _ _ ▸ Or.inr h)
    set P := (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
      (Sum.elim v ![a, b])).lfp
    refine mem_stageComp_lfp_of_realize body ρ v a b (packTag b x y) rfl ?_
    simp only [stageCompBody, Operator.Formula.realize_disj, Operator.Formula.realize_conj,
      Operator.Formula.realize_ofFO, Operator.Formula.realize_neg, Operator.Formula.realize_exs,
      Operator.Formula.realize_rel, realize_term_equal, realize_packTag, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, packTag_zero]
    refine Or.inr ⟨trivial, Or.inr ⟨w, ih1 w w hw1 hw0, ?_, ?_, ?_⟩⟩
    · simpa only [packTag_snd, ScopedEnv.cons_here] using ih2 w y hw1 hy1
    · rw [realize_stageCompDual_lfp body ρ v hab ih1 ih2 (packTag b x y) hw1 hw0 true]
      simpa only [packTag_fst] using hxF
    · rw [realize_stageCompDual_lfp body ρ v hab ih1 ih2 (packTag b x y) hw1 hw0 false]
      simpa only [packTag_snd] using hyF

/-- Completeness of the stage-comparison LFP by induction on stage index `m`. -/
private theorem stageComp_complete {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) {a b : M} (hab : a ≠ b) (m : ℕ) :
    let P := (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
      (Sum.elim v ![a, b])).lfp
    (∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) m →
      packTag a x y ∈ P) ∧
    (∀ x y, x ∈ stage (LFP.step body ρ v) (m + 1) → y ∉ stage (LFP.step body ρ v) (m + 1) →
      packTag b x y ∈ P) := by
  induction m with
  | zero => exact stageComp_complete_zero body ρ v a b
  | succ m ih =>
    exact ⟨fun _ _ hx hy => stageComp_complete_succ_a body ρ v hab ih.1 ih.2 hx hy,
      fun _ _ hx hy => stageComp_complete_succ_b body ρ v hab ih.1 ih.2 hx hy⟩

/-- Correctness of the single-binder Gurevich–Shelah stage-comparison LFP for any two distinct
elements `a ≠ b` in `M`. -/
private theorem realize_stageComp_iff {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) {a b : M} (hab : a ≠ b) (xs : Fin k → M) :
    packTag a xs xs ∈
      (LFP.stepHom (stageCompBody body) (positive_stageCompBody body) ρ
        (Sum.elim v ![a, b])).lfp ↔
      xs ∈ ifpVal (LFP.step body ρ v) := by
  classical
  constructor
  · intro h
    obtain ⟨m, hm, -⟩ := (mem_stageCompTarget_a hab xs xs).mp (stageComp_sound body ρ v hab h)
    exact mem_ifpVal.mpr ⟨m + 1, hm⟩
  · intro h
    have hex : ∃ n, xs ∈ stage (LFP.step body ρ v) n := mem_ifpVal.mp h
    have hn₀ : xs ∈ stage (LFP.step body ρ v) (Nat.find hex) := Nat.find_spec hex
    rcases hfind : Nat.find hex with _ | m
    · rw [hfind] at hn₀; exact False.elim hn₀
    · rw [hfind] at hn₀
      exact (stageComp_complete body ρ v hab m).1 xs xs hn₀
        (Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self m))

/-- Translate a single `IFP` binder (whose body is already in `LFP`) into a raw `LFP` formula
covering all domain sizes (`|M| = 0`, `|M| = 1`, and `|M| ≥ 2`). -/
private def elimOneIFP {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α) :
    LFP.RawFormula L Γ α :=
  let argsL : Fin k → L.Term (α ⊕ Fin 2) := fun i => (args i).relabel Sum.inl
  let big : LFP.RawFormula L Γ α :=
    (Operator.Formula.conj
      (.neg (.ofFO ((Term.var (.inr 0)).equal (.var (.inr 1)))))
      (LFP.lfp (stageCompBody body) (packTag (.var (.inr 0)) argsL argsL))).exs 2
  let hasTwo : LFP.RawFormula L Γ α :=
    (Operator.Formula.neg (.ofFO ((Term.var (.inr 0)).equal (.var (.inr 1))))).exs 2
  let smallBody : LFP.RawFormula L Γ (α ⊕ Fin k) :=
    .conj (eqTuple (fun i => .var (.inr i)) (fun i => (args i).relabel Sum.inl))
      (mapEmpty dropHead body)
  let small : LFP.RawFormula L Γ α := .conj (.neg hasTwo) (smallBody.exs k)
  big.disj small

private theorem wellFormed_elimOneIFP {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α)
    (hwf : body.wellFormed LFP.policy = true) :
    (elimOneIFP body args).wellFormed LFP.policy = true := by
  have hlfp : (LFP.lfp (stageCompBody body) (packTag (.var (.inr 0))
      (fun i => (args i).relabel Sum.inl)
      (fun i => (args i).relabel Sum.inl))).wellFormed LFP.policy = true :=
    (LFP.wellFormed_lfp _ _).mpr ⟨wellFormed_stageCompBody body hwf, positive_stageCompBody body⟩
  simp only [elimOneIFP, Operator.Formula.disj, Operator.Formula.wellFormed,
    Operator.Formula.wellFormed_exs, hlfp, wellFormed_eqTuple,
    wellFormed_mapEmpty dropHead body hwf, Bool.and_self]

private theorem realize_elimOneIFP_of_two {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) {p : Fin 2 → M} (hp : p 0 ≠ p 1) :
    (elimOneIFP body args).Realize LFP.interpretation ρ v ↔
      (fun i => (args i).realize v) ∈ ifpVal (LFP.step body ρ v) := by
  have hbig : ∀ q : Fin 2 → M, q 0 ≠ q 1 →
      ((LFP.lfp (stageCompBody body)
        (packTag (.var (.inr 0)) (fun i => (args i).relabel Sum.inl)
          (fun i => (args i).relabel Sum.inl))).Realize LFP.interpretation ρ (Sum.elim v q) ↔
        (fun i => (args i).realize v) ∈ ifpVal (LFP.step body ρ v)) := by
    intro q hq
    have hqeq : q = ![q 0, q 1] :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun l => l.elim0) j) i
    rw [LFP.realize_lfp _ (positive_stageCompBody body)]
    have harg : (fun j => (packTag (Term.var (Sum.inr (0 : Fin 2)))
        (fun i => (args i).relabel Sum.inl)
        (fun i => (args i).relabel Sum.inl) j).realize (Sum.elim v q)) =
        packTag (q 0) (fun i => (args i).realize v) (fun i => (args i).realize v) := by
      rw [comp_packTag (fun t : L.Term _ => t.realize (Sum.elim v q))]
      simp only [Term.realize_var, Sum.elim_inr, Term.realize_relabel, Function.comp_def,
        Sum.elim_inl]
    rw [harg, hqeq]
    exact realize_stageComp_iff body ρ v hq _
  simp only [elimOneIFP, Operator.Formula.realize_disj, Operator.Formula.realize_exs,
    Operator.Formula.realize_conj, Operator.Formula.realize_neg, Operator.Formula.realize_ofFO,
    realize_term_equal, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro (⟨q, hq, hlfp⟩ | ⟨hno, -⟩)
    · exact (hbig q hq).mp hlfp
    · exact False.elim (hno ⟨p, hp⟩)
  · exact fun h => Or.inl ⟨p, hp, (hbig p hp).mpr h⟩

private theorem realize_elimOneIFP {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} {k : ℕ}
    {M : Type z} [L.Structure M]
    (body : LFP.RawFormula L (k :: Γ) (α ⊕ Fin k)) (args : Fin k → L.Term α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (elimOneIFP body args).Realize LFP.interpretation ρ v ↔
      (fun i => (args i).realize v) ∈ ifpVal (LFP.step body ρ v) := by
  by_cases h2 : ∃ p : Fin 2 → M, p 0 ≠ p 1
  · obtain ⟨p, hp⟩ := h2
    exact realize_elimOneIFP_of_two body args ρ v hp
  · have hsub : Subsingleton M := ⟨fun x y => by
      by_contra hne
      exact h2 ⟨![x, y], hne⟩⟩
    rw [ifpVal_eq_apply_empty_of_subsingleton]
    simp only [elimOneIFP, Operator.Formula.realize_disj, Operator.Formula.realize_exs,
      Operator.Formula.realize_conj, Operator.Formula.realize_neg, Operator.Formula.realize_ofFO,
      realize_term_equal, Term.realize_var, Sum.elim_inr, realize_eqTuple, Term.realize_relabel,
      Function.comp_def, Sum.elim_inl, h2, not_false_eq_true, true_and]
    constructor
    · rintro (⟨q, hq, -⟩ | ⟨xs, hxs, hbody⟩)
      · exact False.elim (h2 ⟨q, hq⟩)
      · have heq : xs = fun i => (args i).realize v := funext hxs
        subst heq
        exact (realize_mapEmpty dropHead body (ScopedEnv.cons ∅ ρ) ρ
          (fun {_} r => by cases r <;> rfl) _).mp hbody
    · intro h
      refine Or.inr ⟨fun i => (args i).realize v, fun _ => rfl, ?_⟩
      exact (realize_mapEmpty dropHead body (ScopedEnv.cons ∅ ρ) ρ
        (fun {_} r => by cases r <;> rfl) _).mpr h

/-- Bottom-up raw translation from `FO(IFP)` to `FO(LFP)`. -/
private def toLFPRaw {L : Language.{u, v}} :
    {Γ : List ℕ} → {α : Type w} → Formula L Γ α → LFP.RawFormula L Γ α
  | _, _, .ofFO φ => .ofFO φ
  | _, _, .rel r ts => .rel r ts
  | _, _, .neg φ => .neg (toLFPRaw φ)
  | _, _, .conj φ ψ => .conj (toLFPRaw φ) (toLFPRaw ψ)
  | _, _, .ex φ => .ex (toLFPRaw φ)
  | _, _, .op _ body args => elimOneIFP (toLFPRaw (body 0)) args

private theorem wellFormed_toLFPRaw {L : Language.{u, v}} :
    ∀ {Γ : List ℕ} {α : Type w} (φ : Formula L Γ α),
      (toLFPRaw φ).wellFormed LFP.policy = true
  | _, _, .ofFO _ => rfl
  | _, _, .rel _ _ => rfl
  | _, _, .neg φ => wellFormed_toLFPRaw φ
  | _, _, .conj φ ψ => by
    simp only [toLFPRaw, Operator.Formula.wellFormed, wellFormed_toLFPRaw, Bool.and_self]
  | _, _, .ex φ => wellFormed_toLFPRaw φ
  | _, _, .op _ body args => wellFormed_elimOneIFP _ args (wellFormed_toLFPRaw (body 0))

/-- Bottom-up translation of any nested `FO(IFP)` formula into a checked positive `FO(LFP)`
formula, via the Gurevich–Shelah stage-comparison construction [GurevichShelah1986]. -/
def toLFP {L : Language.{u, v}} {Γ : List ℕ} {α : Type w} (φ : Formula L Γ α) :
    LFP.Formula L Γ α :=
  ⟨toLFPRaw φ, wellFormed_toLFPRaw φ⟩

/-- **Gurevich–Shelah translation theorem (`FO(IFP) ⊆ FO(LFP)`)** [GurevichShelah1986]: for every
`FO(IFP)` formula `φ`, the checked `FO(LFP)` formula `toLFP φ` defines the exact same relation on
every structure `M` (including sizes `0` and `1`, arbitrary languages `L`, and arbitrary nested
non-monotone `IFP` binders) under `IFP.interpretation`'s `ω`-stage union semantics
(`ifpVal F = ⋃ m : ℕ, (inflate F)^[m] ∅`). On every finite structure, this `ω`-stage union
coincides with the standard stabilized inflationary fixed point (stabilizing by stage `|M| ^ k`;
see `stage_card_eq_ifpVal`, `iterate_card_pow_eq_ifpVal`, and `ifpVal_eq_pfpVal_inflate`). -/
theorem realize_toLFP {L : Language.{u, v}} {M : Type z} [L.Structure M] :
    ∀ {Γ : List ℕ} {α : Type w} (φ : Formula L Γ α)
      (ρ : Operator.RelEnv Γ M) (v : α → M),
      (toLFP φ).Realize ρ v ↔ φ.Realize IFP.interpretation ρ v
  | _, _, .ofFO _, _, _ => Iff.rfl
  | _, _, .rel _ _, _, _ => Iff.rfl
  | _, _, .neg φ, ρ, v => not_congr (realize_toLFP φ ρ v)
  | _, _, .conj φ ψ, ρ, v => and_congr (realize_toLFP φ ρ v) (realize_toLFP ψ ρ v)
  | _, _, .ex φ, ρ, v => exists_congr fun x => realize_toLFP φ ρ (Option.elim · x v)
  | _, _, .op k body args, ρ, v => by
    have hop : Operator.Formula.op k body args = IFP.ifp (body 0) args := by
      unfold IFP.ifp; congr 1 with i : 1; rw [Subsingleton.elim i 0]
    rw [hop, realize_ifp]
    change (elimOneIFP (toLFPRaw (body 0)) args).Realize LFP.interpretation ρ v ↔ _
    rw [realize_elimOneIFP]
    have hstep : LFP.step (toLFPRaw (body 0)) ρ v = IFP.step (body 0) ρ v := by
      funext R; ext xs
      exact realize_toLFP (body 0) (ScopedEnv.cons R ρ) (Sum.elim v xs)
    rw [hstep]

/-- **Gurevich–Shelah (1986) `FO(IFP) = FO(LFP)` on finite structures** [GurevichShelah1986]:
for every `FO(IFP)` formula `φ`, there is a single checked `FO(LFP)` formula equivalent to `φ` on
all finite `L`-structures (in fact, uniformly on every structure under `ω`-stage `ifpVal`, which
stabilizes at stage `|M| ^ k` on finite structures). -/
theorem exists_lfp_iff_ifp {L : Language.{u, v}} {Γ : List ℕ} {α : Type w}
    (φ : Formula L Γ α) :
    ∃ ψ : LFP.Formula L Γ α, ∀ {M : Type z} [L.Structure M] [Finite M]
      (ρ : Operator.RelEnv Γ M) (v : α → M),
      ψ.Realize ρ v ↔ φ.Realize IFP.interpretation ρ v :=
  ⟨toLFP φ, fun ρ v => realize_toLFP φ ρ v⟩

end GurevichShelah

end Cslib.Logic.FO.IFP

/-! ### Ordered FO(IFP) definability -/

namespace Cslib.Logic.FO.Ordered

/-- One FO(IFP) sentence defines the ordered query uniformly over all canonical ordered
structures. -/
@[expose] def IFPDefinable {L : Language} (K : Query L) : Prop :=
  ∃ φ : IFP.Formula (language L) [] Empty,
    ∀ M : Structure L, M ∈ K ↔
      φ.Realize (M := M) IFP.interpretation ScopedEnv.empty Empty.elim

/-- On canonically ordered finite structures, FO(IFP) and FO(LFP) define the same queries,
by the Gurevich–Shelah theorem (`Cslib.Logic.FO.IFP.exists_lfp_iff_ifp` and
`Cslib.Logic.FO.IFP.realize_lfp_eq_ifp`). -/
theorem ifpDefinable_iff_lfpDefinable {L : Language} (K : Query L) :
    IFPDefinable K ↔ LFPDefinable K := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, hψ⟩ := IFP.exists_lfp_iff_ifp φ
    exact ⟨ψ, fun M => (hφ M).trans (hψ (M := M) ScopedEnv.empty Empty.elim).symm⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.val, fun M => (hφ M).trans
      (IFP.realize_lfp_eq_ifp φ.val φ.property ScopedEnv.empty Empty.elim)⟩

/-- FO(IFP) definability is closed under complement. -/
theorem IFPDefinable.compl {L : Language} {K : Query L} (hK : IFPDefinable K) :
    IFPDefinable Kᶜ :=
  let ⟨φ, hφ⟩ := hK
  ⟨.neg φ, fun M => not_congr (hφ M)⟩

end Cslib.Logic.FO.Ordered
