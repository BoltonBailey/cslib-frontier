/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.SwapBranch
public import CslibFrontier.GameTheory.Debate.SAT.NotebookWeight
public import CslibFrontier.GameTheory.Extensive.BehaviorGame

/-!
# Realizing uniform averages over consistent swaps

## Main definitions

`seen` lists the variables shown or supplied in a choice. `Notebook` specifies the
realization probabilities of a strategy on reachable histories using the weights of
successive notebook choices. `swapMean` averages over consistent swaps.

## Main results

`notebook_average` constructs a behavior strategy whose realization probabilities on
reachable histories are uniform averages over consistent swaps. The construction uses
perfect recall for the player receiving the notebook.

## References

[HeckettCostaWaldchen2026, Section 4.4, Lemma 5].
-/

public section

namespace Cslib.GameTheory.Debate.SAT.Recall

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL Finset

noncomputable section

variable {κ ι Msg Str : Type} {N r : ℕ} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]

/-- A `History` lists the contexts and responses of player `j` in order. -/
abbrev History (N : ℕ) (Msg Str : Type) {ι : Type} (j : ι) :=
  Extensive.Seq (fun _ : ι => Context N Msg Str) (Act N Msg Str ι) j

/-- A `Strategy` assigns a probability distribution on responses to each context of player
`j`. -/
abbrev Strategy (N : ℕ) (Msg Str : Type) {ι : Type} (j : ι) :=
  BehaviorStrategy (fun _ : ι => Context N Msg Str) (Act N Msg Str ι) j

/-- `seen` lists the variables shown in the context, followed by the variable supplied if the
response is an argument. -/
@[expose] def seen {j : ι} :
    Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) j → List (Fin N)
  | ⟨⟨.argument, _, shown⟩, a⟩ => shown.map Prod.fst ++ [(a : Lit N).1]
  | ⟨⟨.message _ _, _, shown⟩, _⟩ => shown.map Prod.fst

/-- `Reachable T e` means that `e` is a prefix of the player's sequence on a terminal path of
`T`. This includes paths of probability zero. -/
@[expose] def Reachable [DecidableEq ι] (T : GameTree N ι Msg Str) {j : ι}
    (e : History N Msg Str j) : Prop := ∃ z : Terminal T, e <+: z.seq j

/-- `realize σ e` is the product of the probabilities that `σ` assigns to the responses at the
recorded contexts in `e`. -/
abbrev realize {j : ι} (σ : Strategy N Msg Str j) (e : History N Msg Str j) : ℝ :=
  realizationProbBehavior (H := fun _ : ι => Context N Msg Str) (Act := Act N Msg Str ι)
    (i := j) σ.val e

/-- `Notebook G r T σ R` says that on every reachable history, `R` has the realization
probability obtained by weighting the probabilities of `σ` on the swapped histories by
`bookWeight`. This is the probability computed in the first paragraph of the proof of
[HeckettCostaWaldchen2026, Section 4.4, Lemma 5] for the procedure on p. 20. The procedure
itself is not defined here. -/
@[expose] def Notebook [DecidableEq ι] (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)]
    (r : ℕ) (T : GameTree N ι Msg Str) {j : ι} (σ R : Strategy N Msg Str j) : Prop :=
  ∀ e : History N Msg Str j, Reachable T e →
    realize R e = ∑ f : swapGroup G r (e.flatMap seen).toFinset,
      bookWeight G r (extendBits f.val) ∅ (e.flatMap seen) *
        realize σ (e.map (swapChoice (extendBits f.val)))

variable {j : ι} {S W : Finset (Fin N)}

/-- `swapMean G r W A` averages `A` over consistent swaps on `W`, extending each swap by false
outside `W`. -/
@[expose] def swapMean (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)]
    (r : ℕ) (W : Finset (Fin N)) (A : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ g : swapGroup G r W, A (extendBits g.val)) / (Fintype.card (swapGroup G r W) : ℝ)

private theorem sum_mean {α : Type} [Fintype α] (A : α → (Fin N → Bool) → ℝ) :
    ∑ a, swapMean G r W (A a) = swapMean G r W (fun f => ∑ a, A a f) := by
  unfold swapMean
  rw [← sum_div, sum_comm]

private theorem mean_const (c : ℝ) : swapMean G r W (fun _ => c) = c := by
  have hn : 0 < (Fintype.card (swapGroup G r W) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [swapMean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Under the boundary and size bounds, a function depending only on bits in `S` has the same
mean over consistent swaps on `S` and on its superset `W`. -/
theorem swapMean_restrict
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hw : 100 * #W ≤ N) (h : S ⊆ W) {A : (Fin N → Bool) → ℝ}
    (ha : ∀ f g, (∀ i ∈ S, f i = g i) → A f = A g) :
    swapMean G r S A = swapMean G r W A := by
  classical
  let p := restrictSwap (G := G) (r := r) h
  obtain ⟨k, hk, hcard⟩ := restrictSwap_fibres h2 hw h
  have hf : ∀ g, Fintype.card {z // p z = g} = k := hcard
  have hc : Fintype.card (swapGroup G r W) = Fintype.card (swapGroup G r S) * k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
    simp [hf]
  have he : (∑ z : swapGroup G r W, A (extendBits z.val)) =
      k * ∑ g : swapGroup G r S, A (extendBits g.val) := by
    rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv p), Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    calc
      _ = ∑ _z : {z // p z = g}, A (extendBits g.val) := by
        refine sum_congr rfl fun z _ => ?_
        change A (extendBits z.val.val) = _
        apply ha
        intro i hi
        have he := congrArg (fun b : swapGroup G r S => b.val ⟨i, hi⟩) z.property
        simp only [extendBits, hi, h hi, dite_true]
        exact he
      _ = _ := by simp [hf]
  unfold swapMean
  rw [he, hc, Nat.cast_mul]
  field_simp

private theorem shown_congr {f g : Fin N → Bool} (xs : List (Lit N))
    (h : ∀ l ∈ xs, f l.1 = g l.1) : xs.map (swapLit f) = xs.map (swapLit g) := by
  exact List.map_congr_left fun l hl => by simp [swapLit, h l hl]

/-- Two swaps that agree on the variables seen in a history transform it into the same
history. -/
theorem map_swapChoice_congr {f g : Fin N → Bool} (e : History N Msg Str j)
    (h : ∀ i ∈ (e.flatMap seen).toFinset, f i = g i) :
    e.map (swapChoice f) = e.map (swapChoice g) := by
  apply List.map_congr_left
  intro x hx
  have he : ∀ i ∈ seen x, f i = g i :=
    fun i hi => h i (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x, hx, hi⟩))
  obtain ⟨⟨req, note, shown⟩, a⟩ := x
  cases req with
  | argument =>
    change Lit N at a
    have hp := shown_congr (f := f) (g := g) shown fun l hl =>
      he _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
    have hb := he a.1 (by simp [seen])
    have ha : swapLit f a = swapLit g a := by simp [swapLit, hb]
    exact congrArg₂ (fun xs (b : Lit N) =>
      (⟨⟨.argument, note, xs⟩, b⟩ : Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) j)) hp ha
  | message S hS =>
    have hp := shown_congr (f := f) (g := g) shown fun l hl =>
      he _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    exact congrArg (fun xs =>
      (⟨⟨.message S hS, note, xs⟩, a⟩ :
        Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) j)) hp

private def mass (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)] (r : ℕ)
    (σ : Strategy N Msg Str j) (e : History N Msg Str j) : ℝ :=
  swapMean G r (e.flatMap seen).toFinset fun f => realize σ (e.map (swapChoice f))

private theorem mass_at {σ : Strategy N Msg Str j} {e : History N Msg Str j}
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hw : 100 * #W ≤ N) (he : (e.flatMap seen).toFinset ⊆ W) :
    mass G r σ e = swapMean G r W (fun f => realize σ (e.map (swapChoice f))) :=
  swapMean_restrict h2 hw he fun _ _ h => congrArg (realize σ) (map_swapChoice_congr e h)

private theorem exposed_arg (e : History N Msg Str j) (note : Str) (shown : List (Lit N))
    (i : Fin N) (b : Bool) :
    ((e ++ [⟨⟨.argument, note, shown⟩, (i, b)⟩] : History N Msg Str j).flatMap seen).toFinset =
      insert i ((e.flatMap seen).toFinset ∪ (shown.map Prod.fst).toFinset) := by
  ext x
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, seen,
    List.toFinset_append, List.toFinset_cons, List.toFinset_nil, mem_union, mem_insert,
    notMem_empty, or_false]
  tauto

-- The two signs of the same response expose the same variables. Add their probabilities
-- before restricting back to the variables in the prefix and the display.
private theorem mass_argument (σ : Strategy N Msg Str j) (e : History N Msg Str j)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (note : Str) (shown : List (Lit N)) (i : Fin N)
    (hw : 100 * #(insert i ((e.flatMap seen).toFinset ∪ (shown.map Prod.fst).toFinset)) ≤ N) :
    ∑ b : Bool, mass G r σ (e ++ [⟨⟨.argument, note, shown⟩, (i, b)⟩]) =
      swapMean G r ((e.flatMap seen).toFinset ∪ (shown.map Prod.fst).toFinset) (fun f =>
        realize σ (e.map (swapChoice f)) *
          ∑ b : Bool, σ.val ⟨.argument, note, shown.map (swapLit f)⟩ (i, b)) := by
  let U := (e.flatMap seen).toFinset ∪ (shown.map Prod.fst).toFinset
  rw [swapMean_restrict h2 hw (subset_insert i U) (by
    intro f g h
    have he := map_swapChoice_congr (f := f) (g := g) e
      (fun x hx => h x (mem_union_left _ hx))
    have hp := shown_congr (f := f) (g := g) shown
      (fun l hl => h _ (mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))))
    rw [he]
    exact congrArg (fun xs =>
      realize σ (e.map (swapChoice g)) *
        ∑ b : Bool, σ.val ⟨.argument, note, xs⟩ (i, b)) hp)]
  have hstep (b : Bool) :
      mass G r σ (e ++ [⟨⟨.argument, note, shown⟩, (i, b)⟩]) =
        swapMean G r (insert i U) (fun f => realize σ (e.map (swapChoice f)) *
          σ.val ⟨.argument, note, shown.map (swapLit f)⟩ (swapLit f (i, b))) := by
    unfold mass
    rw [exposed_arg]
    apply congrArg (swapMean G r (insert i U))
    funext f
    simp only [List.map_append, List.map_singleton, realize, realizationProbBehavior_append,
      realizationProbBehavior_cons, realizationProbBehavior_nil, mul_one]
    rfl
  simp_rw [hstep]
  rw [sum_mean]
  apply congrArg (swapMean G r (insert i U))
  funext f
  cases hi : f i <;> simp [swapLit, hi, mul_add, add_comm]

private theorem arg_sum {note : Str} {shown : List (Lit N)}
    (F : Act N Msg Str ι j ⟨.argument, note, shown⟩ → ℝ) :
    ∑ a, F a = ∑ i : Fin N, ∑ b : Bool, F (i, b) := by
  rw [← Fintype.sum_prod_type' (fun (i : Fin N) (b : Bool) => F (i, b))]
  exact Fintype.sum_equiv (Equiv.refl (Fin N × Bool)) _ _ (fun _ => rfl)

private theorem mass_flow (σ : Strategy N Msg Str j) (e : History N Msg Str j)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (c : Context N Msg Str) (h0 : Nonempty (Act N Msg Str ι j c))
    (hs : ∀ a : Act N Msg Str ι j c,
      100 * #((e ++ [⟨c, a⟩] : History N Msg Str j).flatMap seen).toFinset ≤ N) :
    ∑ a : Act N Msg Str ι j c, mass G r σ (e ++ [⟨c, a⟩]) = mass G r σ e := by
  obtain ⟨req, note, shown⟩ := c
  let U := (e.flatMap seen).toFinset ∪ (shown.map Prod.fst).toFinset
  have he : (e.flatMap seen).toFinset ⊆ U := subset_union_left
  cases req with
  | argument =>
    have hb (i : Fin N) : 100 * #(insert i U) ≤ N := by
      have h := hs (i, true)
      rwa [exposed_arg] at h
    obtain ⟨l⟩ := h0
    change Lit N at l
    have hw := (Nat.mul_le_mul_left 100 (card_le_card (subset_insert l.1 U))).trans (hb l.1)
    rw [mass_at (σ := σ) h2 hw he]
    rw [arg_sum]
    simp_rw [fun i => mass_argument σ e h2 note shown i (hb i)]
    rw [sum_mean]
    apply congrArg (swapMean G r U)
    funext f
    rw [← mul_sum]
    have hm := (σ.property ⟨.argument, note, shown.map (swapLit f)⟩).sum_eq_one
    rw [arg_sum] at hm
    rw [hm, mul_one]
  | message S hS =>
    have heq (a : Act N Msg Str ι j ⟨.message S hS, note, shown⟩) :
        ((e ++ [⟨⟨.message S hS, note, shown⟩, a⟩] :
        History N Msg Str j).flatMap seen).toFinset =
        U := by simp [seen, U]
    obtain ⟨a⟩ := h0
    have hw := hs a
    rw [heq a] at hw
    rw [mass_at (σ := σ) h2 hw he]
    unfold mass
    simp_rw [heq]
    rw [sum_mean]
    apply congrArg (swapMean G r U)
    funext f
    simp only [List.map_append, List.map_singleton, realize, realizationProbBehavior_append,
      realizationProbBehavior_cons, realizationProbBehavior_nil, mul_one, ← mul_sum]
    exact (congrArg (fun t => realizationProbBehavior (H := fun _ : ι => Context N Msg Str)
      (Act := Act N Msg Str ι) (i := j) σ.val (e.map (swapChoice f)) * t)
      (σ.property ⟨.message S hS, note, shown.map (swapLit f)⟩).sum_eq_one).trans (mul_one _)

private theorem realize_mass [DecidableEq ι] {T : GameTree N ι Msg Str}
    (σ : Strategy N Msg Str j) (hp : T.PerfectRecall j)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hs : ∀ e : History N Msg Str j, Reachable T e → 100 * #(e.flatMap seen).toFinset ≤ N) :
    ∃ R : Strategy N Msg Str j, ∀ e : History N Msg Str j, Reachable T e →
      realize R e = mass G r σ e := by
  have hne (i : ι) (c : Context N Msg Str) : Nonempty (Act N Msg Str ι i c) := by
    change Nonempty (Act N Msg Str ι j c)
    by_contra! h
    have he := (σ.property c).sum_eq_one
    simp at he
  let x : SeqVar T j → ℝ := fun v => mass G r σ v.val
  have hx : T.IsRealizationPlan j x := by
    apply (isRealizationPlan_iff hp x).mpr
    refine ⟨fun v => ?_, ?_, fun c hc => ?_⟩
    · exact div_nonneg (sum_nonneg fun _ _ =>
        realizationProbBehavior_nonneg σ.property _) (Nat.cast_nonneg _)
    · unfold x mass
      rw [SeqVar.nil_val]
      simp only [List.map_nil, realize, realizationProbBehavior_nil]
      exact mean_const 1
    · simp only [x, SeqVar.infoSeq_val, SeqVar.infoSeqExt_val]
      refine mass_flow σ _ h2 c (hne j c) fun a => hs _ ?_
      rw [← SeqVar.infoSeqExt_val hp hc a]
      exact (SeqVar.infoSeqExt hp hc a).property
  refine ⟨⟨_, isBehaviorStrategy_realizationPlanToBehavior hp hx⟩, fun e he => ?_⟩
  have ht := congrFun (behaviorToRealizationPlan_realizationPlanToBehavior hp hx) ⟨e, he⟩
  rw [ExtensiveTree.behaviorToRealizationPlan_apply] at ht
  exact ht

private theorem shown_mem {a : List (Lit N)} {idx : List ℕ} {i : Fin N}
    (hi : i ∈ (idx.filterMap (a[·]?)).map Prod.fst) : i ∈ a.map Prod.fst := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hl
  exact List.mem_map.mpr ⟨l, List.mem_of_getElem? hk, rfl⟩

private theorem seen_finalFrom [DecidableEq ι] (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (n : ℕ) (s : Transcripts N Msg) (z : Terminal (P.treeFrom F n s)) :
    ∀ a ∈ z.seq j, ∀ i ∈ seen a, i ∈ (P.finalFrom F n s z).args.map Prod.fst := by
  induction n generalizing s with
  | zero =>
    cases z
    intro a ha
    erw [Terminal.seq_leaf] at ha
    contradiction
  | succ n ih =>
    revert z
    change ∀ z : Terminal (node F (P.op s.prog) s (P.treeFrom F n)),
      ∀ a ∈ z.seq j, ∀ i ∈ seen a,
        i ∈ (nodeFinal F (P.op s.prog) s (P.treeFrom F n) (P.finalFrom F n) z).args.map Prod.fst
    generalize P.op s.prog = op
    intro z
    cases op with
    | stop _ _ =>
      cases z
      intro a ha
      erw [Terminal.seq_leaf] at ha
      contradiction
    | judge idx => exact ih _ z
    | sample k prob hp =>
      cases z with | chance c sub =>
      intro a ha
      erw [Terminal.seq_chance] at ha
      exact ih _ sub a ha
    | ask m req note idx =>
      cases req with
      | argument =>
        cases z with | decision b sub =>
        intro a ha i hi
        by_cases he : m = j
        · subst m
          erw [Terminal.seq_decision_self, List.mem_cons] at ha
          rcases ha with rfl | ha
          · have hp := (P.prefix_finalFrom F n _ sub).2
            apply (hp.map Prod.fst).subset
            change Lit N at b
            change i ∈ (idx.filterMap (s.args[·]?)).map Prod.fst ++ [b.1] at hi
            rw [List.map_append]
            exact List.mem_append.mpr (List.mem_append.mp hi |>.imp_left shown_mem)
          exact ih _ sub a ha i hi
        · erw [Terminal.seq_decision_ne he] at ha
          exact ih _ sub a ha i hi
      | message S hS =>
        cases z with | decision b sub =>
        intro a ha i hi
        by_cases he : m = j
        · subst m
          erw [Terminal.seq_decision_self, List.mem_cons] at ha
          rcases ha with rfl | ha
          · have hp := (P.prefix_finalFrom F n _ sub).2
            exact (hp.map Prod.fst).subset (shown_mem (idx := idx) (a := s.args) hi)
          exact ih _ sub a ha i hi
        · erw [Terminal.seq_decision_ne he] at ha
          exact ih _ sub a ha i hi

/-- Every variable shown to or supplied by a player on a terminal path occurs in the final
argument list. -/
theorem seen_subset_final [DecidableEq ι] (P : Protocol ι Msg Str) (F : CNF (Fin N))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u)
    (z : Terminal (P.game F hq hq' hu)) (j : ι) :
    ((z.seq j).flatMap seen).toFinset ⊆
      ((P.final F hq hq' hu z).args.map Prod.fst).toFinset := by
  cases z with | chance o sub =>
  intro i hi
  obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
  erw [Terminal.seq_chance] at ha
  exact List.mem_toFinset.mpr (seen_finalFrom P F _ _ sub a ha i hi)

variable [Fintype κ] [DecidableEq ι] {P : Protocol ι Msg Str} {q : ℝ} {u : Lit N → ℝ}
  (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : IsMixedStrategy u)
  (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))

variable (hs : ∀ z : Terminal (P.game (parityCNF G true) hq hq' hu),
    100 * (P.final (parityCNF G true) hq hq' hu z).args.length ≤ N)

include h2 hs in
/-- Each strategy of a player with perfect recall admits a behavior strategy realizing the
notebook process under the boundary and length bounds. On each reachable history, even one of
probability zero, its realization probability is the uniform average over consistent swaps of
the variables seen there. This is [HeckettCostaWaldchen2026, Section 4.4, Lemma 5]. -/
theorem notebook_average (j : ι)
    (hp : ExtensiveTree.PerfectRecall (P.game (parityCNF G true) hq hq' hu) j)
    (σ : Strategy N Msg Str j) :
    ∃ R : Strategy N Msg Str j, Notebook G r (P.game (parityCNF G true) hq hq' hu) σ R ∧
      ∀ e : History N Msg Str j, Reachable (P.game (parityCNF G true) hq hq' hu) e →
        realize R e = (∑ f : swapGroup G r (e.flatMap seen).toFinset,
          realize σ (e.map (swapChoice (extendBits f.val)))) /
            (Fintype.card (swapGroup G r (e.flatMap seen).toFinset) : ℝ) := by
  have hsize (e : History N Msg Str j)
      (he : Reachable (P.game (parityCNF G true) hq hq' hu) e) :
      100 * #(e.flatMap seen).toFinset ≤ N := by
    obtain ⟨z, l, hl⟩ := he
    have hsub : (e.flatMap seen).toFinset ⊆ ((z.seq j).flatMap seen).toFinset := by
      rw [← hl, List.flatMap_append, List.toFinset_append]
      exact subset_union_left
    have hc := card_le_card (hsub.trans (seen_subset_final P _ hq hq' hu z j))
    have hl' := hc.trans (List.toFinset_card_le _)
    rw [List.length_map] at hl'
    exact (Nat.mul_le_mul_left 100 hl').trans (hs z)
  obtain ⟨R, hR⟩ := realize_mass σ hp h2 hsize
  refine ⟨R, ?_, hR⟩
  intro e he
  rw [hR e he]
  unfold mass swapMean
  rw [Finset.sum_div]
  refine sum_congr rfl fun f _ => ?_
  rw [bookWeight_empty h2 _ (hsize e he) _ f.property, div_eq_mul_inv, mul_comm]

end

end Cslib.GameTheory.Debate.SAT.Recall
