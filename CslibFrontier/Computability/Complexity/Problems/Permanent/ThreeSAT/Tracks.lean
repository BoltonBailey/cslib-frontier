/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Permanent.ThreeSAT.Occurrence
public import CslibFrontier.Foundations.Data.Matrix.Permanent.Split

/-!
# Counting cycle covers of the tracks

After all clause gadgets are eliminated, the matrix of a formula is reduced to its tracks: the
rows are the auxiliary vertices and the exits of a set `P` of occurrences, the columns the
auxiliary vertices and the entries of `P`, and the entries count track edges. A bijection along
track edges chooses one of the two tracks at every auxiliary vertex, that is, an assignment, and
is then forced along the chosen tracks. It exists exactly when `P` is the set of occurrences whose
literal is true under that assignment. `permOn_trackMatrix` counts these bijections: they are as
many as the assignments of the listed variables whose true occurrences are exactly `P`.
-/

@[expose] public section

open Finset Matrix
open Cslib.ForMathlib.Matrix (bijOn mem_bijOn permOn permOn_eq_card)

namespace Cslib.Complexity.PermanentThreeSAT

open Cslib.Logic.PL

variable {φ : CNF ℕ}

/-- The track edges of `φ` as a matrix. -/
def trackMatrix (φ : CNF ℕ) : Matrix (Fin (size φ)) (Fin (size φ)) ℤ :=
  fun k l => trackEntry φ k l

/-- The row vertices left with the occurrences `P`: auxiliary vertices and exits of `P`. -/
def InRows (φ : CNF ℕ) (P : Finset ℕ) (k : ℕ) : Prop :=
  k < numAux φ ∨ ∃ o ∈ P, k = exitIdx φ o

/-- The column vertices left with the occurrences `P`: auxiliary vertices and entries of `P`. -/
def InCols (φ : CNF ℕ) (P : Finset ℕ) (k : ℕ) : Prop :=
  k < numAux φ ∨ ∃ o ∈ P, k = entryIdx φ o

instance (P : Finset ℕ) : DecidablePred (InRows φ P) := fun _ => by
  unfold InRows; infer_instance

instance (P : Finset ℕ) : DecidablePred (InCols φ P) := fun _ => by
  unfold InCols; infer_instance

/-- The value of a variable under an assignment of the listed variables, `false` if unlisted. -/
def assignVal (φ : CNF ℕ) (a : Fin (numAux φ) → Bool) (x : ℕ) : Bool :=
  if h : (varList φ).idxOf x < numAux φ then a ⟨_, h⟩ else false

/-- The occurrences of `P` are exactly the occurrences whose literal is true under `a`. -/
def TrueExactly (φ : CNF ℕ) (P : Finset ℕ) (a : Fin (numAux φ) → Bool) : Prop :=
  ∀ o < numOcc φ, o ∈ P ↔ Literal.eval (assignVal φ a) (litAt φ o) = true

instance (P : Finset ℕ) : DecidablePred (TrueExactly φ P) := fun _ => by
  unfold TrueExactly; infer_instance

/-- The head of the track edge used at `k` under the assignment `a`. -/
def succOf (φ : CNF ℕ) (a : Fin (numAux φ) → Bool) (k : ℕ) : ℕ :=
  if h : k < numAux φ then auxSucc φ k (a ⟨k, h⟩) else exitSucc φ (exitOcc φ k)

theorem assignVal_getD (a : Fin (numAux φ) → Bool) {i : ℕ} (hi : i < numAux φ) :
    assignVal φ a ((varList φ).getD i 0) = a ⟨i, hi⟩ := by
  simp only [assignVal, idxOf_getD_varList hi, hi, ↓reduceDIte]

/-- A true occurrence is the literal of its variable's index with the assigned value. -/
theorem litAt_eq_of_true (hφ : WellFormed φ) (a : Fin (numAux φ) → Bool) {o : ℕ}
    (ho : o < numOcc φ) (ht : Literal.eval (assignVal φ a) (litAt φ o) = true) :
    ∃ (i : ℕ) (hi : i < numAux φ), litAt φ o = ((varList φ).getD i 0, a ⟨i, hi⟩) := by
  have hm := fst_litAt_mem_varList hφ ho
  have hi : (varList φ).idxOf (litAt φ o).1 < numAux φ := List.idxOf_lt_length_iff.2 hm
  exact ⟨_, hi, Prod.ext (getD_varList_idxOf hm).symm
    (Eq.symm (by simpa only [Literal.eval_eq_true_iff, assignVal, hi, ↓reduceDIte] using ht))⟩

theorem eval_of_litAt_eq (a : Fin (numAux φ) → Bool) {o i : ℕ} (hi : i < numAux φ)
    (h : litAt φ o = ((varList φ).getD i 0, a ⟨i, hi⟩)) :
    Literal.eval (assignVal φ a) (litAt φ o) = true := by
  rw [h, Literal.eval_eq_true_iff, assignVal_getD]

theorem succOf_aux (a : Fin (numAux φ) → Bool) {k : ℕ} (hk : k < numAux φ) :
    succOf φ a k = auxSucc φ k (a ⟨k, hk⟩) := by
  rw [succOf, dite_eq_left hk]

theorem succOf_exit (a : Fin (numAux φ) → Bool) (o : ℕ) :
    succOf φ a (exitIdx φ o) = exitSucc φ o := by
  rw [succOf, dite_eq_right (by have := numAux_le_exitIdx φ o; omega), exitOcc_exitIdx]

/-! ### Track entries -/

theorem trackEntry_aux {k : ℕ} (hk : k < numAux φ) (l : ℕ) :
    trackEntry φ k l =
      (if auxSucc φ k true = l then 1 else 0) + (if auxSucc φ k false = l then 1 else 0) := by
  rw [trackEntry, ite_eq_left hk]

theorem trackEntry_exit (o l : ℕ) :
    trackEntry φ (exitIdx φ o) l = if exitSucc φ o = l then 1 else 0 := by
  grind [trackEntry, exitOcc_exitIdx, exitIdx]

theorem trackEntry_zero_or_one (hφ : WellFormed φ) (k l : ℕ) :
    trackEntry φ k l = 0 ∨ trackEntry φ k l = 1 := by
  have := @auxSucc_true_ne_false φ hφ k
  grind [trackEntry]

/-- The aux row has a `1` exactly at the heads of its two tracks. -/
theorem trackEntry_aux_eq_one (hφ : WellFormed φ) {k : ℕ} (hk : k < numAux φ) (l : ℕ) :
    trackEntry φ k l = 1 ↔ l = auxSucc φ k true ∨ l = auxSucc φ k false := by
  have := auxSucc_true_ne_false hφ hk
  grind [trackEntry_aux]

theorem trackEntry_exit_eq_one (o l : ℕ) :
    trackEntry φ (exitIdx φ o) l = 1 ↔ l = exitSucc φ o := by
  grind [trackEntry_exit]

/-! ### Injectivity, mapping and recovery -/

section Lemmas

variable (hφ : WellFormed φ) {P : Finset ℕ} (hP : P ⊆ range (numOcc φ))
  (a : Fin (numAux φ) → Bool)
include hφ hP

omit hP in
private theorem exitSucc_lt_numAux {o : ℕ} (ho : o < numOcc φ) (h : nextOcc φ o = none) :
    exitSucc φ o < numAux φ := by
  rw [exitSucc_eq_none h]
  exact List.idxOf_lt_length_iff.2 (fst_litAt_mem_varList hφ ho)

/-- The used edges lead into the columns when `P` is exactly the true occurrences. -/
theorem inCols_succOf (hgood : TrueExactly φ P a) {k : ℕ} (hk : InRows φ P k) :
    InCols φ P (succOf φ a k) := by
  rcases hk with hk | ⟨o, hoP, rfl⟩
  · rw [succOf_aux a hk]
    rcases h : firstOcc φ ((varList φ).getD k 0, a ⟨k, hk⟩) with _ | o
    · exact Or.inl (by rwa [auxSucc_eq_none h])
    · obtain ⟨ho, hl, -⟩ := firstOcc_eq_some.1 h
      exact Or.inr ⟨o, (hgood o ho).2 (eval_of_litAt_eq a hk hl), auxSucc_eq_some h⟩
  · have ho : o < numOcc φ := mem_range.1 (hP hoP)
    rw [succOf_exit]
    rcases h : nextOcc φ o with _ | o'
    · exact Or.inl (exitSucc_lt_numAux hφ ho h)
    · obtain ⟨ho', -, hl, -⟩ := nextOcc_eq_some.1 h
      exact Or.inr ⟨o', (hgood o' ho').2 (hl ▸ (hgood o ho).1 hoP), exitSucc_eq_some h⟩

omit hφ hP in
private theorem auxSucc_eq_entryIdx_iff {k o : ℕ} (hk : k < numAux φ) (b : Bool) :
    auxSucc φ k b = entryIdx φ o ↔ firstOcc φ ((varList φ).getD k 0, b) = some o := by
  rcases h : firstOcc φ ((varList φ).getD k 0, b) with _ | o'
  · have := numAux_le_entryIdx φ o
    grind [auxSucc_eq_none]
  · simp [auxSucc_eq_some h, (entryIdx_injective φ).eq_iff]

omit hP in
private theorem exitSucc_eq_entryIdx_iff {o o' : ℕ} (ho : o < numOcc φ) :
    exitSucc φ o = entryIdx φ o' ↔ nextOcc φ o = some o' := by
  rcases h : nextOcc φ o with _ | o₁
  · have := exitSucc_lt_numAux hφ ho h
    have := numAux_le_entryIdx φ o'
    grind
  · simp [exitSucc_eq_some h, (entryIdx_injective φ).eq_iff]

/-- The used edges are injective on the rows when `P` is exactly the true occurrences. -/
theorem succOf_injOn (hgood : TrueExactly φ P a) {k₁ k₂ : ℕ} (h₁ : InRows φ P k₁)
    (h₂ : InRows φ P k₂) (h : succOf φ a k₁ = succOf φ a k₂) : k₁ = k₂ := by
  let IsLast (ℓ : Literal ℕ) (B k : ℕ) : Prop :=
    (∃ hk : k < numAux φ, (varList φ).getD k 0 = ℓ.1 ∧ ∀ o < B, litAt φ o ≠ ℓ) ∨
    (∃ o < B, k = exitIdx φ o ∧ litAt φ o = ℓ ∧ ∀ o' < B, o < o' → litAt φ o' ≠ ℓ)
  have uniq {ℓ : Literal ℕ} {B k₁ k₂ : ℕ} (u₁ : IsLast ℓ B k₁) (u₂ : IsLast ℓ B k₂) : k₁ = k₂ := by
    rcases u₁ with ⟨hk₁, hx₁, hnone₁⟩ | ⟨o₁, ho₁, rfl, hl₁, hmax₁⟩ <;>
      rcases u₂ with ⟨hk₂, hx₂, hnone₂⟩ | ⟨o₂, ho₂, rfl, hl₂, hmax₂⟩
    · rw [← idxOf_getD_varList hk₁, hx₁, ← hx₂, idxOf_getD_varList hk₂]
    all_goals grind
  rcases inCols_succOf hφ hP a hgood h₁ with hl | ⟨p, -, hp⟩
  · have hlast {k : ℕ} (hk : InRows φ P k) (he : succOf φ a k = succOf φ a k₁) :
        IsLast ((varList φ).getD (succOf φ a k₁) 0, a ⟨_, hl⟩) (numOcc φ) k := by
      rcases hk with hk | ⟨o, hoP, rfl⟩
      · rcases e : firstOcc φ ((varList φ).getD k 0, a ⟨k, hk⟩) with _ | q
        · obtain rfl : k = succOf φ a k₁ := by rwa [succOf_aux a hk, auxSucc_eq_none e] at he
          exact Or.inl ⟨hk, rfl, firstOcc_eq_none.1 e⟩
        · have := numAux_le_entryIdx φ q
          grind [succOf_aux, auxSucc_eq_some]
      · have ho := mem_range.1 (hP hoP)
        rcases e : nextOcc φ o with _ | q
        · obtain ⟨i, hi, hli⟩ := litAt_eq_of_true hφ a ho ((hgood o ho).1 hoP)
          obtain rfl : i = succOf φ a k₁ := by
            rwa [succOf_exit, exitSucc_eq_none e, hli, idxOf_getD_varList hi] at he
          exact Or.inr ⟨o, ho, rfl, hli,
            fun o' ho' hlt h' => nextOcc_eq_none.1 e o' ho' hlt (h'.trans hli.symm)⟩
        · have := numAux_le_entryIdx φ q
          grind [succOf_exit, exitSucc_eq_some]
    exact uniq (hlast h₁ rfl) (hlast h₂ h.symm)
  · have hlast {k : ℕ} (hk : InRows φ P k) (he : succOf φ a k = entryIdx φ p) :
        IsLast (litAt φ p) p k := by
      rcases hk with hk | ⟨o, hoP, rfl⟩
      · obtain ⟨-, hl, hmin⟩ :=
          firstOcc_eq_some.1 ((auxSucc_eq_entryIdx_iff hk _).1 (succOf_aux a hk ▸ he))
        exact Or.inl ⟨hk, (congrArg Prod.fst hl).symm, fun o ho h' => hmin o ho (h'.trans hl)⟩
      · obtain ⟨-, hlt, hl, hmin⟩ := nextOcc_eq_some.1
          ((exitSucc_eq_entryIdx_iff hφ (mem_range.1 (hP hoP))).1 (succOf_exit a o ▸ he))
        exact Or.inr ⟨o, hlt, rfl, hl.symm, fun o' ho' hlt' h' => hmin o' ho' hlt' (h'.trans hl)⟩
    exact uniq (hlast h₁ hp) (hlast h₂ (h.symm.trans hp))

/-- If the used edges map the rows into and onto the columns, `P` is exactly the set of true
occurrences. -/
theorem trueExactly_of_succOf (hmap : ∀ k, InRows φ P k → InCols φ P (succOf φ a k))
    (hsurj : ∀ l, InCols φ P l → ∃ k, InRows φ P k ∧ succOf φ a k = l) :
    TrueExactly φ P a := by
  have memP {o : ℕ} (h : InCols φ P (entryIdx φ o)) : o ∈ P :=
    h.elim (fun h => by grind [numAux_le_entryIdx])
      fun ⟨_, ho', he⟩ => entryIdx_injective φ he ▸ ho'
  intro o
  induction o using Nat.strong_induction_on with
  | _ o ih =>
    intro ho
    refine ⟨fun hoP => ?_, fun ht => ?_⟩
    · obtain ⟨k, hk | ⟨o', ho'P, rfl⟩, hks⟩ := hsurj _ (Or.inr ⟨o, hoP, rfl⟩)
      · rw [succOf_aux a hk, auxSucc_eq_entryIdx_iff hk] at hks
        exact eval_of_litAt_eq a hk (firstOcc_eq_some.1 hks).2.1
      · have ho' := mem_range.1 (hP ho'P)
        obtain ⟨-, hlt, hl, -⟩ :=
          nextOcc_eq_some.1 ((exitSucc_eq_entryIdx_iff hφ ho').1 (succOf_exit a o' ▸ hks))
        exact hl ▸ (ih o' hlt ho').1 ho'P
    · by_cases hpred : ∃ o' < o, litAt φ o' = litAt φ o
      · obtain ⟨o', hlt, hl, hn⟩ := exists_nextOcc_eq ho hpred
        exact memP (by
          simpa only [succOf_exit, exitSucc_eq_some hn] using
            hmap _ (Or.inr ⟨o', (ih o' hlt (hlt.trans ho)).2 (hl ▸ ht), rfl⟩))
      · obtain ⟨i, hi, hl⟩ := litAt_eq_of_true hφ a ho ht
        have hf : firstOcc φ ((varList φ).getD i 0, a ⟨i, hi⟩) = some o :=
          firstOcc_eq_some.2 ⟨ho, hl, fun o' ho' h => hpred ⟨o', ho', h.trans hl.symm⟩⟩
        exact memP (by simpa only [succOf_aux a hi, auxSucc_eq_some hf] using hmap i (Or.inl hi))

end Lemmas

/-! ### The count -/

/-- The row vertices for the occurrences `P`, as a set of vertices. -/
def rowSet (φ : CNF ℕ) (P : Finset ℕ) : Finset (Fin (size φ)) :=
  univ.filter fun u => InRows φ P u

/-- The column vertices for the occurrences `P`, as a set of vertices. -/
def colSet (φ : CNF ℕ) (P : Finset ℕ) : Finset (Fin (size φ)) :=
  univ.filter fun u => InCols φ P u

@[local simp] private theorem mem_rowSet {P : Finset ℕ} {u : Fin (size φ)} :
    u ∈ rowSet φ P ↔ InRows φ P u := by simp [rowSet]

@[local simp] private theorem mem_colSet {P : Finset ℕ} {u : Fin (size φ)} :
    u ∈ colSet φ P ↔ InCols φ P u := by simp [colSet]

theorem numAux_le_size (φ : CNF ℕ) : numAux φ ≤ size φ := by unfold size; omega

theorem succOf_lt_size (hφ : WellFormed φ) {P : Finset ℕ} (hP : P ⊆ range (numOcc φ))
    {k : ℕ} (hk : InRows φ P k) (a : Fin (numAux φ) → Bool) :
    succOf φ a k < size φ := by
  rcases hk with hk | ⟨o, hoP, rfl⟩
  · simpa only [succOf_aux a hk] using auxSucc_lt_size hk _
  · simpa only [succOf_exit] using exitSucc_lt_size hφ (mem_range.1 (hP hoP))

/-- There are as many row vertices as column vertices. -/
theorem card_rowSet {P : Finset ℕ} (hP : P ⊆ range (numOcc φ)) :
    (rowSet φ P).card = (colSet φ P).card := by
  have hcard (idx : ℕ → ℕ) (hinj : Function.Injective idx)
      (hle : ∀ o, numAux φ ≤ idx o) (hlt : ∀ o < numOcc φ, idx o < size φ) :
      (univ.filter fun u : Fin (size φ) => u.val < numAux φ ∨ ∃ o ∈ P, u.val = idx o).card =
        (univ.filter fun u : Fin (size φ) => u.val < numAux φ).card + P.card := by
    rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 ⟨o, _, h2⟩ => by
      have := hle o
      omega)]
    exact congrArg _ (card_bij (fun o ho => ⟨idx o, hlt o (mem_range.1 (hP ho))⟩)
      (fun o ho => by simpa using ⟨o, ho, rfl⟩)
      (fun _ _ _ _ h => hinj (congrArg Fin.val h))
      (fun u hu => let ⟨o, ho, h⟩ := (mem_filter.1 hu).2; ⟨o, ho, Fin.ext h.symm⟩)).symm
  exact (hcard _ (exitIdx_injective φ) (numAux_le_exitIdx φ) (fun _ => exitIdx_lt_size)).trans
    (hcard _ (entryIdx_injective φ) (numAux_le_entryIdx φ) (fun _ => entryIdx_lt_size)).symm

/-- The bijection of an assignment: follow the chosen tracks on the rows. -/
def bijOfAssign {P : Finset ℕ} (hlt : ∀ k, InRows φ P k → ∀ a, succOf φ a k < size φ)
    (a : Fin (numAux φ) → Bool) (u : Fin (size φ)) : Fin (size φ) :=
  if h : InRows φ P u then ⟨succOf φ a u, hlt u h a⟩ else u

/-- The assignment read off a bijection at the auxiliary vertices. -/
def assignOfBij (f : Fin (size φ) → Fin (size φ)) (i : Fin (numAux φ)) : Bool :=
  decide ((f ⟨i, lt_of_lt_of_le i.isLt (numAux_le_size φ)⟩).val = auxSucc φ i true)

/-- **The count of track bijections**: the permanent sum of the track matrix between the rows and
the columns of `P` is the number of assignments whose true occurrences are exactly `P`. -/
theorem permOn_trackMatrix (hφ : WellFormed φ) {P : Finset ℕ}
    (hP : P ⊆ range (numOcc φ)) :
    permOn (trackMatrix φ) (rowSet φ P) (colSet φ P) =
      ((univ : Finset (Fin (numAux φ) → Bool)).filter (TrueExactly φ P)).card := by
  have hlt : ∀ k, InRows φ P k → ∀ a, succOf φ a k < size φ :=
    fun k hk a => succOf_lt_size hφ hP hk a
  rw [permOn_eq_card (M := trackMatrix φ) fun i j => trackEntry_zero_or_one hφ _ _]
  norm_cast
  have hval (f : Fin (size φ) → Fin (size φ))
      (hf : f ∈ (bijOn (rowSet φ P) (colSet φ P)).filter
        (fun f => ∀ i ∈ rowSet φ P, trackMatrix φ i (f i) = 1)) :
      bijOfAssign hlt (assignOfBij f) = f := by
    simp only [mem_filter, mem_bijOn] at hf
    funext u
    by_cases hu : InRows φ P u
    · have he := hf.2 u (mem_rowSet.2 hu)
      ext
      simp only [bijOfAssign, hu, dite_true]
      rcases hu with hk | ⟨o, -, hko⟩
      · have := auxSucc_true_ne_false hφ hk
        have := (trackEntry_aux_eq_one hφ hk _).1 he
        cases h : assignOfBij f ⟨u, hk⟩ <;> grind [succOf_aux, assignOfBij]
      · grind [trackMatrix, succOf_exit, trackEntry_exit_eq_one]
    · simpa [bijOfAssign, hu] using (hf.1.2.2.2 u (by simp [hu])).symm
  symm
  refine card_bij' (fun a _ => bijOfAssign hlt a) (fun f _ => assignOfBij f) ?_ ?_ ?_ hval
  · intro a ha
    replace ha : TrueExactly φ P a := (mem_filter.1 ha).2
    have hmap : ∀ u ∈ rowSet φ P, bijOfAssign hlt a u ∈ colSet φ P := fun u hu => by
      simp only [mem_colSet]
      simpa [bijOfAssign, mem_rowSet.1 hu] using inCols_succOf hφ hP a ha (mem_rowSet.1 hu)
    have hinj : ∀ u ∈ rowSet φ P, ∀ v ∈ rowSet φ P,
        bijOfAssign hlt a u = bijOfAssign hlt a v → u = v := fun u hu v hv h => by
      simp only [bijOfAssign, mem_rowSet.1 hu, mem_rowSet.1 hv, dite_true, Fin.mk.injEq] at h
      exact Fin.ext (succOf_injOn hφ hP a ha (mem_rowSet.1 hu) (mem_rowSet.1 hv) h)
    refine mem_filter.2 ⟨mem_bijOn.2 ⟨hmap, hinj, fun t ht => ?_,
      fun u hu => by simp [bijOfAssign, show ¬ InRows φ P u by simpa using hu]⟩, fun u hu => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.surj_on_of_inj_on_of_card_le (fun u _ => bijOfAssign hlt a u)
        hmap (fun u v hu hv => hinj u hu v hv) (card_rowSet hP).ge t ht
      exact ⟨u, hu, rfl⟩
    · simp only [trackMatrix, bijOfAssign, mem_rowSet.1 hu, dite_true]
      rcases mem_rowSet.1 hu with hk | ⟨o, -, hko⟩
      · cases h : a ⟨u, hk⟩ <;> simp [succOf_aux a hk, trackEntry_aux_eq_one hφ hk, h]
      · simp [hko, succOf_exit, trackEntry_exit_eq_one]
  · intro f hf
    obtain ⟨⟨hmaps, -, hsurj, -⟩, -⟩ := (mem_filter.1 hf).imp_left mem_bijOn.1
    rw [← hval f hf] at hmaps hsurj
    refine mem_filter.2
      ⟨mem_univ _, trueExactly_of_succOf hφ hP _ (fun k hk => ?_) (fun l hl => ?_)⟩
    · simpa [bijOfAssign, hk] using hmaps ⟨k, hk.elim (·.trans_le (numAux_le_size φ))
        fun ⟨_, hoP, h⟩ => h ▸ exitIdx_lt_size (mem_range.1 (hP hoP))⟩ (mem_rowSet.2 hk)
    · obtain ⟨u, hu, hul⟩ := hsurj ⟨l, hl.elim (·.trans_le (numAux_le_size φ))
        fun ⟨_, hoP, h⟩ => h ▸ entryIdx_lt_size (mem_range.1 (hP hoP))⟩ (mem_colSet.2 hl)
      exact ⟨u, mem_rowSet.1 hu, by simpa [bijOfAssign, mem_rowSet.1 hu] using congrArg Fin.val hul⟩
  · intro a _
    funext i
    cases h : a i <;> simp [assignOfBij, bijOfAssign, show InRows φ P i from Or.inl i.isLt,
      succOf_aux a i.isLt, h, (auxSucc_true_ne_false hφ i.isLt).symm]


end Cslib.Complexity.PermanentThreeSAT
