/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Trace.DependenceOrder
public import Mathlib.Data.Finset.NoncommProd

/-!
# Cartier–Foata normal form for Mazurkiewicz traces

Every trace `t : Cslib.Language.Trace I` over an independence alphabet `(α, I)` admits a unique
factorization as a product of nonempty cliques of pairwise independent letters—called **steps**
(`Trace.Step I`)—such that every letter in each step depends on at least one letter in the
preceding step (`Trace.IsFoataNormalForm`). This is the **Cartier–Foata normal form**
(Diekert and Métivier, *Handbook of Formal Languages*, Vol. 3, Ch. 8 [DiekertMetivier1997]).

The normal form agrees layer by layer with the dependence order `Trace.Occ t`: the `k`-th Foata
step consists precisely of the letters carried by occurrences of dependence height `k`
(`Trace.mem_foataStep_iff_exists_depHeight`), layer `0` consists of the minimal occurrences
(`Trace.mem_foataStep_zero_iff_exists_isMin`), and the number of Foata steps equals the height
(maximum chain cardinality) of the dependence poset (`Trace.foataLength_eq_iff_depHeight`).

## Main definitions

* `Cslib.Language.Trace.Step`: a nonempty finite set of pairwise `I`-independent letters.
* `Cslib.Language.Trace.Step.toTrace`: the trace denoted by a step via `Finset.noncommProd`.
* `Cslib.Language.Trace.Step.FoataLinked`: every letter in the second step depends on some letter
  in the first step.
* `Cslib.Language.Trace.IsFoataNormalForm`: consecutive steps are `Step.FoataLinked`.
* `Cslib.Language.Trace.FoataNormalForm`: bundled Cartier–Foata normal form.
* `Cslib.Language.Trace.foataNormalForm`, `Trace.foataEquiv`: canonical map and equivalence
  `Trace I ≃ FoataNormalForm I`.

## Main results

* `Cslib.Language.Trace.existsUnique_foataNormalForm`: existence and uniqueness of the
  Cartier–Foata normal form [DiekertMetivier1997].
* `Cslib.Language.Trace.mem_foataStep_iff_exists_depHeight`: the `k`-th Foata step consists
  exactly of the letters of occurrences at dependence height `k`.
* `Cslib.Language.Trace.mem_foataStep_zero_iff_exists_isMin`: layer `0` consists of the letters
  of minimal elements of the dependence order.
* `Cslib.Language.Trace.foataLength_eq_iff_depHeight`: the number of Foata layers equals the
  height (maximum chain cardinality) of the dependence order.

## References

* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
-/

public section

universe u

namespace Cslib.Language.Trace

variable {α : Type u} {I : SimpleGraph α}

/-- A **step** (nonempty clique of pairwise independent letters) over an independence graph `I`
[DiekertMetivier1997]. -/
@[ext]
structure Step (I : SimpleGraph α) where
  /-- The finite set of letters executed concurrently in this step. -/
  letters : Finset α
  /-- Every step contains at least one letter. -/
  nonempty : letters.Nonempty
  /-- Distinct letters in a step are independent. -/
  indep : (letters : Set α).Pairwise I.Adj

namespace Step

private theorem commute_of_pairwise {s : Finset α} (hs : (s : Set α).Pairwise I.Adj) :
    (s : Set α).Pairwise (Function.onFun Commute (Trace.of I)) :=
  fun _ ha _ hb h => Trace.commute_of I (hs ha hb h)

/-- Product of a finite set of pairwise independent letters in `Trace I`. -/
private def prodIndep (s : Finset α) (hs : (s : Set α).Pairwise I.Adj) : Trace I :=
  s.noncommProd (Trace.of I) (commute_of_pairwise hs)

private theorem prodIndep_insert [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (hs : ((insert a s : Finset α) : Set α).Pairwise I.Adj) :
    prodIndep (insert a s) hs =
      Trace.of I a * prodIndep s (hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) :=
  Finset.noncommProd_insert_of_notMem s a (Trace.of I) (commute_of_pairwise hs) ha

private theorem prodIndep_eq_ofList (s : Finset α) (hs : (s : Set α).Pairwise I.Adj) :
    prodIndep s hs = Trace.ofList I s.toList := by
  classical
  have hmap (w : List α) : (w.map (Trace.of I)).prod = Trace.ofList I w := by
    induction w with
    | nil => simp
    | cons _ _ ih => simp [ih]
  have hto : s.toList.toFinset = s := Finset.ext fun _ => List.mem_toFinset.trans Finset.mem_toList
  rw [← hmap, prodIndep, ← Finset.noncommProd_toFinset _ _ (hto.symm ▸ commute_of_pairwise hs)
    (Finset.nodup_toList s)]
  exact Finset.noncommProd_congr hto.symm (fun _ _ => rfl) (commute_of_pairwise hs)

private theorem prodIndep_dvd_iff {s : Finset α} (hs : (s : Set α).Pairwise I.Adj) {t : Trace I} :
    prodIndep s hs ∣ t ↔ ∀ a ∈ s, Trace.of I a ∣ t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp [prodIndep]
  | @insert a s ha ih =>
    have hs' : (s : Set α).Pairwise I.Adj :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    refine ⟨fun hdvd b hb => ?_, fun hall => ?_⟩
    · rw [prodIndep_insert ha hs] at hdvd
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact dvd_trans (dvd_mul_right _ _) hdvd
      · have hcomm : Commute (Trace.of I a) (prodIndep s hs') :=
          Finset.noncommProd_commute s (Trace.of I) (commute_of_pairwise hs') (Trace.of I a)
            fun x hx => Trace.commute_of I (hs (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem hx) fun h => ha (h ▸ hx))
        exact (ih hs').mp (dvd_trans (dvd_mul_right _ _) (hcomm.eq ▸ hdvd)) b hbs
    · obtain ⟨t', rfl⟩ := hall a (Finset.mem_insert_self a s)
      obtain ⟨t'', rfl⟩ := (ih hs').mpr fun b hb =>
        ((of_dvd_mul_iff.mp (hall b (Finset.mem_insert_of_mem hb))).resolve_left fun ⟨u, hu⟩ =>
          ha (mem_of.mp (hu.symm ▸ mem_mul.mpr (Or.inl (mem_of.mpr rfl))) ▸ hb)).2
      exact ⟨t'', by rw [prodIndep_insert ha hs, mul_assoc]⟩

/-- A singleton step containing letter `a`. -/
@[expose] def singleton (I : SimpleGraph α) (a : α) : Step I where
  letters := {a}
  nonempty := Finset.singleton_nonempty a
  indep := by
    simp only [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _

@[simp] theorem letters_singleton (a : α) : (Step.singleton I a).letters = {a} := rfl

/-- The trace denoted by a step `s`, formed as the noncommutative product of its pairwise
commuting letters. -/
def toTrace (s : Step I) : Trace I :=
  prodIndep s.letters s.indep

/-- Evaluate a step trace via `Finset.noncommProd`. -/
theorem toTrace_eq_noncommProd (s : Step I) :
    s.toTrace = s.letters.noncommProd (Trace.of I)
      (fun _ ha _ hb h => Trace.commute_of I (s.indep ha hb h)) := by rfl

@[simp] theorem toTrace_singleton (a : α) : (Step.singleton I a).toTrace = Trace.of I a := by
  exact Finset.noncommProd_singleton a (Trace.of I)

/-- Inserting a fresh letter into a step multiplies its trace on the left by `Trace.of I a`. -/
theorem toTrace_insert [DecidableEq α] {a : α} {s₁ s₂ : Step I}
    (ha : a ∉ s₂.letters) (h : s₁.letters = insert a s₂.letters) :
    s₁.toTrace = Trace.of I a * s₂.toTrace := by
  have hs₁ : s₁ = ⟨insert a s₂.letters, Finset.insert_nonempty a s₂.letters, h ▸ s₁.indep⟩ :=
    Step.ext h
  rw [hs₁, toTrace_eq_noncommProd, toTrace_eq_noncommProd]
  exact Finset.noncommProd_insert_of_notMem s₂.letters a (Trace.of I) _ ha

@[simp] theorem length_toTrace (s : Step I) : s.toTrace.length = s.letters.card := by
  rw [toTrace, prodIndep_eq_ofList, length_ofList, Finset.length_toList]

@[simp] theorem count_toTrace [DecidableEq α] (s : Step I) (a : α) :
    s.toTrace.count a = if a ∈ s.letters then 1 else 0 := by
  rw [toTrace, prodIndep_eq_ofList, count_ofList]
  by_cases ha : a ∈ s.letters
  · simp [ha, List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.mpr ha)]
  · simp [ha, List.count_eq_zero.mpr (mt Finset.mem_toList.mp ha)]

@[simp] theorem mem_toTrace_iff (s : Step I) (a : α) : a ∈ s.toTrace ↔ a ∈ s.letters := by
  rw [toTrace, prodIndep_eq_ofList, mem_ofList, Finset.mem_toList]

theorem toTrace_dvd_iff (s : Step I) {t : Trace I} :
    s.toTrace ∣ t ↔ ∀ a ∈ s.letters, Trace.of I a ∣ t :=
  prodIndep_dvd_iff s.indep

theorem of_dvd_toTrace_iff (s : Step I) (a : α) : Trace.of I a ∣ s.toTrace ↔ a ∈ s.letters :=
  ⟨fun ⟨_, hu⟩ => (s.mem_toTrace_iff a).mp (hu ▸ mem_mul.mpr (Or.inl (mem_of.mpr rfl))),
    (s.toTrace_dvd_iff.mp dvd_rfl) a⟩

theorem toTrace_ne_one (s : Step I) : s.toTrace ≠ 1 := fun h =>
  s.nonempty.ne_empty (Finset.card_eq_zero.mp
    (by simpa [length_toTrace] using congrArg Trace.length h))

/-- A step commutes with any letter independent of all letters in the step. -/
theorem commute_of (s : Step I) {b : α} (h : ∀ a ∈ s.letters, I.Adj a b) :
    Commute s.toTrace (Trace.of I b) :=
  (Finset.noncommProd_commute s.letters (Trace.of I) (commute_of_pairwise s.indep) (Trace.of I b)
    fun a ha => (Trace.commute_of I (h a ha)).symm).symm

/-- A step admits a duplicate-free representative word whose elements are exactly `s.letters`. -/
theorem exists_nodup_word (s : Step I) :
    ∃ w : List α, w.Nodup ∧ (∀ a, a ∈ w ↔ a ∈ s.letters) ∧ Trace.ofList I w = s.toTrace :=
  ⟨s.letters.toList, Finset.nodup_toList _, fun _ => Finset.mem_toList,
    (prodIndep_eq_ofList s.letters s.indep).symm⟩

/-- Two consecutive steps `s₁, s₂` satisfy the Cartier–Foata linking condition: every letter in
`s₂` depends on at least one letter in `s₁`. -/
@[expose] def FoataLinked (s₁ s₂ : Step I) : Prop :=
  ∀ b ∈ s₂.letters, ∃ a ∈ s₁.letters, ¬ I.Adj a b

end Step

/-- A list of steps is in **Cartier–Foata normal form** if every pair of consecutive steps
satisfies `Step.FoataLinked` [DiekertMetivier1997]. -/
@[expose] def IsFoataNormalForm (steps : List (Step I)) : Prop :=
  steps.IsChain Step.FoataLinked

@[simp] theorem isFoataNormalForm_nil : IsFoataNormalForm ([] : List (Step I)) :=
  List.IsChain.nil

@[simp] theorem isFoataNormalForm_singleton (s : Step I) : IsFoataNormalForm [s] :=
  List.isChain_singleton s

theorem isFoataNormalForm_cons_cons {s₁ s₂ : Step I} {rest : List (Step I)} :
    IsFoataNormalForm (s₁ :: s₂ :: rest) ↔
      Step.FoataLinked s₁ s₂ ∧ IsFoataNormalForm (s₂ :: rest) :=
  List.isChain_cons_cons

/-- The first step of any Cartier–Foata normal form consists precisely of the letters that
left-divide the product trace. -/
theorem IsFoataNormalForm.mem_head_iff_of_dvd {s : Step I} {rest : List (Step I)}
    (h : IsFoataNormalForm (s :: rest)) (a : α) :
    a ∈ s.letters ↔ Trace.of I a ∣ ((s :: rest).map Step.toTrace).prod := by
  induction rest generalizing s with
  | nil => simpa using (s.of_dvd_toTrace_iff a).symm
  | cons s₂ rest' ih =>
    obtain ⟨hlink, htail⟩ := isFoataNormalForm_cons_cons.mp h
    simp only [List.map_cons, List.prod_cons]
    refine ⟨fun ha => dvd_mul_of_dvd_left ((s.of_dvd_toTrace_iff a).mpr ha) _,
      fun hdvd => by_contra fun hnot => ?_⟩
    obtain ⟨hadj, hdvd'⟩ := (of_dvd_mul_iff.mp hdvd).resolve_left fun hd =>
      hnot ((s.of_dvd_toTrace_iff a).mp hd)
    obtain ⟨b, hb, hdep⟩ := hlink a ((ih htail).mpr hdvd')
    exact hdep (hadj b ((s.mem_toTrace_iff b).mpr hb))

/-- Construct the maximal initial step of any non-identity trace `t`. -/
private theorem exists_first_step {t : Trace I} (ht : t ≠ 1) :
    ∃ s : Step I, (∀ a, a ∈ s.letters ↔ Trace.of I a ∣ t) ∧ ∃ t', t = s.toTrace * t' := by
  classical
  induction t using Trace.induction_on with | h w =>
  let letters := w.toFinset.filter fun a => Trace.of I a ∣ Trace.ofList I w
  have hmem : ∀ a, a ∈ letters ↔ Trace.of I a ∣ Trace.ofList I w := fun a => by
    simp only [letters, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
    rintro ⟨_, hu⟩
    exact mem_ofList.mp (hu ▸ mem_mul.mpr (Or.inl (mem_of.mpr rfl)))
  obtain ⟨a, ha⟩ := exists_of_dvd_of_ne_one ht
  let s : Step I := ⟨letters, ⟨a, (hmem a).mpr ha⟩,
    fun a ha b hb hne => adj_of_of_dvd_of_of_dvd ((hmem a).mp ha) ((hmem b).mp hb) hne⟩
  exact ⟨s, hmem, s.toTrace_dvd_iff.mpr fun a ha => (hmem a).mp ha⟩

/-- Existence of a Cartier–Foata normal form for every trace. -/
private theorem exists_foataNormalForm (t : Trace I) :
    ∃ steps : List (Step I), IsFoataNormalForm steps ∧ (steps.map Step.toTrace).prod = t := by
  induction hn : t.length using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases ht : t = 1
    · exact ⟨[], isFoataNormalForm_nil, by simp [ht]⟩
    · obtain ⟨s, hs_mem, t', rfl⟩ := exists_first_step ht
      have hcard := Finset.card_pos.mpr s.nonempty
      have ht' : t'.length < n :=
        (Nat.lt_add_of_pos_left hcard).trans_eq
          (by simpa only [length_mul, Step.length_toTrace, Nat.add_comm] using hn)
      obtain ⟨rest, hrest, hprod⟩ := ih t'.length ht' t' rfl
      refine ⟨s :: rest, ?_, by simp [hprod]⟩
      cases rest with
      | nil => exact isFoataNormalForm_singleton s
      | cons s₂ rest' =>
        refine isFoataNormalForm_cons_cons.mpr ⟨fun b hb => by_contra fun hnone => ?_, hrest⟩
        push Not at hnone
        have hdvd' : Trace.of I b ∣ t' :=
          hprod ▸ dvd_mul_of_dvd_left ((s₂.of_dvd_toTrace_iff b).mpr hb) _
        have hb_s := (hs_mem b).mpr <|
          of_dvd_mul_iff.mpr (Or.inr ⟨fun a ha => hnone a ((s.mem_toTrace_iff a).mp ha), hdvd'⟩)
        exact I.loopless.irrefl b (hnone b hb_s)

/-- Uniqueness of the Cartier–Foata normal form for every trace. -/
private theorem foataNormalForm_unique {steps₁ steps₂ : List (Step I)}
    (h₁ : IsFoataNormalForm steps₁) (h₂ : IsFoataNormalForm steps₂)
    (heq : (steps₁.map Step.toTrace).prod = (steps₂.map Step.toTrace).prod) :
    steps₁ = steps₂ := by
  induction steps₁ generalizing steps₂ with
  | nil =>
    cases steps₂ with
    | nil => rfl
    | cons s₂ _ => exact (s₂.toTrace_ne_one (mul_eq_one_iff.mp (by simpa using heq.symm)).1).elim
  | cons s₁ r₁ ih =>
    cases steps₂ with
    | nil => exact (s₁.toTrace_ne_one (mul_eq_one_iff.mp (by simpa using heq)).1).elim
    | cons s₂ r₂ =>
      have hs : s₁ = s₂ := Step.ext (Finset.ext fun a => by
        rw [h₁.mem_head_iff_of_dvd, heq, ← h₂.mem_head_iff_of_dvd])
      subst hs
      exact congrArg (s₁ :: ·) (ih h₁.tail h₂.tail (by simpa using heq))

/-- **Cartier–Foata normal form** (Diekert and Métivier, *Handbook of Formal Languages*,
Vol. 3, Ch. 8 [DiekertMetivier1997]): every trace `t : Trace I` admits a unique representation as
a product of steps in Cartier–Foata normal form. -/
theorem existsUnique_foataNormalForm (t : Trace I) :
    ∃! steps : List (Step I), IsFoataNormalForm steps ∧ (steps.map Step.toTrace).prod = t := by
  obtain ⟨steps, hfoata, hprod⟩ := exists_foataNormalForm t
  exact ⟨steps, ⟨hfoata, hprod⟩, fun s ⟨hs_foata, hs_prod⟩ =>
    foataNormalForm_unique hs_foata hfoata (hs_prod.trans hprod.symm)⟩

/-- Bundled Cartier–Foata normal form over an independence graph `I`. -/
@[ext]
structure FoataNormalForm (I : SimpleGraph α) where
  /-- The sequence of parallel steps in normal form. -/
  steps : List (Step I)
  /-- Consecutive steps satisfy the Cartier–Foata dependence linking condition. -/
  isFoata : IsFoataNormalForm steps

/-- Evaluate a Cartier–Foata normal form to its trace. -/
def FoataNormalForm.toTrace (nf : FoataNormalForm I) : Trace I :=
  (nf.steps.map Step.toTrace).prod

/-- Express `FoataNormalForm.toTrace` as the product of step traces. -/
theorem FoataNormalForm.toTrace_eq (nf : FoataNormalForm I) :
    nf.toTrace = (nf.steps.map Step.toTrace).prod := by rfl

@[simp] theorem FoataNormalForm.toTrace_mk (steps : List (Step I)) (h : IsFoataNormalForm steps) :
    (FoataNormalForm.mk steps h).toTrace = (steps.map Step.toTrace).prod := by rfl

/-- The canonical Cartier–Foata normal form of a trace `t`. -/
noncomputable def foataNormalForm (t : Trace I) : FoataNormalForm I :=
  ⟨Classical.choose (existsUnique_foataNormalForm t),
    (Classical.choose_spec (existsUnique_foataNormalForm t)).1.1⟩

@[simp] theorem toTrace_foataNormalForm (t : Trace I) :
    t.foataNormalForm.toTrace = t :=
  (Classical.choose_spec (existsUnique_foataNormalForm t)).1.2

@[simp] theorem foataNormalForm_toTrace (nf : FoataNormalForm I) :
    nf.toTrace.foataNormalForm = nf := by
  ext1
  exact ((Classical.choose_spec (existsUnique_foataNormalForm nf.toTrace)).2 nf.steps
    ⟨nf.isFoata, rfl⟩).symm

/-- Canonical bijection between traces in `Trace I` and Cartier–Foata normal forms
`FoataNormalForm I`. -/
noncomputable def foataEquiv (I : SimpleGraph α) : Trace I ≃ FoataNormalForm I where
  toFun := foataNormalForm
  invFun := FoataNormalForm.toTrace
  left_inv := toTrace_foataNormalForm
  right_inv := foataNormalForm_toTrace

@[simp] theorem foataEquiv_apply (t : Trace I) : foataEquiv I t = t.foataNormalForm := by rfl

@[simp] theorem foataEquiv_symm_apply (nf : FoataNormalForm I) :
    (foataEquiv I).symm nf = nf.toTrace := by rfl

@[simp] theorem foataNormalForm_one_steps : (1 : Trace I).foataNormalForm.steps = [] := by
  have h : (FoataNormalForm.mk ([] : List (Step I)) isFoataNormalForm_nil).toTrace = 1 := rfl
  simp only [← h, foataNormalForm_toTrace]

theorem foataNormalForm_steps_eq_nil_iff {t : Trace I} :
    t.foataNormalForm.steps = [] ↔ t = 1 :=
  ⟨fun h => (toTrace_foataNormalForm t).symm.trans (by simp [FoataNormalForm.toTrace_eq, h]),
    fun h => h ▸ foataNormalForm_one_steps⟩

theorem foataNormalForm_of_steps (a : α) :
    (Trace.of I a).foataNormalForm.steps = [Step.singleton I a] := by
  have h : (FoataNormalForm.mk [Step.singleton I a] (isFoataNormalForm_singleton _)).toTrace =
      Trace.of I a := by simp
  exact congrArg FoataNormalForm.steps (h ▸ foataNormalForm_toTrace _)

/-! ### Correspondence between Foata layers and the dependence order -/

section DependenceLayers

variable [DecidableEq α]

/-- Embed occurrences of `t'` into `s.toTrace * t'` by shifting indices of letters in `s` by `1`. -/
private def shiftOcc (s : Step I) {t' : Trace I} (e' : Occ t') : Occ (s.toTrace * t') where
  letter := e'.letter
  index := e'.index + if e'.letter ∈ s.letters then 1 else 0
  index_lt := by
    rw [count_mul, Step.count_toTrace]
    have hidx := e'.index_lt
    by_cases h : e'.letter ∈ s.letters <;> simp only [h, ↓reduceIte] <;> omega

/-- Every non-minimal occurrence of `s.toTrace * t'` (when `s` is the first Foata step) lies in the
image of `shiftOcc s`. -/
private theorem exists_shiftOcc_of_not_isMin {s : Step I} {rest : List (Step I)}
    (hfoata : IsFoataNormalForm (s :: rest))
    {e : Occ (s.toTrace * (rest.map Step.toTrace).prod)} (hnot : ¬ IsMin e) :
    ∃ e' : Occ ((rest.map Step.toTrace).prod), shiftOcc s e' = e := by
  have hidx := e.index_lt
  rw [count_mul, Step.count_toTrace] at hidx
  by_cases hs : e.letter ∈ s.letters
  · have hpos : 0 < e.index := Nat.pos_of_ne_zero fun h0 => hnot <|
      Occ.isMin_iff_index_zero_and_of_dvd.mpr ⟨h0, (hfoata.mem_head_iff_of_dvd e.letter).mp hs⟩
    simp only [hs, ↓reduceIte] at hidx
    refine ⟨⟨e.letter, e.index - 1, by omega⟩, Occ.ext rfl ?_⟩
    simp only [shiftOcc, hs, ↓reduceIte]
    omega
  · simp only [hs, ↓reduceIte, Nat.zero_add] at hidx
    exact ⟨⟨e.letter, e.index, hidx⟩,
      Occ.ext rfl (by simp only [shiftOcc, hs, ↓reduceIte, Nat.add_zero])⟩

/-- Occurrence of a shifted right-hand position in `w_s ++ w'` where `w_s` is a nodup word for
step `s`. -/
private theorem wordOcc_step_append_right {s : Step I} {t' : Trace I} {w_s w' : List α}
    (hnodup : w_s.Nodup) (hw_mem : ∀ a, a ∈ w_s ↔ a ∈ s.letters)
    (e' : Occ t') (j : Fin w'.length) (hj : wordOcc w' j = e'.toOccurrence) :
    wordOcc (w_s ++ w') ⟨w_s.length + j.val, List.length_append ▸ Nat.add_lt_add_left j.isLt _⟩ =
      (shiftOcc s e').toOccurrence := by
  rw [wordOcc_append_right]
  have hl : w'[j.val] = e'.letter := congrArg Occurrence.letter hj
  have hk : (w'.take j.val).count e'.letter = e'.index := by
    simpa only [wordOcc, Occ.toOccurrence, hl] using congrArg Occurrence.index hj
  have hcnt : w_s.count e'.letter = if e'.letter ∈ s.letters then 1 else 0 := by
    by_cases ha : e'.letter ∈ s.letters
    · simp [ha, List.count_eq_one_of_mem hnodup ((hw_mem _).mpr ha)]
    · simp [ha, List.count_eq_zero.mpr (mt (hw_mem _).mp ha)]
  simp [hl, hk, hcnt, Nat.add_comm, shiftOcc, Occ.toOccurrence]

/-- Direct dependence edges in `t'` correspond bijectively via `shiftOcc s` to direct dependence
edges in `s.toTrace * t'`. -/
private theorem shiftOcc_edge_iff (s : Step I) {t' : Trace I} (e₁' e₂' : Occ t') :
    Occ.Edge (shiftOcc s e₁') (shiftOcc s e₂') ↔ Occ.Edge e₁' e₂' := by
  obtain ⟨w_s, hnodup, hw_mem, hw_eq⟩ := s.exists_nodup_word
  induction t' using Trace.induction_on with | h w' =>
  have hdep : (s.toTrace * Trace.ofList I w').depEdge = (Trace.ofList I (w_s ++ w')).depEdge := by
    rw [← hw_eq, ofList_append]
  simp only [Occ.Edge, hdep, depEdge_ofList, wordDepEdge]
  refine and_congr_right fun _ => ⟨?_, fun ⟨j₁, j₂, hlt, hj₁, hj₂⟩ =>
    ⟨⟨w_s.length + j₁.val, List.length_append ▸ Nat.add_lt_add_left j₁.isLt _⟩,
     ⟨w_s.length + j₂.val, List.length_append ▸ Nat.add_lt_add_left j₂.isLt _⟩,
     Nat.add_lt_add_left hlt _, wordOcc_step_append_right hnodup hw_mem e₁' j₁ hj₁,
     wordOcc_step_append_right hnodup hw_mem e₂' j₂ hj₂⟩⟩
  rintro ⟨i₁, i₂, hlt, hi₁, hi₂⟩
  obtain ⟨j₁, hj₁⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e₁'.index_lt)
  obtain ⟨j₂, hj₂⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e₂'.index_lt)
  have e1 := wordOcc_injective _
    (hi₁.trans (wordOcc_step_append_right hnodup hw_mem e₁' j₁ hj₁).symm)
  have e2 := wordOcc_injective _
    (hi₂.trans (wordOcc_step_append_right hnodup hw_mem e₂' j₂ hj₂).symm)
  exact ⟨j₁, j₂, Nat.lt_of_add_lt_add_left (show w_s.length + j₁.val < w_s.length + j₂.val from by
    simpa only [e1, e2] using Fin.lt_def.mp hlt), hj₁, hj₂⟩

/-- Every minimal occurrence of `t'` has a direct predecessor in the preceding Foata step `s`. -/
private theorem exists_min_pred_of_shiftOcc {s : Step I} {rest : List (Step I)}
    (hfoata : IsFoataNormalForm (s :: rest))
    {e' : Occ ((rest.map Step.toTrace).prod)} (hmin : IsMin e') :
    ∃ e₀ : Occ (s.toTrace * (rest.map Step.toTrace).prod), Occ.Edge e₀ (shiftOcc s e') := by
  cases rest with
  | nil => exact absurd e'.index_lt (by simp)
  | cons s₂ rest' =>
    obtain ⟨hlink, htail⟩ := isFoataNormalForm_cons_cons.mp hfoata
    obtain ⟨a, ha_s, hdep⟩ := hlink e'.letter <|
      (htail.mem_head_iff_of_dvd _).mpr (Occ.isMin_iff_index_zero_and_of_dvd.mp hmin).2
    refine ⟨⟨a, 0, by simp [count_mul, ha_s]⟩, ?_⟩
    obtain ⟨w_s, hnodup, hw_mem, hw_eq⟩ := s.exists_nodup_word
    obtain ⟨w', hw'⟩ := ofList_surjective I ((s₂ :: rest').map Step.toTrace).prod
    have hdep_eq : (s.toTrace * ((s₂ :: rest').map Step.toTrace).prod).depEdge =
        (Trace.ofList I (w_s ++ w')).depEdge := by rw [← hw_eq, ← hw', ofList_append]
    rw [Occ.Edge, hdep_eq, depEdge_ofList]
    obtain ⟨k, hk⟩ := exists_wordOcc_eq (List.count_pos_iff.mpr ((hw_mem a).mpr ha_s))
    obtain ⟨j, hj⟩ := exists_wordOcc_eq (by
      rw [← count_ofList (I := I), hw']
      exact e'.index_lt)
    exact ⟨hdep, ⟨k.val, k.isLt.trans_le (by simp)⟩,
      ⟨w_s.length + j.val, List.length_append ▸ Nat.add_lt_add_left j.isLt _⟩,
      k.isLt.trans_le (Nat.le_add_right _ _), (wordOcc_append_left w_s w' k).trans hk,
      wordOcc_step_append_right hnodup hw_mem e' j hj⟩

/-- Shifting occurrences past the first Foata step increases dependence height by exactly `1`. -/
private theorem depHeight_shiftOcc {s : Step I} {rest : List (Step I)}
    (hfoata : IsFoataNormalForm (s :: rest))
    (e' : Occ ((rest.map Step.toTrace).prod)) :
    depHeight (shiftOcc s e') = depHeight e' + 1 := by
  refine le_antisymm ?_ ?_
  · induction hm : depHeight (shiftOcc s e') generalizing e' with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      cases k with
      | zero => exact Nat.le_add_left _ _
      | succ k' =>
        obtain ⟨e₁, hedge, h1⟩ := exists_depEdge_depHeight_eq hm
        obtain ⟨y, rfl⟩ := exists_shiftOcc_of_not_isMin hfoata fun hmin =>
          Nat.succ_ne_zero _ (h1.symm.trans (depHeight_eq_zero_iff_isMin.mpr hmin))
        have hlt := depHeight_lt_of_lt (Occ.lt_of_edge ((shiftOcc_edge_iff s y e').mp hedge))
        have := ih y h1
        omega
  · induction hk : depHeight e' generalizing e' with
    | zero =>
      obtain ⟨e₀, hedge⟩ := exists_min_pred_of_shiftOcc hfoata (depHeight_eq_zero_iff_isMin.mp hk)
      exact (Nat.zero_le _).trans_lt (depHeight_lt_of_lt (Occ.lt_of_edge hedge))
    | succ k' ih =>
      obtain ⟨y, hedge, hy⟩ := exists_depEdge_depHeight_eq hk
      have hlt := depHeight_lt_of_lt (Occ.lt_of_edge ((shiftOcc_edge_iff s y e').mpr hedge))
      have := ih y hy
      omega

private theorem depHeight_lt_steps_length (steps : List (Step I))
    (hfoata : IsFoataNormalForm steps) (e : Occ ((steps.map Step.toTrace).prod)) :
    depHeight e < steps.length := by
  induction steps with
  | nil => exact absurd e.index_lt (by simp)
  | cons s rest ih =>
    by_cases hmin : IsMin e
    · exact (depHeight_eq_zero_iff_isMin.mpr hmin).symm ▸ Nat.zero_lt_succ _
    · obtain ⟨e', rfl⟩ := exists_shiftOcc_of_not_isMin hfoata hmin
      exact depHeight_shiftOcc hfoata e' ▸ Nat.succ_lt_succ (ih hfoata.tail e')

/-- Transport an occurrence across trace equality without dependent rewriting. -/
private def occCast {t₁ t₂ : Trace I} (h : t₁ = t₂) (e : Occ t₁) : Occ t₂ :=
  ⟨e.letter, e.index, h ▸ e.index_lt⟩

private theorem depHeight_occCast {t₁ t₂ : Trace I} (h : t₁ = t₂) (e : Occ t₁) :
    depHeight (occCast h e) = depHeight e := by
  subst h
  rfl

/-- Every occurrence in a trace has dependence height strictly less than the number of Foata
layers. -/
theorem depHeight_lt_foataLength (t : Trace I) (e : Occ t) :
    depHeight e < t.foataNormalForm.steps.length :=
  depHeight_occCast (toTrace_foataNormalForm t).symm e ▸
    depHeight_lt_steps_length _ t.foataNormalForm.isFoata _

private theorem mem_step_iff_exists_depHeight (steps : List (Step I))
    (hfoata : IsFoataNormalForm steps) (k : Fin steps.length) (a : α) :
    a ∈ steps[k.val].letters ↔
      ∃ e : Occ ((steps.map Step.toTrace).prod), e.letter = a ∧ depHeight e = k.val := by
  induction steps with
  | nil => exact Fin.elim0 k
  | cons s rest ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.getElem_cons_zero]
      refine ⟨fun ha => ⟨⟨a, 0, by simp [ha]⟩, rfl,
          depHeight_eq_zero_iff_isMin.mpr (Occ.isMin_iff_index_zero_and_of_dvd.mpr
            ⟨rfl, (hfoata.mem_head_iff_of_dvd a).mp ha⟩)⟩,
        fun ⟨e, he, h0⟩ => (hfoata.mem_head_iff_of_dvd a).mpr
          (he ▸ (Occ.isMin_iff_index_zero_and_of_dvd.mp (depHeight_eq_zero_iff_isMin.mp h0)).2)⟩
    | succ k' =>
      simp only [Fin.val_succ, List.getElem_cons_succ, ih hfoata.tail k']
      change (∃ e' : Occ ((rest.map Step.toTrace).prod), e'.letter = a ∧ depHeight e' = k'.val) ↔
        ∃ e : Occ (s.toTrace * (rest.map Step.toTrace).prod),
          e.letter = a ∧ depHeight e = k'.val + 1
      refine ⟨fun ⟨e', hl, hh⟩ => ⟨shiftOcc s e', hl, by rw [depHeight_shiftOcc hfoata, hh]⟩,
        fun ⟨e, hl, hh⟩ => ?_⟩
      obtain ⟨e', rfl⟩ := exists_shiftOcc_of_not_isMin hfoata fun hmin =>
        Nat.succ_ne_zero _ (hh.symm.trans (depHeight_eq_zero_iff_isMin.mpr hmin))
      exact ⟨e', hl, Nat.succ.inj ((depHeight_shiftOcc hfoata e').symm.trans hh)⟩

/-- **Layer characterization of the Cartier–Foata normal form** [DiekertMetivier1997]:
for every layer index `k`, a letter `a` belongs to the `k`-th Foata step of `t` if and only if
some occurrence of `a` in `t` has dependence height `k`. -/
theorem mem_foataStep_iff_exists_depHeight (t : Trace I)
    (k : Fin t.foataNormalForm.steps.length) (a : α) :
    a ∈ t.foataNormalForm.steps[k.val].letters ↔
      ∃ e : Occ t, e.letter = a ∧ depHeight e = k.val := by
  have hto : (t.foataNormalForm.steps.map Step.toTrace).prod = t := toTrace_foataNormalForm t
  rw [mem_step_iff_exists_depHeight _ t.foataNormalForm.isFoata k a]
  exact ⟨fun ⟨e, hl, he⟩ => ⟨occCast hto e, hl, (depHeight_occCast hto e).trans he⟩,
    fun ⟨e, hl, he⟩ => ⟨occCast hto.symm e, hl, (depHeight_occCast hto.symm e).trans he⟩⟩

/-- The first Foata layer consists precisely of the letters of minimal elements of the dependence
order. -/
theorem mem_foataStep_zero_iff_exists_isMin (t : Trace I)
    (hk : 0 < t.foataNormalForm.steps.length) (a : α) :
    a ∈ t.foataNormalForm.steps[0].letters ↔ ∃ e : Occ t, e.letter = a ∧ IsMin e := by
  simpa only [depHeight_eq_zero_iff_isMin] using mem_foataStep_iff_exists_depHeight t ⟨0, hk⟩ a

/-- Every height strictly below the number of Foata layers is realized by some occurrence. -/
theorem exists_depHeight_eq_of_lt_foataLength (t : Trace I) {k : ℕ}
    (hk : k < t.foataNormalForm.steps.length) : ∃ e : Occ t, depHeight e = k := by
  obtain ⟨a, ha⟩ := (t.foataNormalForm.steps[k]'hk).nonempty
  obtain ⟨e, _, he⟩ := (mem_foataStep_iff_exists_depHeight t ⟨k, hk⟩ a).mp ha
  exact ⟨e, he⟩

/-- The number of Foata layers equals the height (maximum chain cardinality) of the dependence
poset: every occurrence has height `< n`, and when `n > 0` some occurrence has height `n - 1`. -/
theorem foataLength_eq_iff_depHeight (t : Trace I) (n : ℕ) :
    t.foataNormalForm.steps.length = n ↔
      (∀ e : Occ t, depHeight e < n) ∧ (n = 0 ∨ ∃ e : Occ t, depHeight e + 1 = n) := by
  refine ⟨fun h => h ▸ ⟨depHeight_lt_foataLength t, ?_⟩, fun ⟨hlt, hmax⟩ => le_antisymm ?_ ?_⟩
  · rcases Nat.eq_zero_or_pos t.foataNormalForm.steps.length with h0 | hpos
    · exact Or.inl h0
    · obtain ⟨e, he⟩ := exists_depHeight_eq_of_lt_foataLength t (Nat.sub_lt hpos Nat.one_pos)
      exact Or.inr ⟨e, by omega⟩
  · rcases Nat.eq_zero_or_pos t.foataNormalForm.steps.length with h0 | hpos
    · omega
    · obtain ⟨e, he⟩ := exists_depHeight_eq_of_lt_foataLength t (Nat.sub_lt hpos Nat.one_pos)
      have := hlt e
      omega
  · exact hmax.elim (fun h => h ▸ Nat.zero_le _) fun ⟨e, he⟩ => he ▸ depHeight_lt_foataLength t e

end DependenceLayers

/-! ### Concrete non-vacuity and boundary witnesses -/

private example :
    let I : SimpleGraph (Fin 3) :=
      { Adj := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
        symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩ }
    let s01 : Step I :=
      { letters := {0, 1}
        nonempty := ⟨0, by simp⟩
        indep := by
          intro a ha b hb hne
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hne rfl).elim }
    let s0 : Step I := Step.singleton I 0
    let s1 : Step I := Step.singleton I 1
    let s2 : Step I := Step.singleton I 2
    IsFoataNormalForm [s01, s2, s0] ∧ ¬ IsFoataNormalForm [s0, s1] ∧
      (Trace.ofList I [0, 1, 2, 0]).foataNormalForm.steps = [s01, s2, s0] := by
  intro I s01 s0 s1 s2
  have hvalid : IsFoataNormalForm [s01, s2, s0] := by
    rw [isFoataNormalForm_cons_cons, isFoataNormalForm_cons_cons]
    refine ⟨?_, ?_, isFoataNormalForm_singleton s0⟩
    · intro b hb
      rw [Step.letters_singleton, Finset.mem_singleton] at hb
      subst hb
      exact ⟨0, by simp [s01], by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> omega⟩
    · intro b hb
      rw [Step.letters_singleton, Finset.mem_singleton] at hb
      subst hb
      exact ⟨2, by simp [s2], by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> omega⟩
  have hfail : ¬ IsFoataNormalForm [s0, s1] := by
    rw [isFoataNormalForm_cons_cons]
    rintro ⟨hlink, _⟩
    obtain ⟨a, ha, hdep⟩ := hlink 1 (by simp [s1])
    rw [Step.letters_singleton, Finset.mem_singleton] at ha
    subst ha
    exact hdep (Or.inl ⟨rfl, rfl⟩)
  have hs01 : s01.toTrace = Trace.of I 0 * Trace.of I 1 := by
    rw [Step.toTrace_insert (s₂ := s1) (by decide) rfl, Step.toTrace_singleton]
  have hto : (FoataNormalForm.mk [s01, s2, s0] hvalid).toTrace = Trace.ofList I [0, 1, 2, 0] := by
    simp only [FoataNormalForm.toTrace_mk, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hs01, s2, s0, Step.toTrace_singleton, ofList_cons, ofList_nil,
      mul_assoc]
  exact ⟨hvalid, hfail, by
    simpa only [← hto] using congrArg FoataNormalForm.steps
      (foataNormalForm_toTrace ⟨[s01, s2, s0], hvalid⟩)⟩

end Cslib.Language.Trace
