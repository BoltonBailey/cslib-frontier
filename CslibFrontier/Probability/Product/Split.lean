/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Reindex

/-!
# Splitting the coordinates of a finite product

Split the coordinates of an independent product by a predicate `P`, along Mathlib's
`Equiv.piEquivPiSubtypeProd`. The coordinates satisfying `P` and the remaining coordinates form two
independent products. In particular, the restriction of an independent product to some of its
coordinates, or its composition with an injection of index types, is again an independent product.
An independent product over a sum of index types splits the same way into its two summands, and
an independent product indexed by `Fin (count + 1)` splits into its first `count` coordinates and
its last one.
Conditioning a uniform tuple on the value of one coordinate splits that coordinate off: it becomes
constant, and the other coordinates stay uniform.

## Main results

* `Cslib.Probability.PMF.pi_map_piEquivPiSubtypeProd`,
  `Cslib.Probability.PMF.pi_eq_bind_map_piEquivPiSubtypeProd_symm`: the two parts of a split
  product are independent products, and recombining them recovers the product.
* `Cslib.Probability.PMF.pi_map_restrict`, `Cslib.Probability.PMF.pi_map_comp_injective`:
  restricting an independent product, or reading it along an injection, gives the independent
  product of the selected factors.
* `Cslib.Probability.PMF.pi_eq_bind_map_resample_injOn`: resampling a subset of coordinates along a
  map injective on that subset preserves an i.i.d. product law.
* `Cslib.Probability.PMF.pi_map_sumPiEquivProdPi`, `Cslib.Probability.PMF.bind_pi_sum`: an
  independent product over `ι ⊕ κ` is a pair of independent products over `ι` and `κ`.
* `Cslib.Probability.PMF.pi_fin_succ_last_dep`, `Cslib.Probability.PMF.sum_pi_fin_succ_last_mul`:
  an independent product indexed by `Fin (count + 1)` draws its first `count` coordinates and then
  its last one, and an average under it averages over the last coordinate first.
* `Cslib.Probability.PMF.conditionalSnd_pi_eval`: conditioning an independent tuple on one
  supported coordinate fixes that coordinate and preserves the other factors.
* `Cslib.Probability.PMF.filter_uniformOfFintype_eval_eq`: conditioning a uniform tuple on one
  coordinate sets that coordinate.
* `Cslib.Probability.PMF.uniformOfFintype_map_comp_dep`: a uniform dependent function read
  through an injection is uniform.
-/

public section

namespace Cslib.Probability.PMF

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]

/-- Splitting the coordinates of an independent product by a predicate `P` gives two independent
products: one over the coordinates satisfying `P`, one over the rest. -/
theorem pi_map_piEquivPiSubtypeProd (P : ι → Prop) [DecidablePred P] (p : ∀ i, PMF (α i)) :
    (pi p).map (Equiv.piEquivPiSubtypeProd P α) =
      (pi fun i : {i // P i} => p i).bind fun a =>
        (pi fun i : {i // ¬P i} => p i).map (a, ·) := by
  ext ⟨a, b⟩
  rw [map_equiv_apply, bind_map_prodMk_apply, pi_apply, pi_apply, pi_apply,
    ← Fintype.prod_subtype_mul_prod_subtype P]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Recombining independent products over `{i // P i}` and `{i // ¬P i}` recovers the full
product. -/
theorem pi_eq_bind_map_piEquivPiSubtypeProd_symm (P : ι → Prop) [DecidablePred P]
    (p : ∀ i, PMF (α i)) :
    pi p =
      (pi fun i : {i // P i} => p i).bind fun a =>
        (pi fun i : {i // ¬P i} => p i).map fun b =>
          (Equiv.piEquivPiSubtypeProd P α).symm (a, b) := by
  have h := congrArg (PMF.map (Equiv.piEquivPiSubtypeProd P α).symm)
    (pi_map_piEquivPiSubtypeProd P p)
  rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id, PMF.map_bind] at h
  rw [h]
  congr 1 with a : 1
  rw [PMF.map_comp]
  rfl

/-- Restricting an independent product to the coordinates satisfying `P` gives the independent
product of those coordinates. -/
theorem pi_map_restrict (P : ι → Prop) [DecidablePred P] (p : ∀ i, PMF (α i)) :
    (pi p).map (fun a (i : {i // P i}) => a i) = pi fun i : {i // P i} => p i := by
  have h := congrArg (PMF.map Prod.fst) (pi_map_piEquivPiSubtypeProd P p)
  rw [PMF.map_comp, PMF.map_bind] at h
  have hc (a : ∀ i : {i // P i}, α i) :
      ((pi fun i : {i // ¬P i} => p i).map (a, ·)).map Prod.fst = PMF.pure a := by
    rw [PMF.map_comp]
    exact PMF.map_const _ a
  simp only [hc, PMF.bind_pure] at h
  exact h

/-- Reading an independent product along an equivalence `e` onto the coordinates satisfying `P`
gives the independent product of the factors along `e`. -/
theorem pi_map_comp_subtypeEquiv {κ : Type*} [Fintype κ] (P : ι → Prop) (p : ∀ i, PMF (α i))
    (e : κ ≃ {i // P i}) :
    (pi p).map (fun a k => a (e k)) = pi fun k => p (e k) := by
  classical
  have h := pi_map_piCongrLeft_symm (fun i : {i // P i} => p i) e
  rw [← pi_map_restrict P, PMF.map_comp] at h
  exact h

/-- Reading an independent product along an injection `e` of index types gives the independent
product of the factors along `e`: the coordinates `a (e k)` are independent with laws `p (e k)`. -/
theorem pi_map_comp_injective {κ : Type*} [Fintype κ] (p : ∀ i, PMF (α i)) {e : κ → ι}
    (he : Function.Injective e) :
    (pi p).map (fun a k => a (e k)) = pi fun k => p (e k) :=
  pi_map_comp_subtypeEquiv (· ∈ Set.range e) p (Equiv.ofInjective e he)

/-- Resampling any subset of coordinates selected by `p` along a map `inv : ι → κ` that is
injective on `{x | p x}` preserves an i.i.d. product law. -/
theorem pi_eq_bind_map_resample_injOn {κ : Type*} [Fintype κ] {γ : Type*} [Finite γ]
    (μ : PMF γ) (p : ι → Prop) [DecidablePred p] (inv : ι → κ) (hinv : Set.InjOn inv {x | p x}) :
    pi (fun _ : ι => μ) =
      (pi fun _ : ι => μ).bind fun f =>
        (pi fun _ : κ => μ).map fun g x => if p x then g (inv x) else f x := by
  have hinj : Function.Injective fun x : {x // p x} => inv x.val := fun a b h =>
    Subtype.ext (hinv a.property b.property h)
  calc pi (fun _ : ι => μ)
      = (pi fun _ : {i // p i} => μ).bind fun a =>
          (pi fun _ : {i // ¬p i} => μ).map fun b =>
            (Equiv.piEquivPiSubtypeProd p fun _ => γ).symm (a, b) :=
        pi_eq_bind_map_piEquivPiSubtypeProd_symm p _
    _ = (pi fun _ : {i // ¬p i} => μ).bind fun b =>
          (pi fun _ : {i // p i} => μ).map fun a =>
            (Equiv.piEquivPiSubtypeProd p fun _ => γ).symm (a, b) := by
        simp only [PMF.map]
        exact PMF.bind_comm _ _ _
    _ = ((pi fun _ : ι => μ).map fun f (i : {i // ¬p i}) => f i).bind fun b =>
          ((pi fun _ : κ => μ).map fun g (i : {i // p i}) => g (inv i.val)).map fun a =>
            (Equiv.piEquivPiSubtypeProd p fun _ => γ).symm (a, b) := by
        rw [pi_map_restrict (fun i => ¬p i), pi_map_comp_injective (fun _ : κ => μ) hinj]
    _ = _ := by
        rw [PMF.bind_map]
        congr 1 with f : 1
        dsimp only [Function.comp_def]
        rw [PMF.map_comp]
        congr 1 with g : 1

section Sum

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {β : ι ⊕ κ → Type*} [∀ i, Finite (β i)]

/-- An independent product over `ι ⊕ κ` splits, along Mathlib's `Equiv.sumPiEquivProdPi`, into
independent products over `ι` and over `κ`. -/
theorem pi_map_sumPiEquivProdPi (p : ∀ i, PMF (β i)) :
    (pi p).map (Equiv.sumPiEquivProdPi β) =
      (pi fun i => p (.inl i)).bind fun a => (pi fun j => p (.inr j)).map (a, ·) := by
  ext ⟨a, b⟩
  rw [map_equiv_apply, bind_map_prodMk_apply, pi_apply, pi_apply, pi_apply,
    Fintype.prod_sum_type]
  rfl

/-- An experiment reading the two halves of an independent product over `ι ⊕ κ` samples each half
independently. -/
theorem bind_pi_sum {γ : Type*} (p : ∀ i, PMF (β i))
    (F : (∀ i, β (.inl i)) → (∀ j, β (.inr j)) → PMF γ) :
    (pi p).bind (fun f => F (fun i => f (.inl i)) fun j => f (.inr j)) =
      (pi fun i => p (.inl i)).bind fun a => (pi fun j => p (.inr j)).bind fun b => F a b := by
  have h := congrArg (fun q => q.bind fun ab => F ab.1 ab.2) (pi_map_sumPiEquivProdPi p)
  simp only [PMF.bind_bind, PMF.map, PMF.pure_bind, Function.comp_def] at h
  exact h

end Sum

/-- Split a heterogeneous independent finite sequence into its first `count` draws and its last
draw, glued by `Fin.snoc`. The first-coordinate form is `pi_fin_succ_dep`. -/
theorem pi_fin_succ_last_dep {count : ℕ} {δ : Fin (count + 1) → Type*} [∀ i, Finite (δ i)]
    (p : ∀ i, PMF (δ i)) :
    pi p =
      (pi fun i : Fin count => p i.castSucc).bind fun init =>
        (p (Fin.last count)).map (Fin.snoc init) := by
  ext outcome
  rw [pi_apply, Fin.prod_univ_castSucc,
    bind_map_apply_eq_of_unique _ (a₀ := Fin.init outcome) (b₀ := outcome (Fin.last count))
      (Fin.snoc_init_self outcome)]
  · simp [pi_apply, Fin.init]
  · intro init _ w _ hsnoc
    exact ⟨by simpa [Fin.init_snoc] using congrArg Fin.init hsnoc,
      by simpa [Fin.snoc_last] using congrArg (· (Fin.last count)) hsnoc⟩

/-- The average of a score under an independent product indexed by `Fin (count + 1)` averages
over the last coordinate first, for each value of the first `count` coordinates. -/
theorem sum_pi_fin_succ_last_mul {count : ℕ} {δ : Fin (count + 1) → Type*}
    [∀ i, Fintype (δ i)] (p : ∀ i, PMF (δ i)) (score : (∀ i, δ i) → ℝ) :
    ∑ x, (pi p x).toReal * score x =
      ∑ init, (pi (fun i : Fin count => p i.castSucc) init).toReal *
        ∑ last, (p (Fin.last count) last).toReal * score (Fin.snoc init last) := by
  rw [pi_fin_succ_last_dep, sum_bind_mul]
  simp_rw [sum_map_mul]

/-- Conditioning an independent tuple on a supported coordinate fixes that coordinate
and preserves the other factors. -/
theorem conditionalSnd_pi_eval [DecidableEq ι] (p : ∀ i, PMF (α i)) (i : ι)
    (u : α i) (hu : u ∈ (p i).support) :
    conditionalSnd ((pi p).map fun y => (y i, y)) u =
      pi (Function.update p i (PMF.pure u)) := by
  rw [← pi_bind_update_pair p i, conditionalSnd_bind_pair _ _ _ hu]

/-- Conditioning a uniform tuple on the value `c` of its coordinate `j` sets that coordinate to `c`
and keeps the other coordinates uniform. -/
theorem filter_uniformOfFintype_eval_eq [DecidableEq ι] {γ : Type*} [Fintype γ] [Nonempty γ]
    (j : ι) (c : γ) (h : ∃ d ∈ {d : ι → γ | d j = c}, d ∈ (uniformOfFintype (ι → γ)).support) :
    (uniformOfFintype (ι → γ)).filter {d | d j = c} h =
      (uniformOfFintype (ι → γ)).map (Function.update · j c) := by
  set U := uniformOfFintype (ι → γ)
  -- Draw the value of coordinate `j` first, then the tuple with that value at `j`.
  have hpair : U.map (fun d => (d j, d)) =
      (uniformOfFintype γ).bind fun c' => (U.map (Function.update · j c')).map (c', ·) := by
    rw [← PMF.bind_pure_comp, bind_uniformOfFintype_update j]
    simp only [Function.comp_apply, Function.update_self, PMF.map_comp, Function.comp_def]
    rfl
  have hc : ∃ a ∈ ({c} : Set γ), a ∈ (uniformOfFintype γ).support :=
    ⟨c, rfl, mem_support_uniformOfFintype c⟩
  have hpure : (uniformOfFintype γ).filter {c} hc = PMF.pure c := by
    have hm := map_eq_pure_iff (p := (uniformOfFintype γ).filter {c} hc) (f := id) (b := c)
    rw [PMF.map_id] at hm
    exact hm.mpr fun a ha => (PMF.mem_support_filter_iff hc |>.mp ha).1
  obtain ⟨d, hd, hdU⟩ := h
  have hw : ∃ z ∈ Prod.fst ⁻¹' ({c} : Set γ), z ∈ (U.map fun d => (d j, d)).support :=
    ⟨(d j, d), hd, (PMF.mem_support_map_iff _ _ _).mpr ⟨d, hdU, rfl⟩⟩
  have hw' := hpair ▸ hw
  have hcongr : ∀ (p q : PMF (γ × (ι → γ))) (_ : p = q) hp hq,
      p.filter (Prod.fst ⁻¹' {c}) hp = q.filter (Prod.fst ⁻¹' {c}) hq := by
    rintro p q rfl hp hq
    rfl
  have hfilter := (filter_map U (fun d => (d j, d)) _ hw ⟨d, hd, hdU⟩).symm.trans
    ((hcongr _ _ hpair hw hw').trans (filter_bind_pair _ _ _ hw' hc))
  rw [hpure, PMF.pure_bind] at hfilter
  have h2 := congrArg (PMF.map Prod.snd) hfilter
  simp only [PMF.map_comp, Function.comp_def] at h2
  exact (PMF.map_id _).symm.trans h2

/-- A uniform dependent function read through an injection `g` of index types is uniform. -/
theorem uniformOfFintype_map_comp_dep {S Q : Type*} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] {R : Q → Type*} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {g : S → Q}
    (hg : Function.Injective g) :
    (uniformOfFintype (∀ q, R q)).map (fun f s => f (g s)) = uniformOfFintype (∀ s, R (g s)) := by
  rw [← pi_uniformOfFintype, pi_map_comp_injective _ hg, pi_uniformOfFintype]

end Cslib.Probability.PMF
