/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import CslibFrontier.Probability.PMF.Bool

/-!
# Independent draws from a distribution

`Cslib.Probability.PMF.iid μ k` draws `k` independent samples from `μ`, one coordinate at a time.
A tuple has the product of the masses of its coordinates (`iid_apply`), as for the product
`Cslib.Probability.PMF.pi`, but unlike `pi` it needs no finiteness of the sample space, so it
applies to distributions on infinite types such as the public-coin protocols of communication
complexity. Applying a function to each sample gives independent samples of the image
(`iid_map`), and on finite types the draws form the product distribution (`iid_eq_pi`), so
independent draws of `μ.bind K` are independent draws of `μ` passed through `K` coordinatewise
(`iid_bind`). More generally, `Cslib.Probability.PMF.piFin p` draws each coordinate `i : Fin k`
independently from its own distribution `p i`, again on arbitrary types; `iid μ k` is the constant
family (`piFin_const`).

The *majority tail bound* (`iid_card_ge_le`): among `2 r` independent bits, each `true` with
probability `q ≤ ε ≤ 1 / 2`, at least `r` are `true` with probability at most
`(4 ε (1 - ε)) ^ r`. Each outcome with `t ≥ r` true bits has probability
`q ^ t (1 - q) ^ (2 r - t) ≤ (q (1 - q)) ^ r`, and there are at most `4 ^ r` outcomes. The counting
form `Cslib.card_filter_card_filter_le_le` (majority votes over a uniform sample space) and the
Chernoff bounds `Cslib.Probability.PMF.pi_sum_ge_le_exp` (for finite products) give related tail
bounds.

## Main definitions

* `Cslib.Probability.PMF.iid`: independent draws from a distribution.
* `Cslib.Probability.PMF.piFin`: independent draws from a `Fin k`-indexed family of distributions.

## Main results

* `Cslib.Probability.PMF.iid_apply`, `Cslib.Probability.PMF.mem_support_iid_iff`: masses and
  support.
* `Cslib.Probability.PMF.piFin_apply`, `Cslib.Probability.PMF.mem_support_piFin_iff`,
  `Cslib.Probability.PMF.piFin_const`, `Cslib.Probability.PMF.piFin_map`,
  `Cslib.Probability.PMF.piFin_map_eval`: masses, support, constant families, coordinatewise maps,
  and marginals of `piFin`.
* `Cslib.Probability.PMF.piFin_bind`, `Cslib.Probability.PMF.piFin_pair`: coordinatewise kernels
  and pairing of `piFin`.
* `Cslib.Probability.PMF.piFin_eq_pi`: on finite types, `piFin` coincides with `PMF.pi`.
* `Cslib.Probability.PMF.iid_map`, `Cslib.Probability.PMF.iid_bind_update`,
  `Cslib.Probability.PMF.iid_eq_pi`, `Cslib.Probability.PMF.iid_uniformOfFintype`: images,
  coordinate resampling, finite products, and uniform tuples.
* `Cslib.Probability.PMF.bind_uniformOfFintype_fin_three`,
  `Cslib.Probability.PMF.bind_uniformOfFintype_fin_four`: a uniform triple or quadruple is three
  or four independent uniform draws.
* `Cslib.Probability.PMF.iid_bind`: independent draws through a randomized map.
* `Cslib.Probability.PMF.iid_card_ge_le`: the majority tail bound.

## References

* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

@[expose] public section

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- `k` independent draws from `μ`, as a tuple: draw the first coordinate, then the others. -/
noncomputable def iid (μ : PMF α) : (k : ℕ) → PMF (Fin k → α)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => do
      let a ← μ
      (iid μ k).map (Fin.cons a)

/-- Independent draws from a `Fin k`-indexed family of distributions, as a dependent tuple:
draw the first coordinate, then the others. -/
noncomputable def piFin : {k : ℕ} → {α : Fin k → Type*} →
    ((i : Fin k) → PMF (α i)) → PMF ((i : Fin k) → α i)
  | 0, _, _ => PMF.pure (fun i => i.elim0)
  | _ + 1, _, p => (p 0).bind fun a => (piFin fun j => p j.succ).map (Fin.cons a)

/-- Independent draws from a constant family are `iid`. -/
theorem piFin_const (μ : PMF α) : ∀ k : ℕ, piFin (fun _ : Fin k => μ) = iid μ k
  | 0 => rfl
  | k + 1 => congrArg (μ.bind ·) (funext fun _ => congrArg (PMF.map _) (piFin_const μ k))

/-- A tuple of independent draws has the product of the masses of its coordinates. -/
@[simp] theorem piFin_apply :
    ∀ {k : ℕ} (p : Fin k → PMF α) (v : Fin k → α), piFin p v = ∏ i, p i (v i)
  | 0, _, v => by simp [piFin, Subsingleton.elim v Fin.elim0]
  | _ + 1, p, v => by
    rw [piFin, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (v 0) fun a ha => by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun w =>
        ite_eq_right fun h => (ha.symm (by rw [h, Fin.cons_zero])).elim, mul_zero]]
    rw [PMF.map_apply, tsum_eq_single (Fin.tail v) fun w hw =>
      ite_eq_right fun h => (hw.symm (by rw [h, Fin.tail_cons])).elim, piFin_apply]
    simp [Fin.cons_self_tail, Fin.tail]

/-- A tuple belongs to the support of `piFin p` exactly when each coordinate belongs to the support
of `p j`. -/
theorem mem_support_piFin_iff {k : ℕ} (p : Fin k → PMF α) (v : Fin k → α) :
    v ∈ (piFin p).support ↔ ∀ j, v j ∈ (p j).support := by
  simp [PMF.mem_support_iff, Finset.prod_ne_zero_iff]

/-- Applying coordinatewise functions to independent draws from a family gives independent draws of
the images. -/
theorem piFin_map :
    ∀ {k : ℕ} (p : Fin k → PMF α) (g : Fin k → α → β),
      (piFin fun j => (p j).map (g j)) = (piFin p).map (fun v j => g j (v j))
  | 0, _, _ => by simpa only [piFin, PMF.pure_map] using congrArg PMF.pure (Subsingleton.elim _ _)
  | _ + 1, p, g => by
    simp only [piFin, PMF.map_bind, PMF.bind_map, piFin_map (fun j => p j.succ),
      PMF.map_comp, Function.comp_def]
    exact congrArg (p 0).bind (funext fun a =>
      congrArg (PMF.map · _) (funext fun v => funext (Fin.cases rfl fun _ => rfl)))

/-- Each coordinate of independent draws from a family is distributed as its own law. -/
theorem piFin_map_eval :
    ∀ {k : ℕ} {α : Fin k → Type*} (p : ∀ i, PMF (α i)) (j : Fin k),
      (piFin p).map (fun v => v j) = p j
  | 0, _, _, j => j.elim0
  | _ + 1, _, p, j => by
    cases j using Fin.cases with
    | zero => simp [piFin, PMF.map, PMF.bind_bind, Function.comp_def]
    | succ j' => simp [piFin, PMF.map_bind, PMF.map_comp, Function.comp_def,
        piFin_map_eval (fun i => p i.succ) j']

/-- Passing independent draws through coordinatewise kernels gives independent draws of the
bound distributions. -/
theorem piFin_bind :
    ∀ {k : ℕ} (p : Fin k → PMF α) (K : Fin k → α → PMF β),
      (piFin p).bind (fun x => piFin fun j => K j (x j)) = piFin fun j => (p j).bind (K j)
  | 0, _, _ => by simp [piFin]
  | _ + 1, p, K => by
    simp only [piFin, PMF.bind_bind, PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    congr 1 with a₀
    rw [PMF.bind_comm]
    simp only [← PMF.map_bind, piFin_bind (fun j => p j.succ)]

/-- Independent draws from two families, paired, are the coordinatewise pairs of independent
draws from the paired family. -/
theorem piFin_pair :
    ∀ {k : ℕ} (p q : Fin k → PMF α),
      (piFin p).bind (fun y₁ => (piFin q).map fun y₂ => (y₁, y₂)) =
        (piFin fun j => (p j).bind fun a => (q j).map fun b => (a, b)).map
          (fun v => (fun j => (v j).1, fun j => (v j).2)) := by
  intro _ p q
  simp only [← piFin_bind, piFin_map, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- A tuple of independent draws has the product of the masses of its coordinates. -/
@[simp] theorem iid_apply (μ : PMF α) {k : ℕ} (v : Fin k → α) : iid μ k v = ∏ i, μ (v i) := by
  rw [← piFin_const, piFin_apply]

/-- A tuple can be drawn exactly when each of its coordinates can. -/
theorem mem_support_iid_iff (μ : PMF α) {k : ℕ} (v : Fin k → α) :
    v ∈ (iid μ k).support ↔ ∀ i, v i ∈ μ.support := by
  rw [← piFin_const, mem_support_piFin_iff]

/-- Applying a function to each coordinate of independent draws gives independent draws of the
image. -/
theorem iid_map (μ : PMF α) (g : α → β) (k : ℕ) :
    iid (μ.map g) k = (iid μ k).map (fun v i => g (v i)) := by
  rw [← piFin_const, ← piFin_const, piFin_map]

/-- Resampling one coordinate of independent draws leaves the joint distribution `iid μ k`
unchanged. -/
theorem iid_bind_update (μ : PMF α) {k : ℕ} (j : Fin k) :
    ((iid μ k).bind fun v => μ.bind fun y => PMF.pure (Function.update v j y)) = iid μ k := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [iid, monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.update_cons_zero, PMF.bind_const]
      rw [PMF.bind_comm]
      rfl
    | succ j' =>
      congr 1 with a
      conv_rhs => rw [← ih j']
      simp only [PMF.map_bind, PMF.pure_map, Fin.cons_update]

/-- On a finite type, independent draws from a family `μ` form the product distribution
`pi μ`. -/
theorem piFin_eq_pi [Finite α] {k : ℕ} (μ : Fin k → PMF α) : piFin μ = pi μ :=
  PMF.ext fun _ => piFin_apply _ _

/-- On a finite type, independent draws form the product distribution `pi`. -/
theorem iid_eq_pi [Finite α] (μ : PMF α) (k : ℕ) : iid μ k = pi (fun _ : Fin k => μ) :=
  (piFin_const μ k).symm.trans (piFin_eq_pi _)

/-- On finite types, independent draws of `μ.bind K` are independent draws of `μ` with `K` applied
independently to each coordinate. -/
theorem iid_bind [Finite α] [Finite β] (μ : PMF α) (K : α → PMF β) (k : ℕ) :
    iid (μ.bind K) k = (iid μ k).bind fun x => pi fun i => K (x i) := by
  rw [iid_eq_pi, iid_eq_pi, pi_bind]

/-- Independent uniform draws on a nonempty finite type form the uniform distribution on tuples. -/
theorem iid_uniformOfFintype [Fintype α] [Nonempty α] (k : ℕ) :
    iid (PMF.uniformOfFintype α) k = PMF.uniformOfFintype (Fin k → α) := by
  rw [iid_eq_pi, pi_uniformOfFintype]

/-- Three independent uniform draws are the coordinates of a uniform triple. -/
theorem bind_uniformOfFintype_fin_three {X β : Type} [Fintype X] [Nonempty X]
    (F : X → X → X → PMF β) :
    (PMF.uniformOfFintype (Fin 3 → X)).bind (fun f => F (f 0) (f 1) (f 2)) =
      (PMF.uniformOfFintype X).bind fun a => (PMF.uniformOfFintype X).bind fun b =>
        (PMF.uniformOfFintype X).bind fun c => F a b c := by
  simp only [← iid_uniformOfFintype, iid, monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map,
    PMF.pure_bind, Function.comp_def]
  rfl

/-- Four independent uniform draws are the coordinates of a uniform quadruple. -/
theorem bind_uniformOfFintype_fin_four {X β : Type} [Fintype X] [Nonempty X]
    (F : X → X → X → X → PMF β) :
    (PMF.uniformOfFintype (Fin 4 → X)).bind (fun f => F (f 0) (f 1) (f 2) (f 3)) =
      (PMF.uniformOfFintype X).bind fun a => (PMF.uniformOfFintype X).bind fun b =>
        (PMF.uniformOfFintype X).bind fun c => (PMF.uniformOfFintype X).bind fun d =>
          F a b c d := by
  simp only [← iid_uniformOfFintype, iid, monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map,
    PMF.pure_bind, Function.comp_def]
  rfl

/-- **The majority tail bound**: among `2 r` independent bits that are each `true` with
probability at most `ε ≤ 1 / 2`, at least `r` are `true` with probability at most
`(4 ε (1 - ε)) ^ r`. -/
theorem iid_card_ge_le {q : PMF Bool} {ε : ℝ}
    (hq : (q true).toReal ≤ ε) (hε : ε ≤ 1 / 2) (r : ℕ) :
    ((iid q (2 * r)).toOuterMeasure {v | r ≤ (Finset.univ.filter fun i => v i = true).card}).toReal
      ≤ (4 * ε * (1 - ε)) ^ r := by
  set a := (q true).toReal
  set b := (q false).toReal
  have hab : a + b = 1 := toReal_true_add_toReal_false q
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hab' : a ≤ b := by linarith
  rw [toOuterMeasure_apply_toReal]
  calc _ ≤ ∑ _v : Fin (2 * r) → Bool, (a * b) ^ r := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with hv
        · set t := (Finset.univ.filter fun i => v i = true).card
          set u := (Finset.univ.filter fun i => ¬v i = true).card
          have hv : r ≤ t := hv
          have htu : t + u = 2 * r := by
            simpa only [Finset.card_univ, Fintype.card_fin] using
              Finset.card_filter_add_card_filter_not (s := Finset.univ) (v · = true)
          rw [iid_apply, ENNReal.toReal_prod,
            show ∏ i, (q (v i)).toReal = a ^ t * b ^ u by
              rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_ite]
              exact Finset.prod_congr rfl fun i _ => by cases v i <;> rfl,
            show t = r + (r - u) by omega, pow_add, mul_assoc, mul_pow]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab' _) (by positivity)).trans_eq
              (by rw [← pow_add, Nat.sub_add_cancel (by omega)])) (by positivity)
        · positivity
    _ = (4 * (a * b)) ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_pow, pow_mul]
        norm_num [mul_pow]
    _ ≤ (4 * ε * (1 - ε)) ^ r := pow_le_pow_left₀ (by positivity) (by nlinarith) r

end Cslib.Probability.PMF
