/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.IID

/-!
# Statistical distance of independent products

Replacing independent coordinates costs at most the sum of their individual distances. The same
bound holds when the coordinates are conditionally independent given a shared public sample:
the sample is drawn once and remains visible on both sides. For `k` independent draws from one
law, replacing the law costs at most `k` times its distance; this is the statistical hop that
replaces approximately sampled values by exactly sampled ones.

## Main results

* `Cslib.Probability.PMF.dist_pi_le_sum`: distance between products is at most the sum of distances.
* `Cslib.Probability.PMF.dist_bind_pair_pi_le_sum`: retain the shared public sample in that bound.
* `Cslib.Probability.PMF.dist_iid_le`: `k` independent draws are at distance at most `k` times the
  distance of one draw.
* `Cslib.Probability.CloseTo.piFin_sum`, `Cslib.Probability.CloseTo.piFin`: `CloseTo` of
  `PMF.piFin` over `Fin k` adds to `∑ j, δ j` (and `k * δ` for uniform `δ`) on arbitrary (possibly
  infinite) types.
* `Cslib.Probability.CloseTo.iid`: `CloseTo` of `PMF.iid` over `k` draws adds to `k * ε` on
  arbitrary (possibly infinite) types.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Replacing one independent coordinate cannot cost more than its own statistical distance. -/
theorem dist_pi_update_le [DecidableEq ι] (p : ∀ i, PMF (α i)) (i : ι)
    (a b : PMF (α i)) :
    dist (pi (Function.update p i a)) (pi (Function.update p i b)) ≤ dist a b := by
  have law (q : PMF (α i)) : pi (Function.update p i q) =
      q.bind (fun value => pi (Function.update p i (PMF.pure value))) := by
    simpa only [Function.update_self, Function.update_idem] using
      (pi_bind_update (Function.update p i q) i).symm
  rw [law a, law b]
  exact dist_bind_le _ _ _

open Classical in
/-- The statistical distance of finite independent products is at most the sum of distances. -/
theorem dist_pi_le_sum [DecidableEq ι] (p q : ∀ i, PMF (α i)) :
    dist (pi p) (pi q) ≤ ∑ i, dist (p i) (q i) := by
  classical
  have bound (s : Finset ι) :
      dist (pi fun j => if j ∈ s then p j else q j) (pi q) ≤ ∑ j ∈ s, dist (p j) (q j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let m := fun j => if j ∈ s then p j else q j
      have h1 : (fun j => if j ∈ insert i s then p j else q j) = Function.update m i (p i) :=
        funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*, m]
      have h2 : Function.update m i (q i) = m :=
        funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*, m]
      have hstep : dist (pi (Function.update m i (p i))) (pi m) ≤ dist (p i) (q i) := by
        have := dist_pi_update_le m i (p i) (q i)
        rwa [h2] at this
      rw [h1, Finset.sum_insert hi]
      exact (dist_triangle _ (pi m) _).trans (add_le_add hstep ih)
  simpa using bound Finset.univ

open Classical in
/-- A common public sample may be retained when replacing conditionally independent coordinates.
There is no requirement that the coordinates be independent after the public sample is hidden. -/
theorem dist_bind_pair_pi_le_sum [DecidableEq ι] {Seed : Type*} [Fintype Seed] (seed : PMF Seed)
    (p q : Seed → ∀ i, PMF (α i)) :
    dist (seed.bind (fun s => (pi (p s)).map (s, ·)))
        (seed.bind (fun s => (pi (q s)).map (s, ·))) ≤
      ∑ i, dist (seed.bind (fun s => (p s i).map (s, ·)))
        (seed.bind (fun s => (q s i).map (s, ·))) := by
  rw [dist_bind_pair]
  refine (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (dist_pi_le_sum _ _) ENNReal.toReal_nonneg).trans_eq ?_
  simp only [Finset.mul_sum, dist_bind_pair]
  exact Finset.sum_comm

/-- **Independent draws.** `k` independent draws from `μ` and from `ν` are at statistical distance
at most `k` times the distance between `μ` and `ν`. -/
theorem dist_iid_le {β : Type*} [Fintype β] (μ ν : PMF β) (k : ℕ) :
    dist (iid μ k) (iid ν k) ≤ k * dist μ ν := by
  classical
  rw [iid_eq_pi, iid_eq_pi]
  simpa using dist_pi_le_sum (fun _ : Fin k => μ) (fun _ => ν)

end Cslib.Probability.PMF

namespace Cslib.Probability

open scoped ENNReal

/-- Statistical closeness of `PMF.piFin` with coordinate-dependent bounds: if each coordinate
`p j` is `δ j`-close to `q j`, then `PMF.piFin p` is `(∑ j, δ j)`-close to `PMF.piFin q`, without
finiteness assumptions on the coordinate types. -/
theorem CloseTo.piFin_sum :
    ∀ {k : ℕ} {α : Fin k → Type*} {p q : ∀ j, PMF (α j)} {δ : Fin k → ℝ≥0∞},
      (∀ j, CloseTo (p j) (q j) (δ j)) → CloseTo (PMF.piFin p) (PMF.piFin q) (∑ j, δ j)
  | 0, _, _, _, _, _ => by
    simpa only [PMF.piFin, Finset.univ_eq_empty, Finset.sum_empty] using CloseTo.refl _
  | _ + 1, _, p, q, _, h => by
    rw [PMF.piFin, PMF.piFin, Fin.sum_univ_succ]
    exact (h 0).bind fun a _ => (CloseTo.piFin_sum fun j => h j.succ).map (Fin.cons a)

/-- Statistical closeness of `PMF.piFin`: if each coordinate `p j` is `δ`-close to `q j`, then
`PMF.piFin p` is `(k * δ)`-close to `PMF.piFin q`, without finiteness assumptions on `α`. -/
theorem CloseTo.piFin {α : Type} {k : ℕ} {p q : Fin k → PMF α} {δ : ℝ≥0∞}
    (h : ∀ j, CloseTo (p j) (q j) δ) : CloseTo (PMF.piFin p) (PMF.piFin q) (k * δ) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    CloseTo.piFin_sum (δ := fun _ => δ) h

/-- `k` independent draws from `ε`-close distributions are `(k * ε)`-close, without finiteness
assumptions on the sample space. -/
theorem CloseTo.iid {α : Type} {μ ν : PMF α} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) (k : ℕ) :
    CloseTo (PMF.iid μ k) (PMF.iid ν k) (k * ε) := by
  rw [← PMF.piFin_const, ← PMF.piFin_const]
  exact CloseTo.piFin fun _ => h

end Cslib.Probability
