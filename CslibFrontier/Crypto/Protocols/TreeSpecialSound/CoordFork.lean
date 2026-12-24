/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Extractor
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.ExpectedRuns
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Probability
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate-Wise `O(r²)` Star Forking (`fiberScan` and `coordStarFork`)

Original explicit-constant probabilistic without-replacement coordinate-wise extraction primitives
extending `CslibFrontier.Crypto.Protocols.TreeSpecialSound.Extractor`, motivated by the
coordinate-wise special-soundness extractor of [BeullensSeiler2023] (locator not verified) and the
single-round without-replacement sampling game of [AFK2022] (*J. Cryptol.* 36:36 (2023)
open-access extended version, Section 2.7, printed/PDF pp. 15-16, Lemma 1 on p. 15, and Section 3,
printed/PDF pp. 16-21, Figure 2 and Lemma 2 on pp. 17-19; no theorem is directly transcribed).

Given a randomized cost-tracking sub-extractor `sub : (Fin r → C) → PMF (Option α × ℕ)`,
`coordStarFork` outputs a 2-level `CoordStar C r α` (storing `1 + 2 * r + r * (r - 1) / 2` points
rather than a `3 ^ r` tree) with:

* success probability at least `(𝔼 c, extSuccProb (sub c)) - 3 * r / |C|` (with no cost-cap
  hypothesis, via `scanChallenges_map_fst_congr`), and
* expected run count at most `(1 + 2 * r) * (1 + r) * (𝔼 c, extExpCost (sub c))` whenever `sub`
  has a hard worst-case cost cap `M`.

As an immediate corollary, `exists_coordStar_of_density` shows that any subset `S ⊆ C^r` of density
strictly above `3 * r / |C|` contains a `CoordStar`. An inline private example at the end of the
file checks `C = Fin 7`, `r = 2`, `S = Finset.univ.erase 0` (`|S| = 48`, density `48 / 49 > 6 / 7`).

## Scope

* **Cost-cap hypothesis on expected-cost bounds:** `fiberScan_cost_avg_le` and
  `coordStarFork_expCost_le` require a hard support cap `M` on `sub`'s cost counter so that
  `scanChallenges_map_eq_detScan` can project onto the finite summary type `Bool × Fin (M + 1)`.
  Success-probability bounds (`fiberScan_fail_avg_le`, `le_coordStarFork_prob`) drop `M` by
  zeroing out the cost component via `scanChallenges_map_fst_congr`.
* **No protocol-specific algebra:** this module is purely combinatorial/probabilistic over an
  arbitrary finite challenge type `C`; algebraic extraction (e.g., LaBRADOR folding, random linear
  combination bounds, and binding-fork reduction) lives in downstream protocol modules.
* **Source correspondence:** original explicit-constant constructions and bounds motivated by
  [BeullensSeiler2023] (locator not verified, so exact constant correspondence with
  [BeullensSeiler2023] is not claimed) and the single-round without-replacement sampling game of
  [AFK2022] (*J. Cryptol.* 36:36 (2023) open-access extended version, Section 2.7, printed/PDF
  pp. 15-16, Lemma 1 on p. 15, and Section 3, printed/PDF pp. 16-21, Figure 2 and Lemma 2 on
  pp. 17-19).

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.extSuccProb`, `extExpCostE`, `extExpCost`: success
  probability and (`ℝ≥0∞` / `ℝ`) expected cost of a `PMF (Option α × ℕ)` extractor.
* `Cslib.Crypto.Protocols.TreeSpecialSound.ScanResult`, `fiberScan`: single-fiber
  without-replacement scan over `C \ {x₀}` using `TailPerm` and `scanChallenges`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.sequenceFinSum`, `sequenceUpperTriSum`: sequence a
  `Fin k`-family or strictly upper-triangular `(i < j)` family of fallible `α ⊕ E` results,
  stopping at the first `.inr` error (opaque behind `sequenceFinSum_sound` /
  `sequenceUpperTriSum_sound`).
* `Cslib.Crypto.Protocols.TreeSpecialSound.CoordStar`, `CoordStar.All`, `CoordStar.mapOrBreak`:
  2-level coordinate-wise challenge star, its pointwise validity predicate, and fallible pointwise
  map (opaque behind `CoordStar.mapOrBreak_sound`).
* `Cslib.Crypto.Protocols.TreeSpecialSound.coordStarFork`: composed `O(r²)` coordinate-wise star
  extractor.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.fiberScan_sound`, `fiberScan_cost_le`,
  `fiberScan_fail_avg_le`, `fiberScan_cost_avg_le`: soundness, worst-case cost, average failure
  probability (`≤ need / |C|`), and average conditional tail cost (`≤ need * 𝔼 extExpCost`).
* `Cslib.Crypto.Protocols.TreeSpecialSound.coordStarFork_sound`, `coordStarFork_cost_le`,
  `le_coordStarFork_prob`, `coordStarFork_expCost_le`: soundness, worst-case cost, success
  probability (`≥ 𝔼 extSuccProb - 3 * r / |C|`), and expected cost
  (`≤ (1 + 2 * r) * (1 + r) * 𝔼 extExpCost`).
* `Cslib.Crypto.Protocols.TreeSpecialSound.sequenceFinSum_sound`, `sequenceUpperTriSum_sound`,
  `CoordStar.mapOrBreak_sound`: soundness of fallible sequencing and `CoordStar.mapOrBreak`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.exists_coordStar_of_density`: density threshold
  `> 3 * r / |C|` implies existence of a `CoordStar` inside `S`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [T. Attema, S. Fehr, and M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 2.7 (negative hypergeometric distribution, printed/PDF pp. 15-16;
  Lemma 1 on p. 15) and Section 3 (abstract without-replacement sampling game, printed/PDF
  pp. 16-21; Figure 2 and Lemma 2 on pp. 17-19).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. Extractor success probability and expected cost -/

/-- Success probability `Pr[out.1.isSome = true]` of a cost-tracking extractor `PMF`. -/
@[expose] noncomputable def extSuccProb {α : Type*} (p : PMF (Option α × ℕ)) : ℝ :=
  ((p.map fun r => r.1.isSome) true).toReal

/-- `ℝ≥0∞`-valued expected run count `𝔼[out.2]` of a cost-tracking extractor `PMF`. -/
@[expose] noncomputable def extExpCostE {α : Type*} (p : PMF (Option α × ℕ)) : ℝ≥0∞ :=
  ∑' r, p r * (r.2 : ℝ≥0∞)

/-- Real-valued expected run count `𝔼[out.2]` of a cost-tracking extractor `PMF`. Note that
`(extExpCostE p).toReal` evaluates to `0` when `extExpCostE p = ⊤`; all public theorems on
`extExpCost` in this file guard finiteness via a per-branch `≠ ⊤` or hard cost-cap hypothesis. -/
@[expose] noncomputable def extExpCost {α : Type*} (p : PMF (Option α × ℕ)) : ℝ :=
  (extExpCostE p).toReal

/-- `extSuccProb` is nonnegative. -/
theorem extSuccProb_nonneg {α : Type*} (p : PMF (Option α × ℕ)) : 0 ≤ extSuccProb p :=
  ENNReal.toReal_nonneg

/-- `extSuccProb` is at most `1`. -/
theorem extSuccProb_le_one {α : Type*} (p : PMF (Option α × ℕ)) : extSuccProb p ≤ 1 :=
  toReal_apply_le_one _ _

/-- A hard support cap `M` implies `extExpCostE p ≤ M`. -/
theorem extExpCostE_le_of_cap {α : Type*} {p : PMF (Option α × ℕ)} {M : ℕ}
    (hM : ∀ r d, (r, d) ∈ p.support → d ≤ M) : extExpCostE p ≤ (M : ℝ≥0∞) :=
  tsum_mul_le_of_support p fun ⟨r, d⟩ hm => Nat.cast_le.mpr (hM r d hm)

/-- `extExpCostE` is finite whenever the extractor has a hard cost cap. -/
theorem extExpCostE_ne_top {α : Type*} {p : PMF (Option α × ℕ)} {M : ℕ}
    (hM : ∀ r d, (r, d) ∈ p.support → d ≤ M) : extExpCostE p ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (extExpCostE_le_of_cap hM)

/-- `extExpCostE` unfolds across `PMF.bind`. -/
theorem extExpCostE_bind {β α : Type*} (p : PMF β) (f : β → PMF (Option α × ℕ)) :
    extExpCostE (p.bind f) = ∑' b, p b * extExpCostE (f b) :=
  tsum_bind_mul p f (fun r => (r.2 : ℝ≥0∞))

/-- `extExpCostE` of a `PMF.pure`. -/
@[simp] theorem extExpCostE_pure {α : Type*} (r : Option α) (d : ℕ) :
    extExpCostE (PMF.pure (r, d)) = (d : ℝ≥0∞) :=
  tsum_pure_mul (r, d) (fun x => (x.2 : ℝ≥0∞))

/-- `extExpCostE` is preserved by mapping the first component while leaving cost unchanged. -/
theorem extExpCostE_map_eq {α β : Type*} (p : PMF (Option α × ℕ)) (g : Option α → Option β) :
    extExpCostE (p.map fun r => (g r.1, r.2)) = extExpCostE p :=
  tsum_map_mul p (fun r => (g r.1, r.2)) (fun x => (x.2 : ℝ≥0∞))

/-- `extExpCost` of `uniformOfFintype.bind f` equals `𝔼 c, extExpCost (f c)` when every branch has
finite `extExpCostE`. -/
theorem extExpCost_uniform_bind {C α : Type*} [Fintype C] [Nonempty C]
    {f : C → PMF (Option α × ℕ)} (hfin : ∀ c, extExpCostE (f c) ≠ ⊤) :
    extExpCost ((PMF.uniformOfFintype C).bind f) = 𝔼 c : C, extExpCost (f c) := by
  dsimp only [extExpCost]
  rw [extExpCostE_bind, tsum_fintype, ENNReal.toReal_sum fun c _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hfin c),
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [PMF.uniformOfFintype_apply]
    ennreal_to_real

/-- `extSuccProb` of `uniformOfFintype.bind f` equals `𝔼 c, extSuccProb (f c)`. -/
theorem extSuccProb_uniform_bind {C α : Type*} [Fintype C] [Nonempty C]
    (f : C → PMF (Option α × ℕ)) :
    extSuccProb ((PMF.uniformOfFintype C).bind f) = 𝔼 c : C, extSuccProb (f c) := by
  dsimp only [extSuccProb]
  rw [PMF.map_bind]
  exact toReal_uniformOfFintype_bind_apply _ true

private theorem bind_ite_isSome_apply_true {α : Type*} (p : PMF (Option α × ℕ)) (q : PMF Bool) :
    (p.bind fun r => if r.1.isSome then q else PMF.pure false) true =
      (p.map fun r => r.1.isSome) true * q true := by
  rw [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun r => ?_
  cases r.1.isSome <;> simp

private theorem tsum_map_add_cost {α β : Type*} (p : PMF (α × ℕ)) (g : α → β) (d₀ : ℕ) :
    (∑' x, (p.map fun r => (g r.1, d₀ + r.2)) x * (x.2 : ℝ≥0∞)) =
      (d₀ : ℝ≥0∞) + ∑' r, p r * (r.2 : ℝ≥0∞) := by
  rw [tsum_map_mul]
  simp_rw [Nat.cast_add, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem tsum_mul_add_ite_isSome {α : Type*} (p : PMF (Option α × ℕ)) (c : ℝ≥0∞) :
    (∑' r, p r * ((r.2 : ℝ≥0∞) + if r.1.isSome then c else 0)) =
      extExpCostE p + (p.map fun r => r.1.isSome) true * c := by
  simp_rw [mul_add]
  rw [tsum_add, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine congrArg (extExpCostE p + ·) (tsum_congr fun r => ?_)
  cases r.1.isSome <;> simp

/-! ### 2. Single-fiber without-replacement scan (`fiberScan`) -/

/-- Certified `need`-element list of distinct `(challenge, value)` pairs. -/
abbrev ScanResult (C α : Type) (need : ℕ) : Type :=
  { l : List (C × α) // l.length = need ∧ (l.map Prod.fst).Nodup }

/-- Scan `C \ {x₀}` in a uniformly random order until collecting `need` successes of `f`. -/
@[expose] noncomputable def fiberScan {C α : Type} [Fintype C] [DecidableEq C]
    (need : ℕ) (f : C → PMF (Option α × ℕ)) (x₀ : C) :
    PMF (Option (ScanResult C α need) × ℕ) :=
  letI : Nonempty C := ⟨x₀⟩
  do
    let π ← PMF.uniformOfFintype (TailPerm C x₀)
    scanChallenges need f need (List.ofFn π.val).tail [] 0
      (by simp only [List.length_nil, zero_add]) List.nodup_nil
      (List.nodup_ofFn.mpr π.val.injective).tail
      (fun _ _ h => by cases h)

/-- Support soundness of `fiberScan`: every returned pair `(x, a)` satisfies `x ≠ x₀` and
`P x a`. -/
theorem fiberScan_sound {C α : Type} [Fintype C] [DecidableEq C] {need : ℕ}
    {f : C → PMF (Option α × ℕ)} {P : C → α → Prop}
    (hf : ∀ x a d, (some a, d) ∈ (f x).support → P x a) {x₀ : C}
    {l : ScanResult C α need} {d : ℕ} (hm : (some l, d) ∈ (fiberScan need f x₀).support) :
    ∀ ct ∈ l.val, ct.1 ≠ x₀ ∧ P ct.1 ct.2 := by
  let : Nonempty C := ⟨x₀⟩
  unfold fiberScan at hm
  supp_cases hm with ⟨π, hs⟩
  intro ct hct
  refine ⟨?_, mem_support_scanChallenges hf (fun _ h => by cases h) hs ct hct⟩
  rcases scanChallenges_mem_cs hs ct hct with hnil | hmem
  · cases hnil
  · have hnot : π.val ⟨0, Fintype.card_pos⟩ ∉ (List.ofFn π.val).tail :=
      (List.nodup_cons.mp (list_ofFn_eq_cons_tail π.val ▸ List.nodup_ofFn.mpr π.val.injective)).1
    rw [π.property] at hnot
    exact fun heq => hnot (heq ▸ hmem)

/-- Hard cost cap for `fiberScan`: at most `(|C| - 1) * M`. -/
theorem fiberScan_cost_le {C α : Type} [Fintype C] [DecidableEq C] {need M : ℕ}
    {f : C → PMF (Option α × ℕ)} (hM : ∀ x r d, (r, d) ∈ (f x).support → d ≤ M)
    {x₀ : C} {r : Option (ScanResult C α need)} {d : ℕ}
    (hm : (r, d) ∈ (fiberScan need f x₀).support) : d ≤ (Fintype.card C - 1) * M := by
  unfold fiberScan at hm
  supp_cases hm with ⟨π, hs⟩
  simpa only [zero_add, List.length_tail, List.length_ofFn] using scanChallenges_cost_le hM hs

private theorem detScan_cost_shift {C : Type} {M : ℕ} (ω : C → Bool × Fin (M + 1)) :
    ∀ need cs a b, detScan ω need cs (a + b) =
      ((detScan ω need cs b).1, a + (detScan ω need cs b).2)
  | 0, _, _, _ => by simp only [detScan]
  | _ + 1, [], _, _ => by simp only [detScan]
  | need' + 1, x :: cs', a, b => by
    simp only [detScan]
    split_ifs <;> (rw [Nat.add_assoc]; exact detScan_cost_shift ω _ cs' a (b + (ω x).2.val))

private theorem fiberScan_head_couple {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (need : ℕ) {M : ℕ} (f : C → PMF (Option α × ℕ))
    (hM : ∀ x r d, (r, d) ∈ (f x).support → d ≤ M) :
    ((PMF.uniformOfFintype C).bind fun x₀ =>
      (f x₀).bind fun r₀ =>
        if r₀.1.isSome then (fiberScan need f x₀).map fun r => (r.1.isSome, r₀.2 + r.2)
        else PMF.pure (false, r₀.2)) =
      (Probability.PMF.pi fun c => (f c).map (summary M)).bind fun ω =>
        (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
          ⟨(Fintype.equivFin C).symm⟩).map fun π => detExtract (need + 1) ω π := by
  let pS : C → PMF (Bool × Fin (M + 1)) := fun c => (f c).map (summary M)
  have hinner (x₀ : C) :
      ((f x₀).bind fun r₀ =>
        if r₀.1.isSome then (fiberScan need f x₀).map fun r => (r.1.isSome, r₀.2 + r.2)
        else PMF.pure (false, r₀.2)) =
      (PMF.uniformOfFintype (TailPerm C x₀)).bind fun π =>
        (Probability.PMF.pi pS).map fun ω => detExtract (need + 1) ω π.val := by
    have hpull : ∀ r₀ : Option α × ℕ,
        (if r₀.1.isSome then (fiberScan need f x₀).map fun r => (r.1.isSome, r₀.2 + r.2)
          else PMF.pure (false, r₀.2)) =
        (PMF.uniformOfFintype (TailPerm C x₀)).bind fun π =>
          (Probability.PMF.pi pS).map fun ω =>
            if r₀.1.isSome then detScan ω need (List.ofFn π.val).tail r₀.2
            else (false, r₀.2) := fun r₀ => by
      cases hr : r₀.1.isSome with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
        exact (PMF.map_const _ _).symm
      | true =>
        simp only [↓reduceIte, fiberScan, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun π => ?_)
        have hsc := scanChallenges_map_eq_detScan (total := need) hM (need := need)
          (cs := (List.ofFn π.val).tail) (acc := []) (cost := 0)
          (hLen := by simp only [List.length_nil, zero_add]) (hNodup := List.nodup_nil)
          (hCsNodup := (List.nodup_ofFn.mpr π.val.injective).tail)
          (hDisj := fun _ _ h => by cases h)
        have hcomp := congrArg (PMF.map fun p : Bool × ℕ => (p.1, r₀.2 + p.2)) hsc
        simp only [PMF.map_comp, Function.comp_def] at hcomp
        refine hcomp.trans (congrArg (PMF.map · _) (funext fun ω => ?_))
        simpa only [Nat.add_zero] using
          (detScan_cost_shift ω need (List.ofFn π.val).tail r₀.2 0).symm
    simp_rw [hpull]
    pmf_swap with π
    have hsum : ((f x₀).bind fun r₀ => (Probability.PMF.pi pS).map fun ω =>
          if r₀.1.isSome then detScan ω need (List.ofFn π.val).tail r₀.2 else (false, r₀.2)) =
        (pS x₀).bind fun v => (Probability.PMF.pi pS).map fun ω =>
          if v.1 then detScan ω need (List.ofFn π.val).tail v.2.val else (false, v.2.val) := by
      dsimp only [pS]
      rw [PMF.bind_map]
      refine bind_congr_on_support (f x₀) _ _ fun ⟨r, d⟩ hd => ?_
      simp only [Function.comp_def, summary, min_eq_left (hM x₀ r d hd)]
    rw [hsum]
    have hhead := detScan_head_bind_eq_detExtract need pS π.val
    rwa [π.property] at hhead
  simp_rw [hinner]
  rw [uniform_tailPerm_bind (fun π =>
    (Probability.PMF.pi pS).map fun ω => detExtract (need + 1) ω π)]
  pmf_swap

private theorem fiberScan_extSuccProb_zero_cost {C α : Type} [Fintype C] [DecidableEq C]
    (need : ℕ) (f : C → PMF (Option α × ℕ)) (x₀ : C) :
    extSuccProb (fiberScan need (fun x => (f x).map fun r => (r.1, 0)) x₀) =
      extSuccProb (fiberScan need f x₀) := by
  let : Nonempty C := ⟨x₀⟩
  have hfst : ∀ x, ((f x).map fun r => (r.1, 0)).map Prod.fst = (f x).map Prod.fst := fun x => by
    simp only [PMF.map_comp, Function.comp_def]
  have hmap : (fiberScan need (fun x => (f x).map fun r => (r.1, 0)) x₀).map Prod.fst =
      (fiberScan need f x₀).map Prod.fst := by
    simp only [fiberScan, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun _ => scanChallenges_map_fst_congr hfst)
  have his := congrArg (fun q => (q.map Option.isSome true).toReal) hmap
  simpa only [extSuccProb, PMF.map_comp, Function.comp_def] using his

/-- Single-fiber failure bound: averaged over uniform `x₀ : C`, the probability that `f x₀`
succeeds yet `fiberScan need f x₀` fails to collect `need` additional successes is at most
`need / |C|`. No cost-cap hypothesis is needed because success ignores the cost counter. -/
theorem fiberScan_fail_avg_le {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (need : ℕ) (f : C → PMF (Option α × ℕ)) :
    (𝔼 x₀ : C, extSuccProb (f x₀) * (1 - extSuccProb (fiberScan need f x₀))) ≤
      (need : ℝ) / Fintype.card C := by
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hk : need + 1 ≤ Fintype.card C
  · let f₀ : C → PMF (Option α × ℕ) := fun x => (f x).map fun r => (r.1, 0)
    have hf₀_succ : ∀ x, extSuccProb (f₀ x) = extSuccProb (f x) := fun x => by
      simp only [f₀, extSuccProb, PMF.map_comp, Function.comp_def]
    have hM₀ : ∀ x r d, (r, d) ∈ (f₀ x).support → d ≤ 0 := fun x _ _ hm => by
      obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      exact ((Prod.mk.inj heq).2).symm.le
    let pS : C → PMF (Bool × Fin 1) := fun c => (f₀ c).map (summary 0)
    have hcpl := congrArg (fun q => (q.map Prod.fst true).toReal)
      (fiberScan_head_couple need f₀ hM₀)
    have hlhs : ((((PMF.uniformOfFintype C).bind fun x₀ => (f₀ x₀).bind fun r₀ =>
          if r₀.1.isSome then (fiberScan need f₀ x₀).map fun r => (r.1.isSome, r₀.2 + r.2)
          else PMF.pure (false, r₀.2)).map Prod.fst) true).toReal =
        𝔼 x₀ : C, extSuccProb (f x₀) * extSuccProb (fiberScan need f x₀) := by
      rw [PMF.map_bind, toReal_uniformOfFintype_bind_apply]
      refine Finset.expect_congr rfl fun x₀ _ => ?_
      have hm : (((f₀ x₀).bind fun r₀ =>
            if r₀.1.isSome then (fiberScan need f₀ x₀).map fun r => (r.1.isSome, r₀.2 + r.2)
            else PMF.pure (false, r₀.2)).map Prod.fst) =
          (f₀ x₀).bind fun r₀ =>
            if r₀.1.isSome then (fiberScan need f₀ x₀).map (fun r => r.1.isSome)
            else PMF.pure false := by
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun r₀ => ?_)
        cases r₀.1.isSome <;> simp [PMF.map_comp, Function.comp_def]
      rw [hm, bind_ite_isSome_apply_true, ENNReal.toReal_mul]
      change extSuccProb (f₀ x₀) * extSuccProb (fiberScan need f₀ x₀) = _
      rw [hf₀_succ, fiberScan_extSuccProb_zero_cost]
    have hge := le_detExtract_pi_succ_prob hk pS
    have hpS : ∀ c, ((pS c).map Prod.fst true).toReal = extSuccProb (f c) := fun c => by
      rw [← hf₀_succ c]; simp only [pS, extSuccProb, PMF.map_comp, Function.comp_def, summary]
    simp_rw [hpS] at hge
    rw [← hcpl, hlhs] at hge
    set avg := 𝔼 c : C, extSuccProb (f c)
    set κ := (need : ℝ) / Fintype.card C
    have hκ0 : 0 ≤ κ := by positivity
    have hκ1 : κ < 1 := (div_lt_one hC).mpr (by exact_mod_cast (by omega : need < Fintype.card C))
    have hjoint_ge : avg - κ ≤
        𝔼 x₀ : C, extSuccProb (f x₀) * extSuccProb (fiberScan need f x₀) := by
      by_cases hnn : 0 ≤ avg - κ
      · exact ((le_div_iff₀ (by linarith)).mpr (by nlinarith)).trans hge
      · refine (le_of_lt (lt_of_not_ge hnn)).trans ?_
        exact Finset.expect_nonneg fun x₀ _ =>
          mul_nonneg (extSuccProb_nonneg _) (extSuccProb_nonneg _)
    have hsub : (𝔼 x₀ : C, extSuccProb (f x₀) * (1 - extSuccProb (fiberScan need f x₀))) =
        avg - 𝔼 x₀ : C, extSuccProb (f x₀) * extSuccProb (fiberScan need f x₀) := by
      simp only [avg, Fintype.expect_eq_sum_div_card, mul_sub, mul_one, Finset.sum_sub_distrib,
        sub_div]
    linarith
  · have h1 : (1 : ℝ) ≤ (need : ℝ) / Fintype.card C :=
      (one_le_div hC).mpr (by exact_mod_cast (by omega : Fintype.card C ≤ need))
    refine (Finset.expect_le Finset.univ_nonempty (a := (1 : ℝ))
      fun x₀ _ => ?_).trans h1
    nlinarith [extSuccProb_nonneg (f x₀), extSuccProb_le_one (f x₀),
      extSuccProb_nonneg (fiberScan need f x₀), extSuccProb_le_one (fiberScan need f x₀)]

private theorem summary_cost_eq {α : Type*} {M : ℕ} (p : PMF (Option α × ℕ))
    (hM : ∀ r d, (r, d) ∈ p.support → d ≤ M) :
    ∑ a : Bool × Fin (M + 1), ((p.map (summary M)) a).toReal * (a.2.val : ℝ) =
      extExpCost p := by
  have hE : (∑ a : Bool × Fin (M + 1), (p.map (summary M)) a * (a.2.val : ℝ≥0∞)) =
      extExpCostE p := by
    rw [← tsum_fintype (L := .unconditional _), tsum_map_mul]
    refine tsum_congr fun ⟨r, d⟩ => ?_
    by_cases hmem : (r, d) ∈ p.support
    · simp only [summary, min_eq_left (hM r d hmem)]
    · rw [(p.apply_eq_zero_iff _).mpr hmem, zero_mul, zero_mul]
  dsimp only [extExpCost]
  rw [← hE, ENNReal.toReal_sum fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.natCast_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Single-fiber expected tail cost: averaged over uniform `x₀ : C`, running `fiberScan need f x₀`
only when `f x₀` succeeds adds expected cost at most `need * 𝔼 x, extExpCost (f x)`. -/
theorem fiberScan_cost_avg_le {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (need : ℕ) {M : ℕ} {f : C → PMF (Option α × ℕ)}
    (hM : ∀ x r d, (r, d) ∈ (f x).support → d ≤ M) :
    (𝔼 x₀ : C, extSuccProb (f x₀) * extExpCost (fiberScan need f x₀)) ≤
      (need : ℝ) * (𝔼 x : C, extExpCost (f x)) := by
  let pS : C → PMF (Bool × Fin (M + 1)) := fun c => (f c).map (summary M)
  let piP := Probability.PMF.pi pS
  let kC : ℝ≥0∞ := ((need + 1 : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)
  have hC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfsTop (x₀ : C) : extExpCostE (fiberScan need f x₀) ≠ ⊤ :=
    extExpCostE_ne_top fun _ _ hm => fiberScan_cost_le hM hm
  have hleE : (∑ x₀ : C, (Fintype.card C : ℝ≥0∞)⁻¹ * (extExpCostE (f x₀) +
        ((f x₀).map fun r => r.1.isSome) true * extExpCostE (fiberScan need f x₀))) ≤
      kC * ∑ ω, piP ω * ∑ c : C, ((ω c).2.val : ℝ≥0∞) := by
    calc _ = ∑' x, ((PMF.uniformOfFintype C).bind fun x₀ => (f x₀).bind fun r₀ =>
              if r₀.1.isSome then (fiberScan need f x₀).map fun r => (r.1.isSome, r₀.2 + r.2)
              else PMF.pure (false, r₀.2)) x * (x.2 : ℝ≥0∞) := by
            rw [tsum_bind_mul, tsum_fintype]
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            rw [PMF.uniformOfFintype_apply, tsum_bind_mul]
            refine congrArg _ ((tsum_mul_add_ite_isSome (f x₀) _).symm.trans
              (tsum_congr fun r₀ => congrArg (f x₀ r₀ * ·) ?_))
            cases r₀.1.isSome with
            | false => simp
            | true =>
              simp only [↓reduceIte, extExpCostE]
              exact (tsum_map_add_cost (fiberScan need f x₀) Option.isSome r₀.2).symm
      _ ≤ ∑ ω, piP ω * (kC * ∑ c : C, ((ω c).2.val : ℝ≥0∞)) := by
            rw [fiberScan_head_couple need f hM, tsum_bind_mul, tsum_fintype]
            refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [tsum_map_mul, tsum_fintype]
            exact detExtract_expected_runs_ennreal_le (need + 1) ω
      _ = kC * ∑ ω, piP ω * ∑ c : C, ((ω c).2.val : ℝ≥0∞) := by
            simp_rw [mul_left_comm (piP _), ← Finset.mul_sum]
  have hfTop (x₀ : C) : extExpCostE (f x₀) ≠ ⊤ := extExpCostE_ne_top (hM x₀)
  have hleR := hleE
  dsimp only [kC] at hleR
  ennreal_to_real at hleR
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← div_eq_inv_mul,
    ← Fintype.expect_eq_sum_div_card] at hleR
  rw [sum_pi_mul_sum pS (fun _ a => (a.2.val : ℝ)),
    Finset.sum_congr rfl (fun x _ => summary_cost_eq (f x) (hM x)),
    div_mul_eq_mul_div, mul_div_assoc, ← Fintype.expect_eq_sum_div_card] at hleR
  dsimp only [extExpCost, extSuccProb] at hleR ⊢
  cast_linarith

/-! ### 3. `CoordStar` and `O(r²)` `coordStarFork` -/

/-- Two-level coordinate-wise challenge star in `C^r`, carrying `1 + 2 * r + r * (r - 1) / 2`
values: a base point `c`, two distinct single-coordinate deviations `c[i := c_i']`,
`c[i := c_i'']` per coordinate `i`, and one cross deviation `c[j := c_j', i := c_{i,j}]` per pair
`i < j` (after [BeullensSeiler2023], locator not verified). -/
structure CoordStar (C : Type) (r : ℕ) (α : Type) where
  /-- Base challenge vector `c : Fin r → C`. -/
  base : Fin r → C
  /-- Value at the base challenge vector `base`. -/
  baseVal : α
  /-- First alternative challenge `c_i' ≠ c_i` for each coordinate `i`. -/
  alt1 : Fin r → C
  /-- Second alternative challenge `c_i'' ∉ {c_i, c_i'}` for each coordinate `i`. -/
  alt2 : Fin r → C
  /-- `alt1 i ≠ base i`. -/
  ne10 : ∀ i, alt1 i ≠ base i
  /-- `alt2 i ≠ base i`. -/
  ne20 : ∀ i, alt2 i ≠ base i
  /-- `alt2 i ≠ alt1 i`. -/
  ne21 : ∀ i, alt2 i ≠ alt1 i
  /-- Value at `Function.update base i (alt1 i)`. -/
  val1 : Fin r → α
  /-- Value at `Function.update base i (alt2 i)`. -/
  val2 : Fin r → α
  /-- Cross-coordinate alternative `c_{i,j} ≠ c_i` for each pair `i < j`. -/
  altCross : ∀ (i j : Fin r), i < j → C
  /-- `altCross i j hij ≠ base i`. -/
  neCross : ∀ (i j : Fin r) (hij : i < j), altCross i j hij ≠ base i
  /-- Value at `Function.update (Function.update base j (alt1 j)) i (altCross i j hij)`. -/
  valCross : ∀ (i j : Fin r), i < j → α

/-- Universal predicate asserting `P` holds at all `1 + 2 * r + r * (r - 1) / 2` points of a
`CoordStar`. -/
@[expose] def CoordStar.All {C α : Type} {r : ℕ} (P : (Fin r → C) → α → Prop)
    (st : CoordStar C r α) : Prop :=
  P st.base st.baseVal ∧
  (∀ i : Fin r, P (Function.update st.base i (st.alt1 i)) (st.val1 i)) ∧
  (∀ i : Fin r, P (Function.update st.base i (st.alt2 i)) (st.val2 i)) ∧
  (∀ (i j : Fin r) (hij : i < j),
    P (Function.update (Function.update st.base j (st.alt1 j)) i (st.altCross i j hij))
      (st.valCross i j hij))

private def sequenceFinSumAux {α E : Type*} (k : ℕ) (f : Fin k → α ⊕ E) :
    (rem idx : ℕ) → (acc : Array α) → acc.size = idx → idx + rem = k →
      { arr : Array α // arr.size = k } ⊕ E
  | 0, _, acc, hSize, hSum => .inl ⟨acc, by omega⟩
  | rem + 1, idx, acc, hSize, hSum =>
    match f ⟨idx, by omega⟩ with
    | .inr e => .inr e
    | .inl a =>
      sequenceFinSumAux k f rem (idx + 1) (acc.push a)
        (by simp only [Array.size_push, hSize]) (by omega)

/-- Sequence a `Fin k`-family of fallible results into an `Array`-backed `O(1)`-lookup function,
returning the first `.inr` error in `O(k)` time. Kept opaque behind `sequenceFinSum_sound`. -/
def sequenceFinSum {α E : Type*} (k : ℕ) (f : Fin k → α ⊕ E) : (Fin k → α) ⊕ E :=
  match sequenceFinSumAux k f k 0 (Array.emptyWithCapacity k)
      (by simp only [Array.emptyWithCapacity_eq, List.size_toArray, List.length_nil])
      (Nat.zero_add k) with
  | .inr e => .inr e
  | .inl ⟨arr, hSize⟩ => .inl fun i => arr[i.val]'(hSize ▸ i.isLt)

private theorem sequenceFinSumAux_sound {α E : Type*} {R : E → Prop} {k : ℕ}
    {P : Fin k → α → Prop} {f : Fin k → α ⊕ E}
    (hf : ∀ i, match f i with | .inl a => P i a | .inr e => R e) :
    ∀ (rem idx : ℕ) (acc : Array α) (hSize : acc.size = idx) (hSum : idx + rem = k),
      (∀ (j : ℕ) (hj : j < idx), P ⟨j, by omega⟩ (acc[j]'(hSize ▸ hj))) →
      match sequenceFinSumAux k f rem idx acc hSize hSum with
      | .inl ⟨arr, hArr⟩ => ∀ i : Fin k, P i (arr[i.val]'(hArr ▸ i.isLt))
      | .inr e => R e
  | 0, _, _, _, _, hAcc => fun i => hAcc i.val (by omega)
  | rem + 1, idx, acc, hSize, hSum, hAcc => by
    dsimp only [sequenceFinSumAux]
    have hcur := hf ⟨idx, by omega⟩
    cases hfi : f ⟨idx, by omega⟩ with
    | inr _ => rwa [hfi] at hcur
    | inl a =>
      rw [hfi] at hcur
      refine sequenceFinSumAux_sound hf rem (idx + 1) (acc.push a)
        (by simp only [Array.size_push, hSize]) (by omega) fun j hj => ?_
      by_cases hlt : j < idx
      · simpa only [Array.getElem_push_lt (hSize ▸ hlt)] using hAcc j hlt
      · have hjEq : j = idx := by omega
        subst hjEq
        simpa only [Array.getElem_push, hSize, lt_irrefl, ↓reduceDIte] using hcur

/-- Soundness of `sequenceFinSum`: if every entry satisfies `P i` on `.inl` and `R` on `.inr`, then
the sequenced result satisfies `∀ i, P i (as i)` on `.inl as` and `R e` on `.inr e`. -/
theorem sequenceFinSum_sound {α E : Type*} {R : E → Prop}
    {k : ℕ} {P : Fin k → α → Prop} {f : Fin k → α ⊕ E}
    (hf : ∀ i, match f i with | .inl a => P i a | .inr e => R e) :
    match sequenceFinSum k f with
    | .inl as => ∀ i, P i (as i)
    | .inr e => R e := by
  have h := sequenceFinSumAux_sound hf k 0 (Array.emptyWithCapacity k)
    (by simp only [Array.emptyWithCapacity_eq, List.size_toArray, List.length_nil]) (Nat.zero_add k)
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
  dsimp only [sequenceFinSum]
  cases hm : sequenceFinSumAux k f k 0 (Array.emptyWithCapacity k)
      (by simp only [Array.emptyWithCapacity_eq, List.size_toArray, List.length_nil])
      (Nat.zero_add k) with
  | inr _ => rwa [hm] at h
  | inl arr => rwa [hm] at h

/-- Sequence a fallible computation over all strictly-ordered pairs `(i, j)` with `i < j` in
`Fin r`, filling the off-triangle with `dflt` and stopping at the first `.inr` error. Kept opaque
behind `sequenceUpperTriSum_sound`. -/
def sequenceUpperTriSum {α E : Type*} (r : ℕ) (dflt : α)
    (f : (i j : Fin r) → i < j → α ⊕ E) : (Fin r → Fin r → α) ⊕ E :=
  sequenceFinSum r fun j =>
    sequenceFinSum r fun i =>
      if hij : i < j then f i j hij else .inl dflt

/-- Soundness of `sequenceUpperTriSum`: verifies `P i j hij (vals j i)` for every `i < j` on
`.inl vals`, or `R e` on `.inr e`. -/
theorem sequenceUpperTriSum_sound {α E : Type*} {r : ℕ} {dflt : α}
    {P : (i j : Fin r) → i < j → α → Prop} {R : E → Prop}
    {f : (i j : Fin r) → i < j → α ⊕ E}
    (hf : ∀ i j (hij : i < j), match f i j hij with | .inl a => P i j hij a | .inr e => R e) :
    match sequenceUpperTriSum r dflt f with
    | .inl vals => ∀ i j (hij : i < j), P i j hij (vals j i)
    | .inr e => R e := by
  have h := sequenceFinSum_sound (R := R)
    (P := fun (j : Fin r) (row : Fin r → α) => ∀ (i : Fin r) (hij : i < j), P i j hij (row i))
    (f := fun j => sequenceFinSum r fun i => if hij : i < j then f i j hij else .inl dflt)
    fun j => by
      have hj := sequenceFinSum_sound (R := R)
        (P := fun i a => ∀ hij : i < j, P i j hij a)
        (f := fun i => if hij : i < j then f i j hij else .inl dflt) fun i => by
          split_ifs with hij
          · have hfi := hf i j hij
            cases hm : f i j hij with
            | inr _ => rwa [hm] at hfi
            | inl _ =>
              rw [hm] at hfi
              exact fun _ => hfi
          · exact fun hlt => absurd hlt hij
      cases hmj : sequenceFinSum r (fun i => if hij : i < j then f i j hij else .inl dflt) with
      | inr _ => rwa [hmj] at hj
      | inl _ => rwa [hmj] at hj
  dsimp only [sequenceUpperTriSum]
  cases hm : sequenceFinSum r (fun j => sequenceFinSum r fun i =>
      if hij : i < j then f i j hij else .inl dflt) with
  | inr _ => rwa [hm] at h
  | inl _ =>
    rw [hm] at h
    exact fun i j hij => h j i hij

/-- Map a fallible function `f : α → β ⊕ E` over every point of a `CoordStar`, stopping at the
first `.inr` error. Kept opaque behind `CoordStar.mapOrBreak_sound`. -/
def CoordStar.mapOrBreak {C α β E : Type} {r : ℕ} (f : α → β ⊕ E) (st : CoordStar C r α) :
    CoordStar C r β ⊕ E :=
  match f st.baseVal with
  | .inr e => .inr e
  | .inl b0 =>
    match sequenceFinSum r (fun i => f (st.val1 i)) with
    | .inr e => .inr e
    | .inl v1 =>
      match sequenceFinSum r (fun i => f (st.val2 i)) with
      | .inr e => .inr e
      | .inl v2 =>
        match sequenceUpperTriSum r b0 (fun i j hij => f (st.valCross i j hij)) with
        | .inr e => .inr e
        | .inl vc =>
          .inl { base := st.base, baseVal := b0, alt1 := st.alt1, alt2 := st.alt2
                 ne10 := st.ne10, ne20 := st.ne20, ne21 := st.ne21, val1 := v1, val2 := v2
                 altCross := st.altCross, neCross := st.neCross
                 valCross := fun i j _ => vc j i }

/-- Soundness of `CoordStar.mapOrBreak`: transforms `st.All P` into `st'.All Q` on `.inl st'` or
`R e` on `.inr e`. -/
theorem CoordStar.mapOrBreak_sound {C α β E : Type} {r : ℕ} {f : α → β ⊕ E}
    {P : (Fin r → C) → α → Prop} {Q : (Fin r → C) → β → Prop} {R : E → Prop}
    {st : CoordStar C r α} (hAll : st.All P)
    (hf : ∀ c a, P c a → match f a with | .inl b => Q c b | .inr e => R e) :
    match st.mapOrBreak f with | .inl st' => st'.All Q | .inr e => R e := by
  rcases hAll with ⟨h0, h1, h2, hc⟩
  dsimp only [CoordStar.mapOrBreak]
  have hs0 := hf st.base st.baseVal h0
  cases hm0 : f st.baseVal with
  | inr _ => rwa [hm0] at hs0
  | inl b0 =>
    dsimp only
    rw [hm0] at hs0
    have hs1 := sequenceFinSum_sound (P := fun i b => Q (Function.update st.base i (st.alt1 i)) b)
      (R := R) fun i => hf _ _ (h1 i)
    cases hm1 : sequenceFinSum r (fun i => f (st.val1 i)) with
    | inr _ => rwa [hm1] at hs1
    | inl v1 =>
      dsimp only
      rw [hm1] at hs1
      have hs2 := sequenceFinSum_sound
        (P := fun i b => Q (Function.update st.base i (st.alt2 i)) b)
        (R := R) fun i => hf _ _ (h2 i)
      cases hm2 : sequenceFinSum r (fun i => f (st.val2 i)) with
      | inr _ => rwa [hm2] at hs2
      | inl v2 =>
        dsimp only
        rw [hm2] at hs2
        have hsc := sequenceUpperTriSum_sound (dflt := b0) (R := R)
          (P := fun i j hij b =>
            Q (Function.update (Function.update st.base j (st.alt1 j)) i (st.altCross i j hij)) b)
          fun i j hij => hf _ _ (hc i j hij)
        cases hmc : sequenceUpperTriSum r b0 (fun i j hij => f (st.valCross i j hij)) with
        | inr _ => rwa [hmc] at hsc
        | inl _ =>
          dsimp only
          rw [hmc] at hsc
          exact ⟨hs0, hs1, hs2, hsc⟩

/-- Run `m` independent cost-tracking optional computations, summing all costs and succeeding iff
every coordinate succeeds. -/
private noncomputable def seqOptCost {β : Type} :
    (m : ℕ) → (Fin m → PMF (Option β × ℕ)) → PMF (Option (Fin m → β) × ℕ)
  | 0, _ => PMF.pure (some Fin.elim0, 0)
  | m + 1, fs => do
      let r0 ← fs 0
      (seqOptCost m (fun i => fs i.succ)).map fun rt =>
        (match r0.1, rt.1 with
         | some b0, some bs => some (Fin.cons b0 bs)
         | _, _ => none, r0.2 + rt.2)

private theorem seqOptCost_sound {β : Type} :
    ∀ {m : ℕ} {P : Fin m → β → Prop} {fs : Fin m → PMF (Option β × ℕ)},
      (∀ i b d, (some b, d) ∈ (fs i).support → P i b) →
      ∀ {bs d}, (some bs, d) ∈ (seqOptCost m fs).support → ∀ i, P i (bs i)
  | 0, _, _, _, _, _, _, i => i.elim0
  | m + 1, _, fs, hP, bs, d, hm, i => by
    unfold seqOptCost at hm
    supp_cases hm with ⟨⟨r0, d0⟩, hr0, ⟨rt, dt⟩, hrt, heq⟩
    cases r0 with
    | none => simp only [reduceCtorEq, false_and] at heq
    | some b0 =>
      cases rt with
      | none => simp only [reduceCtorEq, false_and] at heq
      | some bt =>
        simp only [Option.some.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        refine Fin.cases (by simpa only [Fin.cons_zero] using hP 0 b0 d0 hr0)
          (fun j => by
            simpa only [Fin.cons_succ] using
              seqOptCost_sound (fun k b d h => hP k.succ b d h) hrt j) i

private theorem seqOptCost_cost_le {β : Type} {M : ℕ} :
    ∀ {m : ℕ} {fs : Fin m → PMF (Option β × ℕ)},
      (∀ i r d, (r, d) ∈ (fs i).support → d ≤ M) →
      ∀ {r d}, (r, d) ∈ (seqOptCost m fs).support → d ≤ m * M
  | 0, _, _, _, _, hm => by
    simp only [seqOptCost, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    omega
  | m + 1, fs, hM, _, _, hm => by
    unfold seqOptCost at hm
    supp_cases hm with ⟨⟨r0, d0⟩, hr0, ⟨rt, dt⟩, hrt, heq⟩
    have hd0 := hM 0 r0 d0 hr0
    have hdt := seqOptCost_cost_le (fun i => hM i.succ) hrt
    dsimp only at heq
    rw [← heq.2, Nat.succ_mul]
    omega

private theorem seqOptCost_fail_le {β : Type} :
    ∀ (m : ℕ) (fs : Fin m → PMF (Option β × ℕ)),
      1 - extSuccProb (seqOptCost m fs) ≤ ∑ i : Fin m, (1 - extSuccProb (fs i))
  | 0, _ => by
    simp [seqOptCost, extSuccProb]
  | m + 1, fs => by
    have hmul : extSuccProb (seqOptCost (m + 1) fs) =
        extSuccProb (fs 0) * extSuccProb (seqOptCost m (fun i => fs i.succ)) := by
      have hmap : (seqOptCost (m + 1) fs).map (fun r => r.1.isSome) =
          (fs 0).bind fun r0 =>
            if r0.1.isSome then (seqOptCost m fun i => fs i.succ).map (fun r => r.1.isSome)
            else PMF.pure false := by
        simp only [seqOptCost, Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp,
          Function.comp_def]
        refine congrArg (PMF.bind (fs 0)) (funext fun ⟨r0, _⟩ => ?_)
        cases r0 with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact PMF.map_const _ _
        | some _ =>
          simp only [Option.isSome_some, ↓reduceIte]
          exact congrArg (PMF.map · _) (funext fun ⟨rt, _⟩ => by cases rt <;> rfl)
      dsimp only [extSuccProb]
      rw [hmap, bind_ite_isSome_apply_true, ENNReal.toReal_mul]
    rw [hmul, Fin.sum_univ_succ]
    have hih := seqOptCost_fail_le m (fun i => fs i.succ)
    nlinarith [extSuccProb_nonneg (fs 0), extSuccProb_le_one (fs 0),
      extSuccProb_le_one (seqOptCost m (fun i => fs i.succ))]

private theorem seqOptCost_expCostE {β : Type} :
    ∀ (m : ℕ) (fs : Fin m → PMF (Option β × ℕ)),
      extExpCostE (seqOptCost m fs) = ∑ i : Fin m, extExpCostE (fs i)
  | 0, _ => by simp [seqOptCost]
  | m + 1, fs => by
    simp only [seqOptCost, Probability.PMF.monad_bind_eq_bind, extExpCostE_bind,
      Fin.sum_univ_succ, ← seqOptCost_expCostE m]
    have hstep : ∀ r0 : Option β × ℕ,
        extExpCostE ((seqOptCost m fun i => fs i.succ).map fun rt =>
          (match r0.1, rt.1 with
           | some b0, some bs => some (Fin.cons (α := fun _ => β) b0 bs)
           | _, _ => none, r0.2 + rt.2)) =
          (r0.2 : ℝ≥0∞) + extExpCostE (seqOptCost m fun i => fs i.succ) := fun r0 => by
      dsimp only [extExpCostE]
      exact tsum_map_add_cost (seqOptCost m fun i => fs i.succ)
        (fun o => match r0.1, o with
          | some b0, some bs => some (Fin.cons (α := fun _ => β) b0 bs)
          | _, _ => none)
        r0.2
    refine (tsum_congr fun r0 => congrArg (fs 0 r0 * ·) (hstep r0)).trans ?_
    simp_rw [mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rfl

/-- One-level coordinate cross centered at `c₀`: its base value plus `need` distinct neighbors per
coordinate `i : Fin r`. -/
private structure CoordCross (C : Type) (r need : ℕ) (α : Type) where
  /-- Value at the center `c₀`. -/
  baseVal : α
  /-- For each coordinate `i`, `need` distinct neighbor `(x, val)` pairs with `x ≠ c₀ i`. -/
  arms : Fin r → ScanResult C α need

private def CoordCross.All {C α : Type} {r need : ℕ} (P : (Fin r → C) → α → Prop)
    (c₀ : Fin r → C) (cr : CoordCross C r need α) : Prop :=
  P c₀ cr.baseVal ∧
  ∀ (i : Fin r) (ct : C × α), ct ∈ (cr.arms i).val →
    ct.1 ≠ c₀ i ∧ P (Function.update c₀ i ct.1) ct.2

/-- Probe `sub c₀`; if it succeeds, independently run `fiberScan need` along every coordinate
`i : Fin r` to build a `CoordCross C r need α`. -/
private noncomputable def coordForkAt {C α : Type} [Fintype C] [DecidableEq C] {r : ℕ}
    (need : ℕ) (sub : (Fin r → C) → PMF (Option α × ℕ)) (c₀ : Fin r → C) :
    PMF (Option (CoordCross C r need α) × ℕ) := do
  let r0 ← sub c₀
  match r0.1 with
  | none => PMF.pure (none, r0.2)
  | some v0 =>
      (seqOptCost r fun i => fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)).map
        fun rt => (rt.1.map fun arms => ⟨v0, arms⟩, r0.2 + rt.2)

private theorem coordForkAt_sound {C α : Type} [Fintype C] [DecidableEq C] {r need : ℕ}
    {sub : (Fin r → C) → PMF (Option α × ℕ)} {P : (Fin r → C) → α → Prop}
    (hP : ∀ c a d, (some a, d) ∈ (sub c).support → P c a) {c₀ : Fin r → C}
    {cr : CoordCross C r need α} {d : ℕ}
    (hm : (some cr, d) ∈ (coordForkAt need sub c₀).support) : cr.All P c₀ := by
  unfold coordForkAt at hm
  supp_cases hm with ⟨⟨r0, d0⟩, hr0, hrest⟩
  cases r0 with
  | none => simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hrest
  | some v0 =>
    obtain ⟨⟨rt, dt⟩, hrt, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hrest
    cases rt with
    | none => simp only [Option.map_none, Prod.mk.injEq, reduceCtorEq, false_and] at heq
    | some arms =>
      simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      refine ⟨hP c₀ v0 d0 hr0, fun i => ?_⟩
      exact seqOptCost_sound (P := fun i (l : ScanResult C α need) =>
          ∀ ct ∈ l.val, ct.1 ≠ c₀ i ∧ P (Function.update c₀ i ct.1) ct.2)
        (fun i _ _ hi => fiberScan_sound (P := fun x a => P (Function.update c₀ i x) a)
          (fun x a d hx => hP (Function.update c₀ i x) a d hx) hi) hrt i

private theorem coordForkAt_cost_le {C α : Type} [Fintype C] [DecidableEq C] {r need M : ℕ}
    {sub : (Fin r → C) → PMF (Option α × ℕ)} (hM : ∀ c o d, (o, d) ∈ (sub c).support → d ≤ M)
    (c₀ : Fin r → C) {o : Option (CoordCross C r need α)} {d : ℕ}
    (hm : (o, d) ∈ (coordForkAt need sub c₀).support) :
    d ≤ (1 + r * (Fintype.card C - 1)) * M := by
  unfold coordForkAt at hm
  supp_cases hm with ⟨⟨r0, d0⟩, hr0, hrest⟩
  have hd0 := hM c₀ r0 d0 hr0
  cases r0 with
  | none =>
    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
    rw [hrest.2, add_mul, one_mul]
    exact hd0.trans (Nat.le_add_right _ _)
  | some _ =>
    obtain ⟨⟨rt, dt⟩, hrt, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hrest
    have hdt := seqOptCost_cost_le (M := (Fintype.card C - 1) * M)
      (fun i _ _ hi => fiberScan_cost_le (fun x => hM (Function.update c₀ i x)) hi) hrt
    rw [← (Prod.mk.inj heq).2, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hd0 hdt

private theorem coordForkAt_succ_eq {C α : Type} [Fintype C] [DecidableEq C] {r need : ℕ}
    (sub : (Fin r → C) → PMF (Option α × ℕ)) (c₀ : Fin r → C) :
    extSuccProb (coordForkAt need sub c₀) =
      extSuccProb (sub c₀) * extSuccProb (seqOptCost r fun i =>
        fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)) := by
  have hmap : (coordForkAt need sub c₀).map (fun r => r.1.isSome) =
      (sub c₀).bind fun r0 =>
        if r0.1.isSome then
          (seqOptCost r fun i => fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)).map
            (fun r => r.1.isSome)
        else PMF.pure false := by
    simp only [coordForkAt, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨r0, _⟩ => ?_)
    cases r0 <;> simp [PMF.map_comp, Function.comp_def]
  dsimp only [extSuccProb]
  rw [hmap, bind_ite_isSome_apply_true, ENNReal.toReal_mul]

private theorem le_coordForkAt_prob {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {r : ℕ} (need : ℕ) (sub : (Fin r → C) → PMF (Option α × ℕ)) :
    (𝔼 c : Fin r → C, extSuccProb (sub c)) - (r * need : ℕ) / (Fintype.card C : ℝ) ≤
      𝔼 c : Fin r → C, extSuccProb (coordForkAt need sub c) := by
  have hpt : ∀ c₀ : Fin r → C,
      extSuccProb (sub c₀) - ∑ i : Fin r, extSuccProb (sub c₀) *
        (1 - extSuccProb (fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i))) ≤
        extSuccProb (coordForkAt need sub c₀) := fun c₀ => by
    rw [coordForkAt_succ_eq, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left
      (seqOptCost_fail_le r fun i =>
        fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i))
      (extSuccProb_nonneg (sub c₀))]
  have hi : ∀ i : Fin r,
      (𝔼 c₀ : Fin r → C, extSuccProb (sub c₀) *
        (1 - extSuccProb (fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)))) ≤
      (need : ℝ) / Fintype.card C := fun i => by
    rw [← Fintype.expect_expect_update (fun c₀ : Fin r → C => extSuccProb (sub c₀) *
      (1 - extSuccProb (fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)))) i]
    refine Finset.expect_le Finset.univ_nonempty fun c₀ _ => ?_
    simp_rw [Function.update_self, Function.update_idem]
    exact fiberScan_fail_avg_le need (fun x => sub (Function.update c₀ i x))
  have havg_fail : (𝔼 c₀ : Fin r → C, ∑ i : Fin r, extSuccProb (sub c₀) *
        (1 - extSuccProb (fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)))) ≤
      (r * need : ℕ) / (Fintype.card C : ℝ) := by
    rw [Finset.expect_sum_comm]
    calc _ ≤ ∑ _i : Fin r, ((need : ℝ) / Fintype.card C) := Finset.sum_le_sum fun i _ => hi i
      _ = (r * need : ℕ) / (Fintype.card C : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_div_assoc]
  have hle := Finset.expect_le_expect (s := Finset.univ) fun c₀ _ => hpt c₀
  rw [Finset.expect_sub_distrib] at hle
  linarith

private theorem coordForkAt_expCost_eq {C α : Type} [Fintype C] [DecidableEq C]
    {r M : ℕ} (need : ℕ) (sub : (Fin r → C) → PMF (Option α × ℕ))
    (hM : ∀ c o d, (o, d) ∈ (sub c).support → d ≤ M) (c₀ : Fin r → C) :
    extExpCost (coordForkAt need sub c₀) =
      extExpCost (sub c₀) + ∑ i : Fin r, extSuccProb (sub c₀) *
        extExpCost (fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)) := by
  let fs := fun i : Fin r => fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i)
  have hfsM : ∀ i, extExpCostE (fs i) ≠ ⊤ := fun i =>
    extExpCostE_ne_top fun _ _ hm => fiberScan_cost_le (fun x => hM _) hm
  have hE : extExpCostE (coordForkAt need sub c₀) =
      extExpCostE (sub c₀) +
        ((sub c₀).map fun o => o.1.isSome) true * ∑ i : Fin r, extExpCostE (fs i) := by
    simp only [coordForkAt, Probability.PMF.monad_bind_eq_bind, extExpCostE_bind]
    refine (tsum_congr fun o => congrArg (sub c₀ o * ·) ?_).trans
      ((tsum_mul_add_ite_isSome (sub c₀) (extExpCostE (seqOptCost r fs))).trans
        (by rw [seqOptCost_expCostE]))
    rcases o with ⟨_ | v0, d0⟩
    · simp
    · simp only [Option.isSome_some, ↓reduceIte, extExpCostE]
      exact tsum_map_add_cost (seqOptCost r fs)
        (fun rt => rt.map fun arms => (⟨v0, arms⟩ : CoordCross C r need α)) d0
  have hsubTop : extExpCostE (sub c₀) ≠ ⊤ := extExpCostE_ne_top (hM c₀)
  dsimp only [extExpCost, extSuccProb]
  rw [hE]
  ennreal_to_real
  rw [Finset.mul_sum]

private theorem coordForkAt_expCost_le {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {r M : ℕ} (need : ℕ) (sub : (Fin r → C) → PMF (Option α × ℕ))
    (hM : ∀ c o d, (o, d) ∈ (sub c).support → d ≤ M) :
    (𝔼 c : Fin r → C, extExpCost (coordForkAt need sub c)) ≤
      ((1 + r * need : ℕ) : ℝ) * (𝔼 c : Fin r → C, extExpCost (sub c)) := by
  rw [Finset.expect_congr rfl fun c₀ _ => coordForkAt_expCost_eq need sub hM c₀,
    Finset.expect_add_distrib, Finset.expect_sum_comm]
  have hi : ∀ i : Fin r, (𝔼 c₀ : Fin r → C, extSuccProb (sub c₀) *
        extExpCost (fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i))) ≤
      (need : ℝ) * (𝔼 c : Fin r → C, extExpCost (sub c)) := fun i => by
    rw [← Fintype.expect_expect_update (fun c₀ : Fin r → C => extSuccProb (sub c₀) *
        extExpCost (fiberScan need (fun x => sub (Function.update c₀ i x)) (c₀ i))) i,
      ← Fintype.expect_expect_update (fun c : Fin r → C => extExpCost (sub c)) i,
      Finset.mul_expect]
    refine Finset.expect_le_expect fun c₀ _ => ?_
    simp_rw [Function.update_self, Function.update_idem]
    exact fiberScan_cost_avg_le need (fun x => hM (Function.update c₀ i x))
  calc _ ≤ (𝔼 c : Fin r → C, extExpCost (sub c)) +
          ∑ _i : Fin r, (need : ℝ) * (𝔼 c : Fin r → C, extExpCost (sub c)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => hi i)
    _ = ((1 + r * need : ℕ) : ℝ) * (𝔼 c : Fin r → C, extExpCost (sub c)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Project a nested `CoordCross C r 2 (CoordCross C r 1 α)` centered at `c₀` into a
`CoordStar C r α`, returning `none` only if the distinctness invariant is absent. -/
private def extractCoordStar {C α : Type} [DecidableEq C] {r : ℕ} (c₀ : Fin r → C)
    (cr : CoordCross C r 2 (CoordCross C r 1 α)) : Option (CoordStar C r α) :=
  let p1 : Fin r → C × CoordCross C r 1 α := fun j =>
    (cr.arms j).val[0]'(by rw [(cr.arms j).property.1]; decide)
  let p2 : Fin r → C × CoordCross C r 1 α := fun j =>
    (cr.arms j).val[1]'(by rw [(cr.arms j).property.1]; decide)
  let pc : Fin r → Fin r → C × α := fun i j =>
    ((p1 j).2.arms i).val[0]'(by rw [((p1 j).2.arms i).property.1]; decide)
  if h : (∀ i, (p1 i).1 ≠ c₀ i) ∧ (∀ i, (p2 i).1 ≠ c₀ i) ∧ (∀ i, (p2 i).1 ≠ (p1 i).1) ∧
      (∀ i j, i < j → (pc i j).1 ≠ c₀ i) then
    some { base := c₀, baseVal := cr.baseVal.baseVal
           alt1 := fun i => (p1 i).1, alt2 := fun i => (p2 i).1
           ne10 := h.1, ne20 := h.2.left, ne21 := h.2.right.left
           val1 := fun i => (p1 i).2.baseVal, val2 := fun i => (p2 i).2.baseVal
           altCross := fun i j _ => (pc i j).1, neCross := h.2.right.right
           valCross := fun i j _ => (pc i j).2 }
  else none

private theorem extractCoordStar_of_all {C α : Type} [DecidableEq C] {r : ℕ}
    {P : (Fin r → C) → α → Prop} {c₀ : Fin r → C}
    {cr : CoordCross C r 2 (CoordCross C r 1 α)} (hAll : cr.All (CoordCross.All P) c₀) :
    ∃ st : CoordStar C r α, extractCoordStar c₀ cr = some st ∧ st.All P := by
  let p1 : Fin r → C × CoordCross C r 1 α := fun j =>
    (cr.arms j).val[0]'(by rw [(cr.arms j).property.1]; decide)
  let p2 : Fin r → C × CoordCross C r 1 α := fun j =>
    (cr.arms j).val[1]'(by rw [(cr.arms j).property.1]; decide)
  let pc : Fin r → Fin r → C × α := fun i j =>
    ((p1 j).2.arms i).val[0]'(by rw [((p1 j).2.arms i).property.1]; decide)
  have hm1 : ∀ j, (p1 j).1 ≠ c₀ j ∧ (p1 j).2.All P (Function.update c₀ j (p1 j).1) := fun j =>
    hAll.2 j (p1 j) (List.getElem_mem _)
  have hm2 : ∀ j, (p2 j).1 ≠ c₀ j ∧ (p2 j).2.All P (Function.update c₀ j (p2 j).1) := fun j =>
    hAll.2 j (p2 j) (List.getElem_mem _)
  have h21 : ∀ j, (p2 j).1 ≠ (p1 j).1 := fun j heq => by
    have hinj := List.nodup_iff_injective_getElem.mp (cr.arms j).property.2
    have hlen : ((cr.arms j).val.map Prod.fst).length = 2 := by
      rw [List.length_map, (cr.arms j).property.1]
    have := hinj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩)
      (by simpa only [List.getElem_map] using heq)
    exact Nat.one_ne_zero (congrArg Fin.val this)
  have hmc : ∀ i j : Fin r, i < j → (pc i j).1 ≠ c₀ i ∧
      P (Function.update (Function.update c₀ j (p1 j).1) i (pc i j).1) (pc i j).2 :=
    fun i j hij => by
      have h := (hm1 j).2.right i (pc i j) (List.getElem_mem _)
      rwa [Function.update_of_ne (ne_of_lt hij)] at h
  have hcond : (∀ i, (p1 i).1 ≠ c₀ i) ∧ (∀ i, (p2 i).1 ≠ c₀ i) ∧ (∀ i, (p2 i).1 ≠ (p1 i).1) ∧
      (∀ i j, i < j → (pc i j).1 ≠ c₀ i) :=
    ⟨fun i => (hm1 i).1, fun i => (hm2 i).1, h21, fun i j hij => (hmc i j hij).1⟩
  refine ⟨_, by dsimp only [extractCoordStar]; exact dite_eq_left hcond,
    hAll.1.left, fun i => (hm1 i).2.left, fun i => (hm2 i).2.left,
    fun i j hij => (hmc i j hij).2⟩

/-- Original explicit-constant probabilistic `O(r²)` `CoordStar` extractor, motivated by
[BeullensSeiler2023] (locator not verified): composes a 2-neighbor coordinate scan over a
1-neighbor coordinate scan at a uniformly sampled base challenge `c₀ ← C^r`. -/
noncomputable def coordStarFork {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {r : ℕ} (sub : (Fin r → C) → PMF (Option α × ℕ)) :
    PMF (Option (CoordStar C r α) × ℕ) := do
  let c₀ ← PMF.uniformOfFintype (Fin r → C)
  (coordForkAt 2 (coordForkAt 1 sub) c₀).map fun out =>
    (out.1.bind (extractCoordStar c₀), out.2)

/-- Support soundness of `coordStarFork`. -/
theorem coordStarFork_sound {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C] {r : ℕ}
    {sub : (Fin r → C) → PMF (Option α × ℕ)} {P : (Fin r → C) → α → Prop}
    (hP : ∀ c a d, (some a, d) ∈ (sub c).support → P c a)
    {st : CoordStar C r α} {d : ℕ} (hm : (some st, d) ∈ (coordStarFork sub).support) :
    st.All P := by
  unfold coordStarFork at hm
  supp_cases hm with ⟨c₀, ⟨o, _⟩, ho, heq⟩
  cases o with
  | none => simp only [Option.bind_none, reduceCtorEq, false_and] at heq
  | some cr =>
    have hAll := coordForkAt_sound (sub := coordForkAt 1 sub) (P := CoordCross.All P)
      (fun _ _ _ h => coordForkAt_sound (sub := sub) (P := P) hP h) ho
    obtain ⟨st', hst', hstAll⟩ := extractCoordStar_of_all hAll
    simp only [Option.bind_some, hst', Option.some.injEq] at heq
    exact heq.1 ▸ hstAll

/-- Hard worst-case cost cap for `coordStarFork`. -/
theorem coordStarFork_cost_le {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C] {r M : ℕ}
    {sub : (Fin r → C) → PMF (Option α × ℕ)} (hM : ∀ c o d, (o, d) ∈ (sub c).support → d ≤ M)
    {o : Option (CoordStar C r α)} {d : ℕ} (hm : (o, d) ∈ (coordStarFork sub).support) :
    d ≤ (1 + r * (Fintype.card C - 1)) * ((1 + r * (Fintype.card C - 1)) * M) := by
  unfold coordStarFork at hm
  supp_cases hm with ⟨c₀, ⟨_, d'⟩, ho, heq⟩
  have hd : d' = d := heq.2
  rw [← hd]
  exact coordForkAt_cost_le (fun c _ _ h => coordForkAt_cost_le hM c h) c₀ ho

/-- Success probability of `coordStarFork`: at least `(𝔼 c, extSuccProb (sub c)) - 3 * r / |C|`
(after [BeullensSeiler2023], locator not verified). -/
theorem le_coordStarFork_prob {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C] {r : ℕ}
    (sub : (Fin r → C) → PMF (Option α × ℕ)) :
    (𝔼 c : Fin r → C, extSuccProb (sub c)) - (3 * r : ℝ) / Fintype.card C ≤
      extSuccProb (coordStarFork sub) := by
  have heq : extSuccProb (coordStarFork sub) =
      𝔼 c₀ : Fin r → C, extSuccProb (coordForkAt 2 (coordForkAt 1 sub) c₀) := by
    dsimp only [coordStarFork]
    simp only [Probability.PMF.monad_bind_eq_bind, extSuccProb_uniform_bind]
    refine Finset.expect_congr rfl fun c₀ _ => ?_
    dsimp only [extSuccProb]
    congr 1
    rw [PMF.map_comp, PMF.map, PMF.map]
    refine congrArg (fun q : PMF Bool => q true)
      (bind_congr_on_support _ _ _ fun ⟨o, _⟩ ho => ?_)
    cases o with
    | none => rfl
    | some cr =>
      have hAll := coordForkAt_sound (sub := coordForkAt 1 sub)
        (P := CoordCross.All (fun _ _ => True))
        (fun _ _ _ h => coordForkAt_sound (sub := sub) (P := fun _ _ => True)
          (fun _ _ _ _ => trivial) h) ho
      obtain ⟨_, hst', _⟩ := extractCoordStar_of_all hAll
      simp only [Function.comp_apply, Option.bind_some, hst', Option.isSome_some]
  rw [heq]
  have h1 := le_coordForkAt_prob 1 sub
  have h2 := le_coordForkAt_prob 2 (coordForkAt 1 sub)
  push_cast at h1 h2
  have hsum : (r : ℝ) * 1 / Fintype.card C + (r : ℝ) * 2 / Fintype.card C =
      (3 * r : ℝ) / Fintype.card C := by ring
  linarith

/-- Expected cost of `coordStarFork` (`O(r²)`): at most
`(1 + 2 * r) * (1 + r) * 𝔼 c, extExpCost (sub c)` whenever `sub` has a hard support cost cap `M`
(after [BeullensSeiler2023], locator not verified). -/
theorem coordStarFork_expCost_le {C α : Type} [Fintype C] [Nonempty C] [DecidableEq C] {r M : ℕ}
    {sub : (Fin r → C) → PMF (Option α × ℕ)} (hM : ∀ c o d, (o, d) ∈ (sub c).support → d ≤ M) :
    extExpCost (coordStarFork sub) ≤
      ((1 + 2 * r) * (1 + r) : ℕ) * (𝔼 c : Fin r → C, extExpCost (sub c)) := by
  let M1 := (1 + r * (Fintype.card C - 1)) * M
  have hM1 : ∀ c o d, (o, d) ∈ (coordForkAt 1 sub c).support → d ≤ M1 :=
    fun c _ _ h => coordForkAt_cost_le hM c h
  have hfin : ∀ c, extExpCostE ((coordForkAt 2 (coordForkAt 1 sub) c).map fun out =>
      (out.1.bind (extractCoordStar c), out.2)) ≠ ⊤ := fun c => by
    rw [extExpCostE_map_eq _ (fun o => o.bind (extractCoordStar c))]
    exact extExpCostE_ne_top (fun _ _ h => coordForkAt_cost_le hM1 c h)
  dsimp only [coordStarFork]
  simp only [Probability.PMF.monad_bind_eq_bind, extExpCost_uniform_bind hfin]
  have hmap : ∀ c₀, extExpCost ((coordForkAt 2 (coordForkAt 1 sub) c₀).map fun out =>
      (out.1.bind (extractCoordStar c₀), out.2)) =
      extExpCost (coordForkAt 2 (coordForkAt 1 sub) c₀) := fun c₀ => by
    dsimp only [extExpCost]
    rw [extExpCostE_map_eq _ (fun o => o.bind (extractCoordStar c₀))]
  simp_rw [hmap]
  calc _ ≤ ((1 + r * 2 : ℕ) : ℝ) * (𝔼 c, extExpCost (coordForkAt 1 sub c)) :=
        coordForkAt_expCost_le 2 (coordForkAt 1 sub) hM1
    _ ≤ ((1 + r * 2 : ℕ) : ℝ) * (((1 + r * 1 : ℕ) : ℝ) * (𝔼 c, extExpCost (sub c))) :=
        mul_le_mul_of_nonneg_left (coordForkAt_expCost_le 1 sub hM) (Nat.cast_nonneg _)
    _ = ((1 + 2 * r) * (1 + r) : ℕ) * (𝔼 c, extExpCost (sub c)) := by
        push_cast
        ring

/-- Original explicit-constant coordinate-star density bound, motivated by [BeullensSeiler2023]
(locator not verified): any subset `S ⊆ C^r` of density strictly greater than `3 * r / |C|`
contains a valid `CoordStar` of `1 + 2 * r + r * (r - 1) / 2` points. Derived directly from
`le_coordStarFork_prob` and `coordStarFork_sound`. -/
theorem exists_coordStar_of_density {C : Type} [Fintype C] [Nonempty C] {r : ℕ}
    {S : Finset (Fin r → C)}
    (hdens : (3 * r : ℝ) / Fintype.card C < (S.card : ℝ) / Fintype.card (Fin r → C)) :
    ∃ st : CoordStar C r Unit, st.All (fun c _ => c ∈ S) := by
  classical
  let sub : (Fin r → C) → PMF (Option Unit × ℕ) :=
    fun c => if c ∈ S then PMF.pure (some (), 0) else PMF.pure (none, 0)
  have havg : (𝔼 c : Fin r → C, extSuccProb (sub c)) =
      (S.card : ℝ) / Fintype.card (Fin r → C) := by
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    have hpt : ∀ c, extSuccProb (sub c) = if c ∈ S then (1 : ℝ) else 0 := fun c => by
      dsimp only [sub]; split_ifs <;> simp [extSuccProb]
    simp [hpt]
  have hpos : 0 < extSuccProb (coordStarFork sub) := by
    linarith [le_coordStarFork_prob sub]
  have hne : ((coordStarFork sub).map fun r => r.1.isSome) true ≠ 0 := fun h => by
    simp [extSuccProb, h] at hpos
  obtain ⟨⟨o, d⟩, hm, hsome⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
  cases o with
  | none => simp at hsome
  | some st =>
    refine ⟨st, coordStarFork_sound (P := fun c _ => c ∈ S) (fun c _ _ hc => ?_) hm⟩
    dsimp only [sub] at hc
    split_ifs at hc with hmem
    · exact hmem
    · simp at hc

/-! ### 4. Inline non-vacuity check -/

-- Concrete check at `C = Fin 7`, `r = 2`, `S = Finset.univ.erase 0` (`|S| = 48`, density
-- `48 / 49 > 6 / 7`): exercises `le_coordStarFork_prob` (`6 / 49 ≤ extSuccProb`),
-- `coordStarFork_expCost_le` (`≤ 15` for unit-cost `sub`), and `exists_coordStar_of_density`.
private example :
    let S : Finset (Fin 2 → Fin 7) := Finset.univ.erase 0
    let sub : (Fin 2 → Fin 7) → PMF (Option Unit × ℕ) :=
      fun c => if c ∈ S then PMF.pure (some (), 1) else PMF.pure (none, 1)
    (6 / 49 : ℝ) ≤ extSuccProb (coordStarFork sub) ∧
      extExpCost (coordStarFork sub) ≤ 15 ∧
      ∃ st : CoordStar (Fin 7) 2 Unit, st.All (fun c _ => c ∈ S) := by
  intro S sub
  have hcardS : S.card = 48 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ _)]
  have havg : (𝔼 c : Fin 2 → Fin 7, extSuccProb (sub c)) = 48 / 49 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hpt : ∀ c, extSuccProb (sub c) = if c ∈ S then (1 : ℝ) else 0 := fun c => by
      dsimp only [sub]; split_ifs <;> simp [extSuccProb]
    simp [hpt, hcardS]
  have hcost : (𝔼 c : Fin 2 → Fin 7, extExpCost (sub c)) = 1 := by
    have hpt : ∀ c, extExpCost (sub c) = 1 := fun c => by
      dsimp only [sub, extExpCost]; split_ifs <;> simp
    simp [hpt]
  have hM : ∀ c o d, (o, d) ∈ (sub c).support → d ≤ 1 := fun c _ _ hm => by
    dsimp only [sub] at hm; split_ifs at hm <;> simp at hm <;> omega
  refine ⟨?_, ?_, exists_coordStar_of_density (by simp [hcardS]; norm_num)⟩
  · have hp := le_coordStarFork_prob sub
    rw [havg, Fintype.card_fin] at hp
    norm_num at hp ⊢
    linarith
  · have hc := coordStarFork_expCost_le hM
    rw [hcost] at hc
    simpa using hc

-- Concrete positive and negative/boundary checks for `Array`-backed `sequenceFinSum` and
-- `sequenceUpperTriSum`: verifies `k = 0`, full `.inl` lookup at `k = 4` and `(2, 3)`, and early
-- `.inr` error return on the first failing coordinate.
private example :
    (match sequenceFinSum (α := ℕ) (E := ℕ) 0 Fin.elim0 with
      | .inl _ => True | .inr _ => False) ∧
    (match sequenceFinSum (E := ℕ) 4 (fun i => .inl (i.val + 1)) with
      | .inl as => as ⟨3, by decide⟩ = 4 | .inr _ => False) ∧
    (match sequenceFinSum 4 (fun i => if i.val = 2 then .inr (99 : ℕ) else .inl i.val) with
      | .inl _ => False | .inr e => e = 99) ∧
    (match sequenceUpperTriSum (E := ℕ) 4 0 (fun i j _ => .inl (i.val + j.val)) with
      | .inl vals => vals ⟨3, by decide⟩ ⟨2, by decide⟩ = 5 | .inr _ => False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := sequenceFinSum_sound (k := 0) (P := fun _ (_ : ℕ) => True)
      (R := fun (_ : ℕ) => False) (f := Fin.elim0) (fun i => i.elim0)
    cases hm : sequenceFinSum (α := ℕ) (E := ℕ) 0 Fin.elim0 with
    | inl _ => trivial
    | inr _ => rwa [hm] at h
  · have h := sequenceFinSum_sound (k := 4) (P := fun i a => a = i.val + 1)
      (R := fun (_ : ℕ) => False) (f := fun i => .inl (i.val + 1)) (fun _ => rfl)
    cases hm : sequenceFinSum (E := ℕ) 4 (fun i => .inl (i.val + 1)) with
    | inr _ => rwa [hm] at h
    | inl as => rw [hm] at h; exact h ⟨3, by decide⟩
  · have h := sequenceFinSum_sound (k := 4)
      (P := fun i (_ : ℕ) => i.val ≠ 2) (R := fun e : ℕ => e = 99)
      (f := fun i => if i.val = 2 then .inr (99 : ℕ) else .inl i.val)
      (fun i => by split_ifs with hi <;> [rfl; exact hi])
    cases hm : sequenceFinSum 4 (fun i => if i.val = 2 then .inr (99 : ℕ) else .inl i.val) with
    | inr _ => rwa [hm] at h
    | inl _ => rw [hm] at h; exact h ⟨2, by decide⟩ rfl
  · have h := sequenceUpperTriSum_sound (r := 4) (dflt := (0 : ℕ))
      (P := fun i j _ a => a = i.val + j.val) (R := fun (_ : ℕ) => False)
      (f := fun i j _ => .inl (i.val + j.val)) (fun _ _ _ => rfl)
    cases hm : sequenceUpperTriSum (E := ℕ) 4 0 (fun i j _ => .inl (i.val + j.val)) with
    | inr _ => rwa [hm] at h
    | inl vals => rw [hm] at h; exact h ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)

end Cslib.Crypto.Protocols.TreeSpecialSound
