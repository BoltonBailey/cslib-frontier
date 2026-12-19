/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Tournament

/-!
# Bundled tournament contests and site identification

Lifts `Arena` and discounted chain scoring to labeled coordinate bundles `Bundles L V` in
[OpenAI2026Hirsch]. Each `Contest` consists of a site `s : Fin L`, a bundle index, and a
`before`-chain of length `r + 1`, producing a monotone linear `bid` functional on `Values V`.
When a vector `y` identifies site `s`, `Bundles.select` finds a zero coordinate of `y` with
nonpositive value whose strongly negative value makes every incident contest strictly slack;
`Bundles.tight_bound` bounds entries on any tight contest from below.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.tally`: linear functional `u ↦ score q u l` on `Vec X`.
* `Cslib.Polyhedra.Hirsch.Layer.Bundles`: family of disjointly labeled tournament bundles mapping
  sites, bundle indices, and players into `Fin V`.
* `Cslib.Polyhedra.Hirsch.Layer.Bundles.Chain`, `Cslib.Polyhedra.Hirsch.Layer.Bundles.Contest`,
  `Cslib.Polyhedra.Hirsch.Layer.Bundles.Contest.index`,
  `Cslib.Polyhedra.Hirsch.Layer.Bundles.Contest.chain`: length-`(r + 1)` tournament chains and
  site-indexed contest triples with their projections.
* `Cslib.Polyhedra.Hirsch.Layer.Bundles.member`, `Cslib.Polyhedra.Hirsch.Layer.Bundles.bid`:
  coordinate membership in a contest chain and its discounted linear bid functional.
* `Cslib.Polyhedra.Hirsch.Layer.Bundles.Identifies`: predicate stating that `y` vanishes on a
  complete bundle of site `s` and is nonzero on at least one member of every contest of other sites.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Bundles.bid_mono`, `Cslib.Polyhedra.Hirsch.Layer.Bundles.bid_pos`,
  `Cslib.Polyhedra.Hirsch.Layer.Bundles.bid_zero`: monotonicity, positivity on `1`, and vanishing
  of `code.bid q e`.
* `Cslib.Polyhedra.Hirsch.Layer.Bundles.select`: given a vector identifying site `s` and feasible
  nonpositive contest bids, selects a zero coordinate `l` of `y` with `u s l ≤ 0` whose strong
  negativity forces every contest containing `l` to be strictly negative.
* `Cslib.Polyhedra.Hirsch.Layer.Bundles.tight_bound`: uniform lower bound on member coordinates of
  any tight contest when coordinates are bounded above by `K`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Contest` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {X : Type*} {q K : ℝ}

/-- Linear functional `u ↦ score q u l` evaluating the discounted score along `l`. -/
def tally (q : ℝ) (l : List X) : Vec X →ₗ[ℝ] ℝ where
  toFun u := score q u l
  map_add' x y := by induction l <;> simp [score, *]; ring
  map_smul' a x := by induction l <;> simp [score, *]; ring

/-- For `0 ≤ q`, `score q u l` is monotone in `u`. -/
private theorem score_mono (hq : 0 ≤ q) {u v : Vec X} (h : u ≤ v) (l : List X) :
    score q u l ≤ score q v l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact add_le_add (h a) (mul_le_mul_of_nonneg_left ih hq)

/-- If `u` vanishes on every element of `l`, then `score q u l = 0`. -/
private theorem score_zero {u : Vec X} {l : List X} (hz : ∀ x ∈ l, u x = 0) : score q u l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [score, hz a (by simp), ih (fun x hx => hz x (List.mem_cons_of_mem _ hx)), mul_zero,
      add_zero]

/-- Uniform lower bound on every entry of a length-`n` list whose values are bounded above by `K`
and whose discounted score is at least `-C`. -/
private theorem score_bound (hq : 0 < q) (hh : q ≤ 1 / 2) (hk : 0 ≤ K) (n : ℕ) (C : ℝ) :
    ∃ D > 0, ∀ (u : Vec X), (∀ x, u x ≤ K) → ∀ l : List X, l.length = n →
      -C ≤ score q u l → ∀ x ∈ l, -D ≤ u x := by
  induction n generalizing C with
  | zero => exact ⟨1, one_pos, fun _ _ l he => by simp [List.length_eq_zero_iff.mp he]⟩
  | succ n ih =>
    obtain ⟨D, hd, hD⟩ := ih ((C + K) / q)
    refine ⟨max D (C + 2 * q * K), hd.trans_le (le_max_left ..), fun u hu l he hs x hx => ?_⟩
    cases l with
    | nil => simp at he
    | cons a l =>
      rw [score] at hs
      rcases List.mem_cons.mp hx with rfl | hx
      · linarith [mul_le_mul_of_nonneg_left (score_le hq.le hh hk hu l) hq.le,
        le_max_right D (C + 2 * q * K)]
      · have ht : -((C + K) / q) ≤ score q u l := by
          rw [← neg_div, div_le_iff₀ hq]
          linarith [hu a]
        exact (neg_le_neg (le_max_left ..)).trans (hD u hu l (by simpa using he) ht x hx)

/-- Family of `2 ^ r`-dominating tournament bundles labeled injectively per site `Fin L` into
`Fin V`. -/
structure Bundles (L V : ℕ) where
  /-- Chain-length parameter `r`: chains have length `r + 1` and `game` is `2 ^ r`-dominating. -/
  r : ℕ
  /-- Finite player type of the underlying tournament arena. -/
  X : Type
  [finite : Fintype X]
  /-- Finite index type enumerating the parallel bundles at each site. -/
  idx : Type
  [indices : Fintype idx]
  /-- Underlying `2 ^ r`-dominating arena on `X`. -/
  game : Arena X (2 ^ r)
  /-- Coordinate assignment mapping a site, bundle index, and player to a coordinate in `Fin V`. -/
  label : Fin L → idx → X → Fin V
  /-- For each fixed site `s`, the labeling `(i, a) ↦ label s i a` is injective. -/
  unique : ∀ s i j a b, label s i a = label s j b → i = j ∧ a = b

attribute [instance] Bundles.finite Bundles.indices

namespace Bundles

variable {L V : ℕ} (code : Bundles L V)

/-- Type of `game.before`-ordered chains of length `r + 1` in `code.game`. -/
abbrev Chain := {w : Forest.Word code.X (code.r + 1) //
  w.val.length = code.r + 1 ∧ w.val.Pairwise code.game.before}

instance : Fintype code.Chain := Fintype.ofFinite _

/-- A contest triple `(site, bundleIndex, chain)` in `code`. -/
abbrev Contest := Fin L × code.idx × code.Chain

/-- Bundle index component of a `Bundles.Contest`. -/
def Contest.index : code.Contest → code.idx
  | (_, i, _) => i

/-- Chain component of a `Bundles.Contest`. -/
def Contest.chain : code.Contest → code.Chain
  | (_, _, ch) => ch

/-- Predicate asserting that coordinate `l` appears among the labeled players of contest `e`. -/
def member (e : code.Contest) (l : Fin V) : Prop :=
  ∃ a ∈ (Contest.chain code e).val.val, code.label e.1 (Contest.index code e) a = l

/-- Discounted linear bid functional evaluating `tally q` along the coordinates of contest `e`. -/
def bid (q : ℝ) (e : code.Contest) : Values V →ₗ[ℝ] ℝ :=
  (tally q (Contest.chain code e).val.val).comp
    (LinearMap.funLeft ℝ ℝ (code.label e.1 (Contest.index code e)))

/-- For `0 ≤ q`, the contest bid functional `code.bid q e` is monotone. -/
theorem bid_mono (hq : 0 ≤ q) (e : code.Contest) : Monotone (code.bid q e) :=
  fun _ _ hh => score_mono hq (fun a => hh (code.label e.1 (Contest.index code e) a)) _

/-- For `0 < q`, every contest bid evaluates strictly positively on the all-ones vector. -/
theorem bid_pos (hq : 0 < q) (e : code.Contest) : 0 < code.bid q e 1 :=
  score_pos hq
    (fun he => by
      have := (Contest.chain code e).property.1
      simp [he] at this)
    (fun _ _ => one_pos)

/-- If `u` vanishes on all member coordinates of contest `e`, then `code.bid q e u = 0`. -/
theorem bid_zero {u : Values V} {e : code.Contest} (hz : ∀ l, code.member e l → u l = 0) :
    code.bid q e u = 0 := score_zero (fun a ha => hz _ ⟨a, ha, rfl⟩)

/-- Vector `y` identifies site `s` if it vanishes on an entire bundle of site `s` and is nonzero
on at least one member of every contest belonging to any other site. -/
def Identifies (s : Fin L) (y : Values V) : Prop :=
  (∃ i, ∀ a, y (code.label s i a) = 0) ∧
  ∀ e : code.Contest, e.1 ≠ s → ∃ l, code.member e l ∧ y l ≠ 0

/-- Given `y` identifying site `s` and bounded `u` satisfying nonpositive contest bids whose
tight members vanish in `y`, selects `l` with `y l = 0`, `u s l ≤ 0`, and strict slack on every
contest containing `l` whenever `u s l < -delta / 2`. -/
theorem select {s : Fin L} {y : Values V} (hy : code.Identifies s y)
    {delta : ℝ} (hq : 0 < q) (hh : q ≤ 1 / 2) (hk : 0 ≤ K) (hsmall : q * (2 * K) ≤ delta / 2)
    (u : Fin L → Values V) (hu : ∀ t l, u t l ≤ K)
    (feas : ∀ e, code.bid q e (u e.1) ≤ 0)
    (tight : ∀ e, code.bid q e (u e.1) = 0 → ∀ l, code.member e l → y l = 0) :
    ∃ l, y l = 0 ∧ u s l ≤ 0 ∧ (u s l < -delta / 2 →
      ∀ e, code.member e l → code.bid q e (u e.1) < 0) := by
  obtain ⟨⟨i, hi⟩, hf⟩ := hy
  let v := fun a => u s (code.label s i a)
  have hs : ∀ w, w.length = code.r + 1 → w.Pairwise code.game.before → score q v w ≤ 0 :=
    fun w hl hp => feas (s, i, ⟨⟨w, hl.le⟩, hl, hp⟩)
  obtain ⟨a, ha, hl⟩ := code.game.select hq hh hk hsmall (fun a => hu s (code.label s i a)) hs
  refine ⟨code.label s i a, hi a, ha, fun hn e hm => ?_⟩
  by_cases he : e.1 = s
  · obtain ⟨t, j, w⟩ := e
    change t = s at he
    subst t
    obtain ⟨b, hb, hab⟩ := hm
    obtain ⟨rfl, rfl⟩ := code.unique s _ _ _ _ hab
    exact hl hn _ w.property.2 hb
  · obtain ⟨l, hm, hn⟩ := hf e he
    exact lt_of_le_of_ne (feas e) (fun he => hn (tight e he l hm))

/-- Uniform lower bound `-D ≤ u l` on every member `l` of a tight contest `code.bid q e u = 0`
whenever `u` is bounded above by `K`. -/
theorem tight_bound (hq : 0 < q) (hh : q ≤ 1 / 2) (hk : 0 ≤ K) :
    ∃ D > 0, ∀ (e : code.Contest) (u : Values V), (∀ l, u l ≤ K) →
      code.bid q e u = 0 → ∀ l, code.member e l → -D ≤ u l := by
  obtain ⟨D, hd, hh⟩ := score_bound (X := code.X) hq hh hk (code.r + 1) 0
  refine ⟨D, hd, fun e u hu he l ⟨a, ha, hl⟩ => ?_⟩
  rw [← hl]
  exact hh _ (fun x => hu (code.label e.1 e.2.1 x)) _ e.2.2.property.1
    (show -(0 : ℝ) ≤ code.bid q e u by simp [he]) _ ha

end Bundles
end Cslib.Polyhedra.Hirsch.Layer
