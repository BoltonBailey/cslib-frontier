/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.RawBits

/-!
# Barrier bits and reliable key-filtering rules

Augments a raw bit assignment `Coins.Raw` with disjoint barrier bit sets and side predicates
(`Rules`), defining the passing subset `Rules.pass` and the reliability contract `Rules.Reliable`.
Proves the extra-key site-resampling bound `Raw.extra`, barrier invariance under site resampling
(`Rules.barriers_keep`), and the lower bound on simultaneous raw-and-barrier activation
(`Rules.Reliable.start`) in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules`: barrier bit sets disjoint from all raw bits together
  with an acceptance predicate `ok` per key.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.pass`: keys that succeed in `raw.pins`, activate all
  their barrier bits, and satisfy `ok`.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.Compatible`: compatibility of a key set `s` with a key
  `g` (either colocated at `place g` or jointly realizable with `ok g`).
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.Reliable`: quantitative reliability bounds on barrier
  weights (`margin`) and conditional failure probability of `ok` (`loss`).

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.extra`: resampling bound on the joint probability that an
  off-site set `s` succeeds and some key chosen at `site` from the resampled table also succeeds.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.mem`: membership characterization for `Rules.pass`.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.Compatible.sub`: downward closure of `Compatible` under
  subsets.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.barriers_keep`: site-local raw resampling preserves
  barrier activation.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.Reliable.start`: lower bound
  `margin ^ K * raw.pins.weight s` on simultaneous raw and barrier success for sets of size at most
  `K`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Barriers` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Coins

open Table

variable {Bit I Z : Type*} [Fintype Bit] [DecidableEq Bit] [Fintype I]
  {coin : Coins Bit} (raw : coin.Raw I) (place : I → Z) (site : Z)

open Classical in
/-- If `s` avoids `site` and `f` selects at most `N` keys at `site`, the probability that `s`
succeeds before resampling and some key in `f (raw.after place site x)` also succeeds beforehand
is at most `N * raw.rate * raw.pins.weight s`. -/
theorem Raw.extra (s : Finset I) (f : Table Bit → Finset I) (N : ℕ) (hs : site ∉ s.image place)
    (hf : ∀ x, (f x).card ≤ N ∧ ∀ i ∈ f x, place i = site) :
    coin.two.prob (fun x => s ⊆ raw.pins.success x.1 ∧
      ∃ i ∈ f (raw.after place site x),
        i ∈ raw.pins.success x.1) ≤ N * raw.rate * raw.pins.weight s := by
  let A := raw.inSite place site
  let E := fun x : Table Bit × Table Bit => s ⊆ raw.pins.success x.1 ∧ ∃ i ∈ f x.1,
    i ∈ raw.pins.success x.2
  have hh : ∀ x : Table Bit × Table Bit, (s ⊆ raw.pins.success x.1 ∧
      ∃ i ∈ f (raw.after place site x), i ∈ raw.pins.success x.1) → E (swap A x) := by
    rintro x ⟨hp, i, hi, hm⟩
    have he : place i = site := (hf _).2 _ hi
    refine ⟨fun j hj =>
      (raw.fixed place site x (fun h => hs (Finset.mem_image.mpr ⟨j, hj, h⟩))).mp (hp hj),
      i, hi, ?_⟩
    rw [raw.mem] at hm ⊢
    intro b hb
    have ha : b ∈ A := ⟨i, he, hb⟩
    simpa [swap, Table.replace, ha] using hm b hb
  apply ((coin.two.mono hh).trans_eq (coin.preserve A E)).trans
  rw [Law.tensor_prob]
  have hb : ∀ x, coin.law.prob (fun y => E (x, y)) ≤ N * raw.rate *
    Law.ind (s ⊆ raw.pins.success x) := by
    intro x
    by_cases h : s ⊆ raw.pins.success x
    · have ht := raw.pins.extra ∅ (f x) (by simp)
      simp only [Pins.weight, Finset.card_empty, pow_zero, mul_one, Finset.empty_subset,
        true_and] at ht
      simp only [E, h, true_and, Law.ind, ↓reduceIte, mul_one]
      exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf x).1) raw.pos.le)
    · simp [E, h, Law.ind, Law.prob]
  apply (coin.law.mean_mono hb).trans_eq
  rw [Law.mean_scale, Law.mean_ind, raw.pins.prob]
  rfl

open Classical in
/-- Filtering rules over `raw` combining disjoint barrier coin sets with a per-key predicate
`ok`. -/
structure Rules (raw : coin.Raw I) where
  /-- Additional barrier coin coordinates required for each key to pass. -/
  barriers : I → Finset Bit
  /-- Every key's barrier coordinates are disjoint from every key's raw coordinates. -/
  separate : ∀ i j, Disjoint (barriers i) (raw.bits j)
  /-- Auxiliary acceptance predicate evaluated on the full Boolean table for each key. -/
  ok : I → Table Bit → Prop

namespace Rules

variable {raw place} (rule : Rules raw)

open Classical in
/-- Set of keys succeeding in `raw.pins` whose barrier bits are all `true` and that satisfy
`rule.ok`. -/
def pass (x : Table Bit) :=
  raw.pins.success x |>.filter (fun g => All (rule.barriers g) x ∧ rule.ok g x)

open Classical in
/-- Characterization of membership in `rule.pass x`. -/
@[simp] theorem mem (x : Table Bit) (g : I) : g ∈ rule.pass x ↔
    g ∈ raw.pins.success x ∧ All (rule.barriers g) x ∧ rule.ok g x := Finset.mem_filter

open Classical in
/-- Key set `s` is compatible with key `g` if all keys in `s` share `place g`, or if `s` can
succeed in `raw.pins` simultaneously with `rule.ok g`. -/
def Compatible (place : I → Z) (s : Finset I) (g : I) :=
  (∀ j ∈ s, place j = place g) ∨ ∃ x, s ⊆ raw.pins.success x ∧ rule.ok g x

open Classical in
/-- Compatibility of a key set with `g` is inherited by all subsets. -/
theorem Compatible.sub {rule : Rules raw} {s t : Finset I} {g : I}
    (h : rule.Compatible place s g) (ht : t ⊆ s) : rule.Compatible place t g := by
  rcases h with h | ⟨x, hx, hh⟩
  · exact .inl (fun j hj => h j (ht hj))
  · exact .inr ⟨x, ht.trans hx, hh⟩

open Classical in
/-- Quantitative reliability of `rule`: every barrier has weight at least `margin ∈ (0, 1]`, and
for compatible sets `s` of size at most `K`, the conditional failure probability of `rule.ok g`
given `s` is at most `loss`. -/
structure Reliable (place : I → Z) (K : ℕ) (margin loss : ℝ) : Prop where
  /-- Positivity of the barrier weight lower bound `margin`. -/
  pos : 0 < margin
  /-- Upper bound `margin ≤ 1`. -/
  small : margin ≤ 1
  /-- Nonnegativity of the conditional screening failure bound `loss`. -/
  nonneg : 0 ≤ loss
  /-- Every key's barrier bit set has coin weight at least `margin`. -/
  barriers : ∀ i, margin ≤ coin.weight (rule.barriers i)
  /-- Conditional probability that `rule.ok g` fails given a compatible set `s` of size at most `K`
  is at most `loss`. -/
  screen : ∀ g s, s.card ≤ K → rule.Compatible place s g →
    raw.pins.given (fun x => ¬rule.ok g x) s ≤ loss

open Classical in
omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
/-- Because barriers are disjoint from raw bits, resampling a site preserves
`All (rule.barriers g)`. -/
theorem barriers_keep (site : Z) (x : Table Bit × Table Bit) (g : I) :
    All (rule.barriers g) x.1 → All (rule.barriers g) (raw.after place site x) := by
  intro hh b hb
  have hn : b ∉ raw.inSite place site := by
    rintro ⟨j, _, hj⟩
    exact Finset.disjoint_left.mp (rule.separate g j) hb hj
  simpa [Raw.after, Table.replace, hn] using hh _ hb

variable {rule} {K : ℕ} {margin loss : ℝ} (hr : rule.Reliable place K margin loss)

open Classical in
include hr in
/-- For any key set `s` of size at most `K`, the probability that `s` activates both its raw bits
and all of its barriers is at least `margin ^ K * raw.pins.weight s`. -/
theorem Reliable.start {s : Finset I} (hk : s.card ≤ K) :
    margin ^ K * raw.pins.weight s ≤
      coin.law.prob (fun x => s ⊆ raw.pins.success x ∧ ∀ g ∈ s, All (rule.barriers g) x) := by
  let bars := s.biUnion rule.barriers
  have he : ∀ x, (s ⊆ raw.pins.success x ∧ ∀ g ∈ s, All (rule.barriers g) x) ↔
      All (bars ∪ raw.bitsOf s) x := by
    intro x
    change (s ⊆ raw.successes x ∧ _) ↔ _
    rw [raw.all]
    simp only [All, bars, Finset.mem_union, Finset.mem_biUnion]
    aesop
  rw [coin.law.eq_prob he, coin.all_prob]
  apply le_trans _ (coin.weight_union ..)
  rw [raw.cost]
  apply mul_le_mul_of_nonneg_right _ (raw.pins.positive s).le
  apply le_trans _ (coin.weight_many s rule.barriers)
  apply (pow_le_pow_of_le_one hr.pos.le hr.small hk).trans
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hr.pos.le) (fun i _ => hr.barriers i)

end Rules
end Cslib.Polyhedra.Hirsch.Layer.Coins
