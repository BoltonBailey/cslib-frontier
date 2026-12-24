/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.EntryRemoval
import CslibFrontier.Foundations.Algebra.Order.WithTop

/-!
# A quicker test for removing entries from networks with uncertain durations

`ExtendedSTNU.shrink` computes worst-case distances again for every entry. Removing an entry that
the network can do without does not change these distances, so here they are computed once. The test
for an entry then looks only at the first steps from its start.

## Main definitions

* `ExtendedSTNU.waitDist`: the least entries of waits for a link that negative entries lead to.
* `ExtendedSTNU.quickRemove`: the test for one entry.
* `ExtendedSTNU.quickShrink`: goes through a list of entries once.

## Main results

* `ExtendedSTNU.IsDispatchable.quickShrink_eq`: the result is that of `ExtendedSTNU.shrink`.
* `ExtendedSTNU.IsDispatchable.worstDist_eq`, `ExtendedSTNU.IsDispatchable.waitDist_eq`: the
  bounds for a time-point follow from those of the time-points that its negative entries lead to.
* `ExtendedSTNU.IsDispatchable.exists_negPart_eq_top`: every nonempty set of time-points has one
  whose negative entries lead out of the set. So the bounds can be found one time-point after the
  other.

## Why the first steps are enough

A path that starts with a negative entry and goes on along a shortest vee-path is a vee-path. After
a nonnegative first step, the way on could need the entry itself. Then there would be time-points at
a fixed distance for a range of durations, which `ExtendedSTNU.OnlyLinksFix` rules out. This is why
the result needs that assumption, and that every link can take different durations.

## References

* [Hunsberger and Posenato, *Converting Simple Temporal Networks with Uncertainty into Minimal
  Equivalent Dispatchable Form*][HunsbergerPosenato2024Minimal]. The source addresses the same
  problem with another algorithm; see `ExtendedSTNU.shrink`.
-/

namespace Cslib.Algorithms.TemporalNetworks.ExtendedSTNU
open ShortestPaths VeeWalk
variable {V K G : Type*} [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V]

/-- One round for `waitDist`. -/
@[expose] public def waitStep [Fintype V] (N : ExtendedSTNU V K G) (f : V → K → WithTop G) (x : V)
    (k : K) : WithTop G :=
  f x k ⊓ Finset.univ.inf fun z => N.negPart x z + f z k

/-- The least entry of a wait for `k` that negative entries lead to from `x`, with their weight.
The end of `k` counts as a wait for the greatest duration. -/
@[expose] public def waitDist [Fintype V] (N : ExtendedSTNU V K G) (ks : List V) :
    V → K → WithTop G :=
  N.waitStep^[ks.length] fun x k =>
    N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : G) : WithTop G) else ⊤

/-- The least bound for `x` and `y` that a first step from `x` gives with the bounds `T`. -/
@[expose] public def firstStep [Fintype V] (N : ExtendedSTNU V K G) (T : V → V → WithTop G)
    (x y : V) : WithTop G :=
  (Finset.univ.inf fun z => if z = x then ⊤ else
    (N.negPart x z + T z y) ⊓ (N.nonnegPart x z + (T z y ⊔ 0))) ⊓
  Finset.univ.inf fun k => if N.tgt k = x then ⊤ else
    (T (N.tgt k) y ⊔ 0) ⊔ (N.wait x k + T (N.act k) y)

/-- Whether the network can do without one entry, from the bounds `T` and `Q` of the network that
the removal started with. Only the first step from the start of the entry is looked at. -/
@[expose] public def quickRemove [Fintype V] [DecidableEq K] (T : V → V → WithTop G)
    (Q : V → K → WithTop G) (N : ExtendedSTNU V K G) : Entry V K → Bool
  | .inl (i, j) => decide (i = j ∨ (N.without (.inl (i, j))).firstStep T i j ≤ N.req i j)
  | .inr (x, k) =>
    match N.wait x k with
    | ⊤ => true
    | (q : G) =>
      let t := max (N.lower k) (min (N.upper k) (-q))
      decide (N.tgt k = x ∨ (Finset.univ.inf fun z => (N.without (.inr (x, k))).negPart x z +
        (T z (N.act k) ⊓ (Q z k ⊔ ((-t : G) : WithTop G)))) ≤ ((max q (-t) : G) : WithTop G))

/-- Goes through the entries `es` once and removes each that the network can do without. The bounds
`T` and `Q` stay the same. -/
@[expose] public def quickShrink [Fintype V] [DecidableEq K] (T : V → V → WithTop G)
    (Q : V → K → WithTop G) : List (Entry V K) → ExtendedSTNU V K G → ExtendedSTNU V K G
  | [], N => N
  | e :: es, N => quickShrink T Q es (if N.quickRemove T Q e then N.without e else N)

variable [IsOrderedAddMonoid G] {N : ExtendedSTNU V K G} {ω : K → G} {C C' d : V → V → WithTop G}
  {ks : List V} {x y z i j m : V} {a b c w δ : G} {k : K}

/-! ### One entry, for fixed durations -/

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] in
/-- Networks that differ in one entry are equal if that entry is. -/
private theorem eq_of_entry (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (h : C' i j = C i j) : C' = C := funext₂ fun x y => by
  by_cases hxy : x = i ∧ y = j
  · rw [hxy.1, hxy.2, h]
  · exact hC' x y hxy

omit [Fintype K] [DecidableEq V] in
/-- A negative entry can be replaced if there is a negative step onto a shortest path. -/
private theorem vee_of_neg_step (h : HasVees C d) (hc : C i j = c) (hd : IsDistanceMatrix d)
    (hC : ∀ i j, d i j ≤ C i j) (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (hdC' : ∀ i j, d i j ≤ C' i j) (hc0 : c < 0) (ha : C' i m = a) (ha0 : a < 0)
    (hb : d m j ≤ (b : WithTop G)) (hab : a + b ≤ c) : Vee C' i j c := by
  obtain ⟨v, hv, hvb⟩ := WithTop.le_coe_iff.mp hb
  rcases (h m j v hv).cut hc hd hC hC' hdC' with h' | ⟨-, z, a', b₁, b₂, h₁, -, -, -⟩ | ⟨h0, -⟩
  · exact (Vee.cons ha ha0 h').mono_right (by grind)
  · have h₂ := hd.nonneg_add ((hdC' i m).trans_eq ha) (h₁.le hd hdC')
    rcases h₁.neg with ⟨-, h⟩ | h <;> grind
  · grind

omit [Fintype K] [DecidableEq V] in
/-- A nonnegative entry can be replaced if a shortest path goes through `m`, and the way from there
does not need the entry. -/
private theorem vee_of_nonneg_step (h : HasVees C d) (hc : C i j = c) (hd : IsDistanceMatrix d)
    (hC : ∀ i j, d i j ≤ C i j) (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (hdC' : ∀ i j, d i j ≤ C' i j) (hc0 : 0 ≤ c)
    (hz : ∀ u, Walk (fun i j => C' j i) (0 ≤ ·) u j 0 → Walk (fun i j => C' j i) (0 ≤ ·) j u 0 →
      u = j)
    (hmj : m ≠ j) (ha : d i m ≤ (a : WithTop G)) (hb : Vee C' m j b) (hb0 : 0 ≤ b ∨ a < 0)
    (hab : a + b ≤ c) : Vee C' i j c := by
  obtain ⟨u, α, β, h₁, h₂, h₃⟩ := hb
  have hβ := h₂.nonneg
  obtain ⟨v, hv, hva⟩ := WithTop.le_coe_iff.mp (hd.le_add ha (h₁.le hd hdC'))
  rcases (h i u v hv).cut hc hd hC hC' hdC' with ⟨z, p, r, g₁, g₂, g₃⟩ | ⟨h0, -⟩ |
    ⟨-, z, p, p', r, g₁, g₂, g₃, g₄⟩
  · exact ⟨z, p, β + r, g₁, h₂.append g₂, by grind⟩
  · exact absurd hc0 (not_le.mpr h0)
  · have hr := g₃.nonneg
    have h₅ := hd.nonneg_add (g₁.le hd hdC') ((Walk.unflip g₂).le hd hdC')
    have h₆ : r = 0 ∧ β = 0 := by constructor <;> grind
    obtain ⟨rfl, rfl⟩ := h₆
    have hu : u = j := hz u g₃ h₂
    subst hu
    rcases h₁.neg with ⟨rfl, -⟩ | h₇
    · exact absurd rfl hmj
    · grind

/-! ### No two time-points are at a fixed distance for a range of durations -/

/-- The schedules for given durations. -/
private def Sched (N : ExtendedSTNU V K G) (ω : K → G) (s : V → G) : Prop :=
  ∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j

private theorem Sched.le {s : V → G} (h : N.Sched ω s) (hc : N.projection ω x y ≤ (c : WithTop G)) :
    s y ≤ s x + c := by
  have := (h x y).trans (add_le_add_right hc _)
  exact_mod_cast this

/-- A range of durations for every link. -/
private structure IsBox (N : ExtendedSTNU V K G) (lo hi : K → G) : Prop where
  lower_le : ∀ k, N.lower k ≤ lo k
  lt : ∀ k, lo k < hi k
  le_upper : ∀ k, hi k ≤ N.upper k

private theorem IsBox.eq_of_le {lo hi : K → G} (hB : N.IsBox lo hi) (hN : N.WellFormed)
    (hfix : N.OnlyLinksFix) (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s)
    (h : ∀ ω, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) → ∀ s, N.Sched ω s → s y ≤ s x + a ∧ s x ≤ s y + b)
    (hab : a + b ≤ 0) : x = y := by
  classical
  by_contra hne
  have sit : ∀ {ω : K → G}, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) → N.IsSituation ω := fun h k =>
    ⟨(hB.lower_le k).trans (h k).1, (h k).2.trans (hB.le_upper k)⟩
  have pos : ∀ {ω : K → G}, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) → ∀ k, 0 < ω k := fun h k =>
    (hN.lower_pos k).trans_le (sit h k).1
  have h₀ : ∀ k, lo k ≤ lo k ∧ lo k ≤ hi k := fun k => ⟨le_rfl, (hB.lt k).le⟩
  have hl : N.IsLinked x y := by
    by_contra hl
    obtain ⟨s, hs, hsa⟩ := hfix lo (sit h₀) x y hl a
    have := h lo h₀ s hs
    grind
  obtain ⟨s₀, hs₀⟩ := hS lo (sit h₀)
  obtain ⟨k, hk⟩ := exists_duration_eq_of_isLinked hN.tgt_injective hl hne hs₀ (pos h₀)
  have h₁ : ∀ l, lo l ≤ Function.update lo k (hi k) l ∧ Function.update lo k (hi k) l ≤ hi l := by
    intro l
    rcases eq_or_ne l k with rfl | hl
    · simp [(hB.lt l).le]
    · simp [hl, (hB.lt l).le]
  obtain ⟨s₁, hs₁⟩ := hS _ (sit h₁)
  have := hk hs₀ hs₁ (pos h₀) (pos h₁) (fun l hl => by simp [hl]) (by
    have := h _ h₀ _ hs₀; have := h _ h₁ _ hs₁; grind)
  rw [Function.update_self] at this
  exact (hB.lt k).ne' this

/-! ### Bounds that need the entry -/

/-- A path from `x` to `i` of weight `r`, for all durations in some range. If the range of `k` is
not all of its durations, the path goes from `x` to a wait for `k` first. -/
private structure Back (N : ExtendedSTNU V K G) (i x : V) (r : G) (lo hi : K → G) : Prop where
  box : N.IsBox lo hi
  act : ∀ k, ¬ (lo k = N.lower k ∧ hi k = N.upper k) → ∀ ω, N.IsSituation ω → ∀ s,
    N.Sched ω s → s (N.act k) < s x
  tgt : ∀ k, ¬ (lo k = N.lower k ∧ hi k = N.upper k) → ∀ ω, N.IsSituation ω → ω k = N.lower k →
    ∀ s, N.Sched ω s → s (N.tgt k) ≤ s x
  ne : ∀ k, ¬ (lo k = N.lower k ∧ hi k = N.upper k) → x ≠ N.tgt k
  le : ∀ ω, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) → ∀ s, N.Sched ω s → s i ≤ s x + r

omit [AddCommGroup G] [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
private theorem IsBox.isSituation {lo hi : K → G} (h : N.IsBox lo hi)
    (hω : ∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) : N.IsSituation ω := fun k =>
  ⟨(h.lower_le k).trans (hω k).1, (hω k).2.trans (h.le_upper k)⟩

private theorem Back.cons {lo hi : K → G} (h : N.Back i z a lo hi)
    (hlt : ∀ k, N.lower k < N.upper k)
    (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s)
    (hc : ∀ ω, N.IsSituation ω → N.projection ω x z ≤ (c : WithTop G)) (h0 : c < 0) :
    N.Back i x (c + a) lo hi where
  box := h.box
  act k hk ω hω s hs := by have := h.act k hk ω hω s hs; have := hs.le (hc ω hω); grind
  tgt k hk ω hω hωk s hs := by have := h.tgt k hk ω hω hωk s hs; have := hs.le (hc ω hω); grind
  ne k hk := by
    rintro rfl
    have hω : N.IsSituation N.lower := fun k => ⟨le_rfl, (hlt k).le⟩
    obtain ⟨s, hs⟩ := hS _ hω
    have := h.tgt k hk _ hω rfl s hs
    have := hs.le (hc _ hω)
    grind
  le ω hω s hs := by
    have := h.le ω hω s hs
    have := hs.le (hc ω (h.box.isSituation hω))
    grind

private theorem Sched.wait {s : V → G} (h : N.Sched ω s) (hq : N.wait x k = c) :
    s (N.act k) ≤ s x + max c (-ω k) :=
  h.le ((projection_wait x k).trans (by rw [hq]; exact_mod_cast le_rfl))

/-- The wait of `x` for `k` ends before the link does. -/
private theorem Back.wait_act {lo hi : K → G} (h : N.Back i (N.act k) a lo hi)
    (hN : N.WellFormed) (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s) (hx : x ≠ N.tgt k)
    (hq : N.wait x k = c) (hc : -c < N.upper k) : ∃ lo hi, N.Back i x (c + a) lo hi ∧
      ∀ ω, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) → ∀ s, N.Sched ω s →
        s (N.act k) ≤ s x + c ∧ s i ≤ s (N.act k) + a := by
  classical
  have hB := h.box
  have h₀ : ∀ k, lo k ≤ lo k ∧ lo k ≤ hi k := fun k => ⟨le_rfl, (hB.lt k).le⟩
  obtain ⟨s₀, hs₀⟩ := hS lo (hB.isSituation h₀)
  have hk : lo k = N.lower k ∧ hi k = N.upper k := by
    by_contra hk
    exact lt_irrefl _ (h.act k hk lo (hB.isSituation h₀) s₀ hs₀)
  have hlt := hB.lt k
  have hc0 := hN.neg_of_wait hq
  have bef : ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s (N.act k) < s x := fun ω hω s hs => by
    have := hs.wait hq
    have := (hN.lower_pos k).trans_le (hω k).1
    grind
  have box : ∀ ω : K → G, (∀ l, Function.update lo k (max (lo k) (-c)) l ≤ ω l ∧ ω l ≤ hi l) →
      (∀ l, lo l ≤ ω l ∧ ω l ≤ hi l) ∧ -c ≤ ω k := fun ω hω => by
    have hk := (hω k).1
    simp only [Function.update_self] at hk
    refine ⟨fun l => ?_, by grind⟩
    have := hω l
    rcases eq_or_ne l k with rfl | hl
    · grind
    · simpa [hl] using this
  refine ⟨Function.update lo k (max (lo k) (-c)), hi, ⟨⟨fun l => ?_, fun l => ?_, hB.le_upper⟩,
    fun l hl ω hω s hs => ?_, fun l hl ω hω hωl s hs => ?_, fun l hl => ?_, fun ω hω s hs => ?_⟩,
    fun ω hω s hs => ?_⟩
  · rcases eq_or_ne l k with rfl | hl
    · simp [hB.lower_le l]
    · simp [hl, hB.lower_le l]
  · rcases eq_or_ne l k with rfl | hl
    · simp only [Function.update_self]; grind
    · simp [hl, hB.lt l]
  · have := bef ω hω s hs
    rcases eq_or_ne l k with rfl | hlk
    · exact this
    · exact (h.act l (by simpa [hlk] using hl) ω hω s hs).trans this
  · rcases eq_or_ne l k with rfl | hlk
    · have h₁ := hs.wait hq
      have h₂ := hs.le (projection_act_tgt l)
      have h₃ : ¬ -c ≤ N.lower l := fun h₃ => hl ⟨by simp [hk.1, h₃], hk.2⟩
      grind
    · exact (h.tgt l (by simpa [hlk] using hl) ω hω hωl s hs).trans (bef ω hω s hs).le
  · rcases eq_or_ne l k with rfl | hlk
    · exact hx
    · rintro rfl
      have hω : N.IsSituation (Function.update lo l (N.lower l)) := fun m => by
        have := hB.isSituation h₀ m
        rcases eq_or_ne m l with rfl | hm
        · simp [(hB.lower_le m).trans ((hB.lt m).le.trans (hB.le_upper m))]
        · simpa [hm] using this
      obtain ⟨s, hs⟩ := hS _ hω
      have := h.tgt l (by simpa [hlk] using hl) _ hω (by simp) s hs
      have := bef _ hω s hs
      grind
  · obtain ⟨h₁, h₂⟩ := box ω hω
    have := h.le ω h₁ s hs
    have := hs.wait hq
    grind
  · obtain ⟨h₁, h₂⟩ := box ω hω
    have := hs.wait hq
    exact ⟨by grind, h.le ω h₁ s hs⟩

/-- The link `k` ends before the wait of `x` for it does. -/
private theorem Back.wait_tgt {lo hi : K → G} (h : N.Back i (N.tgt k) a lo hi)
    (hq : N.wait x k = c) (hc : N.lower k < -c) :
    ∃ hi', N.IsBox lo hi' ∧ (∀ l, l ≠ k → hi' l = hi l) ∧
      ∀ ω, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi' k) → ∀ s, N.Sched ω s →
        s (N.tgt k) ≤ s x + 0 ∧ s i ≤ s (N.tgt k) + a := by
  classical
  have hB := h.box
  have hk : lo k = N.lower k ∧ hi k = N.upper k := by
    by_contra hk
    exact h.ne k hk rfl
  have hlt := hB.lt k
  refine ⟨Function.update hi k (min (hi k) (-c)), ⟨hB.lower_le, fun l => ?_, fun l => ?_⟩,
    fun l hl => by simp [hl], fun ω hω s hs => ?_⟩
  · rcases eq_or_ne l k with rfl | hl
    · simp only [Function.update_self]; grind
    · simp [hl, hB.lt l]
  · rcases eq_or_ne l k with rfl | hl
    · simp [hB.le_upper l]
    · simp [hl, hB.le_upper l]
  · have h₁ := (hω k).2
    simp only [Function.update_self] at h₁
    have h₂ := hs.wait hq
    have h₃ := hs.le (projection_act_tgt k)
    refine ⟨by grind, h.le ω (fun l => ?_) s hs⟩
    have := hω l
    rcases eq_or_ne l k with rfl | hl
    · grind
    · simpa [hl] using this

/-- The same as a path from `x`, if the path from the end of `k` is there for all durations. -/
private theorem back_of_wait_tgt (hN : N.WellFormed)
    (hlt : ∀ k, N.lower k < N.upper k)
    (hx : x ≠ N.tgt k) (hq : N.wait x k = c) (hc : N.lower k < -c)
    (h : ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s i ≤ s (N.tgt k) + a) :
    ∃ lo hi, N.Back i x a lo hi := by
  classical
  have h' : N.Back i (N.tgt k) a N.lower N.upper := ⟨⟨fun _ => le_rfl, hlt, fun _ => le_rfl⟩,
    fun k hk => absurd ⟨rfl, rfl⟩ hk, fun k hk => absurd ⟨rfl, rfl⟩ hk,
    fun k hk => absurd ⟨rfl, rfl⟩ hk, fun ω hω => h ω hω⟩
  have hc0 : c < 0 := by have := hN.lower_pos k; grind
  obtain ⟨hi, hB, hh, hle⟩ := h'.wait_tgt hq hc
  refine ⟨_, hi, hB, fun l hl ω hω s hs => ?_, fun l hl ω hω hωl s hs => ?_, fun l hl => ?_,
    fun ω hω s hs => ?_⟩
  · obtain rfl : l = k := by_contra fun h => hl ⟨rfl, hh l h⟩
    have := hs.wait hq
    have := (hN.lower_pos l).trans_le (hω l).1
    grind
  · obtain rfl : l = k := by_contra fun h => hl ⟨rfl, hh l h⟩
    have := hs.wait hq
    have := hs.le (projection_act_tgt l)
    grind
  · obtain rfl : l = k := by_contra fun h => hl ⟨rfl, hh l h⟩
    exact hx
  · have := hle ω hω s hs
    grind

/-! ### Every bound is reached without the entry, or needs it -/

section Main
variable [DecidableEq K] {dd : (K → G) → V → V → WithTop G}

omit [IsOrderedAddMonoid G] in
private theorem projection_eq_without : N.projection ω x z =
    (N.without (.inl (i, j))).projection ω x z ⊓ if x = i ∧ z = j then N.req i j else ⊤ := by
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_inf_iff, le_projection_without, le_projection_iff]
  by_cases h : x = i ∧ z = j
  · obtain ⟨rfl, rfl⟩ := h
    simp; tauto
  · have : (Sum.inl (i, j) : Entry V K) ≠ .inl (x, z) := by rintro ⟨⟩; exact h ⟨rfl, rfl⟩
    simp [h, this]

omit [IsOrderedAddMonoid G] in
private theorem nonnegPart_without (hδ : N.req i j = δ) (h : N.nonnegPart x z = c) :
    (N.without (.inl (i, j))).nonnegPart x z = c ∨ x = i ∧ z = j ∧ c = δ := by
  obtain ⟨h₁, h₂⟩ := nonnegPart_eq h
  rw [projection_eq_without (i := i) (j := j)] at h₁
  rcases min_choice ((N.without (.inl (i, j))).projection N.upper x z)
    (if x = i ∧ z = j then N.req i j else ⊤) with h₃ | h₃
  · left
    have : (N.without (.inl (i, j))).projection N.upper x z = c := h₃.symm.trans h₁
    unfold nonnegPart
    rw [show (N.without (.inl (i, j))).upper = N.upper from rfl, this,
      ite_eq_left (by exact_mod_cast h₂)]
  · right
    have h₄ := h₃.symm.trans h₁
    split_ifs at h₄ with hx
    · exact ⟨hx.1, hx.2, by rw [hδ] at h₄; exact_mod_cast h₄.symm⟩
    · simp at h₄

omit [IsOrderedAddMonoid G] in
private theorem negPart_without (hδ : N.req i j = δ) (h0 : 0 ≤ δ) (h : N.negPart x z = c) :
    (N.without (.inl (i, j))).negPart x z = c := by
  obtain ⟨h₁, h₂⟩ := negPart_eq h
  rw [projection_eq_without (i := i) (j := j)] at h₁
  rcases min_choice ((N.without (.inl (i, j))).projection N.lower x z)
    (if x = i ∧ z = j then N.req i j else ⊤) with h₃ | h₃
  · have : (N.without (.inl (i, j))).projection N.lower x z = c := h₃.symm.trans h₁
    unfold negPart
    rw [show (N.without (.inl (i, j))).lower = N.lower from rfl, this,
      ite_eq_left (by exact_mod_cast h₂)]
  · have h₄ := h₃.symm.trans h₁
    split_ifs at h₄ with hx
    · rw [hδ] at h₄
      have : δ = c := by exact_mod_cast h₄
      grind
    · simp at h₄

omit [DecidableEq K] in
/-- The distances of a schedule are at most the entries. -/
private theorem Sched.sub_le {s : V → G} (h : N.Sched ω s) (i j : V) :
    ((s j - s i : G) : WithTop G) ≤ N.projection ω i j :=
  ForMathlib.WithTop.coe_le_coe_add_iff.mp (h i j)

omit [DecidableEq K] in
/-- Schedules respect walks along nonnegative entries. -/
private theorem Sched.walk {s : V → G} (h : N.Sched ω s) (hω : Good N ω)
    (hw : Walk (fun i j => N.nonnegPart j i) (0 ≤ ·) y x b) : s y ≤ s x + b := by
  obtain ⟨b', hb', hw⟩ := hω.walk hw
  have := hw.unflip.le (isDistanceMatrix_sub s) h.sub_le
  norm_cast at this
  grind

/-- Walks along nonnegative entries. -/
private theorem walk_or_back (hδ : N.req i j = δ)
    (hw : Walk (fun i j => N.nonnegPart j i) (0 ≤ ·) y x b) :
    Walk (fun x z => (N.without (.inl (i, j))).nonnegPart z x) (0 ≤ ·) y x b ∨
      ∃ r, r + δ ≤ b ∧ Walk (fun i j => N.nonnegPart j i) (0 ≤ ·) i x r := by
  induction hw with
  | nil => exact .inl (.nil _)
  | cons hc h0 h ih =>
    rcases ih with ih | ⟨r, hr, ih⟩
    · rcases nonnegPart_without hδ hc with h' | ⟨rfl, rfl, rfl⟩
      · exact .inl (.cons h' h0 ih)
      · exact .inr ⟨_, (add_comm _ _).le, h⟩
    · exact .inr ⟨r, by grind, ih⟩

/-- **The dichotomy.** Each bound that the rounds find is reached without the entry from `i` to `j`,
or it comes from a path to `i`. -/
private theorem vee_or_back [Fintype V] (D : N.Dists dd) (hN : N.WellFormed)
    (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s) (hlt : ∀ k, N.lower k < N.upper k)
    (hδ : N.req i j = δ) (h0 : 0 ≤ δ) (n : ℕ) :
    ∀ x (w : G), (N.worstStep fun z => N.nonnegDist ks z j)^[n]
      (fun z => N.nonnegDist ks z j) x ≤ w →
      (∀ ω, N.IsSituation ω → Vee ((N.without (.inl (i, j))).projection ω) x j w) ∨
        ∃ r lo hi, r + δ ≤ w ∧ N.Back i x r lo hi := by
  have hp := isPart_without N (.inl (i, j))
  have hM := hp.wellFormed hN
  have low := fun ω hω i j => (D.le ω hω i j).trans (hp.projection_le (ω := ω) i j)
  have base : ∀ {x} {w : G}, N.nonnegDist ks x j ≤ w →
      (∃ b ≤ w, Walk (fun x z => (N.without (.inl (i, j))).nonnegPart z x) (0 ≤ ·) j x b) ∨
        ∃ r, r + δ ≤ w ∧ ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s i ≤ s x + r := by
    intro x w h
    obtain ⟨b, hb, h⟩ := exists_walk_of_nonnegDist h
    rcases walk_or_back hδ h with h | ⟨r, hr, h⟩
    · exact .inl ⟨b, hb, h⟩
    · exact .inr ⟨r, by grind, fun ω hω s hs => hs.walk (hN.good hω) h⟩
  have full : N.IsBox N.lower N.upper := ⟨fun _ => le_rfl, hlt, fun _ => le_rfl⟩
  induction n with
  | zero =>
    intro x w h
    rcases base h with ⟨b, hb, h⟩ | ⟨r, hr, h⟩
    · refine .inl fun ω hω => ?_
      obtain ⟨b', hb', h⟩ := (hM.good hω).walk h
      exact ⟨x, 0, b', .nil _, h, by grind⟩
    · exact .inr ⟨r, _, _, hr, full, fun k hk => absurd ⟨rfl, rfl⟩ hk,
        fun k hk => absurd ⟨rfl, rfl⟩ hk, fun k hk => absurd ⟨rfl, rfl⟩ hk, fun ω hω => h ω hω⟩
  | succ n ih =>
    intro x w h
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top w), Finset.inf_le_iff (WithTop.coe_lt_top w)] at h
    rcases h with (h | ⟨z, -, h⟩) | ⟨k, -, h⟩
    · exact ih x w h
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      have hc0 := (negPart_eq hc).2
      rcases ih z e he.le with ih | ⟨r, lo, hi, hr, ih⟩
      · refine .inl fun ω hω => ?_
        obtain ⟨c', hc', h0, hp⟩ := (hM.good hω).negPart (negPart_without hδ h0 hc)
        exact (Vee.cons hp h0 (ih ω hω)).mono_right (by grind)
      · refine .inr ⟨c + r, lo, hi, by grind, ih.cons hlt hS (fun ω hω => ?_) hc0⟩
        obtain ⟨c', hc', -, hp⟩ := (hN.good hω).negPart hc
        rw [hp]; exact_mod_cast hc'
    · obtain ⟨h₁, h₂⟩ := sup_le_iff.mp h
      obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le h₂
      have hq0 := hN.neg_of_wait hq
      have hk := hlt k
      by_cases hx : x = N.tgt k
      · subst hx
        rcases base h₁ with ⟨b, hb, g⟩ | ⟨r, hr, g⟩
        · refine .inl fun ω hω => ?_
          obtain ⟨b', hb', g⟩ := (hM.good hω).walk g
          exact ⟨_, 0, b', .nil _, g, by grind⟩
        · exact .inr ⟨r, _, _, hr, full, fun k hk => absurd ⟨rfl, rfl⟩ hk,
            fun k hk => absurd ⟨rfl, rfl⟩ hk, fun k hk => absurd ⟨rfl, rfl⟩ hk, fun ω hω => g ω hω⟩
      by_cases hqu : -q < N.upper k
      · rcases ih _ e he.le with ih | ⟨r, lo, hi, hr, ih⟩
        · by_cases hql : N.lower k < -q
          · rcases base h₁ with ⟨b, hb, g⟩ | ⟨r, hr, g⟩
            · exact .inl fun ω hω => vee_of_wait hM hω (D.ref ω hω) (low ω hω) hq
                (fun _ => ⟨b, hb, g⟩) fun _ => ⟨e, hqe, ih ω hω⟩
            · obtain ⟨lo, hi, hB⟩ := back_of_wait_tgt hN hlt hx hq hql g
              exact .inr ⟨r, lo, hi, hr, hB⟩
          · refine .inl fun ω hω => ?_
            have hpr := projection_wait (N := N.without (.inl (i, j))) (ω := ω) x k
            rw [show (N.without (.inl (i, j))).wait x k = q from hq, ← WithTop.coe_max] at hpr
            obtain ⟨c, hc, hcq⟩ := WithTop.le_coe_iff.mp hpr
            have := (hω k).1
            exact (Vee.cons hc (by grind) (ih ω hω)).mono_right (by grind)
        · obtain ⟨lo, hi, hB, -⟩ := ih.wait_act hN hS hx hq hqu
          exact .inr ⟨q + r, lo, hi, by grind, hB⟩
      · rcases base h₁ with ⟨b, hb, g⟩ | ⟨r, hr, g⟩
        · refine .inl fun ω hω => vee_of_wait hM hω (D.ref ω hω) (low ω hω) hq
            (fun _ => ⟨b, hb, g⟩) fun h => ?_
          have := (hω k).2
          grind
        · obtain ⟨lo, hi, hB⟩ := back_of_wait_tgt hN hlt hx hq (by grind) g
          exact .inr ⟨r, lo, hi, hr, hB⟩

/-! ### Requirements -/

omit [DecidableEq K] in
/-- A walk of weight zero along nonnegative entries has weight zero for all durations. -/
private theorem Sched.le_of_walk_zero {ω' : K → G} {s : V → G} (h : N.Sched ω' s)
    (hN : N.WellFormed) (hω : ∀ k, 0 < ω k)
    (hw : Walk (fun i j => N.projection ω j i) (0 ≤ ·) y x w) (hw0 : w ≤ 0) : s y ≤ s x := by
  induction hw with
  | nil => rfl
  | @cons y z x c w hc h0 hw ih =>
    have := hw.nonneg
    obtain rfl : c = 0 := by grind
    have h₁ : N.req z y ≤ ((0 : G) : WithTop G) := by
      have h₂ : 0 ≤ N.projection ω z y := by rw [hc]; exact_mod_cast le_rfl
      rcases projection_le_coe_iff.mp hc.le with h | ⟨k, ⟨-, -, h⟩ | ⟨ha, h⟩⟩
      · exact h
      · exact absurd (hω k) (not_lt.mpr h)
      · have h₃ := ((projection_nonneg_iff hω).mp h₂).2 k ha
        rcases h with ⟨ht, -⟩ | h
        · exact absurd ht h₃.1
        · have h₄ := le_antisymm (le_sup_left.trans h) h₃.2
          have h₅ := hN.wait_neg z k (by rw [h₄]; simp)
          exact absurd h₅ (not_lt.mpr h₃.2)
    have := h.le ((projection_le_req z y).trans h₁)
    grind

omit [IsOrderedAddMonoid G] [DecidableEq K] in
/-- If only the entry from `i` to `j` changes and its work was the bound `c`, then there still is a
vee-path of weight `c`, or the entry was `c`. -/
private theorem Dists.vee_or_eq (D : N.Dists dd) (hω : N.IsSituation ω)
    (hle : ∀ i j, N.projection ω i j ≤ C' i j)
    (hne : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = N.projection ω x y)
    (heq : N.projection ω i j = C' i j ⊓ (c : WithTop G)) :
    Vee C' i j c ∨ N.projection ω i j = c := by
  by_cases hc : C' i j ≤ N.projection ω i j
  · left
    rw [eq_of_entry hne (le_antisymm hc (hle _ _))]
    obtain ⟨v, hv, hvc⟩ := WithTop.le_coe_iff.mp
      ((D.le ω hω i j).trans (heq.trans_le inf_le_right))
    exact (D.vees ω hω i j v hv).mono_right hvc
  · right
    rw [heq] at hc ⊢
    exact inf_eq_right.mpr (le_of_not_ge fun h => hc (le_inf le_rfl h))

/-- A nonnegative requirement is not needed if a shortest path goes through a time-point from which
one can go on without it. -/
private theorem vee_through (D : N.Dists dd) (hN : N.WellFormed)
    (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s) (hlt : ∀ k, N.lower k < N.upper k)
    (hfix : N.OnlyLinksFix) (hδ : N.req i j = δ) (h0 : 0 ≤ δ) (hω : N.IsSituation ω) (hmj : m ≠ j)
    (ha : dd ω i m ≤ (a : WithTop G)) (hb : Vee ((N.without (.inl (i, j))).projection ω) m j b)
    (hb0 : 0 ≤ b ∨ a < 0) (hab : a + b ≤ δ) :
    Vee ((N.without (.inl (i, j))).projection ω) i j δ := by
  have hp := isPart_without N (.inl (i, j))
  have hM := hp.wellFormed hN
  have ne : ∀ x y, ¬ (x = i ∧ y = j) →
      (N.without (.inl (i, j))).projection ω x y = N.projection ω x y := fun x y hxy => by
    rw [projection_eq_without (N := N) (i := i) (j := j) (x := x) (z := y)]; simp [hxy]
  rcases D.vee_or_eq hω (hp.projection_le) ne (c := δ)
    (by rw [projection_eq_without (i := i) (j := j)]; simp [hδ]) with h | hc
  · exact h
  · refine vee_of_nonneg_step (D.vees ω hω) hc (D.ref ω hω) (D.le ω hω) ne
      (fun i j => (D.le ω hω i j).trans (hp.projection_le i j)) h0 (fun u h₁ h₂ => ?_)
      hmj ha hb hb0 hab
    have full : N.IsBox N.lower N.upper := ⟨fun _ => le_rfl, hlt, fun _ => le_rfl⟩
    refine full.eq_of_le hN hfix hS (a := 0) (b := 0) (fun ω' hω' s hs => ?_) (by simp)
    have hs' : (N.without (.inl (i, j))).Sched ω' s := fun x y =>
      (hs x y).trans (add_le_add_right (hp.projection_le _ _) _)
    have hpos := (hM.good hω).pos
    exact ⟨by simpa using hs'.le_of_walk_zero hM hpos h₂ le_rfl,
      by simpa using hs'.le_of_walk_zero hM hpos h₁ le_rfl⟩

/-- **The quick test is right for nonnegative requirements.** -/
private theorem vee_of_firstStep [Fintype V] {T : V → V → WithTop G} (D : N.Dists dd)
    (hN : N.WellFormed)
    (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s) (hlt : ∀ k, N.lower k < N.upper k)
    (hfix : N.OnlyLinksFix) (hT : ∀ x (w : G), T x j ≤ w → N.worstDist ks x j ≤ w)
    (hδ : N.req i j = δ) (h0 : 0 ≤ δ)
    (h : (N.without (.inl (i, j))).firstStep T i j ≤ δ) (hω : N.IsSituation ω) :
    Vee ((N.without (.inl (i, j))).projection ω) i j δ := by
  have hp := isPart_without N (.inl (i, j))
  have hM := hp.wellFormed hN
  have low := fun i j => (D.le ω hω i j).trans (hp.projection_le (ω := ω) i j)
  have hd := D.ref ω hω
  have through : ∀ {m} {a b : G}, m ≠ j → dd ω i m ≤ (a : WithTop G) →
      Vee ((N.without (.inl (i, j))).projection ω) m j b → (0 ≤ b ∨ a < 0) → a + b ≤ δ →
      Vee ((N.without (.inl (i, j))).projection ω) i j δ :=
    vee_through D hN hS hlt hfix hδ h0 hω
  have dich : ∀ {x} {w : G}, T x j ≤ w → _ := fun {x w} h =>
    vee_or_back D hN hS hlt hδ h0 ks.length x w (hT x w h)
  -- A way back to `i` would put two time-points at a fixed distance.
  have back : ∀ {m} {a r : G} {lo hi}, N.IsBox lo hi → i ≠ m →
      (∀ ω, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) → ∀ s, N.Sched ω s → s m ≤ s i + a ∧ s i ≤ s m + r) →
      a + r ≤ 0 → False := fun hB him h har => him (hB.eq_of_le hN hfix hS h har)
  rw [firstStep, inf_le_iff, Finset.inf_le_iff (WithTop.coe_lt_top δ),
    Finset.inf_le_iff (WithTop.coe_lt_top δ)] at h
  rcases h with ⟨z, -, h⟩ | ⟨k, -, h⟩
  · split_ifs at h with hz
    · simp at h
    rcases inf_le_iff.mp h with h | h
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      rcases dich he.le with ih | ⟨r, lo, hi, hr, hB⟩
      · obtain ⟨c', hc', h0', hp'⟩ := (hM.good hω).negPart hc
        exact (Vee.cons hp' h0' (ih ω hω)).mono_right (by grind)
      · refine (back (a := c) hB.box (Ne.symm hz) (fun ω' hω' s hs => ⟨?_, hB.le ω' hω' s hs⟩)
          (by grind)).elim
        obtain ⟨c', hc', -, hp'⟩ := (hM.good (hB.box.isSituation hω')).negPart hc
        exact hs.le ((hp.projection_le _ _).trans (hp'.trans_le (by exact_mod_cast hc')))
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      obtain ⟨he₁, he₂⟩ := sup_le_iff.mp he.le
      have he0 : 0 ≤ e := by exact_mod_cast he₂
      rcases dich he₁ with ih | ⟨r, lo, hi, hr, hB⟩
      · obtain ⟨c', hc', h0', hp'⟩ := (hM.good hω).nonnegPart hc
        by_cases hzj : z = j
        · subst hzj
          exact ⟨i, 0, c' + 0, .nil _, .cons hp' h0' (.nil _), by grind⟩
        · exact through hzj ((low i z).trans (hp'.trans_le (by exact_mod_cast hc'))) (ih ω hω)
            (.inl he0) hce
      · refine (back (a := c) hB.box (Ne.symm hz) (fun ω' hω' s hs => ⟨?_, hB.le ω' hω' s hs⟩)
          (by grind)).elim
        obtain ⟨c', hc', -, hp'⟩ := (hM.good (hB.box.isSituation hω')).nonnegPart hc
        exact hs.le ((hp.projection_le _ _).trans (hp'.trans_le (by exact_mod_cast hc')))
  · split_ifs at h with hik
    · simp at h
    obtain ⟨h₁, h₂⟩ := sup_le_iff.mp h
    obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le h₂
    replace hq : N.wait i k = q := hq
    change N.tgt k ≠ i at hik
    have hq0 := hN.neg_of_wait hq
    have hk := hlt k
    have hωk := hω k
    have hpos := hN.lower_pos k
    have hia : i ≠ N.act k := by
      rintro rfl
      obtain ⟨s, hs⟩ := hS ω hω
      have := hs.wait hq
      grind
    -- the wait of `i` for `k`, without the entry
    have hpr := projection_wait (N := N.without (.inl (i, j))) (ω := ω) i k
    rw [show (N.without (.inl (i, j))).wait i k = q from hq, ← WithTop.coe_max] at hpr
    obtain ⟨c, hc, hcq⟩ := WithTop.le_coe_iff.mp hpr
    have onAct : -ω k ≤ q → -q < N.upper k →
        Vee ((N.without (.inl (i, j))).projection ω) i j δ := by
      intro hle hqu
      rcases dich he.le with ih | ⟨r, lo, hi, hr, hB⟩
      · exact (Vee.cons hc (by grind) (ih ω hω)).mono_right (by grind)
      · obtain ⟨lo, hi, hB', hle'⟩ := hB.wait_act hN hS (Ne.symm hik) hq hqu
        exact (back hB'.box hia hle' (by grind)).elim
    by_cases hle : q ≤ -ω k ∧ N.lower k < -q
    swap
    · exact onAct (by grind) (by grind)
    · rcases dich (h₁.trans' le_sup_left) with ih | ⟨r, lo, hi, hr, hB⟩
      · obtain ⟨l, hl, hlk⟩ := WithTop.le_coe_iff.mp (projection_act_tgt
          (N := N.without (.inl (i, j))) (ω := ω) k)
        by_cases hkj : N.tgt k = j
        · have hl0 : 0 ≤ l := by
            have h₁ := (low _ _).trans_eq hl
            have h₂ := (low (N.tgt k) (N.act k)).trans (projection_tgt_act k)
            have := hd.nonneg_add h₁ h₂
            grind
          have hl' : (N.without (.inl (i, j))).projection ω (N.act k) j = l := hkj ▸ hl
          exact ⟨N.act k, c + 0, l + 0, .cons hc (by grind) (.nil _), .cons hl' hl0 (.nil _),
            by grind⟩
        · refine through (a := 0) hkj ?_ (ih ω hω) (.inl h0) (by simp)
          exact (hd.le_add ((low _ _).trans_eq hc) ((low _ _).trans_eq hl)).trans
            (by exact_mod_cast (by grind : c + l ≤ 0))
      · obtain ⟨hi', hB', -, hle'⟩ := hB.wait_tgt hq hle.2
        exact (back hB' (Ne.symm hik) hle' (by grind)).elim

/-- What the tables `T` and `Q` have to satisfy. -/
private structure Tables (N : ExtendedSTNU V K G) (T : V → V → WithTop G) (Q : V → K → WithTop G) :
    Prop where
  dist : ∀ {x y} {w : G}, T x y ≤ w ↔ ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s y ≤ s x + w
  wait : ∀ {x k} {w : G}, Q x k ≤ w → ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s →
    s (N.act k) ≤ s x + max w (-ω k)
  neg : ∀ {x k}, Q x k ≠ ⊤ → Q x k < 0
  le_wait : ∀ x k, Q x k ≤ N.wait x k
  le_upper : ∀ k, Q (N.tgt k) k ≤ ((-N.upper k : G) : WithTop G)
  le_add : ∀ x z k, Q x k ≤ N.negPart x z + Q z k

variable {T : V → V → WithTop G} {Q : V → K → WithTop G}

omit [DecidableEq K] in
private theorem Tables.dist_act_neg (h : N.Tables T Q) (hN : N.WellFormed)
    (hQ : Q x k ≤ (w : WithTop G)) :
    ∃ c : G, c < 0 ∧ T x (N.act k) ≤ c := by
  obtain ⟨v, hv, -⟩ := WithTop.le_coe_iff.mp hQ
  have hv0 : v < 0 := by
    have := h.neg (x := x) (k := k) (by simp [hv])
    rw [hv] at this
    exact_mod_cast this
  have hp := hN.lower_pos k
  refine ⟨max v (-N.lower k), by grind, h.dist.mpr fun ω hω s hs => ?_⟩
  have := h.wait hv.le ω hω s hs
  have := (hω k).1
  grind

/-- With negative requirements the test needs no assumptions about fixed distances. -/
private theorem vee_of_firstStep_neg [Fintype V] (D : N.Dists dd) (hN : N.WellFormed)
    (hT : ∀ {x} {w : G}, T x j ≤ w → dd ω x j ≤ w)
    (hδ : N.req i j = δ) (h0 : δ < 0)
    (h : (N.without (.inl (i, j))).firstStep T i j ≤ δ) (hω : N.IsSituation ω) :
    Vee ((N.without (.inl (i, j))).projection ω) i j δ := by
  have hp := isPart_without N (.inl (i, j))
  have hM := hp.wellFormed hN
  have low := fun i j => (D.le ω hω i j).trans (hp.projection_le (ω := ω) i j)
  have ne : ∀ x y, ¬ (x = i ∧ y = j) →
      (N.without (.inl (i, j))).projection ω x y = N.projection ω x y := fun x y hxy => by
    rw [projection_eq_without (N := N) (i := i) (j := j) (x := x) (z := y)]; simp [hxy]
  rw [firstStep, inf_le_iff, Finset.inf_le_iff (WithTop.coe_lt_top δ),
    Finset.inf_le_iff (WithTop.coe_lt_top δ)] at h
  have big : ∀ {u v : WithTop G}, 0 ≤ u → u ⊔ v ≤ δ → False := fun h₁ h₂ =>
    absurd (h₁.trans (le_sup_left.trans h₂)) (not_le.mpr (by exact_mod_cast h0))
  rcases h with ⟨z, -, h⟩ | ⟨k, -, h⟩
  · split_ifs at h with hz
    · simp at h
    rcases inf_le_iff.mp h with h | h
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      obtain ⟨c', hc', h0', hp'⟩ := (hM.good hω).negPart hc
      rcases D.vee_or_eq hω (hp.projection_le) ne (c := δ)
        (by rw [projection_eq_without (i := i) (j := j)]; simp [hδ]) with h | hc
      · exact h
      · exact vee_of_neg_step (D.vees ω hω) hc (D.ref ω hω) (D.le ω hω) ne low h0 hp' h0'
          (hT he.le) (by grind)
    · exact absurd ((add_nonneg (zero_le_nonnegPart _ _) le_sup_right).trans h)
        (not_le.mpr (by exact_mod_cast h0))
  · split_ifs at h with hik
    · simp at h
    exact (big le_sup_right h).elim

/-! ### The test misses nothing -/

omit [DecidableEq K] in
/-- A bound that a walk along nonnegative entries gives has a first step. -/
private theorem Tables.firstStep_of_walk [Fintype V] (h : N.Tables T Q) (hN : N.WellFormed)
    (hw : Walk N.nonnegPart (0 ≤ ·) x y w) (hxy : x ≠ y) : N.firstStep T x y ≤ w := by
  induction hw with
  | nil => exact absurd rfl hxy
  | @cons x z y c w hc h0 hw ih =>
    have hw0 := hw.nonneg
    by_cases hzx : z = x
    · subst hzx
      exact (ih hxy).trans (by exact_mod_cast (by grind : w ≤ c + w))
    · have hT : T z y ≤ w := h.dist.mpr fun ω hω s hs => hs.walk (hN.good hω) (Walk.unflip
        (C := fun i j => N.nonnegPart j i) hw)
      refine inf_le_left.trans ((Finset.inf_le (Finset.mem_univ z)).trans ?_)
      rw [ite_eq_right hzx, hc]
      refine inf_le_right.trans ?_
      rw [WithTop.coe_add]
      exact add_le_add_right (sup_le hT (by exact_mod_cast hw0)) _

omit [DecidableEq K] in
private theorem Tables.dist_of_iterate [Fintype V] (h : N.Tables T Q) (hN : N.WellFormed) {n : ℕ}
    (hw : (N.worstStep fun z => N.nonnegDist ks z y)^[n] (fun z => N.nonnegDist ks z y) x ≤ w) :
    T x y ≤ w := by
  refine h.dist.mpr fun ω hω s hs => ?_
  obtain ⟨z, a, b, ha, hb, hab⟩ := vee_of_iterate hN hω (isDistanceMatrix_sub s) hs.sub_le n x w hw
  have h₁ := ha.le (isDistanceMatrix_sub s) hs.sub_le
  have h₂ := hb.unflip.le (isDistanceMatrix_sub s) hs.sub_le
  norm_cast at h₁ h₂
  grind

omit [DecidableEq K] in
private theorem Tables.firstStep_of_iterate [Fintype V] (h : N.Tables T Q) (hN : N.WellFormed)
    (hS : ∃ ω, N.IsSituation ω ∧ ∃ s, N.Sched ω s) (hxy : x ≠ y) (n : ℕ) :
    (N.worstStep fun z => N.nonnegDist ks z y)^[n] (fun z => N.nonnegDist ks z y) x ≤ w →
      N.firstStep T x y ≤ w := by
  have base : N.nonnegDist ks x y ≤ w → N.firstStep T x y ≤ w := fun hw => by
    obtain ⟨b, hb, hw⟩ := exists_walk_of_nonnegDist hw
    exact (h.firstStep_of_walk hN (Walk.unflip hw) hxy).trans (by exact_mod_cast hb)
  induction n with
  | zero => exact base
  | succ n ih =>
    intro hw
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top w), Finset.inf_le_iff (WithTop.coe_lt_top w)] at hw
    rcases hw with (hw | ⟨z, -, hw⟩) | ⟨k, -, hw⟩
    · exact ih hw
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hw
      have hzx : z ≠ x := by
        rintro rfl
        obtain ⟨ω, hω, s, hs⟩ := hS
        obtain ⟨c', hc', h0, hp⟩ := (hN.good hω).negPart hc
        have := hs.le hp.le
        grind
      refine inf_le_left.trans ((Finset.inf_le (Finset.mem_univ z)).trans ?_)
      rw [ite_eq_right hzx, hc]
      exact inf_le_left.trans ((add_le_add_right (h.dist_of_iterate hN he.le) _).trans
        (by exact_mod_cast hce))
    · obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hw
      by_cases hkx : N.tgt k = x
      · exact base (hkx ▸ h₁)
      · obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le h₂
        obtain ⟨b, hb, g⟩ := exists_walk_of_nonnegDist h₁
        refine inf_le_right.trans ((Finset.inf_le (Finset.mem_univ k)).trans ?_)
        rw [ite_eq_right hkx, hq]
        refine sup_le (sup_le (h.dist_of_iterate hN (n := 0) h₁)
          (by exact_mod_cast g.nonneg.trans hb)) ?_
        exact (add_le_add_right (h.dist_of_iterate hN he.le) _).trans (by exact_mod_cast hqe)

/-! ### Waits -/

omit [IsOrderedAddMonoid G] in
/-- The negative entries with the time `t` for `k` are those of `N`, or they come from `k`. -/
private theorem negPart_withDuration (hN : N.WellFormed) {t : G} (ht : 0 < t)
    (hc : (N.withDuration k t).negPart x z = c) : N.negPart x z ≤ c ∨
      z = N.act k ∧ (N.tgt k = x ∧ -t ≤ c ∨ N.wait x k ≤ c) := by
  obtain ⟨hc₁, hc₀⟩ := negPart_eq hc
  by_contra! hcon
  obtain ⟨hneg, hk⟩ := hcon
  have hno : ¬ N.projection N.lower x z ≤ c := fun hp => by
    apply hneg.not_ge
    unfold negPart
    rw [ite_eq_left (hp.trans_lt (by exact_mod_cast hc₀))]
    exact hp
  rw [projection_le_coe_iff] at hno
  push Not at hno
  rcases projection_le_coe_iff.mp hc₁.le with h' | ⟨l, ⟨-, -, h'⟩ | ⟨ha, h'⟩⟩
  · exact absurd h' (not_le.mpr hno.1)
  · have hl : 0 < (N.withDuration k t).lower l := by
      rcases eq_or_ne l k with rfl | hl
      · simpa [ExtendedSTNU.withDuration] using ht
      · simpa [ExtendedSTNU.withDuration, hl] using hN.lower_pos l
    grind
  · by_cases hlk : l = k
    · subst hlk
      obtain ⟨h₁, h₂⟩ := hk ha.symm
      rcases h' with ⟨h₃, h₄⟩ | h'
      · have := h₁ h₃
        simp only [ExtendedSTNU.withDuration, Function.update_self] at h₄
        grind
      · exact absurd (le_sup_left.trans h') (not_le.mpr h₂)
    · have h₂ := (hno.2 l).2 ha
      simp only [ExtendedSTNU.withDuration, ne_eq, hlk, not_false_eq_true,
        Function.update_of_ne] at h'
      rcases h' with ⟨h₃, h₄⟩ | h'
      · exact absurd h₄ (not_le.mpr (h₂.1 h₃))
      · exact absurd h' (not_le.mpr h₂.2)

/-- The nonnegative entries with the time `t` for `k` are bounds of `N`, unless they leave the start
of `k`. -/
private theorem Sched.le_of_nonnegPart {s : V → G} (hs : N.Sched ω s)
    (hω : N.IsSituation ω) (hN : N.WellFormed) {t : G} (ht : 0 < t) (hx : x ≠ N.act k)
    (hc : (N.withDuration k t).nonnegPart x z = c) : s z ≤ s x + c := by
  have hpos : ∀ l, 0 < (N.withDuration k t).upper l := fun l => by
    rcases eq_or_ne l k with rfl | hl
    · simpa [ExtendedSTNU.withDuration] using ht
    · simpa [ExtendedSTNU.withDuration, hl] using (hN.lower_pos l).trans_le (hN.lower_le_upper l)
  obtain ⟨h₁, h₂⟩ := nonnegPart_eq hc
  have h₃ : 0 ≤ (N.withDuration k t).projection (N.withDuration k t).upper x z := by
    rw [h₁]; exact_mod_cast h₂
  rcases projection_le_coe_iff.mp h₁.le with h' | ⟨l, ⟨ha, hl, h'⟩ | ⟨ha, h'⟩⟩
  · exact hs.le ((projection_le_req x z).trans h')
  · have hlk : l ≠ k := by rintro rfl; exact hx ha.symm
    simp only [ExtendedSTNU.withDuration, ne_eq, hlk, not_false_eq_true,
      Function.update_of_ne] at h'
    change N.act l = x at ha
    change N.tgt l = z at hl
    subst ha hl
    have := hs.le (projection_act_tgt l)
    have := (hω l).2
    grind
  · have h₄ := ((projection_nonneg_iff hpos).mp h₃).2 l ha
    rcases h' with ⟨hl, -⟩ | h'
    · exact absurd hl h₄.1
    · obtain ⟨q, hq, -⟩ := WithTop.le_coe_iff.mp (le_sup_left.trans h')
      have h₅ := hN.wait_neg x l (by rw [show N.wait x l = q from hq]; simp)
      exact absurd h₅ (not_lt.mpr h₄.2)

/-- A nonnegative walk to the start of `k` does not use the time `t` for `k`. -/
private theorem Tables.dist_of_nonnegDist (h : N.Tables T Q) (hN : N.WellFormed) {t : G}
    (ht : 0 < t) (hv : (N.withDuration k t).nonnegDist ks x (N.act k) ≤ (w : WithTop G)) :
    0 ≤ w ∧ T x (N.act k) ≤ w := by
  obtain ⟨b, hb, hw⟩ := exists_walk_of_nonnegDist hv
  refine ⟨hw.nonneg.trans hb, h.dist.mpr fun ω hω s hs => ?_⟩
  have hw := Walk.unflip hw
  clear hv
  suffices ∀ {x y b}, Walk (N.withDuration k t).nonnegPart (0 ≤ ·) x y b → y = N.act k →
      s y ≤ s x + b from (this hw rfl).trans (by grind)
  intro x y b hw hy
  induction hw with
  | nil => simp
  | @cons x z y c w hc h0 hw ih =>
    have := hw.nonneg
    by_cases hx : x = N.act k
    · subst hx hy; grind
    · have := hs.le_of_nonnegPart hω hN ht hx hc
      have := ih hy
      grind

/-- What the rounds find for a wait, if its link can only take the time `t`. -/
private theorem Tables.wait_of_iterate [Fintype V] (h : N.Tables T Q) (hN : N.WellFormed)
    (hS : ∃ ω, N.IsSituation ω ∧ ∃ s, N.Sched ω s) {t : G} (ht : 0 < t) (htu : t ≤ N.upper k)
    (n : ℕ) : ∀ x (v : G), ((N.withDuration k t).worstStep fun z =>
        (N.withDuration k t).nonnegDist ks z (N.act k))^[n]
      (fun z => (N.withDuration k t).nonnegDist ks z (N.act k)) x ≤ v →
        T x (N.act k) ≤ v ∨ Q x k ≤ v := by
  have hself : ¬ ∃ w : G, Q (N.act k) k ≤ w := fun ⟨w, hw⟩ => by
    obtain ⟨c, hc, hT⟩ := h.dist_act_neg hN hw
    obtain ⟨ω, hω, s, hs⟩ := hS
    have := h.dist.mp hT ω hω s hs
    grind
  have hTself : ∀ {v : G}, T (N.act k) (N.act k) ≤ v → 0 ≤ v := fun {v} hv => by
    obtain ⟨ω, hω, s, hs⟩ := hS
    have := h.dist.mp hv ω hω s hs
    grind
  have base : ∀ {x} {v : G}, (N.withDuration k t).nonnegDist ks x (N.act k) ≤ v →
      0 ≤ v ∧ T x (N.act k) ≤ v := h.dist_of_nonnegDist hN ht
  induction n with
  | zero => exact fun x v hv => .inl (base hv).2
  | succ n ih =>
    intro x v hv
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top v), Finset.inf_le_iff (WithTop.coe_lt_top v)] at hv
    rcases hv with (hv | ⟨z, -, hv⟩) | ⟨l, -, hv⟩
    · exact ih x v hv
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hv
      by_cases hneg : N.negPart x z ≤ c
      · rcases ih z e he.le with hT | hQ
        · refine .inl (h.dist.mpr fun ω hω s hs => ?_)
          obtain ⟨c₂, hc₂, hcc⟩ := WithTop.le_coe_iff.mp hneg
          obtain ⟨c', hc', -, hp⟩ := (hN.good hω).negPart hc₂
          have := hs.le hp.le
          have := h.dist.mp hT ω hω s hs
          grind
        · refine .inr ((h.le_add x z k).trans ((add_le_add hneg hQ).trans ?_))
          exact_mod_cast hce
      · -- the entry comes from `k` itself
        have hk := (negPart_withDuration hN ht hc).resolve_left hneg
        obtain ⟨rfl, hk⟩ := hk
        have he0 : 0 ≤ e := by
          rcases ih _ e he.le with hT | hQ
          · exact hTself hT
          · exact absurd ⟨_, hQ⟩ hself
        rcases hk with ⟨rfl, hk⟩ | hk
        · exact .inr ((h.le_upper k).trans (by exact_mod_cast (by grind : -N.upper k ≤ v)))
        · exact .inr ((h.le_wait x k).trans (hk.trans (by exact_mod_cast (by grind : c ≤ v))))
    · obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hv
      obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le h₂
      obtain ⟨hv0, hb⟩ := base h₁
      left
      have neg : ∀ {z} {w : G}, Q z k ≤ w → T z (N.act k) ≤ ((0 : G) : WithTop G) := fun hQ => by
        obtain ⟨c, hc, hT⟩ := h.dist_act_neg hN hQ
        exact hT.trans (by exact_mod_cast hc.le)
      by_cases hlk : l = k
      · subst hlk
        exact (neg ((h.le_wait x l).trans hq.le)).trans (by exact_mod_cast hv0)
      · refine h.dist.mpr fun ω hω s hs => ?_
        have h₃ := hs.wait (N := N) hq
        have h₄ := hs.le (projection_act_tgt l)
        have h₅ := h.dist.mp hb ω hω s hs
        have h₆ := (hN.lower_pos l).trans_le (hω l).1
        have hq0 := hN.neg_of_wait (k := l) hq
        change s (N.act k) ≤ s (N.tgt l) + v at h₅
        rcases ih _ e he.le with hT | hQ
        · have := h.dist.mp hT ω hω s hs
          change s (N.act k) ≤ s (N.act l) + e at this
          grind
        · have := h.dist.mp (neg hQ) ω hω s hs
          change s (N.act k) ≤ s (N.act l) + 0 at this
          grind

/-- If the rounds reach a negative bound, a first step does. -/
private theorem Tables.step_of_iterate [Fintype V] (h : N.Tables T Q) (hN : N.WellFormed)
    (hS : ∃ ω, N.IsSituation ω ∧ ∃ s, N.Sched ω s) {t : G} (ht : 0 < t) (htu : t ≤ N.upper k)
    (hx : N.tgt k ≠ x) (hw : N.wait x k = ⊤) (hb : b < 0) (hbt : -t ≤ b) (n : ℕ) :
    ((N.withDuration k t).worstStep fun z =>
        (N.withDuration k t).nonnegDist ks z (N.act k))^[n]
      (fun z => (N.withDuration k t).nonnegDist ks z (N.act k)) x ≤ b →
    (Finset.univ.inf fun z => N.negPart x z +
        (T z (N.act k) ⊓ (Q z k ⊔ ((-t : G) : WithTop G)))) ≤ b := by
  have base : ∀ {x}, ¬ (N.withDuration k t).nonnegDist ks x (N.act k) ≤ b := fun hv => by
    obtain ⟨c, hc, hw⟩ := exists_walk_of_nonnegDist hv
    have := hw.nonneg
    grind
  induction n with
  | zero => exact fun hv => absurd hv base
  | succ n ih =>
    intro hv
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top b), Finset.inf_le_iff (WithTop.coe_lt_top b)] at hv
    rcases hv with (hv | ⟨z, -, hv⟩) | ⟨l, -, hv⟩
    · exact ih hv
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hv
      have hc₀ := (negPart_eq hc).2
      have hneg := (negPart_withDuration hN ht hc).resolve_right (by simp [hx, hw])
      refine (Finset.inf_le (Finset.mem_univ z)).trans ((add_le_add_left hneg _).trans ?_)
      rcases h.wait_of_iterate hN hS ht htu n z e he.le with hT | hQ
      · exact (add_le_add_right (inf_le_left.trans hT) _).trans (by exact_mod_cast hce)
      · refine (add_le_add_right (inf_le_right.trans (sup_le_sup_right hQ _)) _).trans ?_
        exact_mod_cast (by grind : c + max e (-t) ≤ b)
    · exact absurd (le_sup_left.trans hv) base

/-! ### Both tests agree -/

omit [DecidableEq K] in
private theorem dd_le (hE : ∀ ω, N.IsSituation ω → ∀ E : V → V → WithTop G,
      (∀ s : V → G, (∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j) →
        ∀ i j, (s j : WithTop G) ≤ s i + E i j) → ∀ i j, dd ω i j ≤ E i j)
    (hω : N.IsSituation ω) (h : ∀ s, N.Sched ω s → s y ≤ s x + w) : dd ω x y ≤ w := by
  have := hE ω hω (fun i j => if i = x ∧ j = y then w else ⊤) (fun s hs i j => by
    split_ifs with hij
    · obtain ⟨rfl, rfl⟩ := hij
      exact_mod_cast h s hs
    · simp) x y
  simpa using this

/-- A requirement is not needed if vee-paths do its work. -/
private theorem Dists.removable_req [Finite V] (D : N.Dists dd)
    (hv : ∀ ω, N.IsSituation ω → ∀ c : G, N.req i j ≤ c →
      Vee ((N.without (.inl (i, j))).projection ω) i j c) :
    N.IsEquivalent (N.without (.inl (i, j))) ∧ (N.without (.inl (i, j))).IsDispatchable := by
  refine D.removable (i := i) (j := j) (v := fun _ => N.req i j)
    (isPart_without N (.inl (i, j))) (fun ω x z hxz => ?_) (fun ω => ?_) hv
  · rw [projection_eq_without (N := N) (i := i) (j := j) (x := x) (z := z)]; simp [hxz]
  · rw [projection_eq_without (N := N) (i := i) (j := j) (x := i) (z := j)]; simp

omit [IsOrderedAddMonoid G] in
private theorem projection_eq_without_wait : N.projection ω y z =
    (N.without (.inr (x, k))).projection ω y z ⊓
      if y = x ∧ z = N.act k then N.wait x k ⊔ ((-ω k : G) : WithTop G) else ⊤ := by
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_inf_iff, le_projection_without, le_projection_iff]
  by_cases h : y = x ∧ z = N.act k
  · obtain ⟨rfl, rfl⟩ := h
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_imp_iff, and_self, ite_true]
    constructor
    · exact fun ⟨h₁, h₂⟩ => ⟨⟨h₁, fun l => ⟨(h₂ l).1, fun ha =>
        ⟨((h₂ l).2 ha).1, fun _ => ((h₂ l).2 ha).2⟩⟩⟩, ((h₂ k).2 rfl).2⟩
    · refine fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, fun l => ⟨(h₂ l).1, fun ha => ⟨((h₂ l).2 ha).1, ?_⟩⟩⟩
      by_cases hl : k = l
      · subst hl; exact h₃
      · exact ((h₂ l).2 ha).2 (by simpa using hl)
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_imp_iff, h, ite_false, le_top,
      and_true]
    refine and_congr_right fun _ => forall_congr' fun l => and_congr_right fun _ =>
      forall_congr' fun ha => and_congr_right fun _ => ⟨fun h _ => h, fun h' => h' ?_⟩
    rintro ⟨⟩
    exact h ⟨rfl, ha.symm⟩

/-- A wait is not needed if vee-paths do its work. -/
private theorem Dists.removable_wait [Finite V] (D : N.Dists dd)
    (hv : ∀ ω, N.IsSituation ω → ∀ c : G, N.wait x k ⊔ ((-ω k : G) : WithTop G) ≤ c →
      Vee ((N.without (.inr (x, k))).projection ω) x (N.act k) c) :
    N.IsEquivalent (N.without (.inr (x, k))) ∧ (N.without (.inr (x, k))).IsDispatchable := by
  refine D.removable (i := x) (j := N.act k) (v := fun ω => N.wait x k ⊔ ((-ω k : G) : WithTop G))
    (isPart_without N (.inr (x, k))) (fun ω y z hyz => ?_) (fun ω => ?_) hv
  · rw [projection_eq_without_wait (N := N) (x := x) (k := k) (y := y) (z := z)]; simp [hyz]
  · rw [projection_eq_without_wait (N := N) (x := x) (k := k) (y := x) (z := N.act k)]; simp

omit [IsOrderedAddMonoid G] [DecidableEq K] in
private theorem scheds (h : N.IsDispatchable) (hω : N.IsSituation ω) : ∃ s, N.Sched ω s := by
  obtain ⟨s, l, -, hs, hl⟩ :=
    h ω hω (fun _ => 0) [] ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  exact ⟨s, fun i j => hs.le_add i (hl i) j (hl j)⟩

private theorem Tables.without {e : Entry V K} (h : N.Tables T Q)
    (he : N.IsEquivalent (N.without e)) :
    (N.without e).Tables T Q where
  dist {x y w} := h.dist.trans <| forall_congr' fun ω => forall_congr' fun hω =>
    forall_congr' fun s => imp_congr (he.schedules ω hω s).symm Iff.rfl
  wait hQ ω hω s hs := h.wait hQ ω hω s ((he.schedules ω hω s).mp hs)
  neg := h.neg
  le_wait x k := (h.le_wait x k).trans
    (((isPart_without N e).wait x k).elim (fun h => h.ge) fun h => h ▸ le_top)
  le_upper := h.le_upper
  le_add x z k := (h.le_add x z k).trans <| add_le_add_left (by
    have := (isPart_without N e).projection_le (ω := N.lower) x z
    unfold negPart
    split_ifs with h₁ h₂ h₂
    · exact this
    · exact le_top
    · exact absurd (this.trans_lt h₂) h₁
    · exact le_rfl) _

private theorem quickRemove_req_iff [Fintype V] [Nontrivial G] (h : N.IsDispatchable)
    (hN : N.WellFormed)
    (hks : ∀ v, v ∈ ks) (hlt : ∀ k, N.lower k < N.upper k) (hfix : N.OnlyLinksFix)
    (hT : N.Tables T Q) : N.quickRemove T Q (.inl (i, j)) ↔
      N.IsEquivalent (N.without (.inl (i, j))) ∧ (N.without (.inl (i, j))).IsDispatchable := by
  obtain ⟨dd, D, -, hE⟩ := h.exists_dists
  have hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s := fun ω hω => scheds h hω
  have low : N.IsSituation N.lower := fun k => ⟨le_rfl, (hlt k).le⟩
  simp only [quickRemove, decide_eq_true_eq]
  constructor
  · intro hq
    refine D.removable_req fun ω hω c hc => ?_
    by_cases hij : i = j
    · subst hij
      obtain ⟨s, hs⟩ := hS ω hω
      have := hs.le ((projection_le_req i i).trans hc)
      exact (Vee.nil i).mono_right (by grind)
    · obtain ⟨δ, hr, hδc⟩ := WithTop.le_coe_iff.mp hc
      replace hq := hq.resolve_left hij
      rw [hr] at hq
      refine Vee.mono_right ?_ hδc
      rcases lt_or_ge δ 0 with h0 | h0
      · exact vee_of_firstStep_neg D hN (fun h' => dd_le hE hω (hT.dist.mp h' ω hω)) hr h0 hq hω
      · exact vee_of_firstStep D hN hS hlt hfix (fun x w hw => (h.worstDist_le_iff hN hks).mpr
          (hT.dist.mp hw)) hr h0 hq hω
  · rintro ⟨h₁, h₂⟩
    by_cases hij : i = j
    · exact .inl hij
    right
    have hc := (h.canRemove_iff hN hks (e := .inl (i, j))).mpr ⟨h₁, h₂⟩
    simp only [canRemove, decide_eq_true_eq] at hc
    cases hr : N.req i j with
    | top => exact le_top
    | coe δ =>
      rw [hr] at hc
      exact (hT.without h₁).firstStep_of_iterate ((isPart_without N _).wellFormed hN)
        ⟨_, low, scheds h₂ low⟩ hij ks.length hc

private theorem quickRemove_wait_iff [Fintype V] [Nontrivial G] (h : N.IsDispatchable)
    (hN : N.WellFormed) (hks : ∀ v, v ∈ ks) (hT : N.Tables T Q) :
    N.quickRemove T Q (.inr (x, k)) ↔
      N.IsEquivalent (N.without (.inr (x, k))) ∧ (N.without (.inr (x, k))).IsDispatchable := by
  obtain ⟨dd, D, -, hE⟩ := h.exists_dists
  have hp := isPart_without N (.inr (x, k))
  have hM := hp.wellFormed hN
  cases hq : N.wait x k with
  | top =>
    simp only [quickRemove, hq, true_iff]
    exact D.removable_wait fun ω _ c hc => by simp [hq] at hc
  | coe q =>
    simp only [quickRemove, hq, decide_eq_true_eq]
    set t := max (N.lower k) (min (N.upper k) (-q)) with ht
    have hk := hN.lower_le_upper k
    have hk₀ := hN.lower_pos k
    have t₁ : N.lower k ≤ t := by grind
    have t₂ : t ≤ N.upper k := by grind
    have hq0 := hN.neg_of_wait hq
    constructor
    · intro hc
      refine D.removable_wait fun ω hω c hc' => ?_
      rw [hq] at hc'
      have hc' : max q (-ω k) ≤ c := by exact_mod_cast hc'
      refine Vee.mono_right ?_ hc'
      rcases hc with rfl | hc
      · obtain ⟨c, hc, hcq⟩ := WithTop.le_coe_iff.mp
          (projection_tgt_act (N := N.without (.inr (N.tgt k, k))) (ω := ω) k)
        have := (hN.good hω).pos k
        exact ⟨N.act k, c + 0, 0, .cons hc (by grind) (.nil _), .nil _, by grind⟩
      -- with the time `t` for `k`
      have hω' : N.IsSituation (Function.update ω k t) := fun l => by
        rcases eq_or_ne l k with rfl | hl
        · simp [t₁, t₂]
        · simpa [hl] using hω l
      have low := fun i j => (D.le _ hω' i j).trans (hp.projection_le i j)
      suffices hv : Vee ((N.without (.inr (x, k))).projection (Function.update ω k t)) x (N.act k)
          (max q (-t)) from vee_of_update D hN hp hω ht hv
      rw [Finset.inf_le_iff (WithTop.coe_lt_top _)] at hc
      obtain ⟨z, -, hc⟩ := hc
      obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hc
      obtain ⟨c', hc', h0', hp'⟩ := (hM.good hω').negPart hc
      have hdz : dd (Function.update ω k t) z (N.act k) ≤ e := by
        refine dd_le hE hω' fun s hs => ?_
        rcases inf_le_iff.mp he.le with h' | h'
        · exact hT.dist.mp h' _ hω' s hs
        · obtain ⟨h₁, h₂⟩ := sup_le_iff.mp h'
          have := hT.wait h₁ _ hω' s hs
          simp only [Function.update_self] at this
          have h₂ : -t ≤ e := by exact_mod_cast h₂
          grind
      have key := fun y z => projection_eq_without_wait (N := N)
        (ω := Function.update ω k t) (x := x) (y := y) (z := z) (k := k)
      have ne : ∀ y z, ¬ (y = x ∧ z = N.act k) →
          (N.without (.inr (x, k))).projection (Function.update ω k t) y z =
            N.projection (Function.update ω k t) y z := fun y z hyz => by
        rw [key y z]; simp [hyz]
      rcases D.vee_or_eq hω' (hp.projection_le) ne (c := max q (-t))
        (by rw [key x (N.act k)]; simp [hq]) with h | hval
      · exact h
      · exact vee_of_neg_step (D.vees _ hω') hval (D.ref _ hω') (D.le _ hω')
          ne low (by grind) hp' h0' hdz (by grind)
    · rintro ⟨h₁, h₂⟩
      by_cases hx : N.tgt k = x
      · exact .inl hx
      right
      have hc := (h.canRemove_iff hN hks (e := .inr (x, k))).mpr ⟨h₁, h₂⟩
      simp only [canRemove, hq, decide_eq_true_eq, ← ht] at hc
      have lowS : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
      have hT' := hT.without h₁
      have hS : ∃ ω, (N.without (.inr (x, k))).IsSituation ω ∧
        ∃ s, (N.without (.inr (x, k))).Sched ω s := ⟨_, lowS, scheds h₂ lowS⟩
      exact hT'.step_of_iterate hM hS (hk₀.trans_le t₁) t₂ hx (by simp [ExtendedSTNU.without])
        (by grind) (by grind) ks.length hc

/-! ### The tables -/

omit [DecidableEq K] in
private theorem Sched.lt_of_negPart {s : V → G} (h : N.Sched ω s) (hω : Good N ω)
    (hz : N.negPart x z ≠ ⊤) : s z < s x := by
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hz
  obtain ⟨c', -, h0, hp⟩ := hω.negPart hc.symm
  have := h.le hp.le
  grind

omit [DecidableEq K] in
/-- After as many rounds as there are time-points earlier than `x`, nothing changes at `x`. -/
private theorem Sched.iterate_waitStep_le [Fintype V] {s : V → G} (hs : N.Sched ω s)
    (hω : Good N ω) (f₀ : V → K → WithTop G) (n : ℕ) {x : V} {k : K}
    (hx : (Finset.univ.filter fun z => s z < s x).card ≤ n) :
    N.waitStep^[n] f₀ x k ≤ N.waitStep^[n + 1] f₀ x k := by
  induction n generalizing x k with
  | zero =>
    rw [Function.iterate_succ_apply']
    refine le_inf le_rfl (Finset.le_inf fun z _ => ?_)
    have : N.negPart x z = ⊤ := by
      by_contra hz
      have hz := hs.lt_of_negPart (hω) hz
      rw [Nat.le_zero, Finset.card_eq_zero] at hx
      exact absurd (hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩) (Finset.notMem_empty z)
    simp [this]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (n := n + 1)]
    refine le_inf le_rfl (Finset.le_inf fun z _ => ?_)
    by_cases hz : N.negPart x z = ⊤
    · simp [hz]
    have hz := hs.lt_of_negPart (hω) hz
    have hlt : (Finset.univ.filter fun y => s y < s z).card <
        (Finset.univ.filter fun y => s y < s x).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.mpr
        ⟨z, by simpa using hz, by simp⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.trans hz
    rw [Function.iterate_succ_apply' (n := n)]
    exact (inf_le_right.trans (Finset.inf_le (Finset.mem_univ z))).trans
      (add_le_add_right (ih (x := z) (k := k) (by omega)) _)

omit [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] [DecidableEq K] in
private theorem card_filter_le_length [Fintype V] (hks : ∀ v, v ∈ ks) (s : V → G) (x : V) :
    (Finset.univ.filter fun z => s z < s x).card ≤ ks.length := by
  classical exact
  calc _ ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
    _ ≤ ks.toFinset.card := Finset.card_le_card fun v _ => by simpa using hks v
    _ ≤ _ := ks.toFinset_card_le

omit [DecidableEq K] in
/-- The bounds that `quickShrink` starts with. -/
private theorem tables_worstDist [Fintype V] [Nontrivial G] (h : N.IsDispatchable)
    (hN : N.WellFormed)
    (hks : ∀ v, v ∈ ks) : N.Tables (N.worstDist ks) (N.waitDist ks) := by
  classical
  have hω : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
  obtain ⟨s, hs⟩ := scheds h hω
  set f₀ : V → K → WithTop G := fun x k =>
    N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : G) : WithTop G) else ⊤ with hf₀
  have le₀ : ∀ n x k, N.waitStep^[n] f₀ x k ≤ f₀ x k := fun n x k =>
    Function.antitone_iterate_of_le_id (f := N.waitStep) (fun _ _ _ => inf_le_left)
      (Nat.zero_le n) f₀ x k
  refine ⟨h.worstDist_le_iff hN hks, ?_, ?_, fun x k => (le₀ _ x k).trans inf_le_left, fun k => ?_,
    fun x z k => ?_⟩
  · intro x k w hw ω hω s hs
    change N.waitStep^[ks.length] f₀ x k ≤ w at hw
    generalize ks.length = n at hw
    induction n generalizing x w with
    | zero =>
      rcases inf_le_iff.mp hw with hw | hw
      · obtain ⟨c, hc, hcw⟩ := WithTop.le_coe_iff.mp hw
        have := hs.wait hc
        grind
      · split_ifs at hw with hx
        · subst hx
          have := hs.le (projection_tgt_act k)
          grind
        · simp at hw
    | succ n ih =>
      rw [Function.iterate_succ_apply', waitStep, inf_le_iff,
        Finset.inf_le_iff (WithTop.coe_lt_top w)] at hw
      rcases hw with hw | ⟨z, -, hw⟩
      · exact ih hw
      · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hw
        obtain ⟨c', hc', h0, hp⟩ := (hN.good hω).negPart hc
        have := hs.le hp.le
        have := ih he.le
        grind
  · intro x k
    change N.waitStep^[ks.length] f₀ x k ≠ ⊤ → N.waitStep^[ks.length] f₀ x k < 0
    generalize ks.length = n
    intro hw
    have inf : ∀ {a b : WithTop G}, (a ≠ ⊤ → a < 0) → (b ≠ ⊤ → b < 0) → a ⊓ b ≠ ⊤ → a ⊓ b < 0 :=
      fun {a b} ha hb hab => by
        rcases min_choice a b with h | h <;> rw [h] at hab ⊢
        · exact ha hab
        · exact hb hab
    induction n generalizing x with
    | zero =>
      refine inf (hN.wait_neg x k) (fun hx => ?_) hw
      split_ifs at hx ⊢
      · exact_mod_cast neg_neg_of_pos ((hN.lower_pos k).trans_le (hN.lower_le_upper k))
      · exact absurd rfl hx
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hw ⊢
      refine inf ih (fun hx => ?_) hw
      obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨x, Finset.mem_univ x⟩
        fun z => N.negPart x z + N.waitStep^[n] f₀ z k
      rw [hz] at hx ⊢
      obtain ⟨h₁, h₂⟩ := WithTop.add_ne_top.mp hx
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp h₁
      obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp h₂
      have h₃ := ih h₂
      have h₄ := (negPart_eq hc.symm).2
      rw [← hc, ← he] at *
      have h₃ : e < 0 := by exact_mod_cast h₃
      exact_mod_cast add_neg h₄ h₃
  · refine (le₀ _ _ k).trans (inf_le_right.trans (by simp))
  · refine (hs.iterate_waitStep_le (hN.good hω) f₀ _ (card_filter_le_length hks s x)).trans ?_
    rw [Function.iterate_succ_apply']
    exact inf_le_right.trans (Finset.inf_le (Finset.mem_univ z))

omit [DecidableEq K] in
/-- After as many rounds as there are time-points earlier than `x`, nothing changes at `x`. -/
private theorem Sched.iterate_worstStep_le [Fintype V] {s : V → G} (hs : N.Sched ω s)
    (hN : N.WellFormed) (hω : N.IsSituation ω) (p : V → WithTop G) (n : ℕ) {x : V}
    (hx : (Finset.univ.filter fun z => s z < s x).card ≤ n) :
    (N.worstStep p)^[n] p x ≤ (N.worstStep p)^[n + 1] p x := by
  have card : ∀ {x z}, s z < s x → (Finset.univ.filter fun y => s y < s z).card <
      (Finset.univ.filter fun y => s y < s x).card := fun {x z} hz => by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.mpr
      ⟨z, by simpa using hz, by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.trans hz
  have act : ∀ {x k}, N.wait x k ≠ ⊤ → s (N.act k) < s x := fun {x k} hk => by
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hk
    have := hs.wait hq.symm
    have := hN.neg_of_wait hq.symm
    have := (hN.good hω).pos k
    grind
  induction n generalizing x with
  | zero =>
    have none : ∀ z, ¬ s z < s x := fun z hz => by have := card hz; omega
    rw [Function.iterate_succ_apply', worstStep]
    refine le_inf (le_inf le_rfl (Finset.le_inf fun z _ => ?_)) (Finset.le_inf fun k _ => ?_)
    · rw [show N.negPart x z = ⊤ from by_contra fun hz =>
        none z (hs.lt_of_negPart (hN.good hω) hz)]
      simp
    · rw [show N.wait x k = ⊤ from by_contra fun hk => none _ (act hk)]
      simp
  | succ n ih =>
    rw [Function.iterate_succ_apply' (n := n + 1), worstStep]
    refine le_inf (le_inf le_rfl (Finset.le_inf fun z _ => ?_)) (Finset.le_inf fun k _ => ?_)
    · by_cases hz : N.negPart x z = ⊤
      · simp [hz]
      have hz := hs.lt_of_negPart (hN.good hω) hz
      have := card hz
      rw [Function.iterate_succ_apply' (n := n), worstStep]
      exact (inf_le_left.trans inf_le_right).trans ((Finset.inf_le (Finset.mem_univ z)).trans
        (add_le_add_right (ih (x := z) (by omega)) _))
    · by_cases hk : N.wait x k = ⊤
      · simp [hk]
      have := card (act hk)
      rw [Function.iterate_succ_apply' (n := n), worstStep]
      exact inf_le_right.trans ((Finset.inf_le (Finset.mem_univ k)).trans
        (sup_le_sup_left (add_le_add_right (ih (by omega)) _) _))

omit [DecidableEq K] in
/-- **The worst-case distances from `x` follow from those of the next time-points.** -/
public theorem IsDispatchable.worstDist_eq [Fintype V] (h : N.IsDispatchable)
    (hN : N.WellFormed) (hks : ∀ v, v ∈ ks) (x y : V) :
    N.worstDist ks x y = N.nonnegDist ks x y ⊓
      (Finset.univ.inf fun z => N.negPart x z + N.worstDist ks z y) ⊓
      Finset.univ.inf fun k =>
        N.nonnegDist ks (N.tgt k) y ⊔ (N.wait x k + N.worstDist ks (N.act k) y) := by
  have hω : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
  obtain ⟨s, hs⟩ := scheds h hω
  have hst := hs.iterate_worstStep_le hN hω (fun z => N.nonnegDist ks z y) _
    (card_filter_le_length hks s x)
  rw [Function.iterate_succ_apply', worstStep, inf_assoc] at hst
  refine le_antisymm ?_ ?_
  · rw [inf_assoc]
    exact le_inf (iterate_worstStep_le _ _ x) (hst.trans inf_le_right)
  · -- each round is at least the right-hand side
    change _ ≤ (N.worstStep fun z => N.nonnegDist ks z y)^[ks.length]
      (fun z => N.nonnegDist ks z y) x
    have mono := fun {n m : ℕ} (h : n ≤ m) (z : V) => Function.antitone_iterate_of_le_id
      (f := N.worstStep fun z => N.nonnegDist ks z y)
      (fun _ _ => inf_le_left.trans inf_le_left) h (fun z => N.nonnegDist ks z y) z
    suffices ∀ n ≤ ks.length, _ ≤ (N.worstStep fun z => N.nonnegDist ks z y)^[n]
      (fun z => N.nonnegDist ks z y) x from this _ le_rfl
    intro n hn
    induction n with
    | zero => exact inf_le_left.trans inf_le_left
    | succ n ih =>
      rw [Function.iterate_succ_apply', worstStep]
      refine le_inf (le_inf (ih (by omega)) ?_) ?_
      · exact (inf_le_left.trans inf_le_right).trans (Finset.inf_mono_fun fun z _ =>
          add_le_add_right (mono (by omega) z) _)
      · exact inf_le_right.trans (Finset.inf_mono_fun fun k _ =>
          sup_le_sup_left (add_le_add_right (mono (by omega) _) _) _)

omit [DecidableEq K] in
/-- **The waits from `x` follow from those of the next time-points.** -/
public theorem IsDispatchable.waitDist_eq [Fintype V] (h : N.IsDispatchable)
    (hN : N.WellFormed) (hks : ∀ v, v ∈ ks) (x : V) (k : K) :
    N.waitDist ks x k =
      (N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : G) : WithTop G) else ⊤) ⊓
        Finset.univ.inf fun z => N.negPart x z + N.waitDist ks z k := by
  have hω : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
  obtain ⟨s, hs⟩ := scheds h hω
  set f₀ : V → K → WithTop G := fun x k =>
    N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : G) : WithTop G) else ⊤ with hf₀
  change N.waitStep^[ks.length] f₀ x k = f₀ x k ⊓ Finset.univ.inf fun z =>
    N.negPart x z + N.waitStep^[ks.length] f₀ z k
  have mono := fun {n m : ℕ} (h : n ≤ m) (z : V) => Function.antitone_iterate_of_le_id
    (f := N.waitStep) (fun _ _ _ => inf_le_left) h f₀ z k
  refine le_antisymm (le_inf (mono (Nat.zero_le _) x) ?_) ?_
  · refine (hs.iterate_waitStep_le (hN.good hω) f₀ _ (card_filter_le_length hks s x)).trans ?_
    rw [Function.iterate_succ_apply']
    exact inf_le_right
  · suffices ∀ n ≤ ks.length, _ ≤ N.waitStep^[n] f₀ x k from this _ le_rfl
    intro n hn
    induction n with
    | zero => exact inf_le_left
    | succ n ih =>
      rw [Function.iterate_succ_apply', waitStep]
      exact le_inf (ih (by omega)) (inf_le_right.trans (Finset.inf_mono_fun fun z _ =>
        add_le_add_right (mono (by omega) z) _))

omit [DecidableEq K] in
/-- In every nonempty finite set of time-points there is one without negative entries to the
others. -/
public theorem IsDispatchable.exists_negPart_eq_top
    (h : N.IsDispatchable) (hN : N.WellFormed) (S : Finset V) (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ z ∈ S, N.negPart x z = ⊤ := by
  have hω : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
  obtain ⟨s, hs⟩ := scheds h hω
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image s hS
  exact ⟨x, hx, fun z hz => by_contra fun h =>
    absurd (hs.lt_of_negPart (hN.good hω) h) (not_lt.mpr (hmin z hz))⟩

omit [IsOrderedAddMonoid G] in
/-- With at most one time-point and only one time, both tests remove everything. -/
private theorem quickShrink_eq_of_subsingleton [Fintype V] [Subsingleton G] [Subsingleton V]
    [IsEmpty K] (T : V → V → WithTop G) (Q : V → K → WithTop G) (es : List (Entry V K))
    (N : ExtendedSTNU V K G) : quickShrink T Q es N = ExtendedSTNU.shrink ks es N := by
  induction es generalizing N with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨i, j⟩ | ⟨x, k⟩
    · obtain rfl := Subsingleton.elim i j
      have h : (N.without (.inl (i, i))).worstDist ks i i ≤ N.req i i := by
        cases N.req i i with
        | top => exact le_top
        | coe r =>
          rw [Subsingleton.elim r 0, WithTop.coe_zero]
          exact (iterate_worstStep_le _ _ _).trans (ite_eq_left rfl).le
      simp [quickShrink, ExtendedSTNU.shrink, quickRemove, canRemove, h, ih]
    · exact isEmptyElim k

/-- **The quick test removes the same entries.** If every link can take different durations and only
links fix distances, then the bounds of the given network are enough for the whole run. -/
public theorem IsDispatchable.quickShrink_eq [Fintype V] (h : N.IsDispatchable) (hN : N.WellFormed)
    (hks : ∀ v, v ∈ ks) (hlt : ∀ k, N.lower k < N.upper k) (hfix : N.OnlyLinksFix)
    (es : List (Entry V K)) :
    quickShrink (N.worstDist ks) (N.waitDist ks) es N = ExtendedSTNU.shrink ks es N := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · obtain ⟨hK, hV⟩ := hfix.subsingleton hlt
    exact quickShrink_eq_of_subsingleton _ _ es N
  have hT := tables_worstDist h hN hks
  revert hT
  generalize N.worstDist ks = T
  generalize N.waitDist ks = Q
  intro hT
  induction es generalizing N with
  | nil => rfl
  | cons e es ih =>
    have he : N.quickRemove T Q e ↔ N.canRemove ks e := by
      rw [h.canRemove_iff hN hks]
      rcases e with ⟨i, j⟩ | ⟨x, k⟩
      · exact quickRemove_req_iff h hN hks hlt hfix hT
      · exact quickRemove_wait_iff h hN hks hT
    rw [ExtendedSTNU.quickShrink, ExtendedSTNU.shrink, Bool.eq_iff_iff.mpr he]
    split_ifs with hc
    · obtain ⟨h₁, h₂⟩ := (h.canRemove_iff hN hks).mp hc
      have hp := isPart_without N e
      refine ih h₂ (hp.wellFormed hN) hlt (fun ω hω i j hij a => ?_) (hT.without h₁)
      obtain ⟨s, hs, hne⟩ := hfix ω hω i j hij a
      exact ⟨s, (h₁.schedules ω hω s).mpr hs, hne⟩
    · exact ih h hN hlt hfix hT

end Main

/-- **The assumption on fixed distances is needed.** In `threeDeadlines` more than links fix
distances. The quicker test removes all three deadlines for `1`, and `shrink` keeps one. -/
private example :
    let ks : List (Fin 4) := [0, 1, 2, 3]
    let es : List (Entry (Fin 4) (Fin 1)) := [.inl (2, 1), .inl (3, 1), .inl (0, 1)]
    let quick := quickShrink (threeDeadlines.worstDist ks) (threeDeadlines.waitDist ks) es
      threeDeadlines
    quick.req = ![![⊤, ⊤, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![2, ⊤, ⊤, ⊤], ![0, ⊤, ⊤, ⊤]] ∧
      (shrink ks es threeDeadlines).req =
        ![![⊤, 9, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![2, ⊤, ⊤, ⊤], ![0, ⊤, ⊤, ⊤]] := by
  decide +kernel

/-- A link with one possible duration. -/
private def oneDuration : ExtendedSTNU (Fin 3) (Fin 1) ℤ where
  req := ![![⊤, ⊤, 3], ![⊤, ⊤, 8], ![⊤, 8, ⊤]]
  act _ := 0
  tgt _ := 1
  lower _ := 2
  upper _ := 2
  wait := ![![⊤], ![⊤], ![-1]]

/-- **Every link has to be able to take different durations.** In `oneDuration` the quicker test
removes the deadline of `2` after `0`, and `shrink` keeps it. -/
private example :
    let ks : List (Fin 3) := [0, 1, 2]
    let es : List (Entry (Fin 3) (Fin 1)) := [.inl (0, 2), .inl (1, 2), .inl (2, 1), .inr (2, 0)]
    let quick := quickShrink (oneDuration.worstDist ks) (oneDuration.waitDist ks) es oneDuration
    quick.req 0 2 = ⊤ ∧ (shrink ks es oneDuration).req 0 2 = 3 := by
  decide +kernel

end Cslib.Algorithms.TemporalNetworks.ExtendedSTNU
