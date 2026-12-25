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
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ β = 0 := ⟨by grind, by grind⟩
    obtain rfl := hz u g₃ h₂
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

omit [AddCommGroup G] [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
private theorem IsBox.isSituation {lo hi : K → G} (h : N.IsBox lo hi)
    (hω : ∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) : N.IsSituation ω := fun k =>
  ⟨(h.lower_le k).trans (hω k).1, (hω k).2.trans (h.le_upper k)⟩

private theorem IsBox.eq_of_le {lo hi : K → G} (hB : N.IsBox lo hi) (hN : N.WellFormed)
    (hfix : N.OnlyLinksFix) (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s)
    (h : ∀ ω, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) → ∀ s, N.Sched ω s → s y ≤ s x + a ∧ s x ≤ s y + b)
    (hab : a + b ≤ 0) : x = y := by
  classical
  by_contra hne
  have pos {ω : K → G} (hω : ∀ k, lo k ≤ ω k ∧ ω k ≤ hi k) k : 0 < ω k :=
    (hN.lower_pos k).trans_le (hB.isSituation hω k).1
  have h₀ k : lo k ≤ lo k ∧ lo k ≤ hi k := ⟨le_rfl, (hB.lt k).le⟩
  have hl : N.IsLinked x y := by_contra fun hl =>
    let ⟨s, hs, hsa⟩ := hfix lo (hB.isSituation h₀) x y hl a
    have := h lo h₀ s hs
    by grind
  obtain ⟨s₀, hs₀⟩ := hS lo (hB.isSituation h₀)
  obtain ⟨k, hk⟩ := exists_duration_eq_of_isLinked hN.tgt_injective hl hne
  have h₁ l : lo l ≤ Function.update lo k (hi k) l ∧ Function.update lo k (hi k) l ≤ hi l := by
    rcases eq_or_ne l k with rfl | hl <;> simp [*, (hB.lt l).le]
  obtain ⟨s₁, hs₁⟩ := hS _ (hB.isSituation h₁)
  have h₂ := hk hs₀ hs₁ (pos h₀) (pos h₁) (fun l hl => by simp [hl]) <| by
    have := h _ h₀ _ hs₀
    have := h _ h₁ _ hs₁
    grind
  exact (hB.lt k).ne' (Function.update_self k (hi k) lo ▸ h₂)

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

private theorem Back.cons {lo hi : K → G} (h : N.Back i z a lo hi)
    (hlt : ∀ k, N.lower k < N.upper k)
    (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s)
    (hc : ∀ ω, N.IsSituation ω → N.projection ω x z ≤ (c : WithTop G)) (h0 : c < 0) :
    N.Back i x (c + a) lo hi where
  box := h.box
  act k hk ω hω s hs := (h.act k hk ω hω s hs).trans_le <| by
    have := hs.le (hc ω hω)
    grind
  tgt k hk ω hω hωk s hs := (h.tgt k hk ω hω hωk s hs).trans <| by
    have := hs.le (hc ω hω)
    grind
  ne k hk := by
    rintro rfl
    have hω : N.IsSituation N.lower := fun k => ⟨le_rfl, (hlt k).le⟩
    obtain ⟨s, hs⟩ := hS _ hω
    have := h.tgt k hk _ hω rfl s hs
    have := hs.le (hc _ hω)
    grind
  le ω hω s hs := (h.le ω hω s hs).trans <| by
    have := hs.le (hc ω (h.box.isSituation hω))
    grind

omit [IsOrderedAddMonoid G] in
private theorem back_full (hlt : ∀ k, N.lower k < N.upper k)
    (h : ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s i ≤ s x + a) :
    N.Back i x a N.lower N.upper :=
  ⟨⟨fun _ => le_rfl, hlt, fun _ => le_rfl⟩, fun _ hk => absurd ⟨rfl, rfl⟩ hk,
    fun _ hk => absurd ⟨rfl, rfl⟩ hk, fun _ hk => absurd ⟨rfl, rfl⟩ hk, fun ω hω => h ω hω⟩

private theorem Sched.wait {s : V → G} (h : N.Sched ω s) (hq : N.wait x k = c) :
    s (N.act k) ≤ s x + max c (-ω k) :=
  h.le ((projection_wait x k).trans (hq ▸ le_rfl))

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
  have hk : lo k = N.lower k ∧ hi k = N.upper k :=
    by_contra fun hk => lt_irrefl _ (h.act k hk lo (hB.isSituation h₀) s₀ hs₀)
  have hlt := hB.lt k
  have hc0 := hN.neg_of_wait hq
  have bef ω (hω : N.IsSituation ω) s (hs : N.Sched ω s) : s (N.act k) < s x := by
    have := hs.wait hq
    have := (hN.lower_pos k).trans_le (hω k).1
    grind
  have hres ω (hω : ∀ l, Function.update lo k (max (lo k) (-c)) l ≤ ω l ∧ ω l ≤ hi l) s
      (hs : N.Sched ω s) : s (N.act k) ≤ s x + c ∧ s i ≤ s (N.act k) + a := by
    have hk' : max (lo k) (-c) ≤ ω k := by simpa using (hω k).1
    have h₁ l : lo l ≤ ω l ∧ ω l ≤ hi l :=
      if hl : l = k then hl ▸ ⟨(le_max_left _ _).trans hk', (hω k).2⟩
      else Function.update_of_ne hl _ lo ▸ hω l
    have h₂ : -c ≤ ω k := (le_max_right _ _).trans hk'
    have := hs.wait hq
    exact ⟨by grind, h.le ω h₁ s hs⟩
  refine ⟨Function.update lo k (max (lo k) (-c)), hi, ⟨⟨fun l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [*, hB.lower_le l], fun l => by
    rcases eq_or_ne l k with rfl | hl
    · simp only [Function.update_self]
      grind
    · simp [hl, hB.lt l], hB.le_upper⟩,
    fun l hl ω hω s hs => if hlk : l = k then hlk ▸ bef ω hω s hs
      else (h.act l (by simpa [hlk] using hl) ω hω s hs).trans (bef ω hω s hs),
    fun l hl ω hω hωl s hs => ?_, fun l hl => ?_, fun ω hω s hs =>
      (hres ω hω s hs).2.trans (add_assoc (s x) c a ▸ add_le_add_left (hres ω hω s hs).1 a)⟩,
    hres⟩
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
        rcases eq_or_ne m l with rfl | hm
        · simp [(hB.lower_le m).trans ((hB.lt m).le.trans (hB.le_upper m))]
        · simpa [hm] using hB.isSituation h₀ m
      obtain ⟨s, hs⟩ := hS _ hω
      have := h.tgt l (by simpa [hlk] using hl) _ hω (by simp) s hs
      have := bef _ hω s hs
      grind

/-- The link `k` ends before the wait of `x` for it does. -/
private theorem Back.wait_tgt {lo hi : K → G} (h : N.Back i (N.tgt k) a lo hi)
    (hq : N.wait x k = c) (hc : N.lower k < -c) :
    ∃ hi', N.IsBox lo hi' ∧ (∀ l, l ≠ k → hi' l = hi l) ∧
      ∀ ω, (∀ k, lo k ≤ ω k ∧ ω k ≤ hi' k) → ∀ s, N.Sched ω s →
        s (N.tgt k) ≤ s x + 0 ∧ s i ≤ s (N.tgt k) + a := by
  classical
  have hB := h.box
  have hk : lo k = N.lower k ∧ hi k = N.upper k := by_contra fun hk => h.ne k hk rfl
  have hlt := hB.lt k
  refine ⟨Function.update hi k (min (hi k) (-c)), ⟨hB.lower_le, fun l => by
    rcases eq_or_ne l k with rfl | hl
    · simp only [Function.update_self]
      grind
    · simp [hl, hB.lt l], fun l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [*, hB.le_upper l]⟩,
    fun l hl => by simp [hl], fun ω hω s hs => ?_⟩
  have h₁ : ω k ≤ min (hi k) (-c) := by simpa using (hω k).2
  have h₂ := hs.wait hq
  have h₃ := hs.le (projection_act_tgt k)
  refine ⟨by grind, h.le ω (fun l => if hl : l = k then
      hl ▸ ⟨(hω k).1, h₁.trans (min_le_left _ _)⟩
    else Function.update_of_ne hl _ hi ▸ hω l) s hs⟩

/-- The same as a path from `x`, if the path from the end of `k` is there for all durations. -/
private theorem back_of_wait_tgt (hN : N.WellFormed)
    (hlt : ∀ k, N.lower k < N.upper k)
    (hx : x ≠ N.tgt k) (hq : N.wait x k = c) (hc : N.lower k < -c)
    (h : ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s i ≤ s (N.tgt k) + a) :
    ∃ lo hi, N.Back i x a lo hi := by
  classical
  have hc0 : c < 0 := by
    have := hN.lower_pos k
    grind
  obtain ⟨hi, hB, hh, hle⟩ := (back_full hlt h).wait_tgt hq hc
  have hlk {l} (hl : ¬ (N.lower l = N.lower l ∧ hi l = N.upper l)) : l = k :=
    by_contra fun h => hl ⟨rfl, hh l h⟩
  refine ⟨_, hi, hB, fun l hl ω hω s hs => ?_, fun l hl ω hω hωl s hs => ?_,
    fun l hl => hlk hl ▸ hx, fun ω hω s hs => ?_⟩
  · obtain rfl := hlk hl
    have := hs.wait hq
    have := (hN.lower_pos l).trans_le (hω l).1
    grind
  · obtain rfl := hlk hl
    have := hs.wait hq
    have := hs.le (projection_act_tgt l)
    grind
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
    simp
    tauto
  · have : (Sum.inl (i, j) : Entry V K) ≠ .inl (x, z) :=
      fun he => h (Prod.mk.inj (Sum.inl.inj he.symm))
    simp [h, this]

omit [IsOrderedAddMonoid G] in
private theorem projection_without_ne (h : ¬ (x = i ∧ z = j)) :
    (N.without (.inl (i, j))).projection ω x z = N.projection ω x z :=
  ((projection_eq_without (N := N) (ω := ω) (i := i) (j := j) (x := x) (z := z)).trans
    (by simp [h])).symm

omit [IsOrderedAddMonoid G] in
private theorem projection_without_self :
    N.projection ω i j = (N.without (.inl (i, j))).projection ω i j ⊓ N.req i j :=
  (projection_eq_without (N := N) (ω := ω) (i := i) (j := j) (x := i) (z := j)).trans (by simp)

omit [IsOrderedAddMonoid G] in
private theorem nonnegPart_without (hδ : N.req i j = δ) (h : N.nonnegPart x z = c) :
    (N.without (.inl (i, j))).nonnegPart x z = c ∨ x = i ∧ z = j ∧ c = δ := by
  obtain ⟨h₁, h₂⟩ := nonnegPart_eq h
  rw [projection_eq_without (i := i) (j := j)] at h₁
  rcases min_choice ((N.without (.inl (i, j))).projection N.upper x z)
    (if x = i ∧ z = j then N.req i j else ⊤) with h₃ | h₃
  · exact .inl (by simp [nonnegPart, show (N.without (.inl (i, j))).upper = N.upper from rfl,
      h₃.symm.trans h₁, h₂])
  · have h₄ := h₃.symm.trans h₁
    split_ifs at h₄ with hx
    · exact .inr ⟨hx.1, hx.2, by exact_mod_cast (hδ ▸ h₄).symm⟩
    · simp at h₄

omit [IsOrderedAddMonoid G] in
private theorem negPart_without (hδ : N.req i j = δ) (h0 : 0 ≤ δ) (h : N.negPart x z = c) :
    (N.without (.inl (i, j))).negPart x z = c := by
  obtain ⟨h₁, h₂⟩ := negPart_eq h
  rw [projection_eq_without (i := i) (j := j)] at h₁
  rcases min_choice ((N.without (.inl (i, j))).projection N.lower x z)
    (if x = i ∧ z = j then N.req i j else ⊤) with h₃ | h₃
  · simp [negPart, show (N.without (.inl (i, j))).lower = N.lower from rfl, h₃.symm.trans h₁, h₂]
  · have h₄ := h₃.symm.trans h₁
    split_ifs at h₄ with hx
    · have : δ = c := by exact_mod_cast hδ ▸ h₄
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
  have low ω hω i j := (D.le ω hω i j).trans (hp.projection_le (ω := ω) i j)
  have base {x} {w : G} (h : N.nonnegDist ks x j ≤ w) :
      (∃ b ≤ w, Walk (fun x z => (N.without (.inl (i, j))).nonnegPart z x) (0 ≤ ·) j x b) ∨
        ∃ r, r + δ ≤ w ∧ ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s i ≤ s x + r :=
    let ⟨b, hb, h⟩ := exists_walk_of_nonnegDist h
    (walk_or_back hδ h).imp (fun h => ⟨b, hb, h⟩) fun ⟨r, hr, h⟩ =>
      ⟨r, by grind, fun ω hω s hs => hs.walk (hN.good hω) h⟩
  have ofBase {x} {w : G} (h : N.nonnegDist ks x j ≤ w) :
      (∀ ω, N.IsSituation ω → Vee ((N.without (.inl (i, j))).projection ω) x j w) ∨
        ∃ r lo hi, r + δ ≤ w ∧ N.Back i x r lo hi :=
    (base h).imp (fun ⟨b, hb, g⟩ ω hω =>
      let ⟨b', hb', g⟩ := (hM.good hω).walk g
      ⟨_, 0, b', .nil _, g, by grind⟩) fun ⟨r, hr, g⟩ => ⟨r, _, _, hr, back_full hlt g⟩
  induction n with
  | zero => exact fun _ _ h => ofBase h
  | succ n ih =>
    intro x w h
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top w), Finset.inf_le_iff (WithTop.coe_lt_top w)] at h
    rcases h with (h | ⟨z, -, h⟩) | ⟨k, -, h⟩
    · exact ih x w h
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      refine (ih z e he.le).imp (fun ih ω hω => ?_) fun ⟨r, lo, hi, hr, ih⟩ =>
        ⟨c + r, lo, hi, by grind, ih.cons hlt hS (fun ω hω =>
          let ⟨c', hc', _, hp⟩ := (hN.good hω).negPart hc
          hp ▸ by exact_mod_cast hc') (negPart_eq hc).2⟩
      obtain ⟨c', hc', h0, hp⟩ := (hM.good hω).negPart (negPart_without hδ h0 hc)
      exact (Vee.cons hp h0 (ih ω hω)).mono_right (by grind)
    · obtain ⟨h₁, h₂⟩ := sup_le_iff.mp h
      obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le h₂
      have hq0 := hN.neg_of_wait hq
      have hk := hlt k
      by_cases hx : x = N.tgt k
      · exact hx ▸ ofBase h₁
      by_cases hql : N.lower k < -q
      · rcases base h₁ with ⟨b, hb, g⟩ | ⟨r, hr, g⟩
        · by_cases hqu : -q < N.upper k
          · refine (ih _ e he.le).imp (fun ih ω hω => vee_of_wait hM hω (D.ref ω hω) (low ω hω) hq
              (fun _ => ⟨b, hb, g⟩) fun _ => ⟨e, hqe, ih ω hω⟩) fun ⟨r, _, _, hr, ih⟩ =>
              let ⟨lo, hi, hB, _⟩ := ih.wait_act hN hS hx hq hqu
              ⟨q + r, lo, hi, by grind, hB⟩
          · exact .inl fun ω hω => vee_of_wait hM hω (D.ref ω hω) (low ω hω) hq
              (fun _ => ⟨b, hb, g⟩) fun h => by
                have := (hω k).2
                grind
        · obtain ⟨lo, hi, hB⟩ := back_of_wait_tgt hN hlt hx hq hql g
          exact .inr ⟨r, lo, hi, hr, hB⟩
      · refine (ih _ e he.le).imp (fun ih ω hω => ?_) fun ⟨r, _, _, hr, ih⟩ =>
          let ⟨lo, hi, hB, _⟩ := ih.wait_act hN hS hx hq (by grind)
          ⟨q + r, lo, hi, by grind, hB⟩
        obtain ⟨c, hc, hcq⟩ := WithTop.le_coe_iff.mp
          (WithTop.coe_max q (-ω k) ▸ hq ▸
            projection_wait (N := N.without (.inl (i, j))) (ω := ω) x k)
        have := (hω k).1
        exact (Vee.cons hc (by grind) (ih ω hω)).mono_right (by grind)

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
      have h₂ : 0 ≤ N.projection ω z y := hc.symm ▸ WithTop.coe_nonneg.mpr le_rfl
      rcases projection_le_coe_iff.mp hc.le with h | ⟨k, ⟨-, -, h⟩ | ⟨ha, ⟨ht, -⟩ | h⟩⟩
      · exact h
      · exact absurd (hω k) (not_lt.mpr h)
      · exact absurd ht (((projection_nonneg_iff hω).mp h₂).2 k ha).1
      · have h₃ := ((projection_nonneg_iff hω).mp h₂).2 k ha
        have h₄ := le_antisymm (le_sup_left.trans h) h₃.2
        exact absurd (hN.wait_neg z k (by simp [h₄])) (not_lt.mpr h₃.2)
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
  refine (D.vee_or_eq hω hp.projection_le (fun _ _ => projection_without_ne) (c := δ)
    (hδ ▸ projection_without_self)).elim id fun hc =>
    vee_of_nonneg_step (D.vees ω hω) hc (D.ref ω hω) (D.le ω hω)
      (fun _ _ => projection_without_ne)
      (fun i j => (D.le ω hω i j).trans (hp.projection_le i j)) h0 (fun u h₁ h₂ => ?_)
      hmj ha hb hb0 hab
  refine (⟨fun _ => le_rfl, hlt, fun _ => le_rfl⟩ : N.IsBox N.lower N.upper).eq_of_le
    hN hfix hS (a := 0) (b := 0) (fun ω' _ s hs => ?_) (by simp)
  have hs' : (N.without (.inl (i, j))).Sched ω' s := fun x y =>
    (hs x y).trans (add_le_add_right (hp.projection_le _ _) _)
  exact ⟨by simpa using hs'.le_of_walk_zero hM (hM.good hω).pos h₂ le_rfl,
    by simpa using hs'.le_of_walk_zero hM (hM.good hω).pos h₁ le_rfl⟩

/-- **The quick test is right for nonnegative requirements.** -/
private theorem vee_of_firstStep [Fintype V] {T : V → V → WithTop G} (D : N.Dists dd)
    (hN : N.WellFormed)
    (hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s) (hlt : ∀ k, N.lower k < N.upper k)
    (hfix : N.OnlyLinksFix) (hT : ∀ x (w : G), T x j ≤ w → N.worstDist ks x j ≤ w)
    (hδ : N.req i j = δ) (h0 : 0 ≤ δ)
    (h : (N.without (.inl (i, j))).firstStep T i j ≤ δ) (hω : N.IsSituation ω) :
    Vee ((N.without (.inl (i, j))).projection ω) i j δ := by
  set M := N.without (.inl (i, j))
  have hp := isPart_without N (.inl (i, j))
  have hM := hp.wellFormed hN
  have low i j := (D.le ω hω i j).trans (hp.projection_le (ω := ω) i j)
  have dich {x} {w : G} (hw : T x j ≤ w) :=
    vee_or_back D hN hS hlt hδ h0 ks.length x w (hT x w hw)
  rcases (by simpa [firstStep, Finset.inf_le_iff (WithTop.coe_lt_top δ)] using h) with
    ⟨z, h⟩ | ⟨k, h⟩
  · split_ifs at h with hz
    · simp at h
    have no_back (c : G) {r lo hi} (hB : N.Back i z r lo hi) (hcr : c + r ≤ 0)
        (hle : ∀ ω', N.IsSituation ω' → M.projection ω' i z ≤ c) : False :=
      hz <| (hB.box.eq_of_le hN hfix hS (a := c) (b := r) (fun ω' hω' s hs =>
        ⟨hs.le ((hp.projection_le _ _).trans (hle ω' (hB.box.isSituation hω'))),
          hB.le ω' hω' s hs⟩) hcr).symm
    rcases inf_le_iff.mp h with h | h
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      refine (dich he.le).elim (fun ih =>
        let ⟨_, hc', h0', hp'⟩ := (hM.good hω).negPart hc
        (Vee.cons hp' h0' (ih ω hω)).mono_right (by grind)) fun ⟨_, _, _, hr, hB⟩ =>
        (no_back c hB (by grind) fun ω' hω' =>
          let ⟨_, hc', _, hp'⟩ := (hM.good hω').negPart hc
          hp'.trans_le (by exact_mod_cast hc')).elim
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      have ⟨he₁, he₂⟩ : T z j ≤ e ∧ 0 ≤ e := by simpa using sup_le_iff.mp he.le
      refine (dich he₁).elim (fun ih =>
        let ⟨c', hc', h0', hp'⟩ := (hM.good hω).nonnegPart hc
        if hzj : z = j then ⟨i, 0, c' + 0, .nil _, .cons (hzj ▸ hp') h0' (.nil _), by grind⟩
        else vee_through D hN hS hlt hfix hδ h0 hω hzj
          ((low i z).trans (hp'.trans_le (by exact_mod_cast hc'))) (ih ω hω) (.inl he₂) hce)
        fun ⟨_, _, _, hr, hB⟩ =>
        (no_back c hB (by grind) fun ω' hω' =>
          let ⟨_, hc', _, hp'⟩ := (hM.good hω').nonnegPart hc
          hp'.trans_le (by exact_mod_cast hc')).elim
  · split_ifs at h with hik
    · simp at h
    obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le (le_sup_right.trans h)
    have : _ ∧ _ ∧ _ ∧ _ := ⟨hN.neg_of_wait (k := k) hq, hlt k, hω k, hN.lower_pos k⟩
    obtain ⟨c, hc, hcq⟩ := WithTop.le_coe_iff.mp
      (WithTop.coe_max q (-ω k) ▸ hq ▸ projection_wait (N := M) (ω := ω) i k)
    by_cases hle : q ≤ -ω k ∧ N.lower k < -q
    · refine (dich (le_sup_left.trans (le_sup_left.trans h))).elim (fun ih => ?_)
        fun ⟨_, _, _, hr, hB⟩ =>
          let ⟨_, hB', _, hle'⟩ := hB.wait_tgt hq hle.2
          absurd (hB'.eq_of_le hN hfix hS hle' (by grind)) (Ne.symm hik)
      obtain ⟨l, hl, hlk⟩ := WithTop.le_coe_iff.mp (projection_act_tgt (N := M) (ω := ω) k)
      exact if hkj : N.tgt k = j then
        have := (D.ref ω hω).nonneg_add ((low _ _).trans_eq hl)
          ((low (N.tgt k) (N.act k)).trans (projection_tgt_act k))
        ⟨N.act k, c + 0, l + 0, .cons hc (by grind) (.nil _),
          .cons (hkj ▸ hl) (by grind) (.nil _), by grind⟩
      else vee_through D hN hS hlt hfix hδ h0 hω (a := 0) hkj
        (((D.ref ω hω).le_add ((low _ _).trans_eq hc) ((low _ _).trans_eq hl)).trans
          (by exact_mod_cast (by grind : c + l ≤ 0))) (ih ω hω) (.inl h0) (by simp)
    · refine (dich he.le).elim (fun ih => (Vee.cons hc (by grind) (ih ω hω)).mono_right (by grind))
        fun ⟨_, _, _, hr, hB⟩ =>
          let ⟨_, _, hB', hle'⟩ := hB.wait_act hN hS (Ne.symm hik) hq (by grind)
          absurd (hB'.box.eq_of_le hN hfix hS hle' (by grind)) fun heq =>
            absurd ((hS ω hω).choose_spec.wait (heq ▸ hq)) (by grind)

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
  rw [firstStep, inf_le_iff, Finset.inf_le_iff (WithTop.coe_lt_top δ),
    Finset.inf_le_iff (WithTop.coe_lt_top δ)] at h
  rcases h with ⟨z, -, h⟩ | ⟨k, -, h⟩
  · split_ifs at h with hz
    · simp at h
    rcases inf_le_iff.mp h with h | h
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      obtain ⟨c', hc', h0', hp'⟩ := ((hp.wellFormed hN).good hω).negPart hc
      exact (D.vee_or_eq hω hp.projection_le (fun _ _ => projection_without_ne) (c := δ)
        (hδ ▸ projection_without_self)).elim id fun hc =>
        vee_of_neg_step (D.vees ω hω) hc (D.ref ω hω) (D.le ω hω)
          (fun _ _ => projection_without_ne)
          (fun i j => (D.le ω hω i j).trans (hp.projection_le i j)) h0 hp' h0'
          (hT he.le) (by grind)
    · exact absurd ((add_nonneg (zero_le_nonnegPart _ _) le_sup_right).trans h)
        (not_le.mpr (by exact_mod_cast h0))
  · split_ifs at h with hik
    · simp at h
    exact absurd (le_sup_right.trans (le_sup_left.trans h)) (not_le.mpr (by exact_mod_cast h0))

/-! ### The test misses nothing -/

omit [DecidableEq K] in
/-- A bound that a walk along nonnegative entries gives has a first step. -/
private theorem Tables.firstStep_of_walk [Fintype V] (h : N.Tables T Q) (hN : N.WellFormed)
    (hw : Walk N.nonnegPart (0 ≤ ·) x y w) (hxy : x ≠ y) : N.firstStep T x y ≤ w := by
  induction hw with
  | nil => exact absurd rfl hxy
  | @cons x z y c w hc h0 hw ih =>
    have hw0 := hw.nonneg
    rcases eq_or_ne z x with rfl | hzx
    · exact (ih hxy).trans (by exact_mod_cast (by grind : w ≤ c + w))
    · have hT : T z y ≤ w := h.dist.mpr fun ω hω s hs => hs.walk (hN.good hω) (Walk.unflip
        (C := fun i j => N.nonnegPart j i) hw)
      refine inf_le_left.trans ((Finset.inf_le (Finset.mem_univ z)).trans ?_)
      rw [ite_eq_right hzx, hc]
      exact inf_le_right.trans (WithTop.coe_add c w ▸ add_le_add_right
        (sup_le hT (by exact_mod_cast hw0)) _)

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
  have hno : ¬ N.projection N.lower x z ≤ c := fun hp => hneg.not_ge <| by
    simpa [negPart, hp.trans_lt (WithTop.coe_lt_zero.mpr hc₀)] using hp
  rw [projection_le_coe_iff] at hno
  push Not at hno
  rcases projection_le_coe_iff.mp hc₁.le with h' | ⟨l, ⟨-, -, h'⟩ | ⟨ha, h'⟩⟩
  · exact absurd h' (not_le.mpr hno.1)
  · have hl : 0 < (N.withDuration k t).lower l := by
      rcases eq_or_ne l k with rfl | hl <;> simp [ExtendedSTNU.withDuration, *, hN.lower_pos l]
    grind
  · rcases eq_or_ne l k with rfl | hlk
    · obtain ⟨h₁, h₂⟩ := hk ha.symm
      rcases h' with ⟨h₃, h₄⟩ | h'
      · have := h₁ h₃
        simp only [ExtendedSTNU.withDuration, Function.update_self] at h₄
        grind
      · exact absurd (le_sup_left.trans h') (not_le.mpr h₂)
    · have h₂ := (hno.2 l).2 ha
      simp only [ExtendedSTNU.withDuration, ne_eq, hlk, not_false_eq_true,
        Function.update_of_ne] at h'
      exact h'.elim (fun h => absurd h.2 (not_le.mpr (h₂.1 h.1)))
        fun h => absurd h (not_le.mpr h₂.2)

/-- The nonnegative entries with the time `t` for `k` are bounds of `N`, unless they leave the start
of `k`. -/
private theorem Sched.le_of_nonnegPart {s : V → G} (hs : N.Sched ω s)
    (hω : N.IsSituation ω) (hN : N.WellFormed) {t : G} (ht : 0 < t) (hx : x ≠ N.act k)
    (hc : (N.withDuration k t).nonnegPart x z = c) : s z ≤ s x + c := by
  have hpos l : 0 < (N.withDuration k t).upper l := by
    rcases eq_or_ne l k with rfl | hl <;>
      simp [ExtendedSTNU.withDuration, *, (hN.lower_pos l).trans_le (hN.lower_le_upper l)]
  obtain ⟨h₁, h₂⟩ := nonnegPart_eq hc
  have h₃ : 0 ≤ (N.withDuration k t).projection (N.withDuration k t).upper x z :=
    h₁.symm ▸ WithTop.coe_nonneg.mpr h₂
  rcases projection_le_coe_iff.mp h₁.le with h' | ⟨l, ⟨ha, hl, h'⟩ | ⟨ha, ⟨hl, -⟩ | h'⟩⟩
  · exact hs.le ((projection_le_req x z).trans h')
  · have hlk : l ≠ k := fun h => hx (h ▸ ha.symm)
    simp only [ExtendedSTNU.withDuration, ne_eq, hlk, not_false_eq_true,
      Function.update_of_ne] at h'
    obtain ⟨rfl, rfl⟩ : N.act l = x ∧ N.tgt l = z := ⟨ha, hl⟩
    have := hs.le (projection_act_tgt l)
    have := (hω l).2
    grind
  · exact absurd hl (((projection_nonneg_iff hpos).mp h₃).2 l ha).1
  · obtain ⟨q, hq, -⟩ := WithTop.le_coe_iff.mp (le_sup_left.trans h')
    exact absurd (hN.wait_neg x l (by simp [show N.wait x l = q from hq]))
      (not_lt.mpr (((projection_nonneg_iff hpos).mp h₃).2 l ha).2)

/-- A nonnegative walk to the start of `k` does not use the time `t` for `k`. -/
private theorem Tables.dist_of_nonnegDist (h : N.Tables T Q) (hN : N.WellFormed) {t : G}
    (ht : 0 < t) (hv : (N.withDuration k t).nonnegDist ks x (N.act k) ≤ (w : WithTop G)) :
    0 ≤ w ∧ T x (N.act k) ≤ w := by
  obtain ⟨b, hb, hw⟩ := exists_walk_of_nonnegDist hv
  refine ⟨hw.nonneg.trans hb, h.dist.mpr fun ω hω s hs => ?_⟩
  have hw := Walk.unflip hw
  suffices ∀ {x y b}, Walk (N.withDuration k t).nonnegPart (0 ≤ ·) x y b → y = N.act k →
      s y ≤ s x + b from (this hw rfl).trans (by grind)
  intro x y b hw
  induction hw with
  | nil => exact fun _ => by simp
  | @cons x z y c w hc h0 hw ih =>
    rintro rfl
    have := hw.nonneg
    rcases eq_or_ne x (N.act k) with rfl | hx
    · grind
    · have := hs.le_of_nonnegPart hω hN ht hx hc
      have := ih rfl
      grind

/-- What the rounds find for a wait, if its link can only take the time `t`. -/
private theorem Tables.wait_of_iterate [Fintype V] (h : N.Tables T Q) (hN : N.WellFormed)
    (hS : ∃ ω, N.IsSituation ω ∧ ∃ s, N.Sched ω s) {t : G} (ht : 0 < t) (htu : t ≤ N.upper k)
    (n : ℕ) : ∀ x (v : G), ((N.withDuration k t).worstStep fun z =>
        (N.withDuration k t).nonnegDist ks z (N.act k))^[n]
      (fun z => (N.withDuration k t).nonnegDist ks z (N.act k)) x ≤ v →
        T x (N.act k) ≤ v ∨ Q x k ≤ v := by
  have hTself {v : G} (hv : T (N.act k) (N.act k) ≤ v) : 0 ≤ v :=
    let ⟨ω, hω, s, hs⟩ := hS
    have := h.dist.mp hv ω hω s hs
    by grind
  have hself : ¬ ∃ w : G, Q (N.act k) k ≤ w := fun ⟨_, hw⟩ =>
    let ⟨_, hc, hT⟩ := h.dist_act_neg hN hw
    (hTself hT).not_gt hc
  induction n with
  | zero => exact fun x v hv => .inl (h.dist_of_nonnegDist hN ht hv).2
  | succ n ih =>
    intro x v hv
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top v), Finset.inf_le_iff (WithTop.coe_lt_top v)] at hv
    rcases hv with (hv | ⟨z, -, hv⟩) | ⟨l, -, hv⟩
    · exact ih x v hv
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hv
      by_cases hneg : N.negPart x z ≤ c
      · refine (ih z e he.le).imp (fun hT => h.dist.mpr fun ω hω s hs => ?_) fun hQ =>
          (h.le_add x z k).trans ((add_le_add hneg hQ).trans (by exact_mod_cast hce))
        obtain ⟨c₂, hc₂, hcc⟩ := WithTop.le_coe_iff.mp hneg
        obtain ⟨c', hc', -, hp⟩ := (hN.good hω).negPart hc₂
        have : _ ∧ _ := ⟨hs.le hp.le, h.dist.mp hT ω hω s hs⟩
        grind
      · obtain ⟨rfl, hk⟩ := (negPart_withDuration hN ht hc).resolve_left hneg
        have he0 : 0 ≤ e := (ih _ e he.le).elim hTself fun hQ => absurd ⟨_, hQ⟩ hself
        exact .inr <| hk.elim (fun ⟨h1, _⟩ => h1 ▸ (h.le_upper k).trans
            (by exact_mod_cast (by grind : -N.upper k ≤ v))) fun hk =>
          (h.le_wait x k).trans (hk.trans (by exact_mod_cast (by grind : c ≤ v)))
    · obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hv
      obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le h₂
      obtain ⟨hv0, hb⟩ := h.dist_of_nonnegDist hN ht h₁
      have neg {z} {w : G} (hQ : Q z k ≤ w) : T z (N.act k) ≤ ((0 : G) : WithTop G) :=
        let ⟨_, hc, hT⟩ := h.dist_act_neg hN hQ
        hT.trans (by exact_mod_cast hc.le)
      rcases eq_or_ne l k with rfl | hlk
      · exact .inl ((neg ((h.le_wait x l).trans hq.le)).trans (by exact_mod_cast hv0))
      · refine .inl (h.dist.mpr fun ω hω s hs => ?_)
        have h₅ : s (N.act k) ≤ s (N.tgt l) + v := h.dist.mp hb ω hω s hs
        have : _ ∧ _ ∧ _ ∧ _ :=
          ⟨hs.wait (N := N) hq, hs.le (projection_act_tgt l),
            (hN.lower_pos l).trans_le (hω l).1, hN.neg_of_wait (k := l) hq⟩
        rcases ih _ e he.le with hT | hQ
        · have : s (N.act k) ≤ s (N.act l) + e := h.dist.mp hT ω hω s hs
          grind
        · have : s (N.act k) ≤ s (N.act l) + 0 := h.dist.mp (neg hQ) ω hω s hs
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
  have base {x} (hv : (N.withDuration k t).nonnegDist ks x (N.act k) ≤ b) : False :=
    let ⟨_, _, hw⟩ := exists_walk_of_nonnegDist hv
    have := hw.nonneg
    by grind
  induction n with
  | zero => exact fun hv => absurd hv base
  | succ n ih =>
    intro hv
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top b), Finset.inf_le_iff (WithTop.coe_lt_top b)] at hv
    rcases hv with (hv | ⟨z, -, hv⟩) | ⟨_, -, hv⟩
    · exact ih hv
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hv
      have hc₀ := (negPart_eq hc).2
      refine (Finset.inf_le (Finset.mem_univ z)).trans <|
        (add_le_add_left ((negPart_withDuration hN ht hc).resolve_right (by simp [hx, hw])) _).trans
          ((h.wait_of_iterate hN hS ht htu n z e he.le).elim
            (fun hT => (add_le_add_right (inf_le_left.trans hT) _).trans (by exact_mod_cast hce))
            fun hQ => (add_le_add_right (inf_le_right.trans (sup_le_sup_right hQ _)) _).trans
              (by exact_mod_cast (by grind : c + max e (-t) ≤ b)))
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
    N.IsEquivalent (N.without (.inl (i, j))) ∧ (N.without (.inl (i, j))).IsDispatchable :=
  D.removable (i := i) (j := j) (v := fun _ => N.req i j) (isPart_without N (.inl (i, j)))
    (fun _ _ _ => projection_without_ne) (fun _ => projection_without_self.ge) hv

omit [IsOrderedAddMonoid G] in
private theorem projection_eq_without_wait : N.projection ω y z =
    (N.without (.inr (x, k))).projection ω y z ⊓
      if y = x ∧ z = N.act k then N.wait x k ⊔ ((-ω k : G) : WithTop G) else ⊤ := by
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_inf_iff, le_projection_without, le_projection_iff]
  by_cases h : y = x ∧ z = N.act k
  · obtain ⟨rfl, rfl⟩ := h
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_imp_iff, and_self, ite_true]
    refine ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₁, fun l => ⟨(h₂ l).1, fun ha =>
        ⟨((h₂ l).2 ha).1, fun _ => ((h₂ l).2 ha).2⟩⟩⟩, ((h₂ k).2 rfl).2⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, fun l => ⟨(h₂ l).1, fun ha => ⟨((h₂ l).2 ha).1,
        if hl : k = l then hl ▸ h₃ else ((h₂ l).2 ha).2 (by simpa using hl)⟩⟩⟩⟩
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_imp_iff, h, ite_false, le_top,
      and_true]
    refine and_congr_right fun _ => forall_congr' fun l => and_congr_right fun _ =>
      forall_congr' fun ha => and_congr_right fun _ => ⟨fun h _ => h, fun h' => h' ?_⟩
    rintro ⟨⟩
    exact h ⟨rfl, ha.symm⟩

omit [IsOrderedAddMonoid G] in
private theorem projection_without_wait_ne (h : ¬ (y = x ∧ z = N.act k)) :
    (N.without (.inr (x, k))).projection ω y z = N.projection ω y z :=
  ((projection_eq_without_wait (N := N) (ω := ω) (x := x) (k := k) (y := y) (z := z)).trans
    (by simp [h])).symm

omit [IsOrderedAddMonoid G] in
private theorem projection_without_wait_self :
    N.projection ω x (N.act k) = (N.without (.inr (x, k))).projection ω x (N.act k) ⊓
      (N.wait x k ⊔ ((-ω k : G) : WithTop G)) :=
  (projection_eq_without_wait (N := N) (ω := ω) (x := x) (k := k) (y := x) (z := N.act k)).trans
    (by simp)

/-- A wait is not needed if vee-paths do its work. -/
private theorem Dists.removable_wait [Finite V] (D : N.Dists dd)
    (hv : ∀ ω, N.IsSituation ω → ∀ c : G, N.wait x k ⊔ ((-ω k : G) : WithTop G) ≤ c →
      Vee ((N.without (.inr (x, k))).projection ω) x (N.act k) c) :
    N.IsEquivalent (N.without (.inr (x, k))) ∧ (N.without (.inr (x, k))).IsDispatchable :=
  D.removable (i := x) (j := N.act k) (v := fun ω => N.wait x k ⊔ ((-ω k : G) : WithTop G))
    (isPart_without N (.inr (x, k)))
    (fun _ _ _ => projection_without_wait_ne) (fun _ => projection_without_wait_self.ge) hv

omit [IsOrderedAddMonoid G] [DecidableEq K] in
private theorem scheds (h : N.IsDispatchable) (hω : N.IsSituation ω) : ∃ s, N.Sched ω s :=
  (h ω hω).exists_schedule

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
    have hle := (isPart_without N e).projection_le (ω := N.lower) x z
    unfold negPart
    split_ifs with h₁ h₂ h₂
    exacts [hle, le_top, absurd (hle.trans_lt h₂) h₁, le_rfl]) _

private theorem quickRemove_req_iff [Fintype V] [Nontrivial G] (h : N.IsDispatchable)
    (hN : N.WellFormed)
    (hks : ∀ v, v ∈ ks) (hlt : ∀ k, N.lower k < N.upper k) (hfix : N.OnlyLinksFix)
    (hT : N.Tables T Q) : N.quickRemove T Q (.inl (i, j)) ↔
      N.IsEquivalent (N.without (.inl (i, j))) ∧ (N.without (.inl (i, j))).IsDispatchable := by
  obtain ⟨dd, D, -, hE⟩ := h.exists_dists
  have hS : ∀ ω, N.IsSituation ω → ∃ s, N.Sched ω s := fun ω hω => scheds h hω
  simp only [quickRemove, decide_eq_true_eq]
  refine ⟨fun hq => D.removable_req fun ω hω c hc => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · obtain ⟨_, hs⟩ := hS ω hω
      have := hs.le ((projection_le_req i i).trans hc)
      exact (Vee.nil i).mono_right (by grind)
    · obtain ⟨δ, hr, hδc⟩ := WithTop.le_coe_iff.mp hc
      replace hq := hr ▸ hq.resolve_left hij
      exact Vee.mono_right ((lt_or_ge δ 0).elim
        (fun h0 =>
          vee_of_firstStep_neg D hN (fun h' => dd_le hE hω (hT.dist.mp h' ω hω)) hr h0 hq hω)
        fun h0 => vee_of_firstStep D hN hS hlt hfix
          (fun x w hw => (h.worstDist_le_iff hN hks).mpr (hT.dist.mp hw)) hr h0 hq hω) hδc
  · by_cases hij : i = j
    · exact .inl hij
    have hc := (h.canRemove_iff hN hks (e := .inl (i, j))).mpr ⟨h₁, h₂⟩
    simp only [canRemove, decide_eq_true_eq] at hc
    cases hr : N.req i j with
    | top => exact .inr le_top
    | coe δ =>
      have low : N.IsSituation N.lower := fun k => ⟨le_rfl, (hlt k).le⟩
      exact .inr <| (hT.without h₁).firstStep_of_iterate ((isPart_without N _).wellFormed hN)
        ⟨_, low, scheds h₂ low⟩ hij ks.length (hr ▸ hc)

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
    exact D.removable_wait fun _ _ _ hc => by simp [hq] at hc
  | coe q =>
    simp only [quickRemove, hq, decide_eq_true_eq]
    set t := max (N.lower k) (min (N.upper k) (-q)) with ht
    have t₁ : N.lower k ≤ t := le_max_left _ _
    have t₂ : t ≤ N.upper k := max_le (hN.lower_le_upper k) (min_le_left _ _)
    have hk₀ := hN.lower_pos k
    have hq0 := hN.neg_of_wait hq
    constructor
    · intro hc
      refine D.removable_wait fun ω hω c hc' =>
        Vee.mono_right ?_ (by exact_mod_cast hq ▸ hc' : max q (-ω k) ≤ c)
      rcases hc with rfl | hc
      · obtain ⟨c, hc, hcq⟩ := WithTop.le_coe_iff.mp
          (projection_tgt_act (N := N.without (.inr (N.tgt k, k))) (ω := ω) k)
        have := (hN.good hω).pos k
        exact ⟨N.act k, c + 0, 0, .cons hc (by grind) (.nil _), .nil _, by grind⟩
      have hω' : N.IsSituation (Function.update ω k t) := fun l => by
        rcases eq_or_ne l k with rfl | hl
        · simp [t₁, t₂]
        · simpa [hl] using hω l
      refine vee_of_update D hN hp hω ht ?_
      obtain ⟨z, -, hc⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top _)).mp hc
      obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hc
      obtain ⟨c', hc', h0', hp'⟩ := (hM.good hω').negPart hc
      have hdz : dd (Function.update ω k t) z (N.act k) ≤ e :=
        dd_le hE hω' fun s hs => (inf_le_iff.mp he.le).elim (fun h' => hT.dist.mp h' _ hω' s hs)
          fun h' => by
            have h₁ := hT.wait (le_sup_left.trans h') _ hω' s hs
            simp only [Function.update_self] at h₁
            have : -t ≤ e := by exact_mod_cast le_sup_right.trans h'
            grind
      exact (D.vee_or_eq hω' hp.projection_le (fun _ _ => projection_without_wait_ne)
        (c := max q (-t)) (by
          simpa [hq, WithTop.coe_max] using
            projection_without_wait_self (N := N) (ω := Function.update ω k t)
              (x := x) (k := k))).elim id fun hval =>
        vee_of_neg_step (D.vees _ hω') hval (D.ref _ hω') (D.le _ hω')
          (fun _ _ => projection_without_wait_ne)
          (fun i j => (D.le _ hω' i j).trans (hp.projection_le i j)) (by grind) hp' h0' hdz
          (by grind)
    · rintro ⟨h₁, h₂⟩
      by_cases hx : N.tgt k = x
      · exact .inl hx
      have hc := (h.canRemove_iff hN hks (e := .inr (x, k))).mpr ⟨h₁, h₂⟩
      simp only [canRemove, hq, decide_eq_true_eq, ← ht] at hc
      have lowS : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
      exact .inr <| (hT.without h₁).step_of_iterate hM ⟨_, lowS, scheds h₂ lowS⟩ (hk₀.trans_le t₁)
        t₂ hx (by simp [ExtendedSTNU.without]) (by grind) (by grind) ks.length hc

/-! ### The tables -/

omit [DecidableEq K] in
private theorem Sched.lt_of_negPart {s : V → G} (h : N.Sched ω s) (hω : Good N ω)
    (hz : N.negPart x z ≠ ⊤) : s z < s x := by
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hz
  obtain ⟨c', -, h0, hp⟩ := hω.negPart hc.symm
  have := h.le hp.le
  grind

omit [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] [DecidableEq K] in
private theorem card_filter_lt_of_lt [Fintype V] {s : V → G} {x z : V} (hz : s z < s x) :
    (Finset.univ.filter fun y => s y < s z).card <
      (Finset.univ.filter fun y => s y < s x).card :=
  Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.trans hz⟩).mpr
    ⟨z, by simpa using hz, by simp⟩

omit [DecidableEq K] in
/-- After as many rounds as there are time-points earlier than `x`, nothing changes at `x`. -/
private theorem Sched.iterate_waitStep_le [Fintype V] {s : V → G} (hs : N.Sched ω s)
    (hω : Good N ω) (f₀ : V → K → WithTop G) (n : ℕ) {x : V} {k : K}
    (hx : (Finset.univ.filter fun z => s z < s x).card ≤ n) :
    N.waitStep^[n] f₀ x k ≤ N.waitStep^[n + 1] f₀ x k := by
  induction n generalizing x k with
  | zero =>
    rw [Function.iterate_succ_apply']
    refine le_inf le_rfl (Finset.le_inf fun z _ => by
      rw [show N.negPart x z = ⊤ from by_contra fun hz => by
        have := card_filter_lt_of_lt (hs.lt_of_negPart hω hz)
        omega]
      simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply' (n := n + 1)]
    refine le_inf le_rfl (Finset.le_inf fun z _ => ?_)
    by_cases hz : N.negPart x z = ⊤
    · simp [hz]
    have := card_filter_lt_of_lt (hs.lt_of_negPart hω hz)
    exact Function.iterate_succ_apply' N.waitStep n f₀ ▸
      (inf_le_right.trans (Finset.inf_le (Finset.mem_univ z))).trans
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
    N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : G) : WithTop G) else ⊤
  have le₀ n x k : N.waitStep^[n] f₀ x k ≤ f₀ x k :=
    Function.antitone_iterate_of_le_id (f := N.waitStep) (fun _ _ _ => inf_le_left)
      (Nat.zero_le n) f₀ x k
  have hstep {k} : ∀ n x (w : G), N.waitStep^[n] f₀ x k ≤ w →
      N.waitStep^[n] f₀ x k < 0 ∧
        ∀ ω, N.IsSituation ω → ∀ s, N.Sched ω s → s (N.act k) ≤ s x + max w (-ω k) := by
    intro n
    induction n with
    | zero =>
      intro x w hw
      rcases inf_le_iff.mp hw with hw | hw
      · obtain ⟨c, hc, hcw⟩ := WithTop.le_coe_iff.mp hw
        refine ⟨inf_le_left.trans_lt (hN.wait_neg x k (by simp [hc])), fun ω _ s hs => ?_⟩
        have := hs.wait hc
        grind
      · split_ifs at hw with hx
        · refine ⟨inf_le_right.trans_lt (ite_eq_left hx ▸ by
            exact_mod_cast neg_neg_of_pos ((hN.lower_pos k).trans_le (hN.lower_le_upper k))),
            fun ω _ s hs => ?_⟩
          have := hs.le (hx ▸ projection_tgt_act k)
          grind
        · simp at hw
    | succ n ih =>
      intro x w hw
      rw [Function.iterate_succ_apply', waitStep] at hw ⊢
      rcases inf_le_iff.mp hw with hw | hw
      · exact ⟨inf_le_left.trans_lt (ih x w hw).1, (ih x w hw).2⟩
      · obtain ⟨z, -, hw⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top w)).mp hw
        obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le hw
        obtain ⟨hneg, hwait⟩ := ih z e he.le
        have he0 : e < 0 := by exact_mod_cast he ▸ hneg
        refine ⟨inf_le_right.trans_lt ((Finset.inf_le (Finset.mem_univ z)).trans_lt
          (hc ▸ he ▸ WithTop.coe_add c e ▸ by exact_mod_cast add_neg (negPart_eq hc).2 he0)),
          fun ω hω s hs => ?_⟩
        obtain ⟨c', hc', _, hp⟩ := (hN.good hω).negPart hc
        have := hs.le hp.le
        have := hwait ω hω s hs
        grind
  exact ⟨h.worstDist_le_iff hN hks, fun hw => (hstep ks.length _ _ hw).2,
    fun hx =>
      let ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hx
      (hstep ks.length _ v hv.ge).1,
    fun x k => (le₀ _ x k).trans inf_le_left,
    fun k => (le₀ _ _ k).trans (inf_le_right.trans (by simp)), fun x z k =>
      (hs.iterate_waitStep_le (hN.good hω) f₀ _ (card_filter_le_length hks s x)).trans
        (Function.iterate_succ_apply' N.waitStep ks.length f₀ ▸
          inf_le_right.trans (Finset.inf_le (Finset.mem_univ z)))⟩

omit [DecidableEq K] in
/-- After as many rounds as there are time-points earlier than `x`, nothing changes at `x`. -/
private theorem Sched.iterate_worstStep_le [Fintype V] {s : V → G} (hs : N.Sched ω s)
    (hN : N.WellFormed) (hω : N.IsSituation ω) (p : V → WithTop G) (n : ℕ) {x : V}
    (hx : (Finset.univ.filter fun z => s z < s x).card ≤ n) :
    (N.worstStep p)^[n] p x ≤ (N.worstStep p)^[n + 1] p x := by
  have act {x k} (hk : N.wait x k ≠ ⊤) : s (N.act k) < s x :=
    let ⟨_, hq⟩ := WithTop.ne_top_iff_exists.mp hk
    have : _ ∧ _ ∧ _ := ⟨hs.wait hq.symm, hN.neg_of_wait hq.symm, (hN.good hω).pos k⟩
    by grind
  induction n generalizing x with
  | zero =>
    have none z (hz : s z < s x) : False := by
      have := card_filter_lt_of_lt hz
      omega
    rw [Function.iterate_succ_apply', worstStep]
    refine le_inf (le_inf le_rfl (Finset.le_inf fun z _ => ?_)) (Finset.le_inf fun k _ => ?_)
    · simp only [show N.negPart x z = ⊤ from by_contra fun hz =>
        none z (hs.lt_of_negPart (hN.good hω) hz), WithTop.top_add, le_top]
    · simp only [show N.wait x k = ⊤ from by_contra fun hk => none _ (act hk),
        WithTop.top_add, sup_top_eq, le_top]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (n := n + 1), worstStep]
    refine le_inf (le_inf le_rfl (Finset.le_inf fun z _ => ?_)) (Finset.le_inf fun k _ => ?_)
    · by_cases hz : N.negPart x z = ⊤
      · simp [hz]
      have := card_filter_lt_of_lt (hs.lt_of_negPart (hN.good hω) hz)
      exact Function.iterate_succ_apply' _ n p ▸ (inf_le_left.trans inf_le_right).trans
        ((Finset.inf_le (Finset.mem_univ z)).trans (add_le_add_right (ih (x := z) (by omega)) _))
    · by_cases hk : N.wait x k = ⊤
      · simp [hk]
      have := card_filter_lt_of_lt (act hk)
      exact Function.iterate_succ_apply' _ n p ▸ inf_le_right.trans
        ((Finset.inf_le (Finset.mem_univ k)).trans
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
  rw [Function.iterate_succ_apply', worstStep] at hst
  have mono {n m : ℕ} (h : n ≤ m) (z : V) := Function.antitone_iterate_of_le_id
    (f := N.worstStep fun z => N.nonnegDist ks z y)
    (fun _ _ => inf_le_left.trans inf_le_left) h (fun z => N.nonnegDist ks z y) z
  refine le_antisymm (le_inf (le_inf (iterate_worstStep_le _ _ x)
    (hst.trans (inf_le_left.trans inf_le_right))) (hst.trans inf_le_right)) ?_
  suffices ∀ n ≤ ks.length, _ ≤ (N.worstStep fun z => N.nonnegDist ks z y)^[n]
      (fun z => N.nonnegDist ks z y) x from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => inf_le_left.trans inf_le_left
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply', worstStep]
    exact le_inf (le_inf (ih (by omega)) <| (inf_le_left.trans inf_le_right).trans
      (Finset.inf_mono_fun fun z _ => add_le_add_right (mono (by omega) z) _))
      (inf_le_right.trans (Finset.inf_mono_fun fun k _ =>
        sup_le_sup_left (add_le_add_right (mono (by omega) _) _) _))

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
    N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : G) : WithTop G) else ⊤
  have mono {n m : ℕ} (h : n ≤ m) (z : V) := Function.antitone_iterate_of_le_id
    (f := N.waitStep) (fun _ _ _ => inf_le_left) h f₀ z k
  refine le_antisymm (le_inf (mono (Nat.zero_le _) x) <|
    (hs.iterate_waitStep_le (hN.good hω) f₀ _ (card_filter_le_length hks s x)).trans
      (Function.iterate_succ_apply' N.waitStep ks.length f₀ ▸ inf_le_right)) ?_
  suffices ∀ n ≤ ks.length, _ ≤ N.waitStep^[n] f₀ x k from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => inf_le_left
  | succ n ih =>
    intro hn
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
