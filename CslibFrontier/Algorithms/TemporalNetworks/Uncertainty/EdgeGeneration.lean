/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
import CslibFrontier.Algorithms.ShortestPaths.Walk
public import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Bounds.Defs

/-!
# Edge generation in a network without semi-reducible negative loops

If a network has no semi-reducible negative loop, then keeping the shortest edge for each label and
endpoints, round after round (`table`), changes nothing after as many rounds as the table has
entries (`table_succ_eq`). An edge that keeps getting shorter would descend from one with the same
label and endpoints, which leaves a negative loop. Rounds use the rules for an agent that reacts
strictly after what it observes. What is said of single generated edges (`Generates`) holds for
instantaneous reaction as well.

The edges at the end are closed under the rules only up to shorter edges, and a shorter upper-case
edge may lose the side condition of label removal. The reduction of a path with a lower-case edge
(`Path.reduce`) therefore works from the front of the path and uses label removal only on edges of
positive length, where the side condition is free.

The outcome is stated as an interface for executing the network, `STNU.IsDerivedBound`. A table that
a round does not change, and whose shortest edges have no negative closed walk, is enough for it
(`STNU.exists_isDerivedBound_of_table_succ_eq`). `Checker` tests these two conditions.

## Main definitions

* `STNU.Generates`: the rules generate an edge from a path of the network.
* `STNU.NegEdge`: they generate one of negative length.

## Main results

* `STNU.hasSRNLoop_of_transGen`: generated edges of negative length that form a loop come from a
  semi-reducible negative loop. This holds for both reactions.
* `STNU.table_succ_eq`, `STNU.walkWeight_shortest_nonneg`: without semi-reducible negative loops,
  edge generation ends, and leaves no negative closed walk.
* `STNU.exists_isDerivedBound_of_table_succ_eq`: these two conditions give derived bounds.
* `STNU.exists_isDerivedBound`: a network without semi-reducible negative loops has derived bounds.

## References

* [Hunsberger, *Efficient execution of dynamically controllable simple temporal networks with
  uncertainty*][Hunsberger2016], Section 4: Lemma 11 and Theorem 7. `Path.reduce` takes the place
  of the reductions within `F*` in the proof of Theorem 8.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-! ### Edges that the rules generate -/

/-- The label of an edge that is not lower-case: `none` is ordinary, `some k` is upper-case. -/
private def label : Option K → Label K
  | none => .ordinary
  | some k => .upper k

/-- Some path of the network transforms into a single edge from `u` to `v` of length `w`, which is
ordinary if `l = none` and upper-case for the link `k` if `l = some k`. -/
def Generates (N : STNU V K G) (r : Reaction) (l : Option K) (u v : V) (w : G) : Prop :=
  ∃ es, (edgeGraph V K G).IsWalk N.HasEdge u v es ∧
    Relation.ReflTransGen (N.Transforms r) es [⟨u, label l, w, v⟩]

variable {N : STNU V K G} {r : Reaction}

/-- What holds for the edges of the network and is preserved by the rules holds for the generated
edges. -/
theorem Generates.of_rules {P : Edge V K G → Prop} (hE : ∀ e, N.HasEdge e → P e)
    (hR : ∀ {es e}, N.Rule r es e → (∀ e ∈ es, P e) → P e) {l : Option K} {u v : V} {w : G}
    (h : N.Generates r l u v w) : P ⟨u, l.elim .ordinary .upper, w, v⟩ := by
  obtain ⟨es, hw, ht⟩ := h
  have := (isWalk_of_reflTransGen_transforms hR ht (hw.mono fun e he => hE e (hw.mem e he))).2.2 _
    (.head _)
  cases l <;> exact this

private theorem transforms_append {as as' bs bs' : List (Edge V K G)}
    (ha : Relation.ReflTransGen (N.Transforms r) as as')
    (hb : Relation.ReflTransGen (N.Transforms r) bs bs') :
    Relation.ReflTransGen (N.Transforms r) (as ++ bs) (as' ++ bs') :=
  (PostCorrespondence.reflTransGen_rewrites_append_right ha bs).trans
    (PostCorrespondence.reflTransGen_rewrites_append_left hb as')

private theorem transforms_of_rule {es : List (Edge V K G)} {e : Edge V K G} (h : N.Rule r es e) :
    N.Transforms r es [e] :=
  ⟨[], ⟨es, [e]⟩, [], ⟨e, rfl, h⟩, by simp, by simp⟩

/-- A requirement is an ordinary edge. -/
theorem Generates.requirement {i j : V} {w : G} (h : N.req i j = w) :
    N.Generates r none i j w :=
  ⟨[_], ⟨rfl, .requirement h, rfl⟩, .refl⟩

/-- A contingent link has an upper-case edge. -/
theorem Generates.upper (k : K) :
    N.Generates r (some k) (N.tgt k) (N.act k) (-N.upper k) :=
  ⟨[_], ⟨rfl, .upper k, rfl⟩, .refl⟩

/-- An ordinary edge composes with an edge that follows it. -/
theorem Generates.comp {l : Option K} {d e f : V} {v w : G} (h₁ : N.Generates r none d e v)
    (h₂ : N.Generates r l e f w) (hd : r = .delayed → ∀ k, l = some k → d ≠ N.tgt k) :
    N.Generates r l d f (v + w) := by
  obtain ⟨es₁, p₁, t₁⟩ := h₁
  obtain ⟨es₂, p₂, t₂⟩ := h₂
  refine ⟨es₁ ++ es₂, p₁.append p₂, (transforms_append t₁ t₂).tail (transforms_of_rule ?_)⟩
  cases l with
  | none => exact .noCase ..
  | some k => exact .upperCase _ _ _ _ _ _ fun hr => hd hr k rfl

/-- A lower-case edge composes with a short enough edge that follows it. -/
theorem Generates.lower {l : Option K} {k : K} {f : V} {w : G}
    (h : N.Generates r l (N.tgt k) f w) (hw : r.Guard w)
    (hl : ∀ j, l = some j → N.tgt j ≠ N.tgt k) (hf : r = .delayed → N.tgt k ≠ f) :
    N.Generates r l (N.act k) f (N.lower k + w) := by
  obtain ⟨es, p, t⟩ := h
  refine ⟨_ :: es, ⟨rfl, .lower k, p⟩, .tail
    (transforms_append (as := [_]) .refl t) (transforms_of_rule ?_)⟩
  cases l with
  | none => exact .lowerCase _ _ _ _ _ _ hw hf
  | some j => exact .crossCase _ _ _ _ _ _ _ hw (hl j rfl) hf

/-- The label of a long enough upper-case edge can be removed. -/
theorem Generates.unlabel {k : K} {d a : V} {z : G} (h : N.Generates r (some k) d a z)
    (hz : -N.lower k ≤ z) : N.Generates r none d a z := by
  obtain ⟨es, p, t⟩ := h
  exact ⟨es, p, t.tail (transforms_of_rule (.labelRemoval _ _ _ _ hz))⟩

/-- Edges closed under the rules, each up to a shorter edge with the same label and endpoints. -/
private structure Closed (N : STNU V K G) (E : Option K → V → V → G → Prop) : Prop where
  comp {l d e f v w} : E none d e v → E l e f w → (∀ k, l = some k → d ≠ N.tgt k) →
    ∃ w' ≤ v + w, E l d f w'
  lower {l k f w} : E l (N.tgt k) f w → w ≤ 0 → (∀ j, l = some j → N.tgt j ≠ N.tgt k) →
    N.tgt k ≠ f → ∃ w' ≤ N.lower k + w, E l (N.act k) f w'
  unlabel {k d a z} : E (some k) d a z → -N.lower k ≤ z → ∃ z' ≤ z, E none d a z'

private theorem closed_generates : N.Closed (N.Generates .delayed) where
  comp h₁ h₂ hd := ⟨_, le_rfl, h₁.comp h₂ fun _ => hd⟩
  lower h hw hl hf := ⟨_, le_rfl, h.lower hw hl fun _ => hf⟩
  unlabel h hz := ⟨_, le_rfl, h.unlabel hz⟩

/-! ### Paths of ordinary and upper-case edges -/

/-- A path of length at most `w` from `u` to `v` along the edges `E`, with upper-case labels
in `S`. -/
private inductive Path (E : Option K → V → V → G → Prop) (S : Set K) : V → V → G → Prop
  | nil {u w} (h : 0 ≤ w) : Path E S u u w
  | cons {l u v y w w' w''} (h : E l u v w) (hl : ∀ k, l = some k → k ∈ S) (p : Path E S v y w')
      (hw : w + w' ≤ w'') : Path E S u y w''

variable [IsOrderedAddMonoid G] {E : Option K → V → V → G → Prop} {S : Set K}

omit [IsOrderedAddMonoid G] in
private theorem Path.weaken {u v : V} {w w' : G} (p : Path E S u v w) (h : w ≤ w') :
    Path E S u v w' := by
  cases p with
  | nil h₀ => exact .nil (h₀.trans h)
  | cons e hl p hw => exact .cons e hl p (hw.trans h)

private theorem Path.append {u v y : V} {w w' : G} (p : Path E S u v w) (q : Path E S v y w') :
    Path E S u y (w + w') := by
  induction p with
  | nil h => exact q.weaken (le_add_of_nonneg_left h)
  | cons e hl _ hw ih => exact .cons e hl (ih q) (by grind)

omit [IsOrderedAddMonoid G] in
private theorem Path.single {l : Option K} {u v : V} {w : G} (h : E l u v w)
    (hl : ∀ k, l = some k → k ∈ S) : Path E S u v w := .cons h hl (.nil le_rfl) (by simp)

omit [IsOrderedAddMonoid G] in
private theorem Path.mono {E' : Option K → V → V → G → Prop} {S' : Set K}
    (hE : ∀ l u v w, E l u v w → E' l u v w) (hS : S ⊆ S') {u v : V} {w : G}
    (p : Path E S u v w) : Path E' S' u v w := by
  induction p with
  | nil h => exact .nil h
  | cons e hl _ hw ih => exact .cons (hE _ _ _ _ e) (fun k hk => hS (hl k hk)) ih hw

/-- Without semi-reducible negative loops, every loop of generated edges is nonnegative. -/
private theorem Path.nonneg (hN : ¬ N.HasSRNLoop r) {u : V} {w : G}
    (p : Path (N.Generates r) S u u w) : 0 ≤ w := by
  have key : ∀ {u v : V} {w : G}, Path (N.Generates r) S u v w → ∃ es es',
      (edgeGraph V K G).IsWalk N.HasEdge u v es ∧
      Relation.ReflTransGen (N.Transforms r) es es' ∧
      (∀ e ∈ es', ∀ k, e.label ≠ .lower k) ∧ (edgeGraph V K G).walkWeight es ≤ w := by
    intro u v w p
    induction p with
    | nil h => exact ⟨[], [], rfl, .refl, by simp, by simpa⟩
    | @cons l u v y w w' w'' e _ _ hw ih =>
      obtain ⟨es, p, t⟩ := e
      obtain ⟨fs, fs', q, s, hf, hw'⟩ := ih
      have hes : (edgeGraph V K G).walkWeight es = w := by
        have := (isWalk_of_reflTransGen_transforms (P := fun _ => True) (fun _ _ => trivial) t
          (p.mono fun _ _ => trivial)).2.1
        simpa [edgeGraph] using this.symm
      refine ⟨es ++ fs, _ :: fs', p.append q, transforms_append t s, ?_, ?_⟩
      · intro e he k
        rcases List.mem_cons.mp he with rfl | he
        · cases l <;> simp [label]
        · exact hf e he k
      · rw [ArcGraph.walkWeight_append, hes]
        exact (add_le_add_right hw' _).trans hw
  by_contra hw
  obtain ⟨es, es', p, t, hl, hle⟩ := key p
  exact hN ⟨u, es, p, ⟨es', t, hl⟩, hle.trans_lt (not_le.mp hw)⟩

/-- The rules generate an edge of negative length from `u` to `v`. -/
@[expose] def NegEdge (N : STNU V K G) (r : Reaction) (u v : V) : Prop :=
  ∃ l, ∃ w < 0, N.Generates r l u v w

/-- Generated edges of negative length do not form a loop, unless the network has a semi-reducible
negative loop. -/
theorem hasSRNLoop_of_transGen {u : V} (h : Relation.TransGen (N.NegEdge r) u u) :
    N.HasSRNLoop r := by
  have key : ∀ {v}, Relation.TransGen (N.NegEdge r) u v →
      ∃ w < 0, Path (N.Generates r) Set.univ u v w := by
    intro v h
    induction h with
    | single h =>
      obtain ⟨l, w, hw, h⟩ := h
      exact ⟨w, hw, .single h fun k _ => Set.mem_univ k⟩
    | tail _ h ih =>
      obtain ⟨l, w, hw, h⟩ := h
      obtain ⟨w', hw', p⟩ := ih
      exact ⟨w' + w, add_neg hw' hw, p.append (.single h fun k _ => Set.mem_univ k)⟩
  by_contra hN
  obtain ⟨w, hw, p⟩ := key h
  exact hw.not_ge (p.nonneg hN)

/-- **Reduction.** A path of nonpositive length that leaves a contingent time-point, without the
label of its link, gives a path from the activation that is longer by at most the least duration.
The path is reduced with the lower-case edge from the front. -/
private theorem Path.reduce (hE : N.Closed E) (hN : N.WellFormed) {k : K}
    (hloop : ∀ {w}, Path E S (N.tgt k) (N.tgt k) w → 0 ≤ w) (hk : k ∉ S)
    {v : V} {L : G} (p : Path E S (N.tgt k) v L) (hL : L ≤ 0) (hv : N.tgt k ≠ v) :
    Path E S (N.act k) v (N.lower k + L) := by
  have hk' : ∀ {l : Option K}, (∀ j, l = some j → j ∈ S) →
      ∀ j, l = some j → N.tgt k ≠ N.tgt j := fun hl j hj h =>
    hk (hN.tgt_injective h ▸ hl j hj)
  have key : ∀ {u : V} {L : G}, Path E S u v L →
      (u = N.tgt k → L ≤ 0 → Path E S (N.act k) v (N.lower k + L)) ∧
      (∀ l w, E l (N.tgt k) u w → (∀ j, l = some j → j ∈ S) → w + L ≤ 0 →
        Path E S (N.act k) v (N.lower k + (w + L))) := by
    clear p hL
    intro u L p
    have step : ∀ {l u w L}, E l (N.tgt k) u w → (∀ j, l = some j → j ∈ S) → w ≤ 0 →
        N.tgt k ≠ u → Path E S u v L → Path E S (N.act k) v (N.lower k + (w + L)) := by
      intro l u w L h hl hw hu p
      obtain ⟨w', hw', h'⟩ := hE.lower h hw (fun j hj => (hk' hl j hj).symm) hu
      exact .cons h' hl p (by grind)
    induction p with
    | nil h₀ =>
      exact ⟨fun h => absurd h.symm hv, fun l w h hl hw => step h hl (by grind) hv (.nil h₀)⟩
    | @cons l' u u' y w' L₂ L₃ h' hl' p hL ih =>
      have hA : u = N.tgt k → L₃ ≤ 0 → Path E S (N.act k) y (N.lower k + L₃) := by
        rintro rfl hw
        exact ((ih hv step).2 l' w' h' hl' (hL.trans hw)).weaken (by grind)
      refine ⟨hA, fun l w h hl hw => ?_⟩
      rcases le_or_gt w 0 with hw0 | hw0
      · by_cases hu : N.tgt k = u
        · subst hu
          have h0 := hloop (.single h hl)
          exact (hA rfl (by grind)).weaken (by grind)
        · exact step h hl hw0 hu (.cons h' hl' p hL)
      · obtain ⟨w₁, hw₁, h₁⟩ : ∃ w₁ ≤ w, E none (N.tgt k) u w₁ := by
          cases l with
          | none => exact ⟨w, le_rfl, h⟩
          | some j => exact hE.unlabel h (by have := hN.lower_pos j; grind)
        obtain ⟨w₂, hw₂, h₂⟩ := hE.comp h₁ h' (hk' hl')
        exact ((ih hv step).2 l' w₂ h₂ hl' (by grind)).weaken (by grind)
  exact (key p).1 rfl hL

/-! ### Loops of ordinary and lower-case edges -/

/-- A path of generated ordinary edges and of lower-case edges. -/
private inductive LowerPath (N : STNU V K G) : V → V → G → Prop
  | nil (u) : LowerPath N u u 0
  | ordinary {u v y w w'} (h : N.Generates .delayed none u v w) (p : LowerPath N v y w') :
      LowerPath N u y (w + w')
  | lower (k) {y w'} (p : LowerPath N (N.tgt k) y w') : LowerPath N (N.act k) y (N.lower k + w')

omit [IsOrderedAddMonoid G] in
private theorem LowerPath.append {u v y : V} {w w' : G} (p : N.LowerPath u v w)
    (q : N.LowerPath v y w') : N.LowerPath u y (w + w') := by
  induction p with
  | nil => simpa using q
  | ordinary h _ ih => rw [add_assoc]; exact .ordinary h (ih q)
  | lower k _ ih => rw [add_assoc]; exact .lower k (ih q)

/-- A loop of ordinary and lower-case edges is nonnegative: started where the length so far is
least, it would reduce to a negative loop of ordinary edges. -/
private theorem LowerPath.nonneg (hN : N.WellFormed) (hS : ¬ N.HasSRNLoop) {u : V} {w : G}
    (p : N.LowerPath u u w) : 0 ≤ w := by
  have red {k : K} {v : V} {L : G} (p : Path (N.Generates .delayed) ∅ (N.tgt k) v L) (hL : L ≤ 0)
      (hv : N.tgt k ≠ v) := p.reduce closed_generates hN (Path.nonneg hS) (Set.notMem_empty k) hL hv
  have key : ∀ {u v : V} {L : G}, N.LowerPath u v L → ∃ z L₁ L₂, L₁ + L₂ = L ∧ L₁ ≤ 0 ∧
      Path (N.Generates .delayed) ∅ u z L₁ ∧ ∀ t b, b + L₂ ≤ 0 →
        Path (N.Generates .delayed) ∅ v t b →
        Path (N.Generates .delayed) ∅ z t (b + L₂) := by
    intro u v L p
    induction p with
    | nil u => exact ⟨u, 0, 0, by simp, le_rfl, .nil le_rfl, fun t b _ q => by simpa using q⟩
    | @ordinary u v y w w' h _ ih =>
      obtain ⟨z, L₁, L₂, rfl, h₁, p₁, p₂⟩ := ih
      have e : Path (N.Generates .delayed) ∅ u v w := .single h (by simp)
      rcases le_or_gt (w + L₁) 0 with hw | hw
      · exact ⟨z, w + L₁, L₂, by grind, hw, e.append p₁, p₂⟩
      · refine ⟨u, 0, w + (L₁ + L₂), by simp, le_rfl, .nil le_rfl, fun t b hb q => ?_⟩
        exact (e.append (p₁.append (p₂ t b (by grind) q))).weaken (by grind)
    | @lower k y w' _ ih =>
      obtain ⟨z, L₁, L₂, rfl, h₁, p₁, p₂⟩ := ih
      have hx := hN.lower_pos k
      rcases le_or_gt (N.lower k + L₁) 0 with hw | hw
      · refine ⟨z, N.lower k + L₁, L₂, by grind, hw, red p₁ h₁ ?_, p₂⟩
        rintro rfl
        have := p₁.nonneg hS
        grind
      · refine ⟨N.act k, 0, N.lower k + (L₁ + L₂), by simp, le_rfl, .nil le_rfl,
          fun t b hb q => ?_⟩
        have p₃ := p₁.append (p₂ t b (by grind) q)
        refine (red p₃ (by grind) ?_).weaken (by grind)
        rintro rfl
        have := p₃.nonneg hS
        grind
  by_contra hw
  obtain ⟨z, L₁, L₂, rfl, _, p₁, p₂⟩ := key p
  exact hw ((p₂ z L₁ (not_le.mp hw).le p₁).nonneg hS)

/-! ### Rounds of edge generation -/

section Rounds

variable [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- The least of finitely many lengths is one of them, or there is none. -/
private theorem inf_eq_top_or {ι : Type*} [Fintype ι] (f : ι → WithTop G) :
    Finset.univ.inf f = ⊤ ∨ ∃ i, Finset.univ.inf f = f i := by
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf _ h f
    exact .inr ⟨i, hi⟩

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- An infimum over the indices with a property is attained at one of them, unless it is `⊤`. -/
theorem exists_of_inf_ite_eq {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    {g : ι → WithTop G} {w : G} (hg : (Finset.univ.inf fun i => if p i then g i else ⊤) = w) :
    ∃ i, p i ∧ g i = w := by
  rcases inf_eq_top_or fun i => if p i then g i else ⊤ with h | ⟨i, h⟩
  · rw [h] at hg; exact absurd hg WithTop.top_ne_coe
  · rw [h] at hg
    by_cases hi : p i
    · exact ⟨i, hi, by simpa [hi] using hg⟩
    · simp [hi] at hg

/-- One round of edge generation, keeping the shortest edge for each label and endpoints. The label
`none` is ordinary and `some k` is upper-case. -/
@[expose] def round (N : STNU V K G) (T : Option K × V × V → WithTop G) :
    Option K × V × V → WithTop G
  | (l, d, f) =>
    min (T (l, d, f)) <| min
      (Finset.univ.inf fun e =>
        if ∀ k, l = some k → d ≠ N.tgt k then T (none, d, e) + T (l, e, f) else ⊤) <| min
      (Finset.univ.inf fun k =>
        if N.act k = d ∧ T (l, N.tgt k, f) ≤ 0 ∧ (∀ j, l = some j → N.tgt j ≠ N.tgt k) ∧
          N.tgt k ≠ f then N.lower k + T (l, N.tgt k, f) else ⊤)
      (Finset.univ.inf fun k =>
        if l = none ∧ ((-N.lower k : G) : WithTop G) ≤ T (some k, d, f) then T (some k, d, f)
        else ⊤)

/-- The shortest edges after `n` rounds, by label and endpoints. Lower-case edges are left out: they
are never generated. -/
@[expose] def table (N : STNU V K G) : ℕ → Option K × V × V → WithTop G
  | 0 => fun
    | (none, i, j) => N.req i j
    | (some k, i, j) => if i = N.tgt k ∧ j = N.act k then ((-N.upper k : G) : WithTop G) else ⊤
  | n + 1 => N.round (N.table n)

/-- The shortest edge between two time-points in a table, whatever its label. -/
@[expose] def shortest (T : Option K × V × V → WithTop G) (u v : V) : WithTop G :=
  Finset.univ.inf fun l => T (l, u, v)

omit [IsOrderedAddMonoid G] in
private theorem round_le (T : Option K × V × V → WithTop G) (s) : N.round T s ≤ T s :=
  min_le_left _ _

omit [IsOrderedAddMonoid G] in
private theorem table_antitone : Antitone (N.table) :=
  antitone_nat_of_succ_le fun _ => round_le _

omit [IsOrderedAddMonoid G] in
private theorem round_comp_le (T : Option K × V × V → WithTop G) {l : Option K} {d f : V}
    (hd : ∀ k, l = some k → d ≠ N.tgt k) (e : V) :
    N.round T (l, d, f) ≤ T (none, d, e) + T (l, e, f) := by
  refine (min_le_right _ _).trans ((min_le_left _ _).trans
    ((Finset.inf_le (Finset.mem_univ e)).trans ?_))
  rw [ite_eq_left hd]

omit [IsOrderedAddMonoid G] in
private theorem round_lower_le (T : Option K × V × V → WithTop G) {l : Option K} {k : K} {f : V}
    (hw : T (l, N.tgt k, f) ≤ 0) (hl : ∀ j, l = some j → N.tgt j ≠ N.tgt k) (hf : N.tgt k ≠ f) :
    N.round T (l, N.act k, f) ≤ N.lower k + T (l, N.tgt k, f) := by
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    ((Finset.inf_le (Finset.mem_univ k)).trans ?_)))
  rw [ite_eq_left ⟨rfl, hw, hl, hf⟩]

omit [IsOrderedAddMonoid G] in
private theorem round_unlabel_le (T : Option K × V × V → WithTop G) {k : K} {d f : V}
    (hz : ((-N.lower k : G) : WithTop G) ≤ T (some k, d, f)) :
    N.round T (none, d, f) ≤ T (some k, d, f) := by
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((Finset.inf_le (Finset.mem_univ k)).trans ?_)))
  rw [ite_eq_left ⟨rfl, hz⟩]

omit [IsOrderedAddMonoid G] in
/-- Every edge of a round is an old one or comes from a rule. -/
private theorem round_cases {T : Option K × V × V → WithTop G} {l : Option K} {d f : V} {w : G}
    (h : N.round T (l, d, f) = w) :
    T (l, d, f) = w ∨
    (∃ e, (∀ k, l = some k → d ≠ N.tgt k) ∧ T (none, d, e) + T (l, e, f) = w) ∨
    (∃ k, N.act k = d ∧ T (l, N.tgt k, f) ≤ 0 ∧ (∀ j, l = some j → N.tgt j ≠ N.tgt k) ∧
      N.tgt k ≠ f ∧ N.lower k + T (l, N.tgt k, f) = w) ∨
    ∃ k, l = none ∧ ((-N.lower k : G) : WithTop G) ≤ T (some k, d, f) ∧ T (some k, d, f) = w := by
  simp only [round] at h
  rcases min_choice (T (l, d, f)) _ with h' | h' <;> rw [h'] at h
  · exact .inl h
  rcases min_choice (Finset.univ.inf fun e => if ∀ k, l = some k → d ≠ N.tgt k then
    T (none, d, e) + T (l, e, f) else ⊤) _ with h' | h' <;> rw [h'] at h
  · obtain ⟨e, h₁, h₂⟩ := exists_of_inf_ite_eq h
    exact .inr (.inl ⟨e, h₁, h₂⟩)
  rcases min_choice (Finset.univ.inf fun k => if N.act k = d ∧ T (l, N.tgt k, f) ≤ 0 ∧
    (∀ j, l = some j → N.tgt j ≠ N.tgt k) ∧ N.tgt k ≠ f then N.lower k + T (l, N.tgt k, f)
    else ⊤) _ with h' | h' <;> rw [h'] at h
  · obtain ⟨k, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := exists_of_inf_ite_eq h
    exact .inr (.inr (.inl ⟨k, h₁, h₂, h₃, h₄, h₅⟩))
  · obtain ⟨k, ⟨h₁, h₂⟩, h₃⟩ := exists_of_inf_ite_eq h
    exact .inr (.inr (.inr ⟨k, h₁, h₂, h₃⟩))

omit [IsOrderedAddMonoid G] in
private theorem generates_of_table : ∀ n {l : Option K} {u v : V} {w : G},
    N.table n (l, u, v) = w → N.Generates .delayed l u v w
  | 0, none, u, v, w, h => .requirement h
  | 0, some k, u, v, w, h => by
    simp only [table] at h
    split at h
    · rename_i h'
      obtain ⟨rfl, rfl⟩ := h'
      obtain rfl := WithTop.coe_injective h
      exact .upper k
    · exact absurd h WithTop.top_ne_coe
  | n + 1, l, u, v, w, h => by
    have ih := @generates_of_table n
    rcases round_cases h with h | ⟨e, hd, h⟩ | ⟨k, rfl, h0, hl, hf, h⟩ | ⟨k, rfl, hz, h⟩
    · exact ih h
    · obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.mp h
      exact (ih ha.symm).comp (ih hb.symm) fun _ => hd
    · obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.mp h
      obtain rfl := WithTop.coe_injective ha
      rw [← hb] at h0
      exact (ih hb.symm).lower (WithTop.coe_le_coe.mp h0) hl fun _ => hf
    · rw [h] at hz
      exact (ih h).unlabel (by exact_mod_cast hz)

/-- The edge `s` of length `w` was generated from the edge `s'` of length `w'`. -/
private def Descends (N : STNU V K G) (s : Option K × V × V) (w : G) (s' : Option K × V × V)
    (w' : G) : Prop :=
  ∃ a b, N.LowerPath s.2.1 s'.2.1 a ∧
    Path (N.Generates .delayed) Set.univ s'.2.2 s.2.2 b ∧ a + w' + b = w

omit [IsOrderedAddMonoid G] in
/-- An edge that got shorter in one round has a parent that got shorter in the round before. -/
private theorem exists_descends {n : ℕ} {s : Option K × V × V} {w : G}
    (hw : N.table (n + 2) s = w) (hlt : N.table (n + 2) s < N.table (n + 1) s) :
    ∃ s', ∃ w' : G, N.table (n + 1) s' = w' ∧ N.table (n + 1) s' < N.table n s' ∧
      N.Descends s w s' w' := by
  obtain ⟨l, d, f⟩ := s
  have anti : ∀ s, N.table (n + 1) s ≤ N.table n s := fun s => round_le _ s
  by_contra hcon
  push Not at hcon
  have same : ∀ s', ∀ w' : G, N.table (n + 1) s' = w' → N.Descends (l, d, f) w s' w' →
      N.table n s' = w' := fun s' w' h h' =>
    ((anti s').antisymm (not_lt.mp fun hl => hcon s' w' h hl h')).symm.trans h
  refine hlt.not_ge (hw ▸ ?_)
  rcases round_cases hw with h | ⟨e, hd, h⟩ | ⟨k, rfl, h0, hl, hf, h⟩ | ⟨k, rfl, hz, h⟩
  · exact h.le
  · obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.mp h
    have ga := generates_of_table _ ha.symm
    have gb := generates_of_table _ hb.symm
    have h₁ := same _ a ha.symm ⟨0, b, .nil _, .single gb fun k _ => Set.mem_univ k, by simp⟩
    have h₂ := same _ b hb.symm ⟨a + 0, 0, .ordinary ga (.nil _), .nil le_rfl, by simp⟩
    exact (round_comp_le _ hd e).trans (by rw [h₁, h₂]; rfl)
  · obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.mp h
    obtain rfl := WithTop.coe_injective ha
    have h₂ := same _ b hb.symm ⟨N.lower k + 0, 0, .lower k (.nil _), .nil le_rfl, by simp⟩
    exact (round_lower_le _ (by rw [h₂, hb]; exact h0) hl hf).trans (by rw [h₂]; rfl)
  · have h₂ := same _ w h ⟨0, 0, .nil _, .nil le_rfl, by simp⟩
    exact (round_unlabel_le _ (by rw [h₂, ← h]; exact hz)).trans h₂.le

/-- **Edge generation ends** (after [Hunsberger2016][Hunsberger2016], Theorem 7, p. 123): without
semi-reducible negative loops, nothing changes after as many rounds as there are entries in the
table. For `N` time-points and `K` links that is `(K + 1) * N ^ 2`. The source has
`N ^ 2 + N * K + K`, which is at most that when `N ≥ 2`. The entries here include upper-case edges
that end elsewhere than at the activation of their link, and there are never any of those. -/
theorem table_succ_eq (hN : N.WellFormed) (hS : ¬ N.HasSRNLoop) :
    N.table (Fintype.card (Option K × V × V) + 1) =
      N.table (Fintype.card (Option K × V × V)) := by
  have chain : ∀ n s, ∀ w : G, N.table (n + 1) s = w → N.table (n + 1) s < N.table n s →
      ∃ (f : ℕ → Option K × V × V) (g : ℕ → G), f n = s ∧ g n = w ∧
        (∀ j ≤ n, N.table (j + 1) (f j) = g j ∧ N.table (j + 1) (f j) < N.table j (f j)) ∧
        ∀ i ≤ n, ∀ j ≤ i, N.Descends (f i) (g i) (f j) (g j) := by
    intro n
    have refl : ∀ s w, N.Descends s w s w := fun s w =>
      ⟨0, 0, .nil _, .nil le_rfl, by simp⟩
    induction n with
    | zero =>
      intro s w h hlt
      refine ⟨fun _ => s, fun _ => w, rfl, rfl, ?_, fun _ _ _ _ => refl _ _⟩
      intro j hj
      obtain rfl := Nat.le_zero.mp hj
      exact ⟨h, hlt⟩
    | succ n ih =>
      intro s w h hlt
      obtain ⟨s', w', h', hlt', a, b, pa, pb, hab⟩ := exists_descends h hlt
      obtain ⟨f, g, rfl, rfl, hf, hd⟩ := ih s' w' h' hlt'
      refine ⟨Function.update f (n + 1) s, Function.update g (n + 1) w, by simp, by simp, ?_, ?_⟩
      · intro j hj
        rcases hj.lt_or_eq with hj | rfl
        · simpa [hj.ne] using hf j (by omega)
        · simpa using ⟨h, hlt⟩
      · intro i hi j hj
        rcases hi.lt_or_eq with hi | rfl
        · simpa [hi.ne, (hj.trans_lt hi).ne] using hd i (by omega) j hj
        · rcases hj.lt_or_eq with hj | rfl
          · obtain ⟨a', b', pa', pb', hab'⟩ := hd n le_rfl j (by omega)
            simp only [Function.update_self, Function.update_of_ne hj.ne]
            exact ⟨a + a', b' + b, pa.append pa', pb'.append pb, by grind⟩
          · exact refl _ _
  refine funext fun s => ?_
  by_contra hne
  have hlt := (round_le (N := N) _ s).lt_of_ne hne
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
  obtain ⟨f, g, -, -, hf, hd⟩ := chain _ s w hw.symm hlt
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card (Option K × V × V) + 1) => f i) (by simp)
  wlog h : j < i generalizing i j
  · exact this j i hij.symm hfij.symm (lt_of_le_of_ne (not_lt.mp h) hij)
  obtain ⟨a, b, pa, pb, hab⟩ := hd i (by omega) j (by omega)
  rw [hfij] at pa pb
  have ha := pa.nonneg hN hS
  have hb := pb.nonneg hS
  have h₁ := hf i (by omega)
  have h₂ := hf j (by omega)
  have : (g i : WithTop G) < g j := by
    rw [← h₁.1, ← h₂.1, ← hfij]
    exact h₁.2.trans_le (table_antitone (by omega) _)
  have := WithTop.coe_lt_coe.mp this
  grind

/-- Without semi-reducible negative loops, the shortest edges after any number of rounds have no
negative closed walk. -/
theorem walkWeight_shortest_nonneg (hS : ¬ N.HasSRNLoop) (n : ℕ) {u : V}
    {arcs : List {e : V × V // shortest (N.table n) e.1 e.2 ≠ ⊤}}
    (h : (distanceGraph (shortest (N.table n))).IsWalk (fun _ => True) u u arcs) :
    0 ≤ (distanceGraph (shortest (N.table n))).walkWeight arcs := by
  have key : ∀ arcs u v, (distanceGraph (shortest (N.table n))).IsWalk (fun _ => True) u v arcs →
      Path (N.Generates .delayed) Set.univ u v
        ((distanceGraph (shortest (N.table n))).walkWeight arcs) := by
    intro arcs
    induction arcs with
    | nil => rintro u v rfl; exact .nil le_rfl
    | cons e arcs ih =>
      rintro _ v ⟨rfl, -, h⟩
      obtain ⟨⟨i, j⟩, he⟩ := e
      obtain h' | ⟨l, hl⟩ := inf_eq_top_or fun l => N.table n (l, i, j)
      · exact absurd h' he
      · refine .cons (l := l) (generates_of_table n ?_) (fun _ _ => Set.mem_univ _)
          (ih _ _ h) le_rfl
        exact hl.symm.trans (WithTop.coe_untop _ he).symm
  exact (key _ _ _ h).nonneg hS

end Rounds

/-! ### Shortest paths -/

/-- Without negative loops, there is a shortest path wherever there is a path. The matrix of the
shortest edges, over all labels allowed, reduces this to `ShortestPaths.exists_nodup_walk`. -/
private theorem Path.exists_isLeast [Finite V] [Finite K] {T : Option K × V × V → WithTop G}
    {S : Set K} (hloop : ∀ u w, Path (fun l u v (w : G) => T (l, u, v) = w) S u u w → 0 ≤ w)
    {u v : V} {w : G} (p : Path (fun l u v (w : G) => T (l, u, v) = w) S u v w) :
    ∃ w, IsLeast {w | Path (fun l u v (w : G) => T (l, u, v) = w) S u v w} w := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite K
  let L : Finset (Option K) := Finset.univ.filter fun l => ∀ k, l = some k → k ∈ S
  let W : Matrix V V (MinTropical (WithTop G)) := fun u v =>
    .trop (L.inf fun l => T (l, u, v))
  have toPath : ∀ (l : List V) (u : V) (c : G), walkWeight W u l = .trop (c : WithTop G) →
      Path (fun l u v (w : G) => T (l, u, v) = w) S u (l.getLastD u) c := by
    intro l
    induction l with
    | nil =>
      intro u c h
      have : (0 : WithTop G) = c := congrArg MinTropical.untrop h
      exact .nil (by exact_mod_cast this.le)
    | cons x l ih =>
      intro u c h
      rw [walkWeight_cons] at h
      have h' : L.inf (fun l => T (l, u, x)) + (walkWeight W x l).untrop = c :=
        congrArg MinTropical.untrop h
      obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp h'
      obtain ⟨m, hm, hle⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top a)).mp ha.ge
      obtain ⟨a', ha'⟩ := WithTop.ne_top_iff_exists.mp (hle.trans_lt (WithTop.coe_lt_top a)).ne
      have hle' : a' ≤ a := by rw [← ha'] at hle; exact_mod_cast hle
      rw [List.getLastD_cons]
      exact .cons ha'.symm (by simpa [L] using hm) (ih x b (congrArg MinTropical.trop hb.symm))
        (by grind)
  have ofPath : ∀ {u v w}, Path (fun l u v (w : G) => T (l, u, v) = w) S u v w →
      ∃ l : List V, l.getLastD u = v ∧ (walkWeight W u l).untrop ≤ (w : WithTop G) := by
    intro u v w p
    induction p with
    | nil h => exact ⟨[], rfl, WithTop.coe_le_coe.mpr h⟩
    | @cons l u x _ a _ _ e hl _ hw ih =>
      obtain ⟨m, hm, hle⟩ := ih
      refine ⟨x :: m, by rwa [List.getLastD_cons], ?_⟩
      have h : L.inf (fun l => T (l, u, x)) ≤ a :=
        (Finset.inf_le (by simpa [L] using hl)).trans e.le
      rw [walkWeight_cons]
      exact (add_le_add h hle).trans (by exact_mod_cast hw)
  have hW : NoNegCycle W := fun i l hl => by
    change (0 : WithTop G) ≤ (walkWeight W i l).untrop
    cases h : (walkWeight W i l).untrop with
    | top => exact le_top
    | coe c =>
      exact_mod_cast hloop i c (hl ▸ toPath l i c (congrArg MinTropical.trop h) :)
  have best : ∀ {w}, Path (fun l u v (w : G) => T (l, u, v) = w) S u v w → ∃ l ∈ simpleWalks u v,
      (walkWeight W u l).untrop ≤ (w : WithTop G) := by
    intro w p
    obtain ⟨l, hl, hw⟩ := ofPath p
    obtain ⟨l', hn, hl', hw'⟩ := exists_nodup_walk hW u l
    exact ⟨l', mem_simpleWalks.mpr ⟨hn, hl'.trans hl⟩, (MinTropical.untrop_le_iff.mpr hw').trans hw⟩
  obtain ⟨l₁, h₁, h₁'⟩ := best p
  obtain ⟨l, hl, hmin⟩ := (simpleWalks u v).exists_min_image
    (fun l => (walkWeight W u l).untrop) ⟨l₁, h₁⟩
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
    (((hmin _ h₁).trans h₁').trans_lt (WithTop.coe_lt_top w)).ne
  refine ⟨m, ?_, fun c q => ?_⟩
  · exact (mem_simpleWalks.mp hl).2 ▸ toPath l u m (congrArg MinTropical.trop hm.symm)
  · obtain ⟨l₂, h₂, h₂'⟩ := best q
    exact WithTop.coe_le_coe.mp (hm.le.trans ((hmin _ h₂).trans h₂'))

/-! ### The interface for executing a network -/

/-- Bounds derived from a network, for executing it. `B S u v w` says that `v` must come at
most `w` after `u` as long as the links in `S` may still take their greatest duration. -/
structure IsDerivedBound (N : STNU V K G) (B : Set K → V → V → G → Prop) : Prop where
  refl (S : Set K) (u : V) : B S u u 0
  weaken {S u v w w'} : B S u v w → w ≤ w' → B S u v w'
  mono {S S' u v w} : S ⊆ S' → B S u v w → B S' u v w
  trans {S u v y w w'} : B S u v w → B S v y w' → B S u y (w + w')
  nonneg {S u w} : B S u u w → 0 ≤ w
  requirement (S : Set K) {i j : V} {w : G} : N.req i j = w → B S i j w
  upper {S k} : k ∈ S → B S (N.tgt k) (N.act k) (-N.upper k)
  reduce {S k v w} : B S (N.tgt k) v w → k ∉ S → w ≤ 0 → N.tgt k ≠ v →
    B S (N.act k) v (N.lower k + w)
  exists_isLeast {S u v w} : B S u v w → ∃ w, IsLeast {w | B S u v w} w

/-- If a round changes nothing and the shortest edges have no negative closed walk, then the network
has derived bounds: the lengths of paths in the table. -/
theorem exists_isDerivedBound_of_table_succ_eq [Fintype V] [Fintype K] [DecidableEq V]
    [DecidableEq K] (hN : N.WellFormed) {n : ℕ} (hn : N.table (n + 1) = N.table n)
    (hloop : ∀ u arcs, (distanceGraph (shortest (N.table n))).IsWalk (fun _ => True) u u arcs →
      0 ≤ (distanceGraph (shortest (N.table n))).walkWeight arcs) :
    ∃ B, N.IsDerivedBound B := by
  set E : Option K → V → V → G → Prop := fun l u v w => N.table n (l, u, v) = w with hE
  have le_table : ∀ s, N.table n s ≤ N.table 0 s := table_antitone (Nat.zero_le n)
  have fix : ∀ s, N.round (N.table n) s = N.table n s := fun s => congrFun hn s
  have dom : ∀ {l u v} {w : G}, N.table n (l, u, v) ≤ w → ∃ w' ≤ w, E l u v w' := by
    intro l u v w h
    obtain ⟨w', hw'⟩ := WithTop.ne_top_iff_exists.mp (h.trans_lt (WithTop.coe_lt_top w)).ne
    exact ⟨w', by rw [← hw'] at h; exact_mod_cast h, hw'.symm⟩
  have closed : N.Closed E :=
    { comp := fun {l d e f v w} h₁ h₂ hd => dom <| by
        rw [← fix]
        exact (round_comp_le _ hd e).trans (by rw [h₁, h₂]; rfl)
      lower := fun {l k f w} h hw hl hf => dom <| by
        rw [← fix]
        exact (round_lower_le _ (by rw [h]; exact_mod_cast hw) hl hf).trans (by rw [h]; rfl)
      unlabel := fun {k d a z} h hz => dom <| by
        rw [← fix]
        exact (round_unlabel_le _ (by rw [h]; exact_mod_cast hz)).trans h.le }
  have walk : ∀ {S u v w}, Path E S u v w → ∃ arcs,
      (distanceGraph (shortest (N.table n))).IsWalk (fun _ => True) u v arcs ∧
        (distanceGraph (shortest (N.table n))).walkWeight arcs ≤ w := by
    intro S u v w p
    induction p with
    | nil h => exact ⟨[], rfl, by simpa⟩
    | @cons l u v y w w' w'' e _ _ hw ih =>
      obtain ⟨arcs, h, h'⟩ := ih
      have hle : shortest (N.table n) u v ≤ w := (Finset.inf_le (Finset.mem_univ l)).trans e.le
      have hne := (hle.trans_lt (WithTop.coe_lt_top w)).ne
      refine ⟨⟨(u, v), hne⟩ :: arcs, ⟨rfl, trivial, h⟩, ?_⟩
      rw [ArcGraph.walkWeight_cons]
      exact (add_le_add ((WithTop.untop_le_iff hne).mpr hle) h').trans hw
  have loop : ∀ {S u w}, Path E S u u w → 0 ≤ w := fun p =>
    let ⟨arcs, h, h'⟩ := walk p
    (hloop _ arcs h).trans h'
  refine ⟨Path E, ?_⟩
  exact
    { refl := fun S u => .nil le_rfl
      weaken := Path.weaken
      mono := fun h p => p.mono (fun _ _ _ _ h => h) h
      trans := Path.append
      nonneg := loop
      requirement := fun S i j w h => by
        obtain ⟨w', hw', e⟩ := dom ((le_table (none, i, j)).trans h.le)
        exact (Path.single e (by simp)).weaken hw'
      upper := fun {S k} hk => by
        obtain ⟨w', hw', e⟩ := dom (w := -N.upper k)
          ((le_table (some k, N.tgt k, N.act k)).trans (by simp [table]))
        exact (Path.single e (by simpa using hk)).weaken hw'
      reduce := fun p hk hw hv => p.reduce closed hN loop hk hw hv
      exists_isLeast := Path.exists_isLeast fun _ _ => loop }

/-- A network without semi-reducible negative loops has derived bounds. -/
theorem exists_isDerivedBound [Finite V] (hN : N.WellFormed) (hS : ¬ N.HasSRNLoop) :
    ∃ B, N.IsDerivedBound B := by
  classical
  have := Finite.of_injective N.tgt hN.tgt_injective
  have := Fintype.ofFinite V
  have := Fintype.ofFinite K
  exact exists_isDerivedBound_of_table_succ_eq hN (table_succ_eq hN hS)
    fun _ _ => walkWeight_shortest_nonneg hS _

end Cslib.Algorithms.TemporalNetworks.STNU
