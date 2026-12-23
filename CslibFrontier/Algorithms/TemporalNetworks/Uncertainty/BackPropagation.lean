/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Store
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.EdgeGeneration
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.InstantaneousReaction
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.SearchCertificate
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Soundness
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.MinMax
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Morris's back-propagation algorithm for dynamic controllability

Morris's algorithm decides whether a simple temporal network with uncertainty has a semi-reducible
negative loop, for an agent that reacts instantaneously. From every time-point `x` that a negative
edge enters it searches backwards, the nearest time-point first. A time-point at a nonnegative
distance gives a new ordinary edge into `x`. At a negative distance the search goes on, but first
the time-point is itself searched from. If a time-point is reached at a negative distance while its
own search is under way, the network has a semi-reducible negative loop.

`STNU.backPropagate` is this algorithm, for a network with numbered time-points and links. The
program of `Checker` answers the same question, by `STNU.isControllable_slacken_iff`, with rounds of
edge generation on a slackened network. It also covers delayed reaction, while this one is a
published algorithm.

## Main definitions

* `STNU.backPropagate`: the program.

## Main results

* `STNU.backPropagate_iff_not_hasSRNLoop`: it answers `true` exactly when the network has no
  semi-reducible negative loop.
* `STNU.backPropagate_iff`: on a well-formed network, it answers `true` exactly when the network is
  dynamically controllable with instantaneous reaction.
* `STNU.backPropagate_iff_of_dense`: the same when least durations may be `0`, in dense time.
* `STNU.backPropagate_iff_isCausallyControllable`: in any time domain, when least durations may
  be `0`, it answers `true` exactly when the network is causally controllable.

## Proof

When the program fails, the time-points under way are joined by generated edges of negative length,
which close a loop. When it succeeds, a time-point is finished before any search goes on through it,
and the edges into a finished time-point do not change. So every search is a nearest-first search of
a graph that is fixed where it matters, and the distances are a `STNU.SearchCertificate`.

## Relation to the source

The program is that of [Morris2014][Morris2014], Figure 1, and the theorems on strategies are his
Theorem 3. Morris credits the key ideas to Nicola Muscettola.
The program and the theorem differ from the source as follows.

* Morris assumes that the network is in normal form: a link is first split into a fixed part and a
  link of least duration `0` ([Morris2006][Morris2006], Section 3.1). The program takes the network
  as it is, and a lower-case edge has the least duration of its link as its length. The theorems
  here do not use the normal form.
* Morris also splits time-points, so that the negative edges into one are either all ordinary or one
  upper-case edge, and notes that an implementation can behave as if this were done. Here a
  time-point has one search for each upper-case edge into it and one for its negative ordinary
  edges.
* A search starts from the negative edges only, while Figure 1 as printed puts every edge into `x`
  in the queue. The nonnegative ordinary ones would only be saved again, or replaced by a shorter
  one. A lower-case edge into `x` could be saved as an ordinary edge, which no rule allows, since
  the lower-case rule needs a negative edge after it. This can make the answer `false` for a
  network that is dynamically controllable, such as the example `after` below.
* Of two ordinary edges with the same endpoints only the shorter is kept.
* Morris calls the procedure on time-points that a negative edge enters. On others it adds no edge
  when greatest durations are positive, so the program does not distinguish them.
* The graph has no ordinary edges for the bounds of a contingent link.
* The nearest time-point is found by looking at all of them, not with a heap. There is no claim
  about the running time, which is cubic in the source.
* Times lie in a linearly ordered commutative group. The first theorem needs only that least
  durations are nonnegative, which is necessary, as an example shows, and that distinct links have
  distinct contingent time-points.
* Morris allows least durations of `0`, and in normal form all of them are.
  `STNU.backPropagate_iff_of_dense` covers this for dense time. In discrete time it can fail, as the
  example `overlap` shows. There the theorem is for positive least durations
  (`STNU.backPropagate_iff`) or for strategies that order the events of one instant
  (`STNU.backPropagate_iff_isCausallyControllable`): see `InstantaneousReaction`.

## References

* [Morris, *Dynamic Controllability and Dispatchability Relationships*][Morris2014], Section 4.
* [Morris, *A Structural Characterization of Temporal Dynamic Controllability*][Morris2006],
  Section 3.1, on the normal form.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {n m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]

/-! ### The program -/

/-- The ordinary edges found so far, and the time-points that are finished. -/
private structure Search (n : ℕ) (G : Type*) where
  edges : Vector (WithTop G) (n * n)
  done : Vector Bool n

namespace Search

omit [AddCommGroup G]

/-- The ordinary edge from `u` to `x`. -/
private def edge (s : Search n G) (u x : Fin n) : WithTop G := fetch finProdFinEquiv s.edges (u, x)

/-- Keep the shorter of the ordinary edge from `u` to `x` and one of length `w`. -/
private def tighten (s : Search n G) (u x : Fin n) (w : G) : Search n G :=
  { s with edges := s.edges.set (finProdFinEquiv (u, x)) (min (s.edge u x) w) }

/-- Mark `x` as finished. -/
private def finish (s : Search n G) (x : Fin n) : Search n G := { s with done := s.done.set x true }

private theorem edge_tighten (s : Search n G) (u x : Fin n) (w : G) (v y : Fin n) :
    (s.tighten u x w).edge v y = if v = u ∧ y = x then min (s.edge u x) ↑w else s.edge v y := by
  simp only [edge, tighten, fetch_set, Function.update_apply, Prod.mk.injEq]

omit [LinearOrder G] in
private theorem done_finish (s : Search n G) (x y : Fin n) :
    (s.finish x).done[y] = if y = x then true else s.done[y] := by
  simp only [finish, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj, eq_comm]

end Search

/-- The distances to `x` at the start of a search: over the upper-case edge of the link `start` or,
if there is none, over the negative ordinary edges into `x`. -/
private def seed (N : STNU (Fin n) (Fin m) G) (s : Search n G) (x : Fin n) :
    Option (Fin m) → Vector (WithTop G) n
  | none => .ofFn fun u => if s.edge u x < 0 then s.edge u x else ⊤
  | some k => .ofFn fun u => if N.tgt k = u then ((-N.upper k : G) : WithTop G) else ⊤

/-- The distances after going backwards from `u`, at distance `d`, over the ordinary edges that are
not negative and over the lower-case edges, except that of the link `start`. -/
private def extend (N : STNU (Fin n) (Fin m) G) (s : Search n G) (start : Option (Fin m))
    (u : Fin n) (d : G) (dist : Vector (WithTop G) n) : Vector (WithTop G) n :=
  .ofFn fun v => min dist[v] <| min (if 0 ≤ s.edge v u then d + s.edge v u else ⊤) <|
    Finset.univ.inf fun j =>
      if N.act j = v ∧ N.tgt j = u ∧ start ≠ some j then (d : WithTop G) + N.lower j else ⊤

private theorem getElem_extend {N : STNU (Fin n) (Fin m) G} {s : Search n G}
    {start : Option (Fin m)} {u v : Fin n} {d : G} {dist : Vector (WithTop G) n} :
    (extend N s start u d dist)[v] =
      min dist[v] (min (if 0 ≤ s.edge v u then (d : WithTop G) + s.edge v u else ⊤)
        (Finset.univ.inf fun j => if N.act j = v ∧ N.tgt j = u ∧ start ≠ some j then
          (d : WithTop G) + N.lower j else ⊤)) := by
  simp [extend]

/-- Take time-points off the queue, the nearest first. One at a nonnegative distance gives an
ordinary edge into `x`. Any other is visited, and then the search goes on through it. The number
bounds the length of the queue, so the search does not stop early. -/
private def drain (N : STNU (Fin n) (Fin m) G) (visit : Search n G → Fin n → Option (Search n G))
    (x : Fin n) (start : Option (Fin m)) :
    ℕ → Search n G → Vector (WithTop G) n → List (Fin n) → Option (Search n G)
  | 0, s, _, _ => some s
  | c + 1, s, dist, queue =>
    match queue.argmin (dist[·]) with
    | none => some s
    | some u =>
      match dist[u] with
      | ⊤ => some s
      | (d : G) =>
        if 0 ≤ d then drain N visit x start c (s.tighten u x d) dist (queue.erase u)
        else (visit s u).bind fun s =>
          drain N visit x start c s (extend N s start u d dist) (queue.erase u)

/-- Back-propagation from `x`: a search from each upper-case edge into `x` and one from the negative
ordinary edges. It fails if it is already under way, that is, if `x` is in `path`. The
number is `n + 1` less the length of `path`, which has no repetitions, so it does not run out. -/
private def visit (N : STNU (Fin n) (Fin m) G) :
    ℕ → List (Fin n) → Search n G → Fin n → Option (Search n G)
  | 0, _, _, _ => none
  | c + 1, path, s, x =>
    if x ∈ path then none
    else if s.done[x] then some s
    else
      ((((List.finRange m).filter (N.act · = x)).map some ++ [none]).foldlM (init := s)
        fun s start => drain N (visit N c (x :: path)) x start n s (seed N s x start)
          (List.finRange n)).map fun s : Search n G => s.finish x

/-- **Morris's algorithm.** It answers `true` exactly when the network has no semi-reducible
negative loop, for instantaneous reaction, provided that least durations are nonnegative and
distinct links have distinct contingent time-points (`backPropagate_iff_not_hasSRNLoop`). -/
def backPropagate (N : STNU (Fin n) (Fin m) G) : Bool :=
  ((List.finRange n).foldlM (init := (⟨store finProdFinEquiv fun p => N.req p.1 p.2,
      .replicate n false⟩ : Search n G)) (visit N (n + 1) [])).isSome

/-! ### A failure gives a loop -/

variable [IsOrderedAddMonoid G] {N : STNU (Fin n) (Fin m) G}

/-- Every ordinary edge found is generated by the rules. -/
private def Sound (N : STNU (Fin n) (Fin m) G) (s : Search n G) : Prop :=
  ∀ u x, ∀ w : G, s.edge u x = w → N.Generates .instantaneous none u x w

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
/-- A fold that can fail: `F` holds if it does, and otherwise the invariant `J` is preserved, the
state changes along `R`, and `Q` holds for every element of the list. -/
private theorem foldlM_induction {σ β : Type*} {f : σ → β → Option σ} {J : σ → Prop} {F : Prop}
    {R : σ → σ → Prop} {Q : β → σ → Prop} (hR : ∀ s, R s s)
    (hR' : ∀ {a b c}, R a b → R b c → R a c) (hQ : ∀ {b s s'}, R s s' → Q b s → Q b s') :
    ∀ (l : List β) (s : σ), (∀ s, ∀ b ∈ l, J s →
        (f s b = none → F) ∧ ∀ s', f s b = some s' → J s' ∧ R s s' ∧ Q b s') → J s →
      (l.foldlM f s = none → F) ∧
        ∀ s', l.foldlM f s = some s' → J s' ∧ R s s' ∧ ∀ b ∈ l, Q b s'
  | [], s, _, hs => by simp [hs, hR s]
  | b :: l, s, hf, hs => by
    rw [List.foldlM_cons]
    cases h : f s b with
    | none => simpa using (hf s b (.head _) hs).1 h
    | some s₁ =>
      obtain ⟨h₁, h₂, h₃⟩ := (hf s b (.head _) hs).2 s₁ h
      have ih := foldlM_induction (f := f) (F := F) (Q := Q) hR hR' hQ l s₁
        (fun s b hb => hf s b (.tail _ hb)) h₁
      refine ⟨ih.1, fun s' h' => ?_⟩
      obtain ⟨h₄, h₅, h₆⟩ := ih.2 s' h'
      exact ⟨h₄, hR' h₂ h₅, List.forall_mem_cons.mpr ⟨hQ h₅ h₃, h₆⟩⟩

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem foldlM_sound {σ β : Type*} {f : σ → β → Option σ} {J : σ → Prop} {F : Prop}
    (l : List β) (s : σ)
    (hf : ∀ s, ∀ b ∈ l, J s → (f s b = none → F) ∧ ∀ s', f s b = some s' → J s') (hs : J s) :
    (l.foldlM f s = none → F) ∧ ∀ s', l.foldlM f s = some s' → J s' := by
  have := foldlM_induction (R := fun _ _ => True) (Q := fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) l s
    (fun s b hb hs => ⟨(hf s b hb hs).1, fun s' h => ⟨(hf s b hb hs).2 s' h, trivial, trivial⟩⟩) hs
  exact ⟨this.1, fun s' h => (this.2 s' h).1⟩

omit [IsOrderedAddMonoid G] in
private theorem sound_extend (hN : Function.Injective N.tgt)
    {s : Search n G} (hs : N.Sound s) {start : Option (Fin m)} {x u : Fin n} {d : G} (hd : d < 0)
    {dist : Vector (WithTop G) n}
    (hD : ∀ v, ∀ w : G, dist[v] = (w : WithTop G) → N.Generates .instantaneous start v x w)
    (hu : dist[u] = (d : WithTop G)) (v : Fin n) (w : G)
    (hw : (extend N s start u d dist)[v] = (w : WithTop G)) :
    N.Generates .instantaneous start v x w := by
  have hu := hD u d hu
  rw [getElem_extend] at hw
  rcases min_choice dist[v] _ with h | h <;> rw [h] at hw
  · exact hD v w hw
  rcases min_choice (if 0 ≤ s.edge v u then (d : WithTop G) + s.edge v u else ⊤) _ with h | h <;>
    rw [h] at hw
  · split_ifs at hw
    · obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.mp hw
      obtain rfl := WithTop.coe_injective ha
      rw [add_comm]
      exact (hs v u b hb.symm).comp hu (by simp)
    · exact absurd hw WithTop.top_ne_coe
  · obtain ⟨j, ⟨rfl, rfl, hj⟩, hw'⟩ := exists_of_inf_ite_eq hw
    obtain rfl : d + N.lower j = w := by exact_mod_cast hw'
    rw [add_comm]
    exact hu.lower hd (fun k hk h => hj (by rw [hk, hN h])) (by simp)

private theorem sound_drain (hl : ∀ k, 0 ≤ N.lower k) (hN : Function.Injective N.tgt) {F : Prop}
    {visit : Search n G → Fin n → Option (Search n G)} {x : Fin n} {start : Option (Fin m)}
    (hv : ∀ s u, N.Sound s → N.NegEdge .instantaneous u x →
      (visit s u = none → F) ∧ ∀ s', visit s u = some s' → N.Sound s') :
    ∀ (c : ℕ) (s : Search n G) (dist : Vector (WithTop G) n) (queue : List (Fin n)), N.Sound s →
      (∀ v, ∀ w : G, dist[v] = (w : WithTop G) → N.Generates .instantaneous start v x w) →
      (drain N visit x start c s dist queue = none → F) ∧
        ∀ s', drain N visit x start c s dist queue = some s' → N.Sound s'
  | 0, s, _, _, hs, _ => by simp [drain, hs]
  | c + 1, s, dist, queue, hs, hD => by
    unfold drain
    split
    · simp [hs]
    · rename_i u _
      split
      · simp [hs]
      · rename_i d hd
        split_ifs with h0
        · refine sound_drain hl hN hv c _ _ _ ?_ hD
          intro v y w hw
          rw [Search.edge_tighten] at hw
          split_ifs at hw with h
          · obtain ⟨rfl, rfl⟩ := h
            rcases min_choice (s.edge v y) d with h | h <;> rw [h] at hw
            · exact hs v y w hw
            · obtain rfl := WithTop.coe_injective hw
              have := hD v d hd
              cases start with
              | none => exact this
              | some k => exact this.unlabel ((neg_nonpos.mpr (hl k)).trans h0)
          · exact hs v y w hw
        · have h0 := not_le.mp h0
          obtain ⟨h₁, h₂⟩ := hv s u hs ⟨start, d, h0, hD u d hd⟩
          cases h : visit s u with
          | none => simpa using h₁ h
          | some s' =>
            exact sound_drain hl hN hv c _ _ _ (h₂ s' h) (sound_extend hN (h₂ s' h) h0 hD hd)

omit [IsOrderedAddMonoid G] in
private theorem sound_seed {s : Search n G} (hs : N.Sound s) {x : Fin n} {start : Option (Fin m)}
    (hx : ∀ k, start = some k → N.act k = x) (v : Fin n) (w : G)
    (hw : (seed N s x start)[v] = (w : WithTop G)) :
    N.Generates .instantaneous start v x w := by
  cases start with
  | none =>
    simp only [seed, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hw
    split_ifs at hw
    · exact hs v x w hw
    · exact absurd hw WithTop.top_ne_coe
  | some k =>
    simp only [seed, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hw
    split_ifs at hw with h
    · obtain rfl := WithTop.coe_injective hw
      obtain rfl := hx k rfl
      exact h ▸ .upper k
    · exact absurd hw WithTop.top_ne_coe

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem mem_starts {x : Fin n} {start : Option (Fin m)} :
    start ∈ ((List.finRange m).filter (N.act · = x)).map some ++ [none] ↔
      ∀ k, start = some k → N.act k = x := by
  cases start <;> simp

/-- When a visit fails, the time-points under way are joined by generated edges of negative length,
which close a loop. -/
private theorem sound_visit (hl : ∀ k, 0 ≤ N.lower k) (hN : Function.Injective N.tgt) :
    ∀ (c : ℕ) (path : List (Fin n)) (s : Search n G) (x : Fin n), path.length + c = n + 1 →
      path.Nodup → N.Sound s → (∀ y ∈ path, Relation.TransGen (N.NegEdge .instantaneous) x y) →
      (visit N c path s x = none → N.HasSRNLoop .instantaneous) ∧
        ∀ s', visit N c path s x = some s' → N.Sound s'
  | 0, path, s, x, hc, hp, _, _ => by
    have := hp.length_le_card
    simp at this
    omega
  | c + 1, path, s, x, hc, hp, hs, hr => by
    unfold visit
    split_ifs with hx hd
    · exact ⟨fun _ => hasSRNLoop_of_transGen (hr x hx), by simp⟩
    · simp [hs]
    · have hfold := foldlM_sound (J := N.Sound) (F := N.HasSRNLoop .instantaneous)
        (f := fun s start => drain N (visit N c (x :: path)) x start n s (seed N s x start)
          (List.finRange n)) (((List.finRange m).filter (N.act · = x)).map some ++ [none]) s
        (fun s start hb hs => sound_drain hl hN (fun s u hs hu => sound_visit hl hN c (x :: path)
          s u (by simp; omega) (List.nodup_cons.mpr ⟨hx, hp⟩) hs (by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact .single hu
            · exact .head hu (hr y hy))) n s _ _ hs (sound_seed hs (mem_starts.mp hb))) hs
      refine ⟨fun h => hfold.1 (Option.map_eq_none_iff.mp h), fun s' h => ?_⟩
      obtain ⟨s₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hfold.2 s₁ h₁

/-! ### A success gives a certificate -/

/-- How the program changes its state: edges get shorter, no new edge is negative, and the edges
into a finished time-point do not change any more. -/
private structure Later (s s' : Search n G) : Prop where
  le (u x) : s'.edge u x ≤ s.edge u x
  ge_of_neg {u x} : s'.edge u x < 0 → s.edge u x ≤ s'.edge u x
  done {x : Fin n} : s.done[x] = true → s'.done[x] = true ∧ ∀ u, s'.edge u x = s.edge u x

omit [IsOrderedAddMonoid G] in
private theorem Later.refl (s : Search n G) : Later s s :=
  ⟨fun _ _ => le_rfl, fun _ => le_rfl, fun h => ⟨h, fun _ => rfl⟩⟩

omit [IsOrderedAddMonoid G] in
private theorem Later.trans {s₁ s₂ s₃ : Search n G} (h : Later s₁ s₂) (h' : Later s₂ s₃) :
    Later s₁ s₃ where
  le u x := (h'.le u x).trans (h.le u x)
  ge_of_neg hu := (h.ge_of_neg ((h'.ge_of_neg hu).trans_lt hu)).trans (h'.ge_of_neg hu)
  done hx := by
    obtain ⟨h₁, h₂⟩ := h.done hx
    exact ⟨(h'.done h₁).1, fun u => ((h'.done h₁).2 u).trans (h₂ u)⟩

/-- The distances `D` to `x` respect the edges that the search started from. -/
private def Seeded (N : STNU (Fin n) (Fin m) G) (s : Search n G) (x : Fin n)
    (start : Option (Fin m)) (D : Fin n → WithTop G) : Prop :=
  (start = none → ∀ u, s.edge u x < 0 → D u ≤ s.edge u x) ∧
    ∀ k, start = some k → D (N.tgt k) ≤ ((-N.upper k : G) : WithTop G)

/-- The search to `x` has dealt with `u`. -/
private def Settled (N : STNU (Fin n) (Fin m) G) (s : Search n G) (x : Fin n)
    (start : Option (Fin m)) (D : Fin n → WithTop G) (u : Fin n) : Prop :=
  (0 ≤ D u → s.edge u x ≤ D u) ∧ (D u < 0 → s.done[u] = true ∧
    (∀ v, 0 ≤ s.edge v u → D v ≤ D u + s.edge v u) ∧
      ∀ j, N.tgt j = u → start ≠ some j → D (N.act j) ≤ D u + N.lower j)

omit [IsOrderedAddMonoid G] in
private theorem Seeded.later {s s' : Search n G} (h : Later s s') {x : Fin n}
    {start : Option (Fin m)} {D : Fin n → WithTop G} (hD : Seeded N s x start D) :
    Seeded N s' x start D :=
  ⟨fun hs u hu => (hD.1 hs u ((h.ge_of_neg hu).trans_lt hu)).trans (h.ge_of_neg hu), hD.2⟩

omit [IsOrderedAddMonoid G] in
private theorem Settled.later {s s' : Search n G} (h : Later s s') {x u : Fin n}
    {start : Option (Fin m)} {D : Fin n → WithTop G} (hD : Settled N s x start D u) :
    Settled N s' x start D u := by
  refine ⟨fun h0 => (h.le u x).trans (hD.1 h0), fun h0 => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hD.2 h0
  exact ⟨(h.done h₁).1, fun v hv => by rw [(h.done h₁).2] at hv ⊢; exact h₂ v hv, h₃⟩

/-- Each finished time-point has the distances of its searches, which went through time-points
finished before it. -/
private def Certified (N : STNU (Fin n) (Fin m) G) (s : Search n G) : Prop :=
  ∃ rank : Fin n → ℕ, ∀ x, s.done[x] = true → ∀ start, (∀ k, start = some k → N.act k = x) →
    ∃ D, Seeded N s x start D ∧ (∀ u, Settled N s x start D u) ∧ ∀ u, D u < 0 → rank u < rank x

omit [IsOrderedAddMonoid G] in
private theorem Certified.later {s s' : Search n G} (h : Later s s')
    (hd : ∀ x : Fin n, s'.done[x] = true → s.done[x] = true) (hs : N.Certified s) :
    N.Certified s' := by
  obtain ⟨rank, hr⟩ := hs
  refine ⟨rank, fun x hx start hst => ?_⟩
  obtain ⟨D, h₁, h₂, h₃⟩ := hr x (hd x hx) start hst
  exact ⟨D, h₁.later h, fun u => (h₂ u).later h, h₃⟩

/-- The invariant while the time-points in `path` are under way. -/
private def Inv (N : STNU (Fin n) (Fin m) G) (path : List (Fin n)) (s : Search n G) : Prop :=
  N.Certified s ∧ ∀ y ∈ path, s.done[y] = false

omit [IsOrderedAddMonoid G] in
private theorem later_tighten {s : Search n G} {u x : Fin n} {d : G} (hx : s.done[x] = false)
    (hd : 0 ≤ d) : Later s (s.tighten u x d) where
  le v y := by
    rw [Search.edge_tighten]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact min_le_left _ _
    · rfl
  ge_of_neg {v y} h := by
    rw [Search.edge_tighten] at h ⊢
    split_ifs at h ⊢ with h'
    · obtain ⟨rfl, rfl⟩ := h'
      rcases min_choice (s.edge v y) d with h' | h' <;> rw [h'] at h ⊢
      exact absurd h (not_lt.mpr (by exact_mod_cast hd))
    · rfl
  done {y} hy := by
    refine ⟨hy, fun v => ?_⟩
    rw [Search.edge_tighten, ite_eq_right]
    rintro ⟨-, rfl⟩
    simp [hx] at hy

omit [IsOrderedAddMonoid G] in
private theorem extend_le {s : Search n G} {start : Option (Fin m)} {u v : Fin n} {d : G}
    {dist : Vector (WithTop G) n} :
    (extend N s start u d dist)[v] ≤ dist[v] ∧
      (0 ≤ s.edge v u → (extend N s start u d dist)[v] ≤ d + s.edge v u) ∧
      ∀ j, N.act j = v → N.tgt j = u → start ≠ some j →
        (extend N s start u d dist)[v] ≤ (d : WithTop G) + N.lower j := by
  rw [getElem_extend]
  refine ⟨min_le_left _ _, fun h => ?_, fun j h₁ h₂ h₃ => ?_⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by rw [ite_eq_left h]))
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans
      ((Finset.inf_le (Finset.mem_univ j)).trans ?_))
    rw [ite_eq_left ⟨h₁, h₂, h₃⟩]

private theorem le_extend (hl : ∀ k, 0 ≤ N.lower k) {s : Search n G} {start : Option (Fin m)}
    {u v : Fin n} {d : G} {dist : Vector (WithTop G) n} {t : WithTop G} (h₁ : t ≤ dist[v])
    (h₂ : t ≤ d) : t ≤ (extend N s start u d dist)[v] := by
  rw [getElem_extend]
  refine le_min h₁ (le_min ?_ (Finset.le_inf fun j _ => ?_))
  · split_ifs with h
    · exact h₂.trans (le_add_of_nonneg_right h)
    · exact le_top
  · split_ifs
    · exact h₂.trans (le_add_of_nonneg_right (by exact_mod_cast hl j))
    · exact le_top

/-- What holds while time-points are taken off the queue. -/
private structure Draining (N : STNU (Fin n) (Fin m) G) (s : Search n G) (x : Fin n)
    (start : Option (Fin m)) (dist : Vector (WithTop G) n) (queue : List (Fin n)) : Prop where
  nodup : queue.Nodup
  seeded : Seeded N s x start (dist[·])
  settled {u : Fin n} : u ∉ queue → Settled N s x start (dist[·]) u
  le {u v : Fin n} : u ∉ queue → v ∈ queue → dist[u] ≤ dist[v]

omit [IsOrderedAddMonoid G] in
private theorem draining_seed {s : Search n G} {x : Fin n} {start : Option (Fin m)} :
    Draining N s x start (seed N s x start) (List.finRange n) where
  nodup := List.nodup_finRange n
  seeded := by
    constructor
    · rintro rfl u hu
      simp [seed, hu]
    · rintro k rfl
      simp [seed]
  settled h := absurd (List.mem_finRange _) h
  le h := absurd (List.mem_finRange _) h

section Draining

variable {x u : Fin n} {start : Option (Fin m)} {dist : Vector (WithTop G) n}
  {queue : List (Fin n)} {d : G}

omit [IsOrderedAddMonoid G] in
/-- The search is over when only time-points that it did not reach are left. -/
private theorem Draining.settled_of_top {s : Search n G}
    (h : Draining N s x start dist queue) (htop : ∀ u ∈ queue, dist[u] = ⊤) (u : Fin n) :
    Settled N s x start (dist[·]) u := by
  by_cases hu : u ∈ queue
  · exact ⟨fun _ => by simp [htop u hu], fun h => by simp [htop u hu] at h⟩
  · exact h.settled hu

omit [IsOrderedAddMonoid G] in
/-- Saving an edge deals with the nearest time-point if its distance is nonnegative. -/
private theorem Draining.save {s : Search n G} (h : Draining N s x start dist queue)
    (hle : ∀ v ∈ queue, dist[u] ≤ dist[v]) (hd : dist[u] = (d : WithTop G)) (h0 : 0 ≤ d)
    (hL : Later s (s.tighten u x d)) :
    Draining N (s.tighten u x d) x start dist (queue.erase u) where
  nodup := h.nodup.erase u
  seeded := h.seeded.later hL
  settled {v} hv := by
    by_cases hvu : v = u
    · subst hvu
      refine ⟨fun _ => ?_, fun h => absurd h (not_lt.mpr ?_)⟩
      · rw [Search.edge_tighten, ite_eq_left ⟨rfl, rfl⟩]
        exact (min_le_right _ _).trans hd.ge
      · have h0 : (0 : WithTop G) ≤ d := by exact_mod_cast h0
        exact h0.trans hd.ge
    · exact (h.settled fun h' => hv ((List.mem_erase_of_ne hvu).mpr h')).later hL
  le {v y} hv hy := by
    by_cases hvu : v = u
    · exact hvu ▸ hle y (List.mem_of_mem_erase hy)
    · exact h.le (fun h' => hv ((List.mem_erase_of_ne hvu).mpr h')) (List.mem_of_mem_erase hy)

/-- Going on through the nearest time-point deals with it if its distance is negative. The distances
of the time-points dealt with before do not change. -/
private theorem Draining.pass (hl : ∀ k, 0 ≤ N.lower k) {s : Search n G}
    (h : Draining N s x start dist queue)
    (hu : u ∈ queue) (hle : ∀ v ∈ queue, dist[u] ≤ dist[v]) (hd : dist[u] = (d : WithTop G))
    (h0 : d < 0) {s₁ : Search n G} (hL : Later s s₁) (hdone : s₁.done[u] = true) :
    Draining N s₁ x start (extend N s₁ start u d dist) (queue.erase u) := by
  have same : ∀ v : Fin n, dist[v] ≤ (d : WithTop G) → (extend N s₁ start u d dist)[v] = dist[v] :=
    fun v hv => le_antisymm extend_le.1 (le_extend hl le_rfl hv)
  have old : ∀ v, v ∉ queue.erase u → v = u ∨ v ∉ queue := fun v hv =>
    or_iff_not_imp_left.mpr fun hvu h' => hv ((List.mem_erase_of_ne hvu).mpr h')
  have le : ∀ v, v ∉ queue.erase u → dist[v] ≤ (d : WithTop G) := fun v hv => by
    rcases old v hv with rfl | hv
    exacts [hd.le, (h.le hv hu).trans hd.le]
  refine ⟨h.nodup.erase u, ⟨fun hs v hv => extend_le.1.trans ((h.seeded.later hL).1 hs v hv),
    fun k hk => extend_le.1.trans (h.seeded.2 k hk)⟩, fun {v} hv => ?_, fun {v y} hv hy => ?_⟩
  · unfold Settled
    dsimp only
    rw [same v (le v hv)]
    rcases old v hv with rfl | hv
    · rw [hd]
      exact ⟨fun h => absurd h (not_le.mpr (by exact_mod_cast h0)), fun _ => ⟨hdone,
        fun y hy => extend_le.2.1 hy, fun j hj hst => extend_le.2.2 j rfl hj hst⟩⟩
    · obtain ⟨h₁, h₂⟩ := (h.settled hv).later hL
      refine ⟨h₁, fun h => ?_⟩
      obtain ⟨h₂, h₃, h₄⟩ := h₂ h
      exact ⟨h₂, fun y hy => extend_le.1.trans (h₃ y hy),
        fun j hj hst => extend_le.1.trans (h₄ j hj hst)⟩
  · replace hy := List.mem_of_mem_erase hy
    rw [same v (le v hv)]
    refine le_extend hl ?_ (le v hv)
    rcases old v hv with rfl | hv
    exacts [hle y hy, h.le hv hy]

end Draining

private theorem certified_drain (hl : ∀ k, 0 ≤ N.lower k) {path : List (Fin n)}
    {visit : Search n G → Fin n → Option (Search n G)} {x : Fin n} (hx : x ∈ path)
    {start : Option (Fin m)}
    (hv : ∀ s u s', N.Inv path s → visit s u = some s' →
      N.Inv path s' ∧ Later s s' ∧ s'.done[u] = true) :
    ∀ (c : ℕ) (s : Search n G) (dist : Vector (WithTop G) n) (queue : List (Fin n))
      (s' : Search n G), N.Inv path s → Draining N s x start dist queue → queue.length ≤ c →
      drain N visit x start c s dist queue = some s' →
      N.Inv path s' ∧ Later s s' ∧ ∃ D, Seeded N s' x start D ∧ ∀ u, Settled N s' x start D u
  | 0, s, dist, queue, s', hs, hD, hc, h => by
    obtain rfl := Option.some.inj h
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hc)
    exact ⟨hs, .refl s, _, hD.seeded, hD.settled_of_top fun _ h => absurd h List.not_mem_nil⟩
  | c + 1, s, dist, queue, s', hs, hD, hc, h => by
    unfold drain at h
    split at h
    · rename_i hn
      obtain rfl := Option.some.inj h
      obtain rfl := List.argmin_eq_none.mp hn
      exact ⟨hs, .refl s, _, hD.seeded, hD.settled_of_top fun _ h => absurd h List.not_mem_nil⟩
    · rename_i u hu
      have hq := List.argmin_mem hu
      have hle : ∀ v ∈ queue, dist[u] ≤ dist[v] := fun v hv =>
        List.le_of_mem_argmin (f := fun v : Fin n => dist[v]) hv hu
      have hc' : (queue.erase u).length ≤ c := by
        rw [List.length_erase_of_mem hq]
        omega
      split at h
      · rename_i htop
        obtain rfl := Option.some.inj h
        exact ⟨hs, .refl s, _, hD.seeded, hD.settled_of_top fun v hv =>
          top_le_iff.mp ((le_of_eq htop.symm).trans (hle v hv))⟩
      · rename_i d hd
        split_ifs at h with h0
        · have hL : Later s (s.tighten u x d) := later_tighten (hs.2 x hx) h0
          obtain ⟨h₁, h₂, h₃⟩ := certified_drain hl hx hv c _ _ _ s'
            ⟨hs.1.later hL fun _ h => h, hs.2⟩ (hD.save hle hd h0 hL) hc' h
          exact ⟨h₁, hL.trans h₂, h₃⟩
        · obtain ⟨s₁, hs₁, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hI, hL, hdone⟩ := hv s u s₁ hs hs₁
          obtain ⟨h₁, h₂, h₃⟩ := certified_drain hl hx hv c _ _ _ s' hI
            (hD.pass hl hq hle hd (not_le.mp h0) hL hdone) hc' h
          exact ⟨h₁, hL.trans h₂, h₃⟩

omit [IsOrderedAddMonoid G] in
private theorem later_finish (s : Search n G) (x : Fin n) : Later s (s.finish x) :=
  ⟨fun _ _ => le_rfl, fun _ => le_rfl, fun {y} h =>
    ⟨by rw [Search.done_finish]; split_ifs <;> simp [h], fun _ => rfl⟩⟩

private theorem certified_visit (hl : ∀ k, 0 ≤ N.lower k) :
    ∀ (c : ℕ) (path : List (Fin n)) (s : Search n G) (x : Fin n) (s' : Search n G),
      N.Inv path s → visit N c path s x = some s' →
      N.Inv path s' ∧ Later s s' ∧ s'.done[x] = true
  | 0, _, _, _, _, _, h => by simp [visit] at h
  | c + 1, path, s, x, s', hs, h => by
    unfold visit at h
    split_ifs at h with hx hd
    · obtain rfl := Option.some.inj h
      exact ⟨hs, .refl s, hd⟩
    · obtain ⟨s₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
      have hs₀ : N.Inv (x :: path) s := ⟨hs.1, by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        exacts [by simpa using hd, hs.2 y hy]⟩
      obtain ⟨hI, hL, hQ⟩ := (foldlM_induction (J := N.Inv (x :: path)) (F := True) (R := Later)
        (Q := fun start s => ∃ D, Seeded N s x start D ∧ ∀ u, Settled N s x start D u)
        Later.refl Later.trans (fun h ⟨D, h₁, h₂⟩ => ⟨D, h₁.later h, fun u => (h₂ u).later h⟩) _ s
        (fun s start _ hs => ⟨fun _ => trivial, fun s' h => certified_drain hl (.head _)
          (fun s u s' hs h => certified_visit hl c (x :: path) s u s' hs h) n s _ _ s' hs
          draining_seed (by simp) h⟩) hs₀).2 s₁ h₁
      have hF := later_finish s₁ x
      refine ⟨⟨?_, fun y hy => ?_⟩, hL.trans hF, by rw [Search.done_finish, ite_eq_left rfl]⟩
      · obtain ⟨⟨rank, hr⟩, hp⟩ := hI
        have hx₁ : s₁.done[x] = false := hp x (.head _)
        refine ⟨Function.update rank x (Finset.univ.sup rank + 1), fun y hy start hst => ?_⟩
        have hlt : ∀ u, u ≠ x → Function.update rank x (Finset.univ.sup rank + 1) u <
            Function.update rank x (Finset.univ.sup rank + 1) x := fun u hu => by
          rw [Function.update_of_ne hu, Function.update_self]
          exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
        have hne : ∀ {D : Fin n → WithTop G} {y : Fin n} {u : Fin n}, Settled N s₁ y start D u →
            D u < 0 → u ≠ x := by
          rintro D y u hu h0 rfl
          have := (hu.2 h0).1
          simp [hx₁] at this
        by_cases hyx : y = x
        · subst hyx
          obtain ⟨D, h₁, h₂⟩ := hQ start (mem_starts.mpr hst)
          exact ⟨D, h₁.later hF, fun u => (h₂ u).later hF, fun u h0 => hlt u (hne (h₂ u) h0)⟩
        · rw [Search.done_finish, ite_eq_right hyx] at hy
          obtain ⟨D, h₁, h₂, h₃⟩ := hr y hy start hst
          refine ⟨D, h₁.later hF, fun u => (h₂ u).later hF, fun u h0 => ?_⟩
          rw [Function.update_of_ne (hne (h₂ u) h0), Function.update_of_ne hyx]
          exact h₃ u h0
      · rw [Search.done_finish, ite_eq_right (by rintro rfl; exact hx hy)]
        exact hI.2 y (.tail _ hy)

/-! ### Correctness -/

/-- **Morris's algorithm** answers `true` exactly when the network has no semi-reducible negative
loop, for instantaneous reaction. -/
theorem backPropagate_iff_not_hasSRNLoop (hl : ∀ k, 0 ≤ N.lower k)
    (hN : Function.Injective N.tgt) :
    N.backPropagate = true ↔ ¬ N.HasSRNLoop .instantaneous := by
  unfold backPropagate
  set s₀ : Search n G := ⟨store finProdFinEquiv fun p => N.req p.1 p.2, .replicate n false⟩
  have h₀ : ∀ u v, s₀.edge u v = N.req u v := fun u v => by simp [s₀, Search.edge]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨⟨rank, hr⟩, -⟩, hL, hd⟩ := (foldlM_induction (J := N.Inv []) (F := True) (R := Later)
      (Q := fun x s => s.done[x] = true) Later.refl Later.trans (fun h h' => (h.done h').1) _ s₀
      (fun s x _ hs => ⟨fun _ => trivial, fun s' h => certified_visit hl (n + 1) [] s x s' hs h⟩)
      ⟨⟨0, by simp [s₀]⟩, by simp⟩).2 s hs
    choose! D h₁ h₂ h₃ using fun x => hr x (hd x (List.mem_finRange x))
    classical
    let E : Fin n → Option (Fin m) → Fin n → WithTop G := fun x start =>
      if ∀ k, start = some k → N.act k = x then D x start else fun _ => ⊤
    have hE : ∀ {x start u}, E x start u < 0 →
        (∀ k, start = some k → N.act k = x) ∧ E x start = D x start := fun {x start u} h => by
      by_cases hst : ∀ k, start = some k → N.act k = x
      · exact ⟨hst, ite_eq_left hst⟩
      · simp [E, hst] at h
    refine SearchCertificate.not_hasSRNLoop (O := s.edge) (D := E) (rank := rank) ?_ hl
    constructor
    · exact fun u v => (hL.le u v).trans (h₀ u v).le
    · intro u x hu
      rw [show E x none = D x none from ite_eq_left (by simp)]
      exact (h₁ x none (by simp)).1 rfl u hu
    · intro k
      rw [show E (N.act k) (some k) = D (N.act k) (some k) from ite_eq_left (by simp)]
      exact (h₁ _ (some k) (by simp)).2 k rfl
    · exact fun h => (hE h).1 _ rfl
    · intro x start u v h hv
      obtain ⟨hst, he⟩ := hE h
      rw [he] at h ⊢
      exact ((h₂ x start hst u).2 h).2.1 v hv
    · intro x start j h hj
      obtain ⟨hst, he⟩ := hE h
      rw [he] at h ⊢
      exact ((h₂ x start hst _).2 h).2.2 j rfl hj
    · intro x start u h
      by_cases hst : ∀ k, start = some k → N.act k = x
      · rw [show E x start = D x start from ite_eq_left hst] at h ⊢
        exact (h₂ x start hst u).1 h
      · simp [E, hst]
    · intro x start u h
      obtain ⟨hst, he⟩ := hE h
      exact h₃ x start hst u (he ▸ h)
  · intro h
    rw [← Option.ne_none_iff_isSome]
    exact fun hn => h ((foldlM_sound (J := N.Sound) _ s₀ (fun s x _ hs =>
      sound_visit hl hN (n + 1) [] s x (by simp) List.nodup_nil hs (by simp))
        fun u x w hw => .requirement ((h₀ u x).symm.trans hw)).1 hn)

/-- **Morris's algorithm is correct** ([Morris2014][Morris2014], Theorem 3): on a well-formed
network, it answers `true` exactly when the network is dynamically controllable with instantaneous
reaction. -/
theorem backPropagate_iff (hN : N.WellFormed) :
    N.backPropagate = true ↔ N.IsDynamicallyControllable .instantaneous :=
  (backPropagate_iff_not_hasSRNLoop (fun k => (hN.lower_pos k).le) hN.tgt_injective).trans
    (isDynamicallyControllable_instantaneous_iff hN).symm

/-- **Morris's algorithm is correct in dense time also when least durations may be `0`**
([Morris2014][Morris2014], Theorem 3, with his bounds on durations). -/
theorem backPropagate_iff_of_dense [DenselyOrdered G] (hN : N.WeaklyWellFormed) :
    N.backPropagate = true ↔ N.IsDynamicallyControllable .instantaneous :=
  (backPropagate_iff_not_hasSRNLoop hN.lower_nonneg hN.tgt_injective).trans
    (isDynamicallyControllable_instantaneous_iff_of_dense hN).symm

/-- **Morris's algorithm is correct for causal strategies in any time domain**, also when least
durations may be `0`: on a weakly well-formed network, it answers `true` exactly when the network is
causally controllable. -/
theorem backPropagate_iff_isCausallyControllable (hN : N.WeaklyWellFormed) :
    N.backPropagate = true ↔ N.IsCausallyControllable :=
  (backPropagate_iff_not_hasSRNLoop hN.lower_nonneg hN.tgt_injective).trans
    (isCausallyControllable_iff_not_hasSRNLoop hN).symm

/-! ### Examples -/

/-- A link from `0` to `1` of duration `1`, where `0` must come `w` before `1`. -/
private def early (w : ℤ) : STNU (Fin 2) (Fin 1) ℤ where
  req i j := if i = 1 ∧ j = 0 then (-w : ℤ) else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 1

/-- A link from `0` to `1` of duration between `1` and `4`, where `2` must come at least `1` after
`1`. -/
private def after : STNU (Fin 3) (Fin 1) ℤ where
  req i j := if i = 2 ∧ j = 1 then (-1 : ℤ) else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 4

/-- A link from `0` to `1` of duration between `0` and `3`, where `2` must come at the same time as
`1`. -/
private def together : STNU (Fin 3) (Fin 1) ℤ where
  req i j := if i ≠ 0 ∧ j ≠ 0 then 0 else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := 0
  upper _ := 3

/-- A link from `1` to `2` with a negative least duration, and requirements of length `4` from `0`
to `1`, `-2` from `1` to `0` and `-1` from `2` to `0`. -/
private def negative : STNU (Fin 3) (Fin 1) ℤ where
  req i j := if i = 0 ∧ j = 1 then (4 : ℤ) else if i = 1 ∧ j = 0 then (-2 : ℤ)
    else if i = 2 ∧ j = 0 then (-1 : ℤ) else ⊤
  act _ := 1
  tgt _ := 2
  lower _ := -5
  upper _ := 10

/-- A network without links that has the same requirement for all time-points. -/
private def unlinked (n : ℕ) (w : ℤ) : STNU (Fin n) (Fin 0) ℤ where
  req _ _ := w
  act := nofun
  tgt := nofun
  lower := nofun
  upper := nofun

private theorem wellFormed_early (w : ℤ) : (early w).WellFormed :=
  ⟨by simp [early], by simp [early], fun _ _ _ => Subsingleton.elim _ _⟩

private example : (early 1).IsDynamicallyControllable .instantaneous :=
  (backPropagate_iff (wellFormed_early 1)).mp (by decide +kernel)

/-- The searches from the ordinary and from the upper-case edge into `0` must be kept apart. The
first goes on over the lower-case edge, which the second must not do. -/
private example : ¬ (early 2).IsDynamicallyControllable .instantaneous := fun h =>
  absurd ((backPropagate_iff (wellFormed_early 2)).mpr h) (by decide +kernel)

/-- The search to `1` must not start from the lower-case edge into `1`. That would save an ordinary
edge from `0` to `1`, and the search to `0` would then come back to `0` at a negative distance. -/
private example : after.IsDynamicallyControllable .instantaneous :=
  (backPropagate_iff ⟨by simp [after], by simp [after], fun _ _ _ => Subsingleton.elim _ _⟩).mp
    (by decide +kernel)

/-- A least duration may be `0`. -/
private example : together.IsCausallyControllable :=
  (backPropagate_iff_isCausallyControllable ⟨by simp [together], by simp [together],
    by simp [together], fun _ _ _ => Subsingleton.elim _ _⟩).mp (by decide +kernel)

/-- Two links of duration `0`, each of which starts at the end of the other. -/
private def cycle : STNU (Fin 2) (Fin 2) ℤ where
  req _ _ := ⊤
  act k := k
  tgt k := k + 1
  lower _ := 0
  upper _ := 0

/-- **Greatest durations must not be `0`.** The program accepts this network, which has no
semi-reducible negative loop. But each link would have to start before the other. -/
private example : cycle.backPropagate = true ∧ ¬ cycle.IsCausallyControllable := by
  refine ⟨by decide +kernel, fun ⟨σ, hσ⟩ => ?_⟩
  have h : cycle.IsSituation 0 := fun _ => ⟨le_rfl, le_rfl⟩
  have hlt k : σ 0 (cycle.act k) < σ 0 (cycle.tgt k) := by
    rw [hσ.follows 0 h k]; exact lt_add_of_pos_right _ (rankedDuration_pos le_rfl)
  exact lt_asymm (hlt 0) (hlt 1)

/-- Links from `1` to `2` and from `0` to `3`, both of duration between 0 and 1. The time-point `0`
must come at least one unit before `2`, and `2` at most one unit after `3`. -/
private def overlap (G : Type*) [Ring G] : STNU (Fin 4) (Fin 2) G where
  req i j := if i = 2 ∧ j = 0 then (-1 : G) else if i = 3 ∧ j = 2 then (1 : G) else ⊤
  act := ![1, 0]
  tgt := ![2, 3]
  lower _ := 0
  upper _ := 1

private theorem weaklyWellFormed_overlap (G : Type*) [Ring G] [LinearOrder G]
    [IsStrictOrderedRing G] : (overlap G).WeaklyWellFormed :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one, fun _ => zero_lt_one, by simp [overlap]⟩

/-- **In discrete time the two definitions of instantaneous reaction differ when a least duration is
`0`**, even if all greatest durations are positive. The network is not causally controllable. But
the other definition accepts a strategy that executes `0` at time `0` if both durations are `0`, and
at time `1` otherwise. The second link then ends with `0`, and this makes the situations differ in
what is known at time `0`. -/
private example : (overlap ℤ).IsDynamicallyControllable .instantaneous ∧
    ¬ (overlap ℤ).IsCausallyControllable := by
  constructor
  · have hω {ω} (h : (overlap ℤ).IsSituation ω) : (ω 0 = 0 ∨ ω 0 = 1) ∧ (ω 1 = 0 ∨ ω 1 = 1) := by
      have h₀ := h 0
      have h₁ := h 1
      simp only [overlap] at h₀ h₁
      omega
    let start (ω : Fin 2 → ℤ) : ℤ := if ω 0 = 0 ∧ ω 1 = 0 then 0 else 1
    have hv : (overlap ℤ).IsViable fun ω =>
        ![start ω, 1 + ω 1, 1 + ω 1 + ω 0, start ω + ω 1] := by
      refine ⟨fun ω h k => by fin_cases k <;> simp [overlap], fun ω h i j => ?_⟩
      have h := hω h
      by_cases h₂ : i = 2 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h₂
        have : start ω ≤ 1 + ω 1 + ω 0 + -1 := by simp only [start]; split <;> omega
        exact WithTop.coe_le_coe.mpr this
      by_cases h₃ : i = 3 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := h₃
        have : 1 + ω 1 + ω 0 ≤ start ω + ω 1 + 1 := by simp only [start]; split <;> omega
        exact WithTop.coe_le_coe.mpr this
      · simp [overlap, h₂, h₃]
    refine ⟨_, hv, fun ω₁ ω₂ h₁ h₂ x hx hist => ?_⟩
    have key (k : Fin 2) (d : ℤ) := Set.ext_iff.mp hist (k, d)
    simp only [hv.mem_history h₁, hv.mem_history h₂] at key
    have k₀ := key 0 0
    have k₁ := key 1 0
    have k₂ := key 1 1
    obtain ⟨a₀ | a₀, a₁ | a₁⟩ := hω h₁ <;> obtain ⟨b₀ | b₀, b₁ | b₁⟩ := hω h₂ <;> fin_cases x <;>
      first
      | exact absurd ⟨0, rfl⟩ hx
      | exact absurd ⟨1, rfl⟩ hx
      | simp_all [overlap, start]
  · exact fun h => absurd ((backPropagate_iff_isCausallyControllable
      (weaklyWellFormed_overlap ℤ)).mpr h) (by decide +kernel)

/-- In dense time the same network is not controllable under either definition. -/
private example : ¬ (overlap ℚ).IsDynamicallyControllable .instantaneous ∧
    ¬ (overlap ℚ).IsCausallyControllable := by
  have h : ¬ (overlap ℚ).IsDynamicallyControllable .instantaneous := fun h =>
    absurd ((backPropagate_iff_of_dense (weaklyWellFormed_overlap ℚ)).mpr h) (by decide +kernel)
  exact ⟨h, fun h' => h (h'.isDynamicallyControllable fun _ => le_rfl)⟩

/-- There may be no time-points. -/
private example : (unlinked 0 0).backPropagate = true := by decide +kernel

/-- A negative entry on the diagonal is a negative loop. -/
private example : (unlinked 1 (-1)).backPropagate = false := by decide +kernel

/-- **Least durations must not be negative.** The program accepts this network, but the lower-case
edge of length `-5` and the edges of length `-1` and `4` form a semi-reducible negative loop. -/
private example : Function.Injective negative.tgt ∧ negative.backPropagate = true ∧
    negative.HasSRNLoop .instantaneous := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, by decide +kernel, 1,
    [⟨1, .lower 0, -5, 2⟩, ⟨2, .ordinary, -1, 0⟩, ⟨0, .ordinary, 4, 1⟩],
    ⟨rfl, .lower (N := negative) 0, rfl, .requirement (by simp [negative]), rfl,
      .requirement (by simp [negative]), rfl⟩,
    ⟨[⟨1, .ordinary, -5 + -1, 0⟩, ⟨0, .ordinary, 4, 1⟩],
      .single ⟨[], ⟨[_, _], [_]⟩, [_],
        ⟨_, rfl, .lowerCase _ _ _ _ _ _ (by simp [Reaction.Guard]) nofun⟩, rfl, rfl⟩, by simp⟩, ?_⟩
  simp [ArcGraph.walkWeight, edgeGraph]

end Cslib.Algorithms.TemporalNetworks.STNU
