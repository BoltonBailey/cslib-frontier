/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic

/-!
# A certificate that there is no semi-reducible negative loop

Morris's algorithm for dynamic controllability searches backwards from every time-point that a
negative edge enters (see `BackPropagation`). If all its searches end, the distances that they found
show that the network has no semi-reducible negative loop, for instantaneous reaction. This module
states what is needed of the distances (`STNU.SearchCertificate`) and proves that it is enough
(`STNU.SearchCertificate.not_hasSRNLoop`). It mentions no program.

The distances turn every path into a normal form: first steps of negative length, each a distance
found by a search, and then ordinary edges of nonnegative length. A nonnegative edge that comes
before a negative step merges with it. The edge-generation rules preserve the property that an edge
is no shorter than some path in normal form. So a semi-reducible negative loop gives a loop of such
steps, which can be turned and merged until all of them are negative. This is impossible, since a
negative step leads to a time-point that was finished later.

A shorter path may carry an upper-case label where the edge it stands for has none. A step whose
label is removed therefore counts with at least the length at which that is allowed (`Neg`).

## Main results

* `STNU.SearchCertificate.not_hasSRNLoop`: a certificate excludes semi-reducible negative loops.

## References

* [Morris, *Dynamic Controllability and Dispatchability Relationships*][Morris2014], Section 4. The
  second half of the proof of Theorem 3 has the same purpose. It bypasses the negative edges of a
  given loop in the order in which the searches end, and takes the loop to be breach-free by a
  theorem of [Morris2006][Morris2006]. The proof here needs no such choice.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-- What finished searches leave behind: the ordinary edges `O`, for each time-point `x` and start
`s` the distances `D x s` to `x`, and the order `rank` in which the time-points were finished. -/
structure SearchCertificate (N : STNU V K G) (O : V → V → WithTop G)
    (D : V → Option K → V → WithTop G) (rank : V → ℕ) : Prop where
  /-- An ordinary edge is no longer than the requirement. -/
  req_le (u v) : O u v ≤ N.req u v
  /-- The search to `x` without a link starts from the negative ordinary edges into `x`. -/
  ordinary {u x} : O u x < 0 → D x none u ≤ O u x
  /-- The search of a link starts from its upper-case edge. -/
  upper (k) : D (N.act k) (some k) (N.tgt k) ≤ ((-N.upper k : G) : WithTop G)
  /-- The search of a link is a search to the activation of the link. -/
  act_eq {x k u} : D x (some k) u < 0 → N.act k = x
  /-- A search goes on from a negative distance over nonnegative ordinary edges. -/
  extend {x s u v} : D x s u < 0 → 0 ≤ O v u → D x s v ≤ D x s u + O v u
  /-- A search goes on from a negative distance over a lower-case edge, unless it is the search of
  the same link. -/
  lower {x s j} : D x s (N.tgt j) < 0 → s ≠ some j → D x s (N.act j) ≤ D x s (N.tgt j) + N.lower j
  /-- A nonnegative distance is the length of an ordinary edge, or more. -/
  save {x s u} : 0 ≤ D x s u → O u x ≤ D x s u
  /-- A search goes on only through time-points finished before its own. -/
  rank_lt {x s u} : D x s u < 0 → rank u < rank x

variable {N : STNU V K G} {O : V → V → WithTop G} {D : V → Option K → V → WithTop G}
  {rank : V → ℕ} {S T : Set K}

/-- A time-point `u` at a negative distance from `x`. The length `c` counts for it: at least the
distance, and at least `-lower k` if the search started from the link `k` and `k` is not in `S`,
since the label of `k` must then be removable. -/
private def Neg (N : STNU V K G) (D : V → Option K → V → WithTop G) (S : Set K) (u x : V) (c : G) :
    Prop :=
  ∃ s, D x s u < 0 ∧ D x s u ≤ c ∧ c ≤ 0 ∧ ∀ k, s = some k → k ∉ S → -N.lower k ≤ c

/-- An ordinary edge of nonnegative length. -/
private def Pos (O : V → V → WithTop G) (u v : V) (c : G) : Prop := O u v = c ∧ 0 ≤ c

private theorem Neg.mono (hST : S ⊆ T) {u x : V} {c : G} (h : N.Neg D S u x c) :
    N.Neg D T u x c := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨s, h₁, h₂, h₃, fun k hk hT => h₄ k hk fun hS => hT (hST hS)⟩

variable [IsOrderedAddMonoid G]

omit [IsOrderedAddMonoid G] in
/-- An ordinary edge is one of the two. -/
private theorem SearchCertificate.edge (h : N.SearchCertificate O D rank) {u x : V} {t : G}
    (ht : O u x ≤ t) : (∃ c ≤ t, N.Neg D S u x c) ∨ ∃ c ≤ t, Pos O u x c := by
  obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
  rw [← ho] at ht
  rcases lt_or_ge o 0 with h0 | h0
  · have hO : O u x < 0 := by rw [← ho]; exact_mod_cast h0
    have hD := h.ordinary hO
    exact .inl ⟨o, by exact_mod_cast ht, none, hD.trans_lt hO, by rwa [ho], h0.le, by simp⟩
  · exact .inr ⟨o, by exact_mod_cast ht, ho.symm, h0⟩

omit [IsOrderedAddMonoid G] in
/-- So is a distance. -/
private theorem SearchCertificate.piece (h : N.SearchCertificate O D rank) {u x : V} {s : Option K}
    {t : G} (ht : D x s u ≤ t) (hk : ∀ k, s = some k → k ∉ S → -N.lower k ≤ t)
    (hl : ∀ k, -N.lower k ≤ 0) : (∃ c ≤ t, N.Neg D S u x c) ∨ ∃ c ≤ t, Pos O u x c := by
  rcases lt_or_ge (D x s u) 0 with h0 | h0
  · refine .inl ⟨min t 0, min_le_left _ _, s, h0, ?_, min_le_right _ _, fun k hs hS =>
      le_min (hk k hs hS) (hl k)⟩
    rcases min_choice t 0 with h' | h' <;> rw [h']
    · exact ht
    · exact h0.le
  · exact h.edge ((h.save h0).trans ht)

/-- A nonnegative edge followed by a negative distance is a single one of the two. -/
private theorem SearchCertificate.merge (h : N.SearchCertificate O D rank)
    (hl : ∀ k, -N.lower k ≤ 0)
    {u v x : V} {c e : G} (hp : Pos O u v c) (hn : N.Neg D S v x e) :
    (∃ c' ≤ c + e, N.Neg D S u x c') ∨ ∃ c' ≤ c + e, Pos O u x c' := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := hn
  obtain ⟨ho, hc⟩ := hp
  refine h.piece (s := s) ?_ (fun k hs hS => (h₄ k hs hS).trans (le_add_of_nonneg_left hc)) hl
  refine (h.extend h₁ (v := u) (by rw [ho]; exact_mod_cast hc)).trans ?_
  rw [ho, add_comm, WithTop.coe_add]
  gcongr

/-- `n` negative distances in a row. -/
private inductive NegPath (N : STNU V K G) (D : V → Option K → V → WithTop G) (S : Set K) :
    ℕ → V → V → G → Prop
  | nil (u) : NegPath N D S 0 u u 0
  | cons {n u v y c a} (h : N.Neg D S u v c) (p : NegPath N D S n v y a) :
      NegPath N D S (n + 1) u y (c + a)

/-- `n` nonnegative edges in a row. -/
private inductive PosPath (O : V → V → WithTop G) : ℕ → V → V → G → Prop
  | nil (u) : PosPath O 0 u u 0
  | snoc {n u v y b c} (p : PosPath O n u v b) (h : Pos O v y c) : PosPath O (n + 1) u y (b + c)

private theorem NegPath.nonpos {n : ℕ} {u v : V} {a : G} (p : N.NegPath D S n u v a) : a ≤ 0 := by
  induction p with
  | nil => rfl
  | cons h _ ih => obtain ⟨_, _, _, h, _⟩ := h; exact add_nonpos h ih

private theorem PosPath.nonneg {n : ℕ} {u v : V} {b : G} (p : PosPath O n u v b) : 0 ≤ b := by
  induction p with
  | nil => rfl
  | snoc _ h ih => exact add_nonneg ih h.2

omit [IsOrderedAddMonoid G] in
private theorem PosPath.cons {n : ℕ} {u v y : V} {b c : G} (h : Pos O u v c)
    (p : PosPath O n v y b) : PosPath O (n + 1) u y (c + b) := by
  induction p with
  | nil => simpa using (PosPath.nil (O := O) u).snoc h
  | snoc _ h' ih => rw [← add_assoc]; exact (ih h).snoc h'

omit [IsOrderedAddMonoid G] in
private theorem NegPath.mono (hST : S ⊆ T) {n : ℕ} {u v : V} {a : G}
    (p : N.NegPath D S n u v a) : N.NegPath D T n u v a := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.mono hST) ih

omit [IsOrderedAddMonoid G] in
private theorem NegPath.rank_le (h : N.SearchCertificate O D rank) {n : ℕ} {u v : V} {a : G}
    (p : N.NegPath D S n u v a) : rank u + n ≤ rank v := by
  induction p with
  | nil => rfl
  | cons h' _ ih => obtain ⟨_, h', _⟩ := h'; have := h.rank_lt h'; omega

/-- A path of length at most `w` in normal form: negative distances, with labels in `S` when the
label is not removed, and then nonnegative edges or one more negative distance, with label in `T`.
It has at most `n` parts. -/
private def Normal (N : STNU V K G) (O : V → V → WithTop G) (D : V → Option K → V → WithTop G)
    (S T : Set K) (n : ℕ) (u v : V) (w : G) : Prop :=
  ∃ i j t a b, i + j ≤ n ∧ a + b ≤ w ∧ N.NegPath D S i u t a ∧
    (PosPath O j t v b ∨ j = 1 ∧ N.Neg D T t v b)

omit [IsOrderedAddMonoid G] in
private theorem Normal.nil {n : ℕ} {u : V} {w : G} (hw : 0 ≤ w) : N.Normal O D S T n u u w :=
  ⟨0, 0, u, 0, 0, by simp, by simpa, .nil u, .inl (.nil u)⟩

omit [IsOrderedAddMonoid G] in
private theorem Normal.weaken {n n' : ℕ} {u v : V} {w w' : G} (p : N.Normal O D S T n u v w)
    (hn : n ≤ n') (hw : w ≤ w') : N.Normal O D S T n' u v w' := by
  obtain ⟨i, j, t, a, b, h₁, h₂, h₃⟩ := p
  exact ⟨i, j, t, a, b, h₁.trans hn, h₂.trans hw, h₃⟩

private theorem Normal.cons_neg {n : ℕ} {u v y : V} {c w : G} (h : N.Neg D S u v c)
    (p : N.Normal O D S T n v y w) : N.Normal O D S T (n + 1) u y (c + w) := by
  obtain ⟨i, j, t, a, b, h₁, h₂, h₃, h₄⟩ := p
  exact ⟨i + 1, j, t, c + a, b, by omega, by rw [add_assoc]; gcongr, .cons h h₃, h₄⟩

private theorem Normal.cons_pos (h : N.SearchCertificate O D rank) (hl : ∀ k, -N.lower k ≤ 0)
    {n : ℕ} {u v y : V} {c w : G} (hp : Pos O u v c) (p : N.Normal O D S T n v y w) :
    N.Normal O D S T (n + 1) u y (c + w) := by
  obtain ⟨i, j, t, a, b, h₁, h₂, h₃, h₄⟩ := p
  refine Normal.weaken (n := i + j + 1) (w := c + (a + b)) ?_ (by omega) (by gcongr)
  clear h₁ h₂
  induction h₃ generalizing u c with
  | nil v =>
    rcases h₄ with h₄ | ⟨rfl, h₄⟩
    · exact ⟨0, j + 1, u, 0, c + b, by omega, by simp, .nil u, .inl (.cons hp h₄)⟩
    · rcases h.merge hl hp h₄ with ⟨c', hc, h'⟩ | ⟨c', hc, h'⟩
      · exact ⟨0, 1, u, 0, c', by omega, by simpa using hc, .nil u, .inr ⟨rfl, h'⟩⟩
      · exact ⟨0, 1, u, 0, 0 + c', by omega, by simpa using hc, .nil u, .inl (.snoc (.nil u) h')⟩
  | @cons i v v' y' e a h₃ p ih =>
    rcases h.merge hl hp h₃ with ⟨c', hc, h'⟩ | ⟨c', hc, h'⟩
    · exact ⟨i + 1, j, y', c' + a, b, by omega, by grind, .cons h' p, h₄⟩
    · exact (ih h' h₄).weaken (by omega) (by grind)

/-- Paths in normal form compose. -/
private theorem Normal.append (h : N.SearchCertificate O D rank) (hl : ∀ k, -N.lower k ≤ 0)
    {n m : ℕ} {u v y : V} {w w' : G} (p : N.Normal O D S S n u v w)
    (q : N.Normal O D S T m v y w') : N.Normal O D S T (n + m) u y (w + w') := by
  obtain ⟨i, j, t, a, b, h₁, h₂, h₃, h₄⟩ := p
  have h₅ : N.Normal O D S T (j + m) t y (b + w') := by
    rcases h₄ with h₄ | ⟨rfl, h₄⟩
    · clear h₁ h₂ h₃
      induction h₄ generalizing m w' with
      | nil => simpa using q
      | snoc _ h' ih => exact (ih (q.cons_pos h hl h')).weaken (by omega) (by grind)
    · exact (q.cons_neg h₄).weaken (by omega) le_rfl
  refine Normal.weaken (n := i + (j + m)) (w := a + (b + w')) ?_ (by omega) (by grind)
  clear h₁ h₂ h₄
  induction h₃ with
  | nil => simpa using h₅
  | cons h' _ ih => exact ((ih h₅).cons_neg h').weaken (by omega) (by grind)

omit [IsOrderedAddMonoid G] in
private theorem Normal.of_piece {u x : V} {t : G}
    (h : (∃ c ≤ t, N.Neg D T u x c) ∨ ∃ c ≤ t, Pos O u x c) : N.Normal O D S T 1 u x t := by
  rcases h with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact ⟨0, 1, u, 0, c, by simp, by simpa, .nil u, .inr ⟨rfl, h⟩⟩
  · exact ⟨0, 1, u, 0, 0 + c, by simp, by simpa, .nil u, .inl (.snoc (.nil u) h)⟩

private theorem Normal.unlabel (hl : ∀ k, -N.lower k ≤ 0) {n : ℕ} {u x : V} {k : K} {z : G}
    (p : N.Normal O D ∅ {k} n u x z) (hz : -N.lower k ≤ z) : N.Normal O D ∅ ∅ n u x z := by
  obtain ⟨i, j, t, a, b, h₁, h₂, h₃, h₄⟩ := p
  rcases h₄ with h₄ | ⟨rfl, s, h₄, h₅, h₆, h₇⟩
  · exact ⟨i, j, t, a, b, h₁, h₂, h₃, .inl h₄⟩
  · refine ⟨i, 1, t, a, max b (-N.lower k), h₁, ?_, h₃, .inr ⟨rfl, s, h₄, ?_, ?_, ?_⟩⟩
    · have := h₃.nonpos
      have := hl k
      grind
    · exact h₅.trans (by exact_mod_cast le_max_left _ _)
    · exact max_le h₆ (hl k)
    · intro k' hs _
      by_cases hk : k' = k
      · exact hk ▸ le_max_right _ _
      · exact (h₇ k' hs hk).trans (le_max_left _ _)

/-- **Lower-case edges compose** with paths of negative length. -/
private theorem Normal.lower (h : N.SearchCertificate O D rank) (hl : ∀ k, -N.lower k ≤ 0) {n : ℕ}
    {x : V} {j : K} {w : G} (p : N.Normal O D ∅ T n (N.tgt j) x w) (hw : w < 0) (hj : j ∉ T) :
    N.Normal O D ∅ T (n + 1) (N.act j) x (N.lower j + w) := by
  have key : ∀ {S : Set K} {y : V} {e : G}, j ∉ S → N.Neg D S (N.tgt j) y e →
      (N.act j = y ∧ -N.lower j ≤ e) ∨
        ((∃ c ≤ N.lower j + e, N.Neg D S (N.act j) y c) ∨
          ∃ c ≤ N.lower j + e, Pos O (N.act j) y c) := by
    rintro S y e hS ⟨s, h₁, h₂, h₃, h₄⟩
    by_cases hs : s = some j
    · subst hs
      exact .inl ⟨h.act_eq h₁, h₄ j rfl hS⟩
    · refine .inr (h.piece (s := s) ?_ (fun k hk hS => (h₄ k hk hS).trans ?_) hl)
      · refine (h.lower h₁ hs).trans ?_
        rw [add_comm, WithTop.coe_add]
        gcongr
      · have := hl j; grind
  obtain ⟨i, m, t, a, b, h₁, h₂, h₃, h₄⟩ := p
  generalize hC : N.tgt j = C at h₃
  cases h₃ with
  | nil =>
    subst hC
    rcases h₄ with h₄ | ⟨rfl, h₄⟩
    · have := h₄.nonneg
      grind
    · rcases key hj h₄ with ⟨rfl, h'⟩ | h'
      · exact .nil (by grind)
      · exact (Normal.of_piece h').weaken (by omega) (by grind)
  | @cons i _ y _ e a h₃ p =>
    subst hC
    have q : N.Normal O D ∅ T (i + m) y x (a + b) := ⟨i, m, t, a, b, le_rfl, le_rfl, p, h₄⟩
    rcases key (Set.notMem_empty j) h₃ with ⟨rfl, h'⟩ | ⟨c, hc, h'⟩ | ⟨c, hc, h'⟩
    · exact q.weaken (by omega) (by grind)
    · exact (q.cons_neg h').weaken (by omega) (by grind)
    · exact (q.cons_pos h hl h').weaken (by omega) (by grind)

/-- There is no loop of negative length: turn it until a nonnegative edge comes before a negative
distance, and merge them. When only negative distances are left, their ranks increase. -/
private theorem Normal.nonneg (h : N.SearchCertificate O D rank) (hl : ∀ k, -N.lower k ≤ 0) {n : ℕ}
    {u : V} {w : G} (p : N.Normal O D S S n u u w) : 0 ≤ w := by
  induction n using Nat.strong_induction_on generalizing u w with
  | _ n ih =>
    obtain ⟨i, j, t, a, b, h₁, h₂, h₃, h₄⟩ := p
    rcases h₄ with h₄ | ⟨rfl, s, h₄, _⟩
    · cases h₄ with
      | nil =>
        have := h₃.rank_le h
        obtain rfl : i = 0 := by omega
        cases h₃
        simpa using h₂
      | @snoc j _ v _ b c p hp =>
        cases h₃ with
        | nil => exact (add_nonneg p.nonneg hp.2).trans (by simpa using h₂)
        | @cons i _ y _ e a h₃ q =>
          have q' : N.Normal O D S S (i + j) y v (a + b) :=
            ⟨i, j, t, a, b, le_rfl, le_rfl, q, .inl p⟩
          rcases h.merge hl hp h₃ with ⟨c', hc, h'⟩ | ⟨c', hc, h'⟩
          · have := ih _ (by omega) (q'.cons_neg h')
            grind
          · have := ih _ (by omega) (q'.cons_pos h hl h')
            grind
    · have := h₃.rank_le h
      have := h.rank_lt h₄
      omega

/-- The label of an edge that a search may leave without removing it. -/
private def Label.kept : Label K → Set K
  | .upper k => {k}
  | _ => ∅

/-- What the rules preserve: a lower-case edge is that of its link, and any other edge is no shorter
than a path in normal form. -/
private def Bounded (N : STNU V K G) (O : V → V → WithTop G) (D : V → Option K → V → WithTop G)
    (e : Edge V K G) : Prop :=
  match e.label with
  | .lower k => e.src = N.act k ∧ e.dst = N.tgt k ∧ e.weight = N.lower k
  | l => ∃ n, N.Normal O D ∅ l.kept n e.src e.dst e.weight

/-- A certificate excludes semi-reducible negative loops. -/
theorem SearchCertificate.not_hasSRNLoop (h : N.SearchCertificate O D rank)
    (hl : ∀ k, 0 ≤ N.lower k) :
    ¬ N.HasSRNLoop .instantaneous := by
  replace hl : ∀ k, -N.lower k ≤ 0 := fun k => neg_nonpos.mpr (hl k)
  have base : ∀ e, N.HasEdge e → N.Bounded O D e := by
    rintro _ (hr | k | k)
    · exact ⟨1, .of_piece (h.edge (hr ▸ h.req_le _ _))⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨1, .of_piece (h.piece (h.upper k) (by simp [Label.kept]) hl)⟩
  have step : ∀ {es e}, N.Rule .instantaneous es e → (∀ e ∈ es, N.Bounded O D e) →
      N.Bounded O D e := by
    rintro _ _ (⟨d, e, f, v, w⟩ | ⟨d, e, f, v, w, k, _⟩ | ⟨a, c, f, v, w, k, hw, _⟩ |
      ⟨a, c, f, v, w, k, j, hw, hj, _⟩ | ⟨d, a, z, k, hz⟩) hes
    · obtain ⟨n, p⟩ := hes _ (.head _)
      obtain ⟨m, q⟩ := hes _ (.tail _ (.head _))
      exact ⟨n + m, p.append h hl q⟩
    · obtain ⟨n, p⟩ := hes _ (.head _)
      obtain ⟨m, q⟩ := hes _ (.tail _ (.head _))
      exact ⟨n + m, p.append h hl q⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hes _ (.head _)
      obtain ⟨m, q⟩ := hes _ (.tail _ (.head _))
      dsimp only at h₁ h₂ h₃ q
      subst h₁ h₂ h₃
      exact ⟨m + 1, q.lower h hl hw (Set.notMem_empty k)⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hes _ (.head _)
      obtain ⟨m, q⟩ := hes _ (.tail _ (.head _))
      dsimp only at h₁ h₂ h₃ q
      subst h₁ h₂ h₃
      exact ⟨m + 1, q.lower h hl hw fun hk => hj (by rw [Set.mem_singleton_iff.mp hk])⟩
    · obtain ⟨n, p⟩ := hes _ (.head _)
      exact ⟨n, p.unlabel hl hz⟩
  rintro ⟨u, es, hw, ⟨es', ht, hn⟩, hneg⟩
  obtain ⟨hw', hww, hb⟩ := isWalk_of_reflTransGen_transforms step ht
    (hw.mono fun e he => base e (hw.mem e he))
  have path : ∀ {es' : List (Edge V K G)} {u v : V},
      (edgeGraph V K G).IsWalk (fun _ => True) u v es' →
      (∀ e ∈ es', ∀ k, e.label ≠ .lower k) → (∀ e ∈ es', N.Bounded O D e) →
        ∃ n, N.Normal O D Set.univ Set.univ n u v ((edgeGraph V K G).walkWeight es') := by
    intro es'
    induction es' with
    | nil => rintro u _ rfl _ _; exact ⟨0, .nil le_rfl⟩
    | cons e es' ih =>
      rintro u v ⟨rfl, _, h₂⟩ hn hb
      obtain ⟨m, q⟩ := ih h₂ (fun e he => hn e (.tail _ he)) fun e he => hb e (.tail _ he)
      obtain ⟨n, i, j, t, a, b, h₃, h₄, h₅, h₆⟩ :
          ∃ n, N.Normal O D ∅ e.label.kept n e.src e.dst e.weight := by
        have := hb e (.head _)
        have hk := hn e (.head _)
        unfold Bounded at this
        split at this
        · exact absurd ‹_› (hk _)
        · exact this
      exact ⟨n + m, Normal.append h hl ⟨i, j, t, a, b, h₃, h₄, h₅.mono (Set.empty_subset _),
        h₆.imp_right fun h => ⟨h.1, h.2.mono (Set.subset_univ _)⟩⟩ q⟩
  obtain ⟨n, p⟩ := path hw' hn hb
  exact (hww ▸ hneg).not_ge (p.nonneg h hl)

end Cslib.Algorithms.TemporalNetworks.STNU
