/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Expander
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.DegreeThree
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Numbering
import Mathlib.Tactic.Positivity.Finset

/-!
# The explicit graph

The hard graph has a constant number of vertices at each point of a torus, and they are joined by a
rule that does not depend on
the size of the torus. We record this rule as a finite *blueprint*. The graph `Γ n` of the theorem
is built from it in three
steps: take the largest torus that fits, split the vertices into paths, and number them.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Equiv

/-- A finite description of one bipartite graph for each torus. Each side has a copy of `T` at each
point. The graph is a union of
`Δ + 1` perfect matchings, and the matching `c` moves the point along `word c` and the element of
`T` by `shuffle c`. -/
structure Blueprint where
  /-- The type that is copied at each point of the torus. -/
  T : Type
  [fintype : Fintype T]
  [nonempty : Nonempty T]
  /-- One less than the number of perfect matchings. -/
  Δ : ℕ
  /-- The walk on the torus along which the matching `c` moves each point. -/
  word : Fin (Δ + 1) → List Generator
  /-- The permutation of `T` that the matching `c` applies. -/
  shuffle : Fin (Δ + 1) → Perm T

attribute [instance] Blueprint.fintype Blueprint.nonempty

/-- The perfect matchings of a blueprint, on a torus of side `q`. -/
def Blueprint.perms (B : Blueprint) (q : ℕ) (c : Fin (B.Δ + 1)) : Perm (Torus q × B.T) :=
  (walk q (B.word c)).prodCongr (B.shuffle c)

/-- If pigeons and holes are joined along fixed words, then the blow-ups for all tori lie inside the
graphs of one blueprint. -/
theorem exists_blueprint {A : Type} [Finite A] (word : A
    → List Generator) (T : Type) [Finite T] [Nonempty T] :
    ∃ B : Blueprint, ∀ (q s : ℕ) [NeZero q],
      HardToSeparate (blowUp (fun i =>
          walk q (word i)) T) s → HardToSeparate (unionOfPerms (B.perms q)) s := by
  have := Fintype.ofFinite T
  classical
  -- An edge stays at its node, leads from a pigeon to a hole, or leads back. We combine each move
  -- with each shuffle.
  let move (m : Option (A ⊕ A)) : List Generator := m.elim [] (Sum.elim word fun i =>
      backwards (word i))
  obtain ⟨_ | Δ, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option (A ⊕ A) × Perm (Bool × T))
  · exact (e (none, 1)).elim0
  let B : Blueprint :=
    { T := Bool × T, Δ, word := fun c => move (e.symm c).1, shuffle := fun c => (e.symm c).2 }
  have edge {q} (m) (a b : Torus q × Bool × T) (h : walk q (move m) a.1 = b.1) : (a,
      b) ∈ unionOfPerms (B.perms q) :=
    ⟨e (m, swap a.2 b.2), show (walk q (move (e.symm (e _)).1) a.1,
        (e.symm (e _)).2 a.2) = b by simp [h]⟩
  refine ⟨B, fun q s _ hard => ?_⟩
  refine hard.embed (W := Torus q × Bool × T) ⟨fun a =>
      (a.1.elim id id, a.1.isLeft, a.2), ?injective⟩ ?edges
    fun a _ => edge none a a rfl
  case injective => rintro ⟨p | p, t⟩ ⟨p' | p', t'⟩ <;> simp
  case edges =>
    rintro ⟨⟨u, t⟩, ⟨w, t'⟩⟩ ((rfl : u = w) | ⟨i, (rfl : nb _ u i = w)⟩)
    · exact edge none _ _ rfl
    · rcases u with p | h
      · exact edge (some (.inl i)) _ _ rfl
      · exact edge (some (.inr i)) _ _ (DFunLike.congr_fun (walk_backwards q (word i)) h)

namespace Blueprint
variable (B : Blueprint)

/-- After the splitting into paths, a vertex is a point of the torus together with one of finitely
many kinds. -/
abbrev Kind := B.T × PathVertex B.Δ

/-- The number of kinds. -/
def kinds : ℕ := Fintype.card B.Kind

theorem kinds_pos : 0 < B.kinds := Fintype.card_pos

/-- The side of the largest torus that fits into `n` vertices, when `B.kinds ≤ n`
(`Cslib.CryptoNotes.MonotoneMatching.Blueprint.side_spec`). For smaller `n` it is `1`. -/
def side (n : ℕ) : ℕ := max 1 (n / B.kinds).sqrt

instance (n : ℕ) : NeZero (B.side n) := ⟨by rw [side]; omega⟩

/-- The kind of the vertex with the number `u` is given by the last digit of `u` in base `B.kinds`.
-/
private def kind (u : ℕ) : B.Kind :=
  (Fintype.equivFin B.Kind).symm ⟨u % B.kinds, Nat.mod_lt _ B.kinds_pos⟩

/-- The coordinates of its point are the next two digits, in base `q`. -/
private def point (q u : ℕ) : Torus q := ((u / B.kinds : ℕ), (u / B.kinds / q : ℕ))

/-- The vertex with the number `u`. -/
private def vertex (q u : ℕ) : (Torus q × B.T) × PathVertex B.Δ := ((B.point q u, (B.kind u).1),
    (B.kind u).2)

/-- **The graph `Γ n`.** -/
def graph (n : ℕ) : BipartiteGraph (Fin n) :=
  numbered (split (B.perms (B.side n)) Set.univ) (B.kinds * B.side n
      * B.side n) (B.vertex (B.side n)) n

private theorem vertex_injective (q : ℕ) : ∀ u < B.kinds * q * q, ∀ w < B.kinds * q * q,
    B.vertex q u = B.vertex q w → u = w := by
  intro u hu w hw same
  simp only [vertex, point, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at same
  obtain ⟨⟨⟨middle, first⟩, kind₁⟩, kind₂⟩ := same
  have last : u % B.kinds = w % B.kinds :=
      congrArg Fin.val ((Fintype.equivFin B.Kind).symm.injective (Prod.ext kind₁ kind₂))
  have small {u} (hu : u < B.kinds * q * q) : u / B.kinds / q % q = u / B.kinds / q :=
    Nat.mod_eq_of_lt (by rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul hu)
  rw [small hu, small hw] at first
  exact Nat.ext_div_mod (Nat.ext_div_mod first middle) last

theorem degreeAtMost_graph (n : ℕ) : DegreeAtMost (B.graph n) 3 :=
  (degreeAtMost_split _ _).numbered (by norm_num) (B.vertex_injective _)

/-- The torus fits, and it takes up at least a quarter of the vertices. -/
theorem side_spec {n : ℕ} (hn : B.kinds ≤ n) : B.kinds * B.side n ^ 2 ≤ n ∧ n ≤ 4 * B.kinds
    * B.side n ^ 2 := by
  have pos : 1 ≤ (n / B.kinds).sqrt := Nat.le_sqrt.2 (Nat.div_pos hn B.kinds_pos)
  rw [side, max_eq_right pos]
  refine ⟨(Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans (Nat.mul_div_le _ _), ?_⟩
  calc n ≤ B.kinds * (n / B.kinds + 1) := (Nat.lt_mul_div_succ n B.kinds_pos).le
    _ ≤ B.kinds * ((n / B.kinds).sqrt + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' _)
    _ ≤ B.kinds * (2 * (n / B.kinds).sqrt) ^ 2 := by gcongr; omega
    _ = _ := by ring

/-- Splitting, numbering and padding keep the graph hard. -/
theorem hardToSeparate_graph {n s : ℕ} (hn : B.kinds
    ≤ n) (h : HardToSeparate (unionOfPerms (B.perms (B.side n))) s) :
    HardToSeparate (B.graph n) s := by
  refine h.split.numbered (B.vertex_injective _) ?_ (le_of_eq_of_le (by ring) (B.side_spec hn).1)
  simp only [kinds, Fintype.card_prod, ZMod.card]
  ring

end Blueprint

end MonotoneMatching

end Cslib.CryptoNotes
