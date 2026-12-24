/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Inputs

/-!
# Hiding the liar's answers in the inputs

The answer at a node is a color `a + b`. The permutation of the active block holds `a`, and the
vertex of `U` in that block
holds `b`. The matching then sends this vertex along the edge of color `a + b`, to the active block
of the neighbor. So an
edge of the matching leaves `U` only if an edge of the expander is selected at one of its ends.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv Cslib.Probability

variable {A P : Type} [AddCommGroup A]

/-- The paper's `c_u ^ a`. If `active i` is the active block in the direction `i`, it adds `a` to
the color of each
destination that is active. -/
def shift {J : Type} (active : A → J) (a : A) : Perm (A × J) :=
  (Equiv.addLeft a).viaEmbedding ⟨fun i => (i, active i), fun _ _ h => congrArg Prod.fst h⟩

private theorem shift_apply {J : Type} (active : A → J) (a i : A) : shift active a (i, active i) =
    (a + i, active (a + i)) :=
  (Equiv.addLeft a).viaEmbedding_apply ⟨fun i => (i, active i), fun _ _ h => congrArg Prod.fst h⟩ i

private theorem Allowed.perm_apply {Q : Type} [DecidableEq Q] {y : Allowed (Q × Q)} {w : Q × Q}
    (h : some w ∈ y.sample.support) :
    y.perm w.1 = w.2 := by
  cases y <;> simp_all [Allowed.sample, Allowed.perm]

namespace Design

variable (G : Design A P)

/-- The position and the true entry that represent `a` in the positive table at `u`. -/
def trueEntry (ρ : G.Rho) (u : P ⊕ P) (a : A) : Fin (G.J u) × Perm (G.Q u) := ((ρ u).1,
    shift (G.activeAt ρ u) a * (ρ u).2)

/-- The paper's `w_u(b)`: the pair that represents `b` in the active block at `u`. -/
def truePair (ρ : G.Rho) (u : P ⊕ P) (b : A) : G.Q u × G.Q u := ((ρ u).2.symm (G.toActive ρ u b),
    G.toActive ρ u 0)

variable [Fintype P] [Fintype A] [DecidableEq A]

/-- The uniform distribution on `Σ(b)`. -/
def encodeNeg (ρ : G.Rho) (κ : G.Kappa) (b : P ⊕ P → A) : PMF G.NegTables :=
  PMF.pi fun u => tableIn ((κ u).showing (ρ u).1 (.only (G.truePair ρ u (b u))))

/-- The uniform distribution on `Ξ(a)`. -/
def encodePos (ρ : G.Rho) (a : P ⊕ P → A) : PMF G.PosTables :=
  PMF.pi fun u => tableWith (G.trueEntry ρ u (a u))

variable [DecidableEq P] {G} {κ : G.Kappa} {ρ : G.Rho} {a b : P ⊕ P → A} {ξ : G.PosTables}
  {x : G.NegTables}

omit [DecidableEq A] in
/-- Of the external blocks, `U` meets only the active one. -/
private theorem entry_external (hx : x ∈ (G.encodeNeg ρ κ b).support) {u} (ordinary : u ≠ .inr G.h₀)
    (j) : x u (G.external κ u j) = if j = (ρ u).1 then some (G.truePair ρ u (b u)) else none := by
  have allowed :=
    (PMF.mem_support_pi_iff _ _).1 ((PMF.mem_support_pi_iff _ _).1 hx u) ((κ u).external j)
  rw [external, ite_eq_right ordinary]
  by_cases active : j = (ρ u).1 <;> simpa [Layout.showing, Allowed.sample, active] using allowed

omit [DecidableEq A] in
/-- The vertices of sign `-` of `U` in external blocks are joined to each other, along the color 0.
-/
private theorem marked_minus (hx : x ∈ (G.encodeNeg ρ κ b).support) (u j q) :
    G.marked ρ x false u (G.external κ u j) = some q ↔ j = (ρ u).1 ∧ G.toActive ρ u 0 = q := by
  by_cases closed : u = .inr G.h₀
  · simp [marked, external, closed]
  · by_cases active : j = (ρ u).1 <;>
      simp [marked, closed, entry_external hx closed, active, truePair]

/-- The vertex of sign `+` of `U` in the active block is sent along the edge that the node selects.
-/
private theorem marked_plus (hξ : ξ ∈ (G.encodePos ρ a).support) (hx : x ∈ (G.encodeNeg ρ κ
    b).support) (u j q) :
    G.marked ρ x true u (G.external κ u j) = some ((ξ u j).symm q) ↔
      u ≠ .inr G.h₀ ∧ j = (ρ u).1 ∧ G.toActive ρ u ((a + b) u) = q := by
  have entry : ξ u (ρ u).1 = shift (G.activeAt ρ u) (a u) * (ρ u).2 := by
    obtain ⟨decoys, -, eq⟩ :=
      (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_pi_iff _ _).1 hξ u)
    exact eq ▸ Function.update_self ..
  by_cases closed : u = .inr G.h₀
  · simp [marked, closed]
  · by_cases active : j = (ρ u).1
    · simp [marked, closed, entry_external hx closed, active, truePair, eq_symm_apply, entry,
        toActive, shift_apply]
    · simp [marked, closed, entry_external hx closed, active]

/-- In an internal block, `U` contains no vertex or the two ends of an edge. -/
private theorem marked_internal (hx : x ∈ (G.encodeNeg ρ κ b).support) {u l}
    (internal : l ∉ Set.range (G.external κ u)) (q) :
    G.marked ρ x true u l = some ((G.route κ ξ u l).symm q) ↔ G.marked ρ x false u l = some q := by
  rw [route, Function.extend_apply' _ _ _ internal]
  have inactive : l ≠ G.external κ u (ρ u).1 := fun h => internal ⟨_, h.symm⟩
  by_cases closed : u = .inr G.h₀
  · rw [external, ite_eq_left closed] at inactive
    simp [marked, closed, inactive]
  · rw [external, ite_eq_right closed] at internal inactive
    have allowed := (PMF.mem_support_pi_iff _ _).1 ((PMF.mem_support_pi_iff _ _).1 hx u) l
    rw [Layout.showing, Function.update_of_ne inactive, ite_eq_right internal] at allowed
    cases h : x u l with
    | none => simp [marked, closed, h]
    | some w => simp [marked, closed, h, eq_symm_apply, Allowed.perm_apply (h ▸ allowed)]

/-- **Lemma 4.5.** An edge of the matching that leaves `U` points to an edge of the expander that `a
+ b` violates. -/
theorem violates_of_leaves (hξ : ξ ∈ (G.encodePos ρ a).support) {e} (he : e ∈ G.positive
    κ ξ) :
    ∃ edge, ∀ b, ∀ x ∈ (G.encodeNeg ρ κ b).support,
      ¬(G.InU ρ x false e.1 ↔ G.InU ρ x true e.2) → Violates G.π G.h₀ (a + b) edge := by
  refine G.positive_cases ?internal_pigeon ?internal_hole ?minus ?plus he
  case internal_pigeon =>
    exact fun p l q internal =>
        ⟨(p, 0), fun b x hx leaves => (leaves (marked_internal hx internal q).symm).elim⟩
  case internal_hole =>
    exact fun h l q internal =>
        ⟨(h, 0), fun b x hx leaves => (leaves (marked_internal hx internal q)).elim⟩
  case minus =>
    refine fun p i j j' => ⟨(p, i), fun b x hx leaves => (leaves ?_).elim⟩
    refine (marked_minus hx (.inl p) j _).trans (.trans ?_ (marked_minus hx (.inr _) j' _).symm)
    obtain rfl | other := eq_or_ne 0 i
    · simp only [toActive, activeAt_pigeon, activeAt_hole, Prod.mk.injEq, true_and]
      exact and_comm.trans (and_congr eq_comm eq_comm)
    · simp [toActive, other]
  case plus =>
    refine fun p i j j' => ⟨(p, i), fun b x hx leaves satisfied => leaves ?_⟩
    refine (marked_plus hξ hx (.inr _) j' _).trans (.trans ?_ (marked_plus hξ hx (.inl p) j _).symm)
    generalize a + b = z at satisfied
    simp only [toActive, Prod.mk.injEq, ne_eq, Sum.inr.injEq] at satisfied ⊢
    have := G.activeAt_pigeon ρ p i
    have := G.activeAt_hole ρ p i
    grind

end Design

end MonotoneMatching

end Cslib.CryptoNotes
