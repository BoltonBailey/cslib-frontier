/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Encoding
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Approximation
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.AllowedValues
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Decoys
import CslibFrontier.Tactic.UniformRelabel

/-!
# Both sides can be approximated by DNFs

For each side we check the three conditions: bounded density, removal, and conical junta. A fraction
`1 / r` of the values may
leak.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Design

open _root_.Finset _root_.Function _root_.Equiv Cslib.Probability

variable {A P : Type} [AddCommGroup A] (G : Design A P)

/-! ## Positive inputs

The meaning of an entry depends on the positions at the neighbors. So we average over the pigeons
first, and we treat the
positions at the holes next to a pigeon as a part of the value that its table has to hide. This is
why the pigeons need much
longer tables than the holes. -/

/-- The number of positions at a neighbor that are still open when we average over a node. -/
@[reducible] private def openPositions : P ⊕ P → ℕ
  | .inl _ => G.JH
  | .inr _ => 1

private instance (u) : Nonempty (Fin (G.openPositions u)) :=
  ⟨0, by cases u; exacts [G.JH_pos, Nat.one_pos]⟩

/-- The paper's `I_u`: the values that the table at `u` has to hide. -/
private abbrev Index (u : P ⊕ P) := A × (A → Fin (G.openPositions u))

/-- The value that stands for the color `a`. -/
private def index (ρ : G.Rho) : ∀ u, A → G.Index u
  | .inl p, a => (a, G.activeAt ρ (.inl p))
  | .inr _, a => (a, fun _ => 0)

/-- The paper's `γ_i`. At a pigeon it does not depend on `ρ`. -/
private def indexPerm (ρ : G.Rho) : ∀ u, G.Index u → Perm (G.Q u)
  | .inl _, i => shift i.2 i.1
  | .inr h, i => shift (G.activeAt ρ (.inr h)) i.1

private theorem indexPerm_index (ρ : G.Rho) (u a) : G.indexPerm ρ u (G.index ρ u a)
    = shift (G.activeAt ρ u) a := by
  cases u <;> rfl

variable [DecidableEq P]

/-- The only dependence on `ρ` is that of the holes on the pigeons. -/
private theorem indexPerm_update {u w : P ⊕ P} (h : u.isLeft.toNat ≤ w.isLeft.toNat) (ρ : G.Rho)
    (r) : G.indexPerm (update ρ u r) w = G.indexPerm ρ w := by
  obtain p | h' := w
  · rfl
  obtain p | h'' := u
  · simp at h
  have : G.activeAt (update ρ (.inr h'') r) (.inr h') = G.activeAt ρ (.inr h') := funext fun i =>
      by simp [activeAt]
  exact funext fun i => congrArg (shift · i.1) this

variable [Fintype A] [DecidableEq A] [Fintype P] {r k : ℕ}

/-- The masks make the true entries uniform. -/
private theorem law_trueEntry (a : P ⊕ P → A) : ((PMF.uniformOfFintype G.Rho).map fun ρ u =>
    G.trueEntry ρ u (a u)) = PMF.uniformOfFintype G.Rho := by
  relabel_uniform fun ρ u => G.trueEntry ρ u (a u)
  intro ρ ρ' h
  have positions (u) : (ρ u).1 = (ρ' u).1 := (Prod.mk.inj (congrFun h u)).1
  have active (u) : G.activeAt ρ u = G.activeAt ρ' u := funext fun i =>
      by cases u <;> exact positions _
  refine funext fun u => Prod.ext (positions u) ?_
  have masked := (Prod.mk.inj (congrFun h u)).2
  rwa [active, mul_right_inj] at masked

/-- **Lemma 4.6.** Sets of positive inputs can be approximated by DNFs, once `J_H` is large and
`J_P` is much larger. -/
theorem approximable_encodePos (hk : Fintype.card (P ⊕ P) ≤ r * (k + 1))
    (holes : 4 * Fintype.card A ^ 3 * tolerance (Fintype.card A) 1 4 r ^ 2 ≤ G.JH)
    (pigeons : 4 * (Fintype.card A * G.JH ^ Fintype.card A) ^ 3
        * tolerance (Fintype.card A) 1 4 r ^ 2 ≤ G.JP) :
    Approximable (PMF.uniformOfFintype G.Rho) G.encodePos k := by
  classical
  have hT := tolerance_pos (Fintype.card_pos (α := A)) Nat.one_pos 4 r
  refine approximable_of_tolerance (y := fun ρ a u =>
      G.trueEntry ρ u (a u)) (C := fun y => PMF.pi fun u => tableWith (y u))
    (μ := PMF.pi fun u =>
        PMF.uniformOfFintype (Fin (G.J u) × Perm (G.Q u))) (K := 1) (N :=
        4) le_rfl four_ne_zero hk ?density ?removal
    (sqrt_two_pow_mem _) ?junta
  case density =>
      exact fun a => by
        simpa using DensityAtMost.of_eq ((G.law_trueEntry a).trans PMF.pi_uniformOfFintype.symm)
  case removal => simpa using hasRemoval_tableWith (fun u => Fin (G.J u)) fun u => Perm (G.Q u)
  case junta =>
    intro f hf
    let τ (ρ : G.Rho) (u) (i : G.Index u) := tableWith ((ρ u).1, G.indexPerm ρ u i * (ρ u).2)
    have order (u w) (ne : u ≠ w) (h : u.isLeft.toNat ≤ w.isLeft.toNat) (ρ r) : τ (update ρ u r) w
        = τ ρ w := by
      simp only [τ, G.indexPerm_update h, update_of_ne ne.symm]
    have hides (ρ u) : Hides (PMF.uniformOfFintype _) (fun r =>
        τ (update ρ u r) u) (PMF.uniformOfFintype _) 1 (4 / Fintype.card (Fin (G.J u))) := by
      simp only [τ, G.indexPerm_update le_rfl, update_self]
      exact hides_tableWith zero_le_one fun i =>
          .of_eq (by relabel_uniform prodCongr (.refl _) (.mulLeft (G.indexPerm ρ u i)))
    have long (u) : 4 * Fintype.card (G.Index u) ^ 3 * tolerance (Fintype.card A) 1 4 r ^ 2
        ≤ Fintype.card (Fin (G.J u)) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      cases u
      exacts [pigeons, by simpa [openPositions] using holes]
    have near := averaging _ order hides le_rfl ⟨by
        positivity, Nat.cast_inv_le_one (tolerance (Fintype.card A) 1 4 r)⟩
      (fun u => by exact_mod_cast long_enough hT (long u)) hf k
    simpa only [τ, indexPerm_index, PMF.pi_uniformOfFintype, Nat.cast_one, trueEntry] using
      near.rename G.index

/-! ## Negative inputs

The set `U` has to miss all the external blocks but one, which a random `U` rarely does. So the
density `K`, and with it the
threshold, depends on `J_P`, and `L` is chosen last. -/

/-- The bound `K` on the density at one node. -/
@[expose] def _root_.Cslib.CryptoNotes.MonotoneMatching.densityBound (d JP : ℕ) : ℕ :=
  (4 * (d * JP) ^ 2) ^ JP

omit [DecidableEq P] [DecidableEq A] in
/-- **Lemma 4.7.** For every `ρ`, sets of negative inputs can be approximated by DNFs, once `L` is
large. -/
theorem approximable_encodeNeg (hk : Fintype.card (P ⊕ P) ≤ r * (k + 1))
    (long : 16 * Fintype.card A ^ 3
        * tolerance (Fintype.card A) (densityBound (Fintype.card A) G.JP) 600 r ^ 2 ≤ G.L)
    (ρ : G.Rho) : Approximable (PMF.pi fun _ => layoutLaw _ _ _) (G.encodeNeg ρ) k := by
  classical
  have base : 0 < 4 * (Fintype.card A * G.JP) ^ 2 :=
    Nat.mul_pos four_pos (Nat.pow_pos (Nat.mul_pos Fintype.card_pos (G.JH_pos.trans_le G.JH_le)))
  have hK : 0 < densityBound (Fintype.card A) G.JP := Nat.pow_pos base
  have hT := tolerance_pos (Fintype.card_pos (α := A)) hK 600 r
  have bound (u) : (4 * Fintype.card (G.Q u × G.Q u) : ℝ) ^ Fintype.card (Fin (G.J u))
      ≤ densityBound (Fintype.card A) G.JP := by
    have pairs : Fintype.card (G.Q u × G.Q u) ≤ (Fintype.card A * G.JP) ^ 2 := by
      rw [Fintype.card_prod, ← pow_two, Fintype.card_prod, Fintype.card_fin]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (G.J'_le u)) 2
    rw [Fintype.card_fin]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 pairs) _).trans (Nat.pow_le_pow_right
        base (G.J_le u))
  refine approximable_of_tolerance (y := fun (κ : G.Kappa) b u =>
      (κ u).showing (ρ u).1 (.only (G.truePair ρ u (b u))))
    (C := fun y => PMF.pi fun u => tableIn (y u))
    (μ := PMF.pi fun u => PMF.pi fun _ : Fin G.L => allowedLaw (G.Q u × G.Q u)) (N := 600)
    (c₁ := 1)
    hK (by norm_num) hk ?density ?removal ⟨zero_le_one, one_le_pow₀ one_le_two⟩ ?junta
  case density =>
      exact fun b =>
      .pi_map fun u => (density_layoutLaw (ρ u).1 (.only (G.truePair ρ u (b u)))).mono (bound u)
  case removal => simpa using hasRemoval_tableIn (Fin G.L) fun u => G.Q u × G.Q u
  case junta =>
    refine fun f hf =>
        averaging (τ := fun (κ : G.Kappa) u b =>
        tableIn ((κ u).showing (ρ u).1 (.only (G.truePair ρ u b))))
      (ν := fun u =>
          (PMF.pi fun _ => allowedLaw _).bind tableIn) (fun _ => 0) (fun u w ne _ κ r => ?_)
      (fun κ u => ?_)
      (Nat.one_le_cast.2 hK) ⟨by
          positivity, Nat.cast_inv_le_one _⟩ (fun _ => long_enough hT long) hf k
    · simp only [update_of_ne ne.symm]
    · simpa using hides_tableIn (L := Fin G.L) (ρ u).1 (G.truePair ρ u) (bound u)

end MonotoneMatching.Design

end Cslib.CryptoNotes
