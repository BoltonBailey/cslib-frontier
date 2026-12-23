/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP.Image
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# A self-reduction tree for satisfiability, computable in polynomial time

Fortnow's argument [Fortnow2026, Section 3] runs on the self-reduction tree of a satisfiability
problem. Here the problem is `encCNF '' SAT`, the encodings of satisfiable formulas, which is the
oracle language of `Cslib.Complexity.PWithOracleQueries`. The tree of an instance `u` is taken
from an exact-length verifier `V` of that problem: an assignment is a certificate of length
`p |u|`, the node `u|y` is the Cook–Levin reduction of the instance "some certificate of length
`p |u|` extending `y` is accepted by `V`", and the leaf at `y` is `V (u, y)`. Every function is
total on bit strings, so the tree needs no decoder, and instances that are not formulas are trees
all of whose nodes are false.

## Main definitions

* `Cslib.Complexity.TwoQueries.TreeSystem.IsPoly`: the tree system for `encCNF '' SAT`, with
  depth, nodes and leaves computable in polynomial time.

## Main results

* `Cslib.Complexity.TwoQueries.exists_isPoly`: such a tree system exists.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- A tree system for the satisfiable formulas, whose depth, nodes and leaves are computable in
polynomial time on every bit string. -/
structure TreeSystem.IsPoly (T : TreeSystem) : Prop where
  /-- The predicate is membership in the encodings of the satisfiable formulas. -/
  s_iff : ∀ w, T.s w = true ↔ w ∈ encCNF '' SAT
  /-- The depth is computable in polynomial time. -/
  depth_pt : ComputableInPolyTime T.depth encBits encUnary
  /-- The nodes are computable in polynomial time. -/
  sub_pt : ComputableInPolyTime (fun x : Str × Str => T.sub x.1 x.2) (encProd encBits encBits)
    encBits
  /-- The leaves are computable in polynomial time. -/
  leaf_pt : ComputableInPolyTime (fun x : Str × Str => T.leaf x.1 x.2) (encProd encBits encBits)
    encBool

/-- A prefix shorter than a list extends by one more element of the list. -/
private theorem prefix_extend {y c : Str} (hpre : y <+: c) (hlen : y.length < c.length) :
    ∃ b : Bool, y ++ [b] <+: c := by
  obtain ⟨t, rfl⟩ := hpre
  cases t with
  | nil => simp at hlen
  | cons b t => exact ⟨b, t, by simp⟩

open scoped Classical in
/-- **The laws of a self-reduction tree.** The nodes `g (u, y)`, where `g` reduces the pairs
`(u, y)` such that some certificate of length `ℓ |u|` extending `y` is accepted by `V` to
satisfiability, satisfy the root, the OR and the leaf equations. -/
private theorem tree_laws {ℓ : ℕ → ℕ} {V : Str × Str → Bool}
    {g : Str × Str → Cslib.Logic.PL.CNF ℕ} {E : Set (Str × Str)}
    (hO' : ∀ u : Str, u ∈ encCNF '' SAT ↔ ∃ c : Str, c.length = ℓ u.length ∧ V (u, c) = true)
    (hsub : ∀ u y : Str, encCNF (g (u, y)) ∈ encCNF '' SAT ↔ (u, y) ∈ E)
    (hmem : ∀ u y : Str, (u, y) ∈ E ↔
      ∃ c : Str, c.length = ℓ u.length ∧ y <+: c ∧ V (u, c) = true) :
    (∀ u : Str, decide (encCNF (g (u, [])) ∈ encCNF '' SAT) = decide (u ∈ encCNF '' SAT)) ∧
    (∀ u y : Str, y.length < ℓ u.length →
      decide (encCNF (g (u, y)) ∈ encCNF '' SAT) =
        (decide (encCNF (g (u, y ++ [false])) ∈ encCNF '' SAT) ||
          decide (encCNF (g (u, y ++ [true])) ∈ encCNF '' SAT))) ∧
    (∀ u y : Str, y.length = ℓ u.length →
      decide (encCNF (g (u, y)) ∈ encCNF '' SAT) = V (u, y)) := by
  have h_nil : ∀ u : Str, decide (encCNF (g (u, [])) ∈ encCNF '' SAT) =
      decide (u ∈ encCNF '' SAT) := by
    intro u
    rw [decide_eq_decide, hsub, hmem, hO']
    simp
  have h_or : ∀ u y : Str, y.length < ℓ u.length →
      decide (encCNF (g (u, y)) ∈ encCNF '' SAT) =
        (decide (encCNF (g (u, y ++ [false])) ∈ encCNF '' SAT) ||
          decide (encCNF (g (u, y ++ [true])) ∈ encCNF '' SAT)) := by
    intro u y hy
    rw [← Bool.decide_or, decide_eq_decide, hsub, hsub, hsub, hmem, hmem, hmem]
    constructor
    · rintro ⟨c, hc, hpre, hv⟩
      obtain ⟨b, hb⟩ := prefix_extend hpre (by omega)
      cases b
      · exact Or.inl ⟨c, hc, hb, hv⟩
      · exact Or.inr ⟨c, hc, hb, hv⟩
    · rintro (⟨c, hc, hpre, hv⟩ | ⟨c, hc, hpre, hv⟩)
      · exact ⟨c, hc, (List.prefix_append y [false]).trans hpre, hv⟩
      · exact ⟨c, hc, (List.prefix_append y [true]).trans hpre, hv⟩
  have h_leaf : ∀ u y : Str, y.length = ℓ u.length →
      decide (encCNF (g (u, y)) ∈ encCNF '' SAT) = V (u, y) := by
    intro u y hy
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hsub, hmem]
    constructor
    · rintro ⟨c, hc, hpre, hv⟩
      rw [← hpre.eq_of_length (by omega)] at hv
      exact hv
    · intro hv
      exact ⟨y, hy, List.prefix_refl y, hv⟩
  exact ⟨h_nil, h_or, h_leaf⟩

/-- **A polynomial-time self-reduction tree for `encCNF '' SAT`.** -/
theorem exists_isPoly : ∃ T : TreeSystem, T.IsPoly := by
  classical
  obtain ⟨p, V, hV, hO⟩ := mem_NP.1 image_SAT_mem_NP
  -- the pairs `(u, y)` such that some certificate of length `p |u|` extends `y`
  let B : Set ((Str × Str) × Str) :=
    {z | z.2.length = p.eval z.1.1.length ∧ z.2.take z.1.2.length = z.1.2 ∧
      V (z.1.1, z.2) = true}
  have hB : B ∈ P (encProd (encProd encBits encBits) encBits) := by
    refine mem_P.2 ⟨fun z => decide (z.2.length = p.eval z.1.1.length) &&
      decide (z.2.take z.1.2.length = z.1.2) && V (z.1.1, z.2), ?_, fun z => by simp [B, and_assoc]⟩
    have _ := hV
    have _ := unary_eval p
    polytime
  let E : Set (Str × Str) := {a | ∃ b : Str, b.length ≤ p.eval (encProd encBits encBits a).length ∧
    (a, b) ∈ B}
  have hE : E ∈ NP (encProd encBits encBits) :=
    mem_NP_setOf_exists_mem Decoder.bits (P_subset_NP hB) p
  have hmem : ∀ u y : Str, (u, y) ∈ E ↔ ∃ c : Str, c.length = p.eval u.length ∧ y <+: c ∧
      V (u, c) = true := by
    intro u y
    constructor
    · rintro ⟨c, -, hlen, htake, hv⟩
      exact ⟨c, hlen, List.prefix_iff_eq_take.2 htake.symm, hv⟩
    · rintro ⟨c, hlen, hpre, hv⟩
      refine ⟨c, ?_, hlen, (List.prefix_iff_eq_take.1 hpre).symm, hv⟩
      rw [hlen]
      exact p.eval_mono (by enc_len)
  obtain ⟨g, hg, hgE⟩ := CookLevin.SAT_npHard (encProd encBits encBits) E hE
  have hsub : ∀ u y : Str, encCNF (g (u, y)) ∈ encCNF '' SAT ↔ (u, y) ∈ E := by
    intro u y
    rw [hgE]
    exact ⟨fun ⟨_, h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨_, h, rfl⟩⟩
  have hO' : ∀ u : Str, u ∈ encCNF '' SAT ↔ ∃ c : Str, c.length = p.eval u.length ∧
      V (u, c) = true := hO
  have henc : ComputableInPolyTime (fun φ : Cslib.Logic.PL.CNF ℕ => encCNF φ) encCNF encBits :=
    .of_eq fun _ => rfl
  obtain ⟨h_nil, h_or, h_leaf⟩ := tree_laws (ℓ := fun n => p.eval n) hO' hsub hmem
  have hdepth : ComputableInPolyTime (fun u : Str => p.eval u.length) encBits encUnary := by
    have _ := unary_eval p
    polytime
  exact ⟨⟨fun w => decide (w ∈ encCNF '' SAT), fun u => p.eval u.length,
    fun u y => encCNF (g (u, y)), fun u y => V (u, y), h_nil, h_or, h_leaf⟩,
    fun w => decide_eq_true_iff, hdepth, henc.comp hg, hV⟩

end Cslib.Complexity.TwoQueries
