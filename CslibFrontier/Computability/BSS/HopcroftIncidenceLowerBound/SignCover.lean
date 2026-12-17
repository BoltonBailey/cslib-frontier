/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Defs
public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.IncidenceGeometry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erickson Monochromatic Sign-Cover Lower Bounds and Certified `OrdAlgTree` Wrapper

Connects `Cslib.Incidence` hyperplane geometry to Hopcroft's problem on `Cslib.BSS.OrdAlgTree`,
proving Erickson's ([Erickson1996], §3) unconditional `Ω(n^(4/3))` monochromatic sign-cover lower
bound, a general-`(d, n, m)` non-vacuity witness for `SignCoverCertifiedOrdAlgTree`, and a
`d`-dimensional `SatisfiesIncidenceBound` transfer to `IncidenceBicliqueCover`.

## Main definitions

* `Cslib.Incidence.HopcroftCoord`, `Cslib.Incidence.hopcroftInput`, `Cslib.Incidence.HasIncidence`,
  `Cslib.Incidence.ordTreeLeafPath`: canonical `Cslib.BSS.OrdAlgTree` interface for Hopcroft's
  incidence problem.
* `Cslib.Incidence.IndexRect`, `Cslib.Incidence.MonochromaticSignCover`,
  `Cslib.Incidence.MonochromaticSignCover.work`: strict-sign monochromatic rectangle covers and
  their partition-cover work `Φ(P, H)`.
* `Cslib.Incidence.SignCoverCertifiedOrdAlgTree`,
  `Cslib.Incidence.SignCoverCertifiedOrdAlgTree.leafWork`: leaf-cover-certified `OrdAlgTree`
  wrapper taking the monochromatic sign cover as a caller-supplied field (`leafRects`) independent
  of `tree.depth` and operational execution (does not prove [Erickson1996], §4 operational runtime
  extraction `T_A = Ω(Φ)`).
* `Cslib.Incidence.shiftedElekesPts`, `Cslib.Incidence.shiftedElekesHyps`: zero-incidence shifted
  Elekes lattice family in `ℝ²` (`n = 2 * k ^ 3`, `m = k ^ 3`) with `k ^ 4` boundary pairs.
* `Cslib.Incidence.IncidenceBicliqueCover`, `Cslib.Incidence.IncidenceBicliqueCover.work`:
  incidence biclique / twin-slab covers in `ℝ^d`.

## Main results

* `Cslib.Incidence.ordTreeLeafPath_fst_eq_evalFrom`: `ordTreeLeafPath` output agrees with
  `Cslib.BSS.AlgTree.evalFrom`.
* `Cslib.Incidence.SignCoverCertifiedOrdAlgTree.extract_signCover`: unboxes a rejecting leaf's
  `leafRects` into a `MonochromaticSignCover` of matching work.
* `Cslib.Incidence.shiftedElekes_not_hasIncidence`: shifted Elekes instances have zero incidences.
* `Cslib.Incidence.hopcroft_signCover_work_ge_elekes`: unconditional `k ^ 4` (`Ω(n ^ (4 / 3))`)
  Erickson ([Erickson1996], §3) monochromatic sign-cover work lower bound.
* `Cslib.Incidence.signCoverCertifiedOrdAlgTree_leafWork_ge_elekes` and
  `Cslib.Incidence.nonempty_signCoverCertifiedOrdAlgTree`: leaf-cover-certified `OrdAlgTree`
  wrapper corollary and general-`(d, n, m)` non-vacuity witness.
* `Cslib.Incidence.bicliqueCover_work_ge_of_incidenceBound`: `d`-dimensional pure-math premise
  transfer from `SatisfiesIncidenceBound` to `IncidenceBicliqueCover.work`.

## Implementation notes

* `shiftedElekesPts` and `shiftedElekesHyps` remain `@[expose]` with explicit `finProdFinEquiv`
  definitions so downstream concrete witnesses can unfold them directly.
* `card_le_add_of_monotone_pairs` proves the monotone-grid-walk bound `|S| ≤ |π₁(S)| + |π₂(S)|`
  by induction on `|π₁(S)| + |π₂(S)|`, stripping the joint minimum `(a₀, b₀)` at each step.
* `pairwiseSignTree` and `dotPrefixTree` construct an explicit canonical `OrdAlgTree` that tests
  every `(i, j)` pair in `ℝ^d` without divisions, witnessing
  `Nonempty (SignCoverCertifiedOrdAlgTree d n m)`.

## References

* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [J. Erickson, *New lower bounds for Hopcroft's problem*][Erickson1996], §3.
-/

open scoped BigOperators

public section

namespace Cslib.Incidence

open Cslib.BSS (AlgArg AlgTree BranchSem OrdAlgTree PosBranch)

/-! ### Section 1: Hopcroft BSS interface and monochromatic sign covers -/

section HopcroftInterface

variable {d n m : ℕ}

/-- Input coordinate index for Hopcroft's problem on `n` points and `m` hyperplanes in `ℝ^d`. -/
inductive HopcroftCoord (d n m : ℕ) : Type
  /-- Coordinate `c` of point `i`. -/
  | pt (i : Fin n) (c : Fin d)
  /-- Coordinate `c` of the normal vector of hyperplane `j`. -/
  | normal (j : Fin m) (c : Fin d)
  /-- Right-hand-side offset of hyperplane `j`. -/
  | rhs (j : Fin m)
  deriving DecidableEq

/-- Canonical input vector `HopcroftCoord d n m → ℝ` for `Cslib.BSS.OrdAlgTree`. -/
@[expose] def hopcroftInput (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) : HopcroftCoord d n m → ℝ
  | .pt i c => P i c
  | .normal j c => (H j).normal c
  | .rhs j => (H j).rhs

/-- Hopcroft incidence decision predicate: some point `P i` lies on some hyperplane `H j`. -/
@[expose] def HasIncidence (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) : Prop :=
  ∃ (i : Fin n) (j : Fin m), (H j).Contains (P i)

/-- Execute a canonical `Cslib.BSS.OrdAlgTree` from computed values `vals`, returning both its
leaf output and the root-to-leaf branch path `List Bool` identifying the reached leaf. -/
@[expose] noncomputable def ordTreeLeafPath {σ γ : Type*} {k : ℕ} (x : σ → ℝ) (vals : Fin k → ℝ) :
    OrdAlgTree ℝ σ (fun _ => γ) k → Option (γ × List Bool)
  | .leaf out => some (out, [])
  | .comp .add a b next =>
      ordTreeLeafPath x (Fin.snoc vals (a.eval x vals + b.eval x vals)) next
  | .comp .sub a b next =>
      ordTreeLeafPath x (Fin.snoc vals (a.eval x vals - b.eval x vals)) next
  | .comp .mul a b next =>
      ordTreeLeafPath x (Fin.snoc vals (a.eval x vals * b.eval x vals)) next
  | .comp .div a b next =>
      open scoped Classical in
      let bv := b.eval x vals
      if bv = 0 then none
      else ordTreeLeafPath x (Fin.snoc vals (a.eval x vals / bv)) next
  | .branch kind v yes no =>
      open scoped Classical in
      if BranchSem.branchPred kind (v.eval x vals) then
        (ordTreeLeafPath x vals yes).map fun p => (p.fst, true :: p.snd)
      else
        (ordTreeLeafPath x vals no).map fun p => (p.fst, false :: p.snd)

/-- The output projected from `ordTreeLeafPath` agrees with `Cslib.BSS.AlgTree.evalFrom`. -/
theorem ordTreeLeafPath_fst_eq_evalFrom {σ γ : Type*} {k : ℕ} (T : OrdAlgTree ℝ σ (fun _ => γ) k)
    (x : σ → ℝ) (vals : Fin k → ℝ) :
    (ordTreeLeafPath x vals T).map Prod.fst = T.evalFrom x vals := by
  induction T with
  | leaf out =>
    rw [ordTreeLeafPath, AlgTree.evalFrom_leaf]
    rfl
  | comp op a b next ih =>
    cases op with
    | add =>
      rw [ordTreeLeafPath, AlgTree.evalFrom_comp_add]
      exact ih _
    | sub =>
      rw [ordTreeLeafPath, AlgTree.evalFrom_comp_sub]
      exact ih _
    | mul =>
      rw [ordTreeLeafPath, AlgTree.evalFrom_comp_mul]
      exact ih _
    | div =>
      classical
      rw [ordTreeLeafPath, AlgTree.evalFrom_comp_div]
      dsimp only
      split_ifs with h0
      · rfl
      · exact ih _
  | branch kind v yes no ihY ihN =>
    classical
    rw [ordTreeLeafPath, AlgTree.evalFrom_branch]
    split_ifs with hb
    · rw [Option.map_map]
      exact ihY vals
    · rw [Option.map_map]
      exact ihN vals

/-- An index-space rectangle `pts × hyps ⊆ Fin n × Fin m`. -/
structure IndexRect (n m : ℕ) where
  /-- Point indices in the rectangle. -/
  pts : Finset (Fin n)
  /-- Hyperplane indices in the rectangle. -/
  hyps : Finset (Fin m)

/-- Strict-sign monochromatic rectangle cover certifying Hopcroft non-incidence on `(P, H)`
([Erickson1996], §3, combinatorial monochromatic-cover work `Φ(P, H)`). -/
structure MonochromaticSignCover (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) where
  /-- Number of monochromatic rectangles in the cover. -/
  numRects : ℕ
  /-- Point index subset of each rectangle. -/
  ptsRect : Fin numRects → Finset (Fin n)
  /-- Hyperplane index subset of each rectangle. -/
  hypRect : Fin numRects → Finset (Fin m)
  /-- Every point–hyperplane index pair `(i, j)` is covered by at least one rectangle. -/
  covers_all : ∀ i : Fin n, ∀ j : Fin m, ∃ t : Fin numRects, i ∈ ptsRect t ∧ j ∈ hypRect t
  /-- Every rectangle is strictly positive or strictly negative with respect to `(P, H)`. -/
  monochromatic : ∀ t : Fin numRects,
    (∀ i ∈ ptsRect t, ∀ j ∈ hypRect t, (H j).rhs < ∑ c, (H j).normal c * P i c) ∨
    (∀ i ∈ ptsRect t, ∀ j ∈ hypRect t, ∑ c, (H j).normal c * P i c < (H j).rhs)

/-- Total partition-cover work `∑ t, (|U_t| + |V_t|)` of a `MonochromaticSignCover`. -/
@[expose] def MonochromaticSignCover.work {P : Fin n → Fin d → ℝ}
    {H : Fin m → AffineHyperplane d} (C : MonochromaticSignCover P H) : ℕ :=
  ∑ t : Fin C.numRects, ((C.ptsRect t).card + (C.hypRect t).card)

/-- A leaf-cover-certified `Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool` wrapper for
Hopcroft's problem: it pairs a canonical decision tree deciding `HasIncidence` with a
caller-supplied monochromatic sign cover `leafRects π` at every rejecting leaf `π`, completely
independent of `tree.depth` and operational execution. The sign may vary with the input.
Every decider admits the same singleton cover on every path, and duplicating those rectangles
inflates work without changing execution. This wrapper does not formalize an
operational Erickson ([Erickson1996], §4) query-region partitioning algorithm or prove
Theorem 4.2 / Corollary 4.3 runtime extraction (`T_A = Ω(Φ)`), which remains an open
formalization step. -/
structure SignCoverCertifiedOrdAlgTree (d n m : ℕ) where
  /-- Underlying canonical ordered algebraic decision tree. -/
  tree : OrdAlgTree ℝ (HopcroftCoord d n m) (fun _ => Bool)
  /-- `tree` decides Hopcroft's incidence problem on all `(P, H)`. -/
  decides : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d),
    tree.eval (hopcroftInput P H) =
      some (open scoped Classical in decide (HasIncidence P H))
  /-- Caller-supplied monochromatic cover rectangles associated to each leaf path `π`. -/
  leafRects : List Bool → List (IndexRect n m)
  /-- On every non-incident input reaching leaf path `π`, `leafRects π` covers `Fin n × Fin m`. -/
  leaf_covers : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) (π : List Bool),
    ordTreeLeafPath (hopcroftInput P H) Fin.elim0 tree = some (false, π) →
    ∀ i : Fin n, ∀ j : Fin m, ∃ r ∈ leafRects π, i ∈ r.pts ∧ j ∈ r.hyps
  /-- On every non-incident input reaching leaf path `π`, each rectangle in `leafRects π` is
  strictly sign-monochromatic. -/
  input_monochromatic : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) (π : List Bool),
    ordTreeLeafPath (hopcroftInput P H) Fin.elim0 tree = some (false, π) →
    ∀ r ∈ leafRects π,
      (∀ i ∈ r.pts, ∀ j ∈ r.hyps, (H j).rhs < ∑ c, (H j).normal c * P i c) ∨
      (∀ i ∈ r.pts, ∀ j ∈ r.hyps, ∑ c, (H j).normal c * P i c < (H j).rhs)

/-- Total monochromatic cover work of the caller-supplied rectangles `leafRects π` at leaf path
`π` of a `SignCoverCertifiedOrdAlgTree` (independent of `tree.depth`). -/
@[expose] def SignCoverCertifiedOrdAlgTree.leafWork
    (A : SignCoverCertifiedOrdAlgTree d n m) (π : List Bool) : ℕ :=
  ((A.leafRects π).map fun r => r.pts.card + r.hyps.card).sum

/-- Every non-incident input `(P, H)` reaches a unique rejecting leaf `π` of `A.tree` and unboxes
its caller-supplied `leafRects π` as a `MonochromaticSignCover P H` with work `A.leafWork π`. -/
theorem SignCoverCertifiedOrdAlgTree.extract_signCover
    (A : SignCoverCertifiedOrdAlgTree d n m)
    {P : Fin n → Fin d → ℝ} {H : Fin m → AffineHyperplane d}
    (hno : ¬ HasIncidence P H) :
    ∃ (π : List Bool) (C : MonochromaticSignCover P H),
      ordTreeLeafPath (hopcroftInput P H) Fin.elim0 A.tree = some (false, π) ∧
      C.work = A.leafWork π := by
  classical
  have heval := A.decides P H
  have hdec : (open scoped Classical in decide (HasIncidence P H)) = false := by
    simp [hno]
  rw [hdec] at heval
  have hfst := ordTreeLeafPath_fst_eq_evalFrom A.tree (hopcroftInput P H) Fin.elim0
  change (ordTreeLeafPath (hopcroftInput P H) Fin.elim0 A.tree).map Prod.fst =
    A.tree.eval (hopcroftInput P H) at hfst
  rw [heval] at hfst
  cases hpath : ordTreeLeafPath (hopcroftInput P H) Fin.elim0 A.tree with
  | none =>
    rw [hpath] at hfst
    cases hfst
  | some outπ =>
    rcases outπ with ⟨out, π⟩
    rw [hpath, Option.map_some] at hfst
    have hout : out = false := Option.some.inj hfst
    subst hout
    let L := A.leafRects π
    let C : MonochromaticSignCover P H :=
      { numRects := L.length
        ptsRect := fun t => (L.get t).pts
        hypRect := fun t => (L.get t).hyps
        covers_all := fun i j => by
          rcases A.leaf_covers P H π hpath i j with ⟨r, hr, hi, hj⟩
          rcases List.mem_iff_get.mp hr with ⟨t, rfl⟩
          exact ⟨t, hi, hj⟩
        monochromatic := fun t =>
          A.input_monochromatic P H π hpath (L.get t) (List.get_mem L t) }
    refine ⟨π, C, rfl, ?_⟩
    unfold MonochromaticSignCover.work SignCoverCertifiedOrdAlgTree.leafWork
    change ∑ t : Fin L.length, ((L.get t).pts.card + (L.get t).hyps.card) =
      (L.map fun r => r.pts.card + r.hyps.card).sum
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_get (by simp) fun i _ _ => ?_
    simp

end HopcroftInterface

/-! ### Section 2: Erickson §3 monochromatic sign-cover lower bound on shifted Elekes lattices -/

/-- Elementary monotone-grid-walk lemma: if `S ⊆ A ×ˢ B` is monotone with respect to `ℕ` orders
(`(a₁, b₁), (a₂, b₂) ∈ S ∧ a₁ < a₂ → b₁ ≤ b₂`), then `S.card ≤ A.card + B.card`. -/
private theorem card_le_add_of_monotone_pairs :
    ∀ (N : ℕ) (S : Finset (ℕ × ℕ)),
      (S.image Prod.fst).card + (S.image Prod.snd).card ≤ N →
      (∀ p ∈ S, ∀ q ∈ S, p.fst < q.fst → p.snd ≤ q.snd) →
      S.card ≤ (S.image Prod.fst).card + (S.image Prod.snd).card := by
  intro N
  induction N with
  | zero =>
    intro S hN _
    have h0 : (S.image Prod.fst).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.image_eq_empty] at h0
    simp [h0]
  | succ N ih =>
    intro S hN hmono
    by_cases hS : S = ∅
    · simp [hS]
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
      set A := S.image Prod.fst
      set B := S.image Prod.snd
      have hAne : A.Nonempty := hSne.image Prod.fst
      have hBne : B.Nonempty := hSne.image Prod.snd
      let a₀ := A.min' hAne
      let b₀ := B.min' hBne
      have ha₀_mem : a₀ ∈ A := Finset.min'_mem A hAne
      have hb₀_mem : b₀ ∈ B := Finset.min'_mem B hBne
      have ha₀_le : ∀ p ∈ S, a₀ ≤ p.fst := fun p hp =>
        Finset.min'_le A p.fst (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hb₀_le : ∀ p ∈ S, b₀ ≤ p.snd := fun p hp =>
        Finset.min'_le B p.snd (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      -- Phase 1: Monotonicity forces the joint minimum `(a₀, b₀)` to lie in `S`
      have hab_mem : (a₀, b₀) ∈ S := by
        rcases Finset.mem_image.mp ha₀_mem with ⟨p, hpS, hpa⟩
        rcases Finset.mem_image.mp hb₀_mem with ⟨q, hqS, hqb⟩
        by_cases hpb : p.snd = b₀
        · exact (Prod.ext hpa hpb : p = (a₀, b₀)) ▸ hpS
        · by_cases hqa : q.fst = a₀
          · exact (Prod.ext hqa hqb : q = (a₀, b₀)) ▸ hqS
          · exfalso
            have hle := ha₀_le q hqS
            have hb_le := hmono p hpS q hqS (by omega)
            have hb_ge := hb₀_le p hpS
            omega
      -- Phase 2: Erasing `(a₀, b₀)` strictly drops at least one projection cardinality
      let S' := S.erase (a₀, b₀)
      have hS'_sub : S' ⊆ S := Finset.erase_subset _ _
      have hS'_mono : ∀ p ∈ S', ∀ q ∈ S', p.fst < q.fst → p.snd ≤ q.snd :=
        fun p hp q hq => hmono p (hS'_sub hp) q (hS'_sub hq)
      have hA'_sub : S'.image Prod.fst ⊆ A := Finset.image_subset_image hS'_sub
      have hB'_sub : S'.image Prod.snd ⊆ B := Finset.image_subset_image hS'_sub
      have hdrop : a₀ ∉ S'.image Prod.fst ∨ b₀ ∉ S'.image Prod.snd := by
        by_contra hboth
        push Not at hboth
        rcases Finset.mem_image.mp hboth.left with ⟨p, hpS', hpa⟩
        rcases Finset.mem_image.mp hboth.right with ⟨q, hqS', hqb⟩
        have hpS : p ∈ S := hS'_sub hpS'
        have hqS : q ∈ S := hS'_sub hqS'
        have hp_ne : p ≠ (a₀, b₀) := (Finset.mem_erase.mp hpS').left
        have hq_ne : q ≠ (a₀, b₀) := (Finset.mem_erase.mp hqS').left
        have hpb_ne : p.snd ≠ b₀ := fun h => hp_ne (Prod.ext hpa h)
        have hqa_ne : q.fst ≠ a₀ := fun h => hq_ne (Prod.ext h hqb)
        have hpb_ge := hb₀_le p hpS
        have hqa_ge := ha₀_le q hqS
        have hle := hmono p hpS q hqS (by omega)
        omega
      have hsum_lt : (S'.image Prod.fst).card + (S'.image Prod.snd).card + 1 ≤
          A.card + B.card := by
        rcases hdrop with ha_not | hb_not
        · have hA'_lt : (S'.image Prod.fst).card < A.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hA'_sub, fun heq => ha_not (heq ▸ ha₀_mem)⟩)
          have hB'_le : (S'.image Prod.snd).card ≤ B.card := Finset.card_le_card hB'_sub
          omega
        · have hA'_le : (S'.image Prod.fst).card ≤ A.card := Finset.card_le_card hA'_sub
          have hB'_lt : (S'.image Prod.snd).card < B.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hB'_sub, fun heq => hb_not (heq ▸ hb₀_mem)⟩)
          omega
      have hih := ih S' (by omega) hS'_mono
      have hcard_S : S.card = S'.card + 1 := (Finset.card_erase_add_one hab_mem).symm
      omega

/-- Shifted Elekes point family in `ℝ²` (`2 * k ^ 3` points, coordinates `(x, y)` for
`x < k, y < 2 * k ^ 2`). -/
@[expose] def shiftedElekesPts (k : ℕ) : Fin (2 * k ^ 3) → Fin 2 → ℝ := fun idx =>
  let xy := finProdFinEquiv.symm (idx.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
  ![(xy.fst.val : ℝ), (xy.snd.val : ℝ)]

/-- Shifted Elekes hyperplane family in `ℝ²` (`k ^ 3` lines `(-a) * x + y = b - 1 / 2` for
`a < k, b < k ^ 2`), having zero incidences with `shiftedElekesPts k` and `k ^ 4` strict-positive
boundary pairs `y = a * x + b`. -/
@[expose] noncomputable def shiftedElekesHyps (k : ℕ) :
    Fin (k ^ 3) → AffineHyperplane 2 := fun idx =>
  let ab := finProdFinEquiv.symm (idx.cast (by ring : k ^ 3 = k * k ^ 2))
  ⟨![-(ab.fst.val : ℝ), 1], (ab.snd.val : ℝ) - 1 / 2⟩

/-- The shifted Elekes instance has zero point–hyperplane incidences for every `k : ℕ`. -/
theorem shiftedElekes_not_hasIncidence (k : ℕ) :
    ¬ HasIncidence (shiftedElekesPts k) (shiftedElekesHyps k) := by
  rintro ⟨i, j, hinc⟩
  unfold AffineHyperplane.Contains shiftedElekesPts shiftedElekesHyps at hinc
  dsimp only at hinc
  set xy := finProdFinEquiv.symm (i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
  set ab := finProdFinEquiv.symm (j.cast (by ring : k ^ 3 = k * k ^ 2))
  rw [Fin.sum_univ_two] at hinc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hinc
  let lhs : ℤ := (xy.snd.val : ℤ) - (ab.fst.val : ℤ) * (xy.fst.val : ℤ)
  have hint : (2 : ℤ) * lhs = (2 : ℤ) * (ab.snd.val : ℤ) - 1 := by
    have hr : (2 : ℝ) * ((xy.snd.val : ℝ) - (ab.fst.val : ℝ) * (xy.fst.val : ℝ)) =
        (2 : ℝ) * (ab.snd.val : ℝ) - 1 := by linarith
    have hr' : (((2 : ℤ) * lhs : ℤ) : ℝ) = (((2 : ℤ) * (ab.snd.val : ℤ) - 1 : ℤ) : ℝ) := by
      dsimp only [lhs]
      push_cast
      exact hr
    exact Int.cast_injective hr'
  omega

/-- **Unconditional `Ω(n^(4/3))` Hopcroft Monochromatic Sign-Cover Lower Bound**
([Erickson1996], §3): via convex upper-envelope slope monotonicity (`I_bdry(U, V) ≤ |U| + |V|`)
on the zero-incidence shifted Elekes lattice (`n = 2 * k ^ 3`, `m = k ^ 3`), every
`MonochromaticSignCover` has work at least `k ^ 4` (`Φ(P_k, H_k) ≥ k ^ 4 = Ω(n ^ (4 / 3))`). -/
theorem hopcroft_signCover_work_ge_elekes (k : ℕ)
    (C : MonochromaticSignCover (shiftedElekesPts k) (shiftedElekesHyps k)) :
    k ^ 4 ≤ C.work := by
  classical
  let ptCoord : Fin (2 * k ^ 3) → Fin k × Fin (2 * k ^ 2) := fun i =>
    finProdFinEquiv.symm (i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
  let hypCoord : Fin (k ^ 3) → Fin k × Fin (k ^ 2) := fun j =>
    finProdFinEquiv.symm (j.cast (by ring : k ^ 3 = k * k ^ 2))
  let isBdry : Fin (2 * k ^ 3) × Fin (k ^ 3) → Prop := fun ij =>
    (ptCoord ij.fst).snd.val = (hypCoord ij.snd).fst.val * (ptCoord ij.fst).fst.val +
      (hypCoord ij.snd).snd.val
  let B : Finset (Fin (2 * k ^ 3) × Fin (k ^ 3)) :=
    (Finset.univ ×ˢ Finset.univ).filter isBdry
  -- Phase 1: Count the `k ^ 4` boundary pairs `y = a * x + b`
  have hB_card : B.card = k ^ 4 := by
    let Φ : (Fin k × Fin (k ^ 2)) × Fin k → Fin (2 * k ^ 3) × Fin (k ^ 3) := fun ⟨⟨a, b⟩, x⟩ =>
      have hy : a.val * x.val + b.val < 2 * k ^ 2 := by
        have hax : a.val * x.val < k * k := Nat.mul_lt_mul'' a.isLt x.isLt
        have hb : b.val < k ^ 2 := b.isLt
        nlinarith
      ((finProdFinEquiv (x, ⟨a.val * x.val + b.val, hy⟩)).cast
          (by ring : k * (2 * k ^ 2) = 2 * k ^ 3),
       (finProdFinEquiv (a, b)).cast (by ring : k * k ^ 2 = k ^ 3))
    have hcard : B.card = Fintype.card ((Fin k × Fin (k ^ 2)) × Fin k) := by
      symm
      refine Finset.card_bij (fun z _ => Φ z) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, x⟩ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        simp only [isBdry, ptCoord, hypCoord, Φ, Fin.cast_cast, Fin.cast_eq_self,
          Equiv.symm_apply_apply]
      · intro ⟨⟨a₁, b₁⟩, x₁⟩ _ ⟨⟨a₂, b₂⟩, x₂⟩ _ heq
        rcases Prod.ext_iff.mp heq with ⟨hp, hh⟩
        have hh' : (a₁, b₁) = (a₂, b₂) := by
          simpa only [hypCoord, Φ, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] using
            congrArg hypCoord hh
        have hp' : x₁ = x₂ := by
          simpa only [ptCoord, Φ, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] using
            congrArg (fun i => (ptCoord i).fst) hp
        rcases Prod.ext_iff.mp hh' with ⟨rfl, rfl⟩
        rw [hp']
      · intro ij hij
        rw [Finset.mem_filter] at hij
        let x := (ptCoord ij.fst).fst
        let y := (ptCoord ij.fst).snd
        let a := (hypCoord ij.snd).fst
        let b := (hypCoord ij.snd).snd
        refine ⟨((a, b), x), Finset.mem_univ _, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
        · have hyeq : y.val = a.val * x.val + b.val := hij.right
          have hpair :
              (x, (⟨a.val * x.val + b.val, by
                rw [← hyeq]
                exact y.isLt⟩ : Fin (2 * k ^ 2))) = ptCoord ij.fst :=
            Prod.ext rfl (Fin.ext hyeq.symm)
          have h1 := congrArg (fun p => (finProdFinEquiv p).val) hpair
          simp only [ptCoord, Equiv.apply_symm_apply, Fin.val_cast] at h1
          simpa only [Φ, Fin.val_cast] using h1
        · have h1 : (finProdFinEquiv (hypCoord ij.snd)).val = ij.snd.val := by
            simp only [hypCoord, Equiv.apply_symm_apply, Fin.val_cast]
          simpa only [Φ, Fin.val_cast] using h1
    rw [hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  -- Phase 2: Characterize strictly positive pairs as `a * x + b ≤ y`
  have hpos_iff : ∀ i j,
      (shiftedElekesHyps k j).rhs <
        ∑ c, (shiftedElekesHyps k j).normal c * shiftedElekesPts k i c ↔
      (hypCoord j).fst.val * (ptCoord i).fst.val + (hypCoord j).snd.val ≤ (ptCoord i).snd.val := by
    intro i j
    unfold shiftedElekesPts shiftedElekesHyps
    dsimp only
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    change (hypCoord j).snd.val - (1 / 2 : ℝ) <
        -((hypCoord j).fst.val : ℝ) * ((ptCoord i).fst.val : ℝ) + ((ptCoord i).snd.val : ℝ) ↔ _
    constructor
    · intro hlt
      have h2 : (2 : ℤ) * ((hypCoord j).snd.val : ℤ) - 1 <
          (2 : ℤ) * ((ptCoord i).snd.val : ℤ) -
            (2 : ℤ) * ((hypCoord j).fst.val : ℤ) * ((ptCoord i).fst.val : ℤ) := by
        have hr : (2 : ℝ) * ((hypCoord j).snd.val : ℝ) - 1 <
            (2 : ℝ) * ((ptCoord i).snd.val : ℝ) -
              (2 : ℝ) * ((hypCoord j).fst.val : ℝ) * ((ptCoord i).fst.val : ℝ) := by linarith
        exact_mod_cast hr
      zify
      nlinarith
    · intro hle
      have hr : ((hypCoord j).fst.val : ℝ) * ((ptCoord i).fst.val : ℝ) +
          ((hypCoord j).snd.val : ℝ) ≤ ((ptCoord i).snd.val : ℝ) := by
        exact_mod_cast hle
      linarith
  -- Phase 3: Bound boundary pairs covered by each monochromatic rectangle via slope monotonicity
  have hrect_bound : ∀ t : Fin C.numRects,
      (B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card ≤
        (C.ptsRect t).card + (C.hypRect t).card := by
    intro t
    rcases C.monochromatic t with hpos | hneg
    · let R := B ∩ (C.ptsRect t ×ˢ C.hypRect t)
      let xMap : Fin (2 * k ^ 3) → ℕ := fun i => (ptCoord i).fst.val
      let aMap : Fin (k ^ 3) → ℕ := fun j => (hypCoord j).fst.val
      let S : Finset (ℕ × ℕ) := R.image fun ij => (xMap ij.fst, aMap ij.snd)
      have hge : ∀ i ∈ C.ptsRect t, ∀ j ∈ C.hypRect t,
          (hypCoord j).fst.val * (ptCoord i).fst.val + (hypCoord j).snd.val ≤
            (ptCoord i).snd.val :=
        fun i hi j hj => (hpos_iff i j).mp (hpos i hi j hj)
      have hinj : Set.InjOn (fun ij : Fin (2 * k ^ 3) × Fin (k ^ 3) => (xMap ij.fst, aMap ij.snd))
          (R : Set (Fin (2 * k ^ 3) × Fin (k ^ 3))) := by
        intro ij₁ h1 ij₂ h2 heq
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_product] at h1 h2
        rcases Prod.ext_iff.mp heq with ⟨hx_eq, ha_eq⟩
        have hb₁ : (ptCoord ij₁.fst).snd.val =
            (hypCoord ij₁.snd).fst.val * (ptCoord ij₁.fst).fst.val +
              (hypCoord ij₁.snd).snd.val := h1.left.right
        have hb₂ : (ptCoord ij₂.fst).snd.val =
            (hypCoord ij₂.snd).fst.val * (ptCoord ij₂.fst).fst.val +
              (hypCoord ij₂.snd).snd.val := h2.left.right
        have h12 := hge ij₁.fst (Finset.mem_product.mp h1.right).left
          ij₂.snd (Finset.mem_product.mp h2.right).right
        have h21 := hge ij₂.fst (Finset.mem_product.mp h2.right).left
          ij₁.snd (Finset.mem_product.mp h1.right).right
        have hx_val : (ptCoord ij₁.fst).fst.val = (ptCoord ij₂.fst).fst.val := hx_eq
        have ha_val : (hypCoord ij₁.snd).fst.val = (hypCoord ij₂.snd).fst.val := ha_eq
        have hb_eq : (hypCoord ij₁.snd).snd.val = (hypCoord ij₂.snd).snd.val := by
          rw [← hx_val, ← ha_val] at hb₂
          rw [← ha_val] at h12
          rw [← hx_val] at h21
          omega
        have hy_eq : (ptCoord ij₁.fst).snd.val = (ptCoord ij₂.fst).snd.val := by
          rw [hb₁, hb₂, hx_val, ha_val, hb_eq]
        have hi_eq : ij₁.fst = ij₂.fst := by
          have := congrArg finProdFinEquiv
            (Prod.ext (Fin.ext hx_eq) (Fin.ext hy_eq) : ptCoord ij₁.fst = ptCoord ij₂.fst)
          simp only [ptCoord, Equiv.apply_symm_apply] at this
          exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val this)
        have hj_eq : ij₁.snd = ij₂.snd := by
          have := congrArg finProdFinEquiv
            (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq) : hypCoord ij₁.snd = hypCoord ij₂.snd)
          simp only [hypCoord, Equiv.apply_symm_apply] at this
          exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val this)
        exact Prod.ext hi_eq hj_eq
      have hmono : ∀ p ∈ S, ∀ q ∈ S, p.fst < q.fst → p.snd ≤ q.snd := by
        intro p hp q hq hlt
        rcases Finset.mem_image.mp hp with ⟨ij₁, h1, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨ij₂, h2, rfl⟩
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_product] at h1 h2
        have hb₁ : (ptCoord ij₁.fst).snd.val =
            (hypCoord ij₁.snd).fst.val * (ptCoord ij₁.fst).fst.val +
              (hypCoord ij₁.snd).snd.val := h1.left.right
        have hb₂ : (ptCoord ij₂.fst).snd.val =
            (hypCoord ij₂.snd).fst.val * (ptCoord ij₂.fst).fst.val +
              (hypCoord ij₂.snd).snd.val := h2.left.right
        have h12 := hge ij₁.fst (Finset.mem_product.mp h1.right).left
          ij₂.snd (Finset.mem_product.mp h2.right).right
        have h21 := hge ij₂.fst (Finset.mem_product.mp h2.right).left
          ij₁.snd (Finset.mem_product.mp h1.right).right
        dsimp only [xMap, aMap] at hlt ⊢
        have hcross : (hypCoord ij₁.snd).fst.val * (ptCoord ij₂.fst).fst.val +
            (hypCoord ij₂.snd).fst.val * (ptCoord ij₁.fst).fst.val ≤
            (hypCoord ij₁.snd).fst.val * (ptCoord ij₁.fst).fst.val +
            (hypCoord ij₂.snd).fst.val * (ptCoord ij₂.fst).fst.val := by omega
        by_contra hgt
        have ha_gt : (hypCoord ij₂.snd).fst.val < (hypCoord ij₁.snd).fst.val := by omega
        zify at hcross hlt ha_gt
        nlinarith
      have hR_card : (B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card = S.card :=
        (Finset.card_image_of_injOn hinj).symm
      have hS_le := card_le_add_of_monotone_pairs _ S le_rfl hmono
      have hA_le : (S.image Prod.fst).card ≤ (C.ptsRect t).card :=
        (Finset.card_le_card (t := (C.ptsRect t).image xMap) fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨p, hpS, rfl⟩
          rcases Finset.mem_image.mp hpS with ⟨ij, hijR, rfl⟩
          exact Finset.mem_image.mpr ⟨ij.fst,
            (Finset.mem_product.mp (Finset.mem_inter.mp hijR).right).left, rfl⟩).trans
          Finset.card_image_le
      have hB_le : (S.image Prod.snd).card ≤ (C.hypRect t).card :=
        (Finset.card_le_card (t := (C.hypRect t).image aMap) fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨p, hpS, rfl⟩
          rcases Finset.mem_image.mp hpS with ⟨ij, hijR, rfl⟩
          exact Finset.mem_image.mpr ⟨ij.snd,
            (Finset.mem_product.mp (Finset.mem_inter.mp hijR).right).right, rfl⟩).trans
          Finset.card_image_le
      omega
    · have hempty : B ∩ (C.ptsRect t ×ˢ C.hypRect t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ij hij
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_product] at hij
        have hstrict := hneg ij.fst (Finset.mem_product.mp hij.right).left
          ij.snd (Finset.mem_product.mp hij.right).right
        have hge_bdry : (hypCoord ij.snd).fst.val * (ptCoord ij.fst).fst.val +
            (hypCoord ij.snd).snd.val ≤ (ptCoord ij.fst).snd.val :=
          le_of_eq hij.left.right.symm
        have hpos_bdry := (hpos_iff ij.fst ij.snd).mpr hge_bdry
        linarith
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  -- Phase 4: Sum rectangle bounds over all `t : Fin C.numRects`
  have hcover : B ⊆ Finset.univ.biUnion fun t : Fin C.numRects =>
      B ∩ (C.ptsRect t ×ˢ C.hypRect t) := by
    intro ij hij
    rcases C.covers_all ij.fst ij.snd with ⟨t, hi, hj⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
      Finset.mem_inter.mpr ⟨hij, Finset.mem_product.mpr ⟨hi, hj⟩⟩⟩
  calc k ^ 4
      = B.card := hB_card.symm
    _ ≤ (Finset.univ.biUnion fun t : Fin C.numRects =>
          B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card := Finset.card_le_card hcover
    _ ≤ ∑ t : Fin C.numRects, (B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card := Finset.card_biUnion_le
    _ ≤ ∑ t : Fin C.numRects, ((C.ptsRect t).card + (C.hypRect t).card) :=
          Finset.sum_le_sum fun t _ => hrect_bound t
    _ = C.work := rfl

/-- Leaf-cover-certified `Cslib.BSS.OrdAlgTree` wrapper corollary of
`hopcroft_signCover_work_ge_elekes`: for any `SignCoverCertifiedOrdAlgTree` deciding Hopcroft's
problem on `n = 2 * k ^ 3` points and `m = k ^ 3` lines in `ℝ²`, the rejecting leaf `π` reached on
the zero-incidence shifted Elekes instance has caller-supplied cover work `k ^ 4 ≤ A.leafWork π`.
This bounds only the caller-supplied `leafRects π` (independent of `A.tree.depth`) and does not
prove Erickson ([Erickson1996], §4, Theorem 4.2, Corollary 4.3) operational query-region
partition-graph runtime extraction (`T_A = Ω(Φ)`), which remains open. -/
theorem signCoverCertifiedOrdAlgTree_leafWork_ge_elekes (k : ℕ)
    (A : SignCoverCertifiedOrdAlgTree 2 (2 * k ^ 3) (k ^ 3)) :
    ∃ π : List Bool,
      ordTreeLeafPath (hopcroftInput (shiftedElekesPts k) (shiftedElekesHyps k)) Fin.elim0 A.tree =
        some (false, π) ∧
      k ^ 4 ≤ A.leafWork π := by
  obtain ⟨π, C, hpath, hwork⟩ :=
    A.extract_signCover (shiftedElekes_not_hasIncidence k)
  exact ⟨π, hpath, hwork ▸ hopcroft_signCover_work_ge_elekes k C⟩

/-! ### Section 3: General non-vacuity witness for `SignCoverCertifiedOrdAlgTree` -/

section NonVacuityWitness

variable {d n m : ℕ}

/-- Helper tree accumulating `∑ c : Fin k, (H j).normal c * P i c` into an `AlgArg` and passing it
at the updated scope to `cont`. -/
private def dotPrefixTree (i : Fin n) (j : Fin m) :
    (k : ℕ) → k ≤ d → {off : ℕ} → AlgArg ℝ (HopcroftCoord d n m) off →
    (∀ {off' : ℕ}, AlgArg ℝ (HopcroftCoord d n m) off' →
      OrdAlgTree ℝ (HopcroftCoord d n m) (fun _ => Bool) off') →
    OrdAlgTree ℝ (HopcroftCoord d n m) (fun _ => Bool) off
  | 0, _, _, acc, cont => cont acc
  | k + 1, hk, off, acc, cont =>
      .comp .mul (.input (.normal j ⟨k, hk⟩)) (.input (.pt i ⟨k, hk⟩))
        (.comp .add acc.castSucc (.val (Fin.last off))
          (dotPrefixTree i j k (Nat.le_of_succ_le hk) (.val (Fin.last (off + 1))) cont))

private theorem ordTreeLeafPath_dotPrefixTree
    (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d)
    (i : Fin n) (j : Fin m)
    (cont : ∀ {off' : ℕ}, AlgArg ℝ (HopcroftCoord d n m) off' →
      OrdAlgTree ℝ (HopcroftCoord d n m) (fun _ => Bool) off') :
    ∀ (k : ℕ) (hk : k ≤ d) {off : ℕ} (acc : AlgArg ℝ (HopcroftCoord d n m) off)
      (vals : Fin off → ℝ),
      ∃ (off' : ℕ) (acc' : AlgArg ℝ (HopcroftCoord d n m) off') (vals' : Fin off' → ℝ),
        acc'.eval (hopcroftInput P H) vals' =
          acc.eval (hopcroftInput P H) vals +
            ∑ c : Fin k, (H j).normal ⟨c.val, lt_of_lt_of_le c.isLt hk⟩ *
              P i ⟨c.val, lt_of_lt_of_le c.isLt hk⟩ ∧
        ordTreeLeafPath (hopcroftInput P H) vals (dotPrefixTree i j k hk acc cont) =
          ordTreeLeafPath (hopcroftInput P H) vals' (cont acc') := by
  intro k
  induction k with
  | zero =>
    intro hk off acc vals
    exact ⟨off, acc, vals, by simp, rfl⟩
  | succ k ih =>
    intro hk off acc vals
    let x := hopcroftInput P H
    let prodVal : ℝ := (H j).normal ⟨k, hk⟩ * P i ⟨k, hk⟩
    let vals1 : Fin (off + 1) → ℝ := Fin.snoc vals prodVal
    let sumVal : ℝ := acc.eval x vals + prodVal
    let vals2 : Fin (off + 2) → ℝ := Fin.snoc vals1 sumVal
    obtain ⟨off', acc', vals', heval', hpath⟩ :=
      ih (Nat.le_of_succ_le hk) (.val (Fin.last (off + 1))) vals2
    refine ⟨off', acc', vals', ?_, ?_⟩
    · rw [heval', AlgArg.eval_val]
      simp only [vals2, Fin.snoc_last, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      dsimp only [sumVal, prodVal, x]
      ring
    · rw [dotPrefixTree, ordTreeLeafPath, ordTreeLeafPath]
      simp only [AlgArg.eval_input, AlgArg.eval_val, AlgArg.eval_castSucc, hopcroftInput]
      change ordTreeLeafPath x (Fin.snoc vals1 (acc.eval x vals + vals1 (Fin.last off)))
          (dotPrefixTree i j k (Nat.le_of_succ_le hk) (.val (Fin.last (off + 1))) cont) = _
      simpa only [vals1, Fin.snoc_last] using hpath

/-- Decision tree testing every `(i, j) ∈ pairs` for strict inequality (`>` vs `<` vs `=`). -/
private def pairwiseSignTree :
    List (Fin n × Fin m) → {off : ℕ} → OrdAlgTree ℝ (HopcroftCoord d n m) (fun _ => Bool) off
  | [], _ => .leaf false
  | (i, j) :: rest, _ =>
      dotPrefixTree i j d le_rfl (.const 0) fun {off'} dotArg =>
        .comp .sub dotArg (.input (.rhs j))
          (.branch .pos (.val (Fin.last off'))
            (pairwiseSignTree rest)
            (.comp .sub (.input (.rhs j)) dotArg.castSucc
              (.branch .pos (.val (Fin.last (off' + 1)))
                (pairwiseSignTree rest)
                (.leaf true))))

private theorem ordTreeLeafPath_pairwiseSignTree
    (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) :
    ∀ (pairs : List (Fin n × Fin m)) {off : ℕ} (vals : Fin off → ℝ),
      ∃ π : List Bool,
        ordTreeLeafPath (hopcroftInput P H) vals (pairwiseSignTree pairs) =
          some (open scoped Classical in
            decide (∃ ij ∈ pairs, (H ij.snd).Contains (P ij.fst)), π) := by
  classical
  intro pairs
  induction pairs with
  | nil =>
    intro off vals
    exact ⟨[], by simp [pairwiseSignTree, ordTreeLeafPath]⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro off vals
    let x := hopcroftInput P H
    obtain ⟨off', dotArg, vals', hdot_eval, hdot_path⟩ :=
      ordTreeLeafPath_dotPrefixTree P H i j
        (fun {off'} dotArg =>
          .comp .sub dotArg (.input (.rhs j))
            (.branch .pos (.val (Fin.last off'))
              (pairwiseSignTree rest)
              (.comp .sub (.input (.rhs j)) dotArg.castSucc
                (.branch .pos (.val (Fin.last (off' + 1)))
                  (pairwiseSignTree rest)
                  (.leaf true)))))
        d le_rfl (.const 0) vals
    have hs : dotArg.eval x vals' = ∑ c : Fin d, (H j).normal c * P i c := by
      simpa using hdot_eval
    let s := ∑ c : Fin d, (H j).normal c * P i c
    let r := (H j).rhs
    let vals1 : Fin (off' + 1) → ℝ := Fin.snoc vals' (s - r)
    let vals2 : Fin (off' + 2) → ℝ := Fin.snoc vals1 (r - s)
    -- Unfold the two sign branches comparing `s` against `r`
    have hstep : ordTreeLeafPath x vals (pairwiseSignTree ((i, j) :: rest)) =
        if 0 < s - r then
          (ordTreeLeafPath x vals1 (pairwiseSignTree rest)).map
            fun p => (p.fst, true :: p.snd)
        else if 0 < r - s then
          ((ordTreeLeafPath x vals2 (pairwiseSignTree rest)).map
            fun p => (p.fst, true :: p.snd)).map fun p => (p.fst, false :: p.snd)
        else
          some (true, [false, false]) := by
      rw [pairwiseSignTree, hdot_path, ordTreeLeafPath, ordTreeLeafPath]
      simp only [AlgArg.eval_input, AlgArg.eval_val, Cslib.BSS.branchPred_pos, hopcroftInput]
      have hsub1 : dotArg.eval (hopcroftInput P H) vals' - (H j).rhs = s - r := by
        change dotArg.eval x vals' - r = s - r
        rw [hs]
      rw [hsub1]
      change (if 0 < vals1 (Fin.last off') then
          (ordTreeLeafPath x vals1 (pairwiseSignTree rest)).map
            fun p => (p.fst, true :: p.snd)
        else
          (ordTreeLeafPath x vals1
            (.comp .sub (.input (.rhs j)) dotArg.castSucc
              (.branch .pos (.val (Fin.last (off' + 1)))
                (pairwiseSignTree rest)
                (.leaf true)))).map fun p => (p.fst, false :: p.snd)) = _
      simp only [vals1, Fin.snoc_last]
      split_ifs with hgt hlt
      · rfl
      · rw [ordTreeLeafPath, ordTreeLeafPath]
        simp only [AlgArg.eval_input, AlgArg.eval_val, AlgArg.eval_castSucc,
          Cslib.BSS.branchPred_pos, x, hopcroftInput, hs, Fin.snoc_last]
        change Option.map (fun p => (p.1, false :: p.2))
            (if 0 < r - s then
              (ordTreeLeafPath x vals2 (pairwiseSignTree rest)).map fun p => (p.1, true :: p.2)
            else
              (ordTreeLeafPath x vals2 (.leaf true)).map fun p => (p.1, false :: p.2)) = _
        simp only [hlt, ↓reduceIte]
        rfl
      · rw [ordTreeLeafPath, ordTreeLeafPath]
        simp only [AlgArg.eval_input, AlgArg.eval_val, AlgArg.eval_castSucc,
          Cslib.BSS.branchPred_pos, x, hopcroftInput, hs, Fin.snoc_last]
        change Option.map (fun p => (p.1, false :: p.2))
            (if 0 < r - s then
              (ordTreeLeafPath x vals2 (pairwiseSignTree rest)).map fun p => (p.1, true :: p.2)
            else
              (ordTreeLeafPath x vals2 (.leaf true)).map fun p => (p.1, false :: p.2)) = _
        simp only [hlt, ↓reduceIte, ordTreeLeafPath, Option.map_some]
    change ∃ π, ordTreeLeafPath x vals (pairwiseSignTree ((i, j) :: rest)) = _
    rw [hstep]
    split_ifs with hgt hlt
    · obtain ⟨π', hπ'⟩ := ih vals1
      refine ⟨true :: π', ?_⟩
      rw [hπ', Option.map_some]
      have hnot : ¬ (H j).Contains (P i) := by
        unfold AffineHyperplane.Contains
        dsimp only [s, r] at hgt
        linarith
      simp [hnot]
    · obtain ⟨π', hπ'⟩ := ih vals2
      refine ⟨false :: true :: π', ?_⟩
      rw [hπ', Option.map_some, Option.map_some]
      have hnot : ¬ (H j).Contains (P i) := by
        unfold AffineHyperplane.Contains
        dsimp only [s, r] at hlt
        linarith
      simp [hnot]
    · refine ⟨[false, false], ?_⟩
      have heq : (H j).Contains (P i) := by
        unfold AffineHyperplane.Contains
        dsimp only [s, r] at hgt hlt
        linarith
      simp [heq]

end NonVacuityWitness

/-- **General Non-Vacuity Witness for `SignCoverCertifiedOrdAlgTree`:** for every `d, n, m : ℕ`,
there exists a `SignCoverCertifiedOrdAlgTree d n m` (testing all point–hyperplane pairs in turn
and supplying singleton rectangles `{i} × {j}` as `leafRects`). -/
theorem nonempty_signCoverCertifiedOrdAlgTree (d n m : ℕ) :
    Nonempty (SignCoverCertifiedOrdAlgTree d n m) := by
  classical
  let allPairs : List (Fin n × Fin m) :=
    (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j)
  have hall_mem : ∀ (i : Fin n) (j : Fin m), (i, j) ∈ allPairs := fun i j => by
    simp [allPairs, List.mem_finRange]
  let T : OrdAlgTree ℝ (HopcroftCoord d n m) (fun _ => Bool) := pairwiseSignTree allPairs
  let rects : List (IndexRect n m) := allPairs.map fun ij => ⟨{ij.fst}, {ij.snd}⟩
  have hdec : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d),
      ∃ π : List Bool,
        ordTreeLeafPath (hopcroftInput P H) Fin.elim0 T =
          some (open scoped Classical in decide (HasIncidence P H), π) := by
    intro P H
    obtain ⟨π, hπ⟩ := ordTreeLeafPath_pairwiseSignTree P H allPairs Fin.elim0
    have hiff : (∃ ij ∈ allPairs, (H ij.snd).Contains (P ij.fst)) ↔ HasIncidence P H := by
      constructor
      · rintro ⟨⟨i, j⟩, _, h⟩
        exact ⟨i, j, h⟩
      · rintro ⟨i, j, h⟩
        exact ⟨(i, j), hall_mem i j, h⟩
    refine ⟨π, ?_⟩
    simpa [T, hiff] using hπ
  refine ⟨{
    tree := T
    decides := fun P H => by
      obtain ⟨π, hπ⟩ := hdec P H
      have hfst := ordTreeLeafPath_fst_eq_evalFrom T (hopcroftInput P H) Fin.elim0
      change (ordTreeLeafPath (hopcroftInput P H) Fin.elim0 T).map Prod.fst =
        T.eval (hopcroftInput P H) at hfst
      rw [← hfst, hπ, Option.map_some]
    leafRects := fun _ => rects
    leaf_covers := fun _ _ _ _ i j =>
      ⟨⟨{i}, {j}⟩, List.mem_map.mpr ⟨(i, j), hall_mem i j, rfl⟩,
        Finset.mem_singleton_self i, Finset.mem_singleton_self j⟩
    input_monochromatic := fun P H π hpath r hr => by
      obtain ⟨π', hπ'⟩ := hdec P H
      rw [hπ'] at hpath
      have hout : (open scoped Classical in decide (HasIncidence P H)) = false :=
        (Prod.ext_iff.mp (Option.some.inj hpath)).left
      have hno : ¬ HasIncidence P H := decide_eq_false_iff_not.mp hout
      rcases List.mem_map.mp hr with ⟨⟨i, j⟩, _, rfl⟩
      have hne : ∑ c : Fin d, (H j).normal c * P i c ≠ (H j).rhs :=
        fun h => hno ⟨i, j, h⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right
        intro i' hi' j' hj'
        rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']
        exact hlt
      · left
        intro i' hi' j' hj'
        rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']
        exact hgt
  }⟩

/-! ### Section 4: `d`-dimensional incidence biclique / twin-slab cover lower bound -/

section BicliqueCover

variable {d n m : ℕ}

/-- Incidence biclique cover (equivalently, twin-hyperplane slab cover `H^- < p < H^+`) covering
every incident pair `(i, j)` of `(P, H)` by rectangles `U_t × V_t ⊆ I(P, H)`. -/
structure IncidenceBicliqueCover (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) where
  /-- Number of incidence bicliques in the cover. -/
  numRects : ℕ
  /-- Point index subset of each biclique. -/
  ptsRect : Fin numRects → Finset (Fin n)
  /-- Hyperplane index subset of each biclique. -/
  hypRect : Fin numRects → Finset (Fin m)
  /-- Every incident pair `(i, j)` is covered by at least one biclique. -/
  covers_inc : ∀ i : Fin n, ∀ j : Fin m, (H j).Contains (P i) →
    ∃ t : Fin numRects, i ∈ ptsRect t ∧ j ∈ hypRect t
  /-- Every biclique lies entirely inside the incidence graph `I(P, H)`. -/
  all_inc : ∀ t : Fin numRects, ∀ i ∈ ptsRect t, ∀ j ∈ hypRect t, (H j).Contains (P i)

/-- Total work `∑ t, (|U_t| + |V_t|)` of an `IncidenceBicliqueCover`. -/
@[expose] def IncidenceBicliqueCover.work {P : Fin n → Fin d → ℝ}
    {H : Fin m → AffineHyperplane d} (C : IncidenceBicliqueCover P H) : ℕ :=
  ∑ t : Fin C.numRects, ((C.ptsRect t).card + (C.hypRect t).card)

/-- **Higher-dimensional pure-math premise transfer (`SatisfiesIncidenceBound =>` Biclique /
Twin-Slab Cover Work Lower Bound):** in any dimension `d`, if injective `(P, H)` satisfies
`SatisfiesIncidenceBound` with `α < 1`, `β < 1`, `0 < C₀`, then every `IncidenceBicliqueCover`
satisfies `incidenceIdxCount P H ≤ max (4 * C₀) ((2 * C₀)^(1 / (1 - α))) * C.work`. -/
theorem bicliqueCover_work_ge_of_incidenceBound
    {P : Fin n ↪ Fin d → ℝ} {H : Fin m ↪ AffineHyperplane d} {α β C₀ : ℝ}
    (hα : α < 1) (hβ : β < 1) (hC₀ : 0 < C₀)
    (hinc : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H) α β C₀)
    (C : IncidenceBicliqueCover P H) :
    (incidenceIdxCount P H : ℝ) ≤
      max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α))) * (C.work : ℝ) := by
  classical
  set M := max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α)))
  have hM_ge : 4 * C₀ ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM_ge
  let Iset : Finset (Fin n × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun ij => (H ij.snd).Contains (P ij.fst)
  have hcov : Iset ⊆ Finset.univ.biUnion fun t : Fin C.numRects => C.ptsRect t ×ˢ C.hypRect t := by
    intro ij hij
    rw [Finset.mem_filter] at hij
    rcases C.covers_inc ij.fst ij.snd hij.right with ⟨t, hi, hj⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_product.mpr ⟨hi, hj⟩⟩
  have hnat : incidenceIdxCount P H ≤
      ∑ t : Fin C.numRects, (C.ptsRect t).card * (C.hypRect t).card := by
    calc incidenceIdxCount P H
        = Iset.card := rfl
      _ ≤ (Finset.univ.biUnion fun t : Fin C.numRects => C.ptsRect t ×ˢ C.hypRect t).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ t : Fin C.numRects, (C.ptsRect t ×ˢ C.hypRect t).card := Finset.card_biUnion_le
      _ = ∑ t : Fin C.numRects, (C.ptsRect t).card * (C.hypRect t).card :=
          Finset.sum_congr rfl fun t _ => Finset.card_product _ _
  have hreal : (incidenceIdxCount P H : ℝ) ≤
      ∑ t : Fin C.numRects, ((C.ptsRect t).card : ℝ) * ((C.hypRect t).card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hnat
    simpa only [Nat.cast_sum, Nat.cast_mul] using h
  have hterm : ∀ t : Fin C.numRects,
      ((C.ptsRect t).card : ℝ) * ((C.hypRect t).card : ℝ) ≤
        M * (((C.ptsRect t).card : ℝ) + ((C.hypRect t).card : ℝ)) := by
    intro t
    have hU : (C.ptsRect t).map P ⊆ Finset.univ.map P :=
      Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hV : (C.hypRect t).map H ⊆ Finset.univ.map H :=
      Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hbic : ∀ p ∈ (C.ptsRect t).map P, ∀ h ∈ (C.hypRect t).map H, h.Contains p := by
      intro p hp h hh
      rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hh with ⟨j, hj, rfl⟩
      exact C.all_inc t i hi j hj
    have htri := biclique_card_le_of_satisfiesIncidenceBound hα hβ hC₀ hinc hU hV hbic
    rw [Finset.card_map, Finset.card_map] at htri
    have hu_nn : (0 : ℝ) ≤ (C.ptsRect t).card := Nat.cast_nonneg _
    have hv_nn : (0 : ℝ) ≤ (C.hypRect t).card := Nat.cast_nonneg _
    rcases htri with hu | hv
    · nlinarith
    · nlinarith
  calc (incidenceIdxCount P H : ℝ)
      ≤ ∑ t : Fin C.numRects, ((C.ptsRect t).card : ℝ) * ((C.hypRect t).card : ℝ) := hreal
    _ ≤ ∑ t : Fin C.numRects, M * (((C.ptsRect t).card : ℝ) + ((C.hypRect t).card : ℝ)) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = M * ∑ t : Fin C.numRects, (((C.ptsRect t).card : ℝ) + ((C.hypRect t).card : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = M * (C.work : ℝ) := by
        unfold IncidenceBicliqueCover.work
        rw [Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => by rw [Nat.cast_add]

end BicliqueCover

end Cslib.Incidence
