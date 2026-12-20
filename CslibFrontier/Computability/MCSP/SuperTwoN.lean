/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.MonotoneForest
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Circuit.Boolean.LinearHash
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import CslibFrontier.Probability.BitString.AffineHash.ThreeWise
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional `(2 + 1 / 105)N` De Morgan circuit lower bound for quadratic MCSP

Combines `CslibFrontier.Computability.MCSP.MonotoneForest`
with a uniform `1/4` vanishing bound on rank-1 quadratic probes
`rankOneQuad a b0 c d z = b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))` over subsets of `{0,1}^m` to
obtain an unconditional `(2 + 1 / 105) * 2 ^ m - O(m^2 log m)` De Morgan circuit size lower bound
for `mcspSquare m` (`13 ≤ m`), and `8,630,785,718 ≤ complexity (mcspSquare 32)`.

To our knowledge, the uniform `1/4` rank-1 quadratic probe averaging lemma on `U ⊆ {0,1}^m`, the
forest mask reduction, and the `(2 + 1 / 105)N` unconditional De Morgan lower bound
for `mcspSquare` formalized here are original to this development.

## Main definitions

* `Cslib.MCSP.SuperTwoN.rankOneQuad`: canonical rank-1 quadratic Boolean probe over `BitString m`.

## Main results

* `Cslib.MCSP.SuperTwoN.card_rankOneQuad_restrict_of_card_le_three`: exact label counts
  for supports of size at most three, conditional on the two quadratic directions.

* `Cslib.MCSP.SuperTwoN.mcspSquare_accepts_rankOneQuad`: `mcspSquare m` accepts every rank-1
  quadratic probe (`13 ≤ m`), through the synthesis bound `≤ 12m + 8`.
* `Cslib.MCSP.SuperTwoN.quad_reindexed_forest_size_ports`,
  `Cslib.MCSP.SuperTwoN.mcspSquare_quad_super_twoN_ports`,
  and `Cslib.MCSP.SuperTwoN.mcspSquare_32_super_twoN`:
  unconditional `(2 + 1 / 105)N - O(m^2 log m)` lower bound for `mcspSquare` and concrete arity-32
  lower bound `8,630,785,718 ≤ complexity (mcspSquare 32)`.
-/

public section

namespace Cslib.MCSP.SuperTwoN

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure Cslib.MCSP.MonotoneForest

/-- Rank-1 quadratic Boolean probe `z ↦ b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))`. -/
@[expose] def rankOneQuad {m : ℕ} (a : BitString m) (b0 : Bool) (c d : BitString m)
    (z : BitString m) : Bool :=
  b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))

/-- For `m ≥ 13`, every rank-1 quadratic truth table is accepted by `mcspSquare m`. -/
theorem mcspSquare_accepts_rankOneQuad (m : ℕ) (hm : 13 ≤ m) (a : BitString m) (b0 : Bool)
    (c d : BitString m) :
    mcspSquare m (MCSP.truthTable m (rankOneQuad a b0 c d)) = true := by
  rw [mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  have hDot (v : BitString m) : complexity interpretation (single fun z => v ⬝ᵥ z) ≤ 4 * m + 1 := by
    simpa only [Bool.false_xor] using complexity_affine_dot_le v false
  have := hDot c
  have := hDot d
  have := complexity_and_le (fun z => c ⬝ᵥ z) (fun z => d ⬝ᵥ z)
  have := complexity_affine_dot_le a b0
  have := complexity_xor_le (fun z => b0 ^^ (a ⬝ᵥ z)) (fun z => c ⬝ᵥ z && d ⬝ᵥ z)
  change complexity interpretation (single fun z => b0 ^^ (a ⬝ᵥ z) ^^ (c ⬝ᵥ z && d ⬝ᵥ z)) ≤ _
  nlinarith

/-- Each forest root has either an absorbing witness or all of its direct
input leaves fixed to the reference table. -/
private def IsForestMask {n g : ℕ} (p : Program signature n g) (root : Wire n g)
    (x : BitString n) (P : Finset (Fin n)) : Prop :=
  ∀ b r, r ∈ forestRoots p root b →
    (∃ i ∈ forestInputs p root b r, i ∈ P ∧ x i = !b) ∨ forestInputs p root b r ⊆ P

private theorem IsForestMask.trace_eq {n g : ℕ} {p : Program signature n g} {root : Wire n g}
    {x y z : BitString n} {P : Finset (Fin n)} (h : IsForestMask p root x P)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (hy : ∀ i ∈ P, y i = x i) (hz : ∀ i ∈ P, z i = x i)
    (hStop : ∀ k ∈ StopGate p root,
      (∀ a i, (p.lines k).wires a = .input i → z i = y i) ∨
      p.trace interpretation z (.gate k) = p.trace interpretation y (.gate k)) :
    p.trace interpretation z root = p.trace interpretation y root :=
  stopReaders_perturbation_invariant h0 h1 y z hStop fun b r hr =>
    (h b r hr).imp
      (fun ⟨i, hi, hiP, hxi⟩ => ⟨i, hi, (hy i hiP).trans hxi, (hz i hiP).trans hxi⟩)
      (fun hsub i hi => (hz i (hsub hi)).trans (hy i (hsub hi)).symm)

/-! ### Affine and quadratic vanishing bounds over `GF(2)` -/

open scoped Classical in
/-- Original exact small-support count. On up to three distinct inputs every labelling
occurs equally often, even with the quadratic directions fixed. In particular the weighted
constant-probe probability `(|U| - 1) / 2^|U|` equals `1/4` for both pairs and triples. -/
theorem card_rankOneQuad_restrict_of_card_le_three {m : ℕ} (U : Finset (BitString m))
    (hU : U.card ≤ 3) (c d : BitString m) (y : U → Bool) :
    (Finset.univ.filter fun ab : BitString m × Bool =>
      U.restrict (rankOneQuad ab.1 ab.2 c d) = y).card * 2 ^ U.card = 2 ^ (m + 1) := by
  let e : BitString m × Bool ≃ BitString (m + 1) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Bool))
  let q (x : BitString m) := (c ⬝ᵥ x) && (d ⬝ᵥ x)
  have h := ((BitString.LinearHash.isKWiseIndependentHash_dotProduct_cons_true m).comp_seedEquiv
    e).dens_filter_restrict_eq hU (fun x => y x ^^ q x)
  rw [Finset.dens_eq_card_div_card, Fintype.card_prod, Fintype.card_bool, BitString.card,
    ← pow_succ, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul] at h
  have hset : (Finset.univ.filter fun ab : BitString m × Bool =>
      U.restrict (rankOneQuad ab.1 ab.2 c d) = y) =
      Finset.univ.filter fun ab =>
        U.restrict (fun x => e ab ⬝ᵥ Fin.cons true x) = fun x => y x ^^ q x :=
    Finset.filter_congr fun ab _ => by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun x => ?_
      change (ab.2 ^^ (ab.1 ⬝ᵥ x) ^^ q x) = y x ↔
        Matrix.vecCons ab.2 ab.1 ⬝ᵥ Matrix.vecCons true x = (y x ^^ q x)
      rw [Matrix.cons_dotProduct_cons, Bool.mul_eq_and, Bool.and_true, Bool.add_eq_xor]
      cases ab.2 ^^ (ab.1 ⬝ᵥ x) <;> cases q x <;> cases y x <;> decide
  rw [hset]
  exact_mod_cast h

open scoped Classical in
/-- The set of affine parameters `(a, b0)` that are identically equal to `target` on `U`. -/
private noncomputable def constAffines {m : ℕ} (U : Finset (BitString m)) (target : Bool) :
    Finset (BitString m × Bool) :=
  Finset.univ.filter fun ab => ∀ z ∈ U, (ab.2 ^^ (ab.1 ⬝ᵥ z)) = target

open scoped Classical in
/-- The set of rank-1 quadratic parameters `((a, b0), (c, d))` constant at `target` on `U`. -/
private noncomputable def constQuad {m : ℕ} (U : Finset (BitString m)) (target : Bool) :
    Finset ((BitString m × Bool) × (BitString m × BitString m)) :=
  Finset.univ.filter fun p => ∀ z ∈ U, rankOneQuad p.1.1 p.1.2 p.2.1 p.2.2 z = target

open scoped Classical in
/-- The set of quadratic directions `(c, d)` extendable to a `target`-constant probe on `U`. -/
private noncomputable def goodCD {m : ℕ} (U : Finset (BitString m)) (target : Bool) :
    Finset (BitString m × BitString m) :=
  Finset.univ.filter fun cd => ∃ ab : BitString m × Bool,
    ∀ z ∈ U, rankOneQuad ab.1 ab.2 cd.1 cd.2 z = target

/-- If a rank-1 quadratic probe is constant on a 2-plane square
`{y, y + u1, y + u2, y + u1 + u2}`, then `(c ⬝ᵥ u1 && d ⬝ᵥ u2) ^^ (c ⬝ᵥ u2 && d ⬝ᵥ u1) = false`. -/
private theorem det_zero_of_quad_const_on_square {m : ℕ} {a : BitString m} {b0 target : Bool}
    {c d y u1 u2 : BitString m}
    (h0 : rankOneQuad a b0 c d y = target)
    (h1 : rankOneQuad a b0 c d (y + u1) = target)
    (h2 : rankOneQuad a b0 c d (y + u2) = target)
    (h3 : rankOneQuad a b0 c d (y + u1 + u2) = target) :
    ((c ⬝ᵥ u1 && d ⬝ᵥ u2) ^^ (c ⬝ᵥ u2 && d ⬝ᵥ u1)) = false := by
  have hSum : (rankOneQuad a b0 c d y + rankOneQuad a b0 c d (y + u1) +
      rankOneQuad a b0 c d (y + u2) + rankOneQuad a b0 c d (y + u1 + u2)) = false := by
    rw [h0, h1, h2, h3]
    cases target <;> rfl
  simp only [rankOneQuad, ← Bool.add_eq_xor, ← Bool.mul_eq_and, dotProduct_add] at hSum ⊢
  rw [← hSum]
  ring_nf
  simp only [show (2 : Bool) = 0 from rfl, show (4 : Bool) = 0 from rfl, mul_zero, add_zero]

open scoped Classical in
private theorem card_filter_mem_submodule {m : ℕ} (V : Submodule Bool (BitString m)) :
    (Finset.univ.filter (· ∈ V)).card = 2 ^ Module.finrank Bool V := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool]

/-- A basis of a `Bool`-submodule `V` of `BitString m` indexed by `Fin (finrank Bool V)`. -/
private noncomputable def spanBasis {m : ℕ} (V : Submodule Bool (BitString m)) :
    Fin (Module.finrank Bool V) → BitString m :=
  let b := (Module.finBasis (ZMod 2) (Cslib.BitString.submoduleZModIso (Fin m) V)).reindex
    (finCongr (Cslib.BitString.finrank_submoduleZModIso V))
  fun i => (Cslib.BitString.toZModSpace (Fin m)).symm (b i).val

private theorem spanBasis_mem {m : ℕ} (V : Submodule Bool (BitString m))
    (i : Fin (Module.finrank Bool V)) : spanBasis V i ∈ V :=
  Cslib.BitString.mem_submoduleZModIso.mp (Subtype.property _)

/-- Linear evaluation of dot products against `spanBasis V`. -/
private noncomputable def evalBasis {m : ℕ} (V : Submodule Bool (BitString m)) :
    BitString m →ₗ[Bool] (Fin (Module.finrank Bool V) → Bool) :=
  (Matrix.of fun i j => spanBasis V i j).mulVecLin

private theorem evalBasis_apply {m : ℕ} (V : Submodule Bool (BitString m))
    (c : BitString m) (i : Fin (Module.finrank Bool V)) :
    evalBasis V c i = c ⬝ᵥ spanBasis V i := by
  simp only [evalBasis, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.of_apply, dotProduct_comm]

private theorem ker_evalBasis {m : ℕ} (V : Submodule Bool (BitString m)) :
    LinearMap.ker (evalBasis V) = Cslib.BitString.orthogonal V := by
  let b := (Module.finBasis (ZMod 2) (Cslib.BitString.submoduleZModIso (Fin m) V)).reindex
    (finCongr (Cslib.BitString.finrank_submoduleZModIso V))
  have hSpan : Submodule.span Bool (Set.range (spanBasis V)) = V :=
    (Cslib.BitString.submoduleZModIso (Fin m)).injective <| by
      rw [Cslib.BitString.submoduleZModIso_span, ← Set.range_comp,
        show Cslib.BitString.toZModSpace (Fin m) ∘ spanBasis V =
            (Cslib.BitString.submoduleZModIso (Fin m) V).subtype ∘ b from
          funext fun i => (Cslib.BitString.toZModSpace (Fin m)).apply_symm_apply _,
        Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  ext y
  simp only [LinearMap.mem_ker, funext_iff, evalBasis_apply, Pi.zero_apply,
    Cslib.BitString.mem_orthogonal, ← hSpan]
  refine ⟨fun hy x hx => ForMathlib.dotProduct_eq_zero_of_mem_span_left ?_ hx, fun hy i => ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [dotProduct_comm]
    exact hy i
  · rw [dotProduct_comm]
    exact hy _ (Submodule.subset_span ⟨i, rfl⟩)

open scoped Classical in
private theorem card_evalBasis_fiber {m : ℕ} (V : Submodule Bool (BitString m))
    (t : Fin (Module.finrank Bool V) → Bool) :
    (Finset.univ.filter fun c : BitString m => evalBasis V c = t).card =
      2 ^ (m - Module.finrank Bool V) := by
  have hDim := Cslib.BitString.finrank_orthogonal_add_finrank_bool V
  have hRN := Cslib.BitString.finrank_range_add_finrank_ker_bool (evalBasis V)
  rw [Fintype.card_fin] at hDim hRN
  rw [ker_evalBasis] at hRN
  have hRangeTop : LinearMap.range (evalBasis V) = ⊤ :=
    (Cslib.BitString.submoduleZModIso _).injective <| by
      rw [map_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [Cslib.BitString.finrank_submoduleZModIso, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
      linarith
  rw [LinearMap.card_filter_eq_card_ker (evalBasis V) (LinearMap.range_eq_top.mp hRangeTop t),
    ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool, ker_evalBasis,
    Nat.eq_sub_of_add_eq hDim]

open scoped Classical in
private theorem card_constAffines_false {m : ℕ} (U : Finset (BitString m)) (x0 : BitString m)
    (hx0 : x0 ∈ U) :
    (constAffines U false).card =
      2 ^ (m - Module.finrank Bool (Submodule.span Bool ((U.image (x0 + ·) : Finset (BitString m)) :
        Set (BitString m)))) := by
  let V := Submodule.span Bool ((U.image (x0 + ·) : Finset (BitString m)) : Set (BitString m))
  have hDim := Cslib.BitString.finrank_orthogonal_add_finrank_bool V
  rw [Fintype.card_fin] at hDim
  have hEq : constAffines U false =
      (Finset.univ.filter (· ∈ Cslib.BitString.orthogonal V)).image fun a => (a, a ⬝ᵥ x0) := by
    ext ⟨a, b0⟩
    simp only [constAffines, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, Cslib.BitString.mem_orthogonal]
    have hXor {u v : Bool} (h : (u ^^ v) = false) : u = v := by cases u <;> cases v <;> simp_all
    refine ⟨fun h => ⟨a, fun w hw => ForMathlib.dotProduct_eq_zero_of_mem_span_left ?_ hw, rfl,
      (hXor (h x0 hx0)).symm⟩, ?_⟩
    · intro z hz
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      rw [dotProduct_comm, dotProduct_add, Bool.add_eq_xor, ← hXor (h x0 hx0), ← hXor (h z' hz'),
        Bool.xor_self]
      rfl
    · rintro ⟨a, hOrth, rfl, rfl⟩ z hz
      have hDot := hOrth (x0 + z)
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)))
      rw [dotProduct_comm, dotProduct_add, Bool.add_eq_xor] at hDot
      exact hDot
  rw [hEq, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h,
    card_filter_mem_submodule, Nat.eq_sub_of_add_eq hDim]

open scoped Classical in
/-- For distinct nonzero `u1, u2`, at most `5/8` of pairs `(c, d)` have zero determinant on
`(u1, u2)`. -/
private theorem card_det_zero_pair {m : ℕ} (u1 u2 : BitString m)
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hne : u1 ≠ u2) :
    (Finset.univ.filter fun cd : BitString m × BitString m =>
      ((cd.1 ⬝ᵥ u1 && cd.2 ⬝ᵥ u2) ^^ (cd.1 ⬝ᵥ u2 && cd.2 ⬝ᵥ u1)) = false).card * 8 ≤
      5 * 2 ^ (2 * m) := by
  rcases m with _ | m
  · exact absurd (Subsingleton.elim _ _) hu1
  have hu12 : u1 + u2 ≠ 0 := fun h => hne <| by
    simpa [BitString.add_cancel_right] using congrArg (· + u2) h
  let fiber (c : BitString (m + 1)) :=
    Finset.univ.filter fun d : BitString (m + 1) =>
      ((c ⬝ᵥ u1 && d ⬝ᵥ u2) ^^ (c ⬝ᵥ u2 && d ⬝ᵥ u1)) = false
  have hFib (c : BitString (m + 1)) :
      2 * (fiber c).card =
        2 ^ (m + 1) + if c ⬝ᵥ u1 = false ∧ c ⬝ᵥ u2 = false then 2 ^ (m + 1) else 0 := by
    cases h1 : c ⬝ᵥ u1 <;> cases h2 : c ⬝ᵥ u2
    · simp [fiber, h1, h2, two_mul]
    · simpa [fiber, h1, h2, pow_succ'] using Cslib.BitString.card_dotProduct_eq_false hu1
    · simpa [fiber, h1, h2, pow_succ'] using Cslib.BitString.card_dotProduct_eq_false hu2
    · have hEq : fiber c = Finset.univ.filter fun d => d ⬝ᵥ (u1 + u2) = false :=
        Finset.filter_congr fun d _ => by
          rw [h1, h2, Bool.true_and, Bool.true_and, dotProduct_add, Bool.add_eq_xor]
          cases d ⬝ᵥ u1 <;> cases d ⬝ᵥ u2 <;> decide
      simpa [h1, h2, hEq, pow_succ'] using Cslib.BitString.card_dotProduct_eq_false hu12
  have hBoth := Cslib.BitString.card_dotProduct_eq_false_and_eq_false hu1 hu2 hne
  rw [mul_comm]
  refine le_of_eq ?_
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  dsimp only
  simp_rw [← Finset.card_filter]
  change 8 * ∑ c, (fiber c).card = _
  rw [show (8 : ℕ) = 4 * 2 from rfl, mul_assoc, Finset.mul_sum]
  simp_rw [hFib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, BitString.card,
    smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [show 2 ^ (2 * (m + 1)) = 2 ^ (m + 1) * 2 ^ (m + 1) by rw [two_mul, pow_add]]
  nlinarith [hBoth]

open scoped Classical in
private theorem card_det_zero_fin_le (d : ℕ) :
    (Finset.univ.filter fun t : (Fin d → Bool) × (Fin d → Bool) =>
      ∀ i j : Fin d, ((t.1 i && t.2 j) ^^ (t.1 j && t.2 i)) = false).card ≤ 3 * 2 ^ d := by
  let S : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
    Finset.univ.filter fun t => ∀ i j : Fin d, ((t.1 i && t.2 j) ^^ (t.1 j && t.2 i)) = false
  let A : Finset ((Fin d → Bool) × (Fin d → Bool)) := {0} ×ˢ Finset.univ
  let B : Finset ((Fin d → Bool) × (Fin d → Bool)) := Finset.univ ×ˢ {0}
  let C : Finset ((Fin d → Bool) × (Fin d → Bool)) := Finset.univ.image fun v => (v, v)
  have hGCov : S ⊆ A ∪ B ∪ C := by
    rintro ⟨tc, td⟩ hMem
    have hDet := (Finset.mem_filter.mp hMem).2
    by_cases htc : tc = 0
    · simp [A, htc]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp htc
      have hi : tc i = true := Bool.eq_true_of_not_eq_false hi
      have hRel (j : Fin d) : td j = (tc j && td i) := by
        have := hDet i j
        grind
      cases htdi : td i
      · have htd0 : td = 0 := funext fun j => (hRel j).trans (by simp [htdi]; rfl)
        simp [B, htd0]
      · exact Finset.mem_union_right _ <| Finset.mem_image.mpr
          ⟨tc, Finset.mem_univ _,
            Prod.ext rfl (funext fun j => by simpa [htdi] using (hRel j).symm)⟩
  have hA : A.card = 2 ^ d := by simp [A]
  have hB : B.card = 2 ^ d := by simp [B]
  have hC : C.card ≤ 2 ^ d := Finset.card_image_le.trans (by simp)
  finset_card [S, A, B, C]

open scoped Classical in
/-- Among all pairs `(c, d)`, those with zero determinant on `spanBasis V` occupy at most
`3 / 2 ^ (finrank Bool V)` fraction. -/
private theorem card_det_zero_basis {m : ℕ} (V : Submodule Bool (BitString m)) :
    (Finset.univ.filter fun cd : BitString m × BitString m =>
      ∀ i j : Fin (Module.finrank Bool V),
        ((cd.1 ⬝ᵥ spanBasis V i && cd.2 ⬝ᵥ spanBasis V j) ^^
         (cd.1 ⬝ᵥ spanBasis V j && cd.2 ⬝ᵥ spanBasis V i)) = false).card *
      2 ^ Module.finrank Bool V ≤ 3 * 2 ^ (2 * m) := by
  have hd : Module.finrank Bool V ≤ m := by
    linarith [Cslib.BitString.finrank_orthogonal_add_finrank_bool V, Fintype.card_fin m]
  set d := Module.finrank Bool V
  let G : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
    Finset.univ.filter fun t => ∀ i j : Fin d, ((t.1 i && t.2 j) ^^ (t.1 j && t.2 i)) = false
  let fiber (t : (Fin d → Bool) × (Fin d → Bool)) : Finset (BitString m × BitString m) :=
    (Finset.univ.filter (evalBasis V · = t.1)) ×ˢ (Finset.univ.filter (evalBasis V · = t.2))
  have hSub : (Finset.univ.filter fun cd : BitString m × BitString m =>
      ∀ i j : Fin d, ((cd.1 ⬝ᵥ spanBasis V i && cd.2 ⬝ᵥ spanBasis V j) ^^
        (cd.1 ⬝ᵥ spanBasis V j && cd.2 ⬝ᵥ spanBasis V i)) = false) ⊆ G.biUnion fiber :=
    fun cd hcd => Finset.mem_biUnion.mpr ⟨(evalBasis V cd.1, evalBasis V cd.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => by
        simpa only [evalBasis_apply] using (Finset.mem_filter.mp hcd).2 i j⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hCardLe := (Finset.card_le_card hSub).trans <| Finset.card_biUnion_le.trans <| by
    simp only [fiber, Finset.card_product, card_evalBasis_fiber, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_det_zero_fin_le d)
  calc _ * 2 ^ d
      ≤ 3 * 2 ^ d * (2 ^ (m - d) * 2 ^ (m - d)) * 2 ^ d := Nat.mul_le_mul_right _ hCardLe
    _ = 3 * (2 ^ d * 2 ^ (m - d) * (2 ^ d * 2 ^ (m - d))) := by ring
    _ = 3 * 2 ^ (2 * m) := by rw [← pow_add, Nat.add_sub_cancel' hd, ← pow_add, two_mul]

open scoped Classical in
/-- Every `goodCD` pair has exactly `|constAffines U false|` extensions `(a, b0)`. -/
private theorem card_constQuad_eq {m : ℕ} (U : Finset (BitString m)) (target : Bool) :
    (constQuad U target).card = (goodCD U target).card * (constAffines U false).card := by
  have hQuadDiff (a a0 : BitString m) (b0 b00 : Bool) (c d z : BitString m) :
      ((b0 ^^ b00) ^^ ((a + a0) ⬝ᵥ z)) =
        (rankOneQuad a b0 c d z ^^ rankOneQuad a0 b00 c d z) := by
    simp only [rankOneQuad, add_dotProduct, ← Bool.add_eq_xor, ← Bool.mul_eq_and]
    ring_nf
    simp [show (2 : Bool) = 0 from rfl]
  have hFibCard (cd : BitString m × BitString m) (hcd : cd ∈ goodCD U target) :
      ((constQuad U target).filter fun p => p.2 = cd).card = (constAffines U false).card := by
    obtain ⟨⟨a0, b00⟩, hW⟩ := (Finset.mem_filter.mp hcd).2
    have hEq : (constQuad U target).filter (·.2 = cd) =
        (constAffines U false).image fun ab => ((ab.1 + a0, ab.2 ^^ b00), cd) := by
      ext ⟨⟨a, b0⟩, cd'⟩
      simp only [constQuad, constAffines, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨hQ, rfl⟩ => ⟨(a + a0, b0 ^^ b00), fun z hz => ?_,
          ⟨BitString.add_cancel_right a a0, by cases b0 <;> cases b00 <;> rfl⟩, rfl⟩, ?_⟩
      · rw [hQuadDiff a a0 b0 b00 cd'.1 cd'.2 z, hQ z hz, hW z hz, Bool.xor_self]
      · rintro ⟨⟨a', b'⟩, hA, ⟨rfl, rfl⟩, rfl⟩
        refine ⟨fun z hz => ?_, rfl⟩
        have hD := hQuadDiff (a' + a0) a0 (b' ^^ b00) b00 cd.1 cd.2 z
        rw [BitString.add_cancel_right,
          show (b' ^^ b00 ^^ b00) = b' by cases b' <;> cases b00 <;> rfl,
          hA z hz, hW z hz] at hD
        cases hT : target <;> cases hR : rankOneQuad (a' + a0) (b' ^^ b00) cd.1 cd.2 z <;>
          simp only [hT, hR] at hD <;> first | rfl | cases hD
    rw [hEq, Finset.card_image_of_injective _ fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (add_right_cancel h.1.1) (by cases b1 <;> cases b2 <;> cases b00 <;> simp_all)]
  rw [Finset.card_eq_sum_card_fiberwise (s := constQuad U target) (f := Prod.snd)
      (t := goodCD U target)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, (Finset.mem_filter.mp hp).2⟩),
    Finset.sum_congr rfl hFibCard, Finset.sum_const, smul_eq_mul]

open scoped Classical in
/-- Any subset of a `Bool`-submodule `V` strictly exceeding half plus 1 contains a non-degenerate
2-plane square `{y, y + u1, y + u2, y + u1 + u2}`. -/
private theorem exists_square_in_dense_half {m : ℕ} {V : Submodule Bool (BitString m)}
    {U' : Finset (BitString m)} (hdPos : 1 ≤ Module.finrank Bool V)
    (hSub : ∀ w ∈ U', w ∈ V) (hLarge : 2 ^ Module.finrank Bool V < 2 * (U'.card - 1)) :
    ∃ y ∈ U', ∃ u1 u2 : BitString m,
      u1 ≠ 0 ∧ u2 ≠ 0 ∧ u1 ≠ u2 ∧ y + u1 ∈ U' ∧ y + u2 ∈ U' ∧ y + u1 + u2 ∈ U' := by
  let Vfin := Finset.univ.filter (· ∈ V)
  have hVCard : Vfin.card = 2 ^ Module.finrank Bool V := card_filter_mem_submodule V
  have h2d : 2 ≤ 2 ^ Module.finrank Bool V :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hdPos
  obtain ⟨v, hvFin, hv0⟩ := Finset.exists_mem_ne (by omega : 1 < Vfin.card) 0
  have hv : v ∈ V := (Finset.mem_filter.mp hvFin).2
  let Uv := U'.image (· + v)
  have hUnionSub : U' ∪ Uv ⊆ Vfin := Finset.union_subset
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub w hw⟩)
    (Finset.image_subset_iff.mpr fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.add_mem (hSub u hu) hv⟩)
  have hPow : 2 ^ Module.finrank Bool V = 2 * 2 ^ (Module.finrank Bool V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hdPos]
  have hInterCard : 4 ≤ (U' ∩ Uv).card := by
    finset_card [U', Uv, Vfin, add_left_injective v]
  let Pv := U'.filter fun y => y + v ∈ U'
  have hInterSub : U' ∩ Uv ⊆ Pv := fun y hy => by
    obtain ⟨hyU, hyUv⟩ := Finset.mem_inter.mp hy
    obtain ⟨z, hzU, rfl⟩ := Finset.mem_image.mp hyUv
    exact Finset.mem_filter.mpr ⟨hyU, by rwa [BitString.add_cancel_right]⟩
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 ∈ Pv := by finset_card [U' ∩ Uv, Pv]
  obtain ⟨y2, hy2Pv, hy2Not⟩ : ∃ y2 ∈ Pv, y2 ∉ ({y1, y1 + v} : Finset (BitString m)) := by
    finset_card [U' ∩ Uv, Pv, {y1}, {y1 + v}]
  refine ⟨y1, (Finset.mem_filter.mp hy1).1, v, y1 + y2, hv0,
    fun h => hy2Not (by simp [show y2 = y1 by
      simpa [BitString.add_cancel_left] using congrArg (y1 + ·) h]),
    fun h => hy2Not (by simp [show y2 = y1 + v by rw [h, BitString.add_cancel_left]]),
    (Finset.mem_filter.mp hy1).2,
    by simpa [BitString.add_cancel_left] using (Finset.mem_filter.mp hy2Pv).1, ?_⟩
  rw [add_comm y1 v, add_assoc, BitString.add_cancel_left, add_comm]
  exact (Finset.mem_filter.mp hy2Pv).2

open scoped Classical in
/-- Any subset exceeding `3/4` of `V` contains a 2-plane square in every pair of directions. -/
private theorem exists_square_for_every_pair {m : ℕ} {V : Submodule Bool (BitString m)}
    {U' : Finset (BitString m)} (hSub : ∀ w ∈ U', w ∈ V)
    (hDense : 3 * 2 ^ Module.finrank Bool V < 4 * U'.card)
    {u1 u2 : BitString m} (hu1 : u1 ∈ V) (hu2 : u2 ∈ V) :
    ∃ y ∈ U', y + u1 ∈ U' ∧ y + u2 ∈ U' ∧ y + u1 + u2 ∈ U' := by
  let Vfin := Finset.univ.filter (· ∈ V)
  have hVCard : Vfin.card = 2 ^ Module.finrank Bool V := card_filter_mem_submodule V
  have hSubFin : U' ⊆ Vfin := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub w hw⟩
  let bad := Vfin \ U'
  have hBad : 4 * bad.card < Vfin.card := by finset_card [Vfin, U']
  let covered := bad ∪ bad.image (· + u1) ∪ bad.image (· + u2) ∪ bad.image (· + (u1 + u2))
  obtain ⟨y, hyVfin, hyNot⟩ : ∃ y ∈ Vfin, y ∉ covered := by
    have hCovCard : covered.card < Vfin.card := by
      finset_card [bad, bad.image (· + u1), bad.image (· + u2), bad.image (· + (u1 + u2))]
    finset_card [Vfin, covered]
  have hyV : y ∈ V := (Finset.mem_filter.mp hyVfin).2
  simp only [covered, Finset.mem_union, not_or] at hyNot
  have hNotBad {w : BitString m} (hwV : w ∈ V) (hNotCov : w ∉ bad) : w ∈ U' := by
    by_contra hNotU
    exact hNotCov (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwV⟩, hNotU⟩)
  have hShift {v : BitString m} (hvV : v ∈ V) (hv : y ∉ bad.image (· + v)) : y + v ∈ U' :=
    hNotBad (V.add_mem hyV hvV) fun hImg => hv <|
      BitString.add_cancel_right y v ▸ Finset.mem_image_of_mem (· + v) hImg
  refine ⟨y, hNotBad hyV hyNot.1.1.1, hShift hu1 hyNot.1.1.2, hShift hu2 hyNot.1.2, ?_⟩
  rw [add_assoc]
  exact hShift (V.add_mem hu1 hu2) hyNot.2

open scoped Classical in
private theorem det_zero_of_goodCD_square {m : ℕ} {U : Finset (BitString m)} {target : Bool}
    {x0 : BitString m} {cd : BitString m × BitString m} (hcd : cd ∈ goodCD U target)
    {y' u1 u2 : BitString m}
    (hy' : y' ∈ U.image (x0 + ·)) (hy'1 : y' + u1 ∈ U.image (x0 + ·))
    (hy'2 : y' + u2 ∈ U.image (x0 + ·)) (hy'12 : y' + u1 + u2 ∈ U.image (x0 + ·)) :
    ((cd.1 ⬝ᵥ u1 && cd.2 ⬝ᵥ u2) ^^ (cd.1 ⬝ᵥ u2 && cd.2 ⬝ᵥ u1)) = false := by
  obtain ⟨⟨a, b0⟩, hab⟩ := (Finset.mem_filter.mp hcd).2
  have hPull {z : BitString m} (hz : z ∈ U.image (x0 + ·)) : x0 + z ∈ U := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rwa [BitString.add_cancel_left]
  exact det_zero_of_quad_const_on_square
    (hab (x0 + y') (hPull hy'))
    (hab (x0 + y' + u1) (by simpa only [add_assoc] using hPull hy'1))
    (hab (x0 + y' + u2) (by simpa only [add_assoc] using hPull hy'2))
    (hab (x0 + y' + u1 + u2) (by simpa only [add_assoc] using hPull hy'12))

open scoped Classical in
/-- Uniform `1/4` vanishing bound for rank-1 quadratic probes on any `U : Finset (BitString m)`. -/
private theorem card_quad_const_mul_le {m : ℕ} (U : Finset (BitString m)) (target : Bool) :
    4 * (U.card - 1) * (constQuad U target).card ≤ 2 ^ (3 * m + 1) := by
  by_cases hU2 : U.card ≤ 1
  · simp [Nat.sub_eq_zero_of_le hU2]
  · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let U' := U.image (x0 + ·)
    let V := Submodule.span Bool (U' : Set (BitString m))
    have hd : Module.finrank Bool V ≤ m := by
      linarith [Cslib.BitString.finrank_orthogonal_add_finrank_bool V, Fintype.card_fin m]
    set d := Module.finrank Bool V with hdDef
    have hU'Card : U'.card = U.card := Finset.card_image_of_injective _ (add_right_injective x0)
    have hU'Sub : ∀ w ∈ U', w ∈ V := fun _ hw => Submodule.subset_span (Finset.mem_coe.mpr hw)
    have hULeSpan : U.card ≤ 2 ^ d := by
      rw [← hU'Card, ← card_filter_mem_submodule V]
      exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'Sub w hw⟩
    have hGoodTarget : 2 * (U.card - 1) * (goodCD U target).card ≤ 2 ^ d * 2 ^ (2 * m) := by
      by_cases hCase1 : 2 * (U.card - 1) ≤ 2 ^ d
      · exact Nat.mul_le_mul hCase1 <| (Finset.card_le_univ _).trans_eq <| by
          rw [Fintype.card_prod, BitString.card, ← pow_add, two_mul]
      · have hDGe1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 => by
          rw [h0] at hULeSpan
          omega
        by_cases hCase2 : 4 * (U.card - 1) ≤ 3 * 2 ^ d
        · obtain ⟨y', hy', u1, u2, hu1, hu2, hne, hy'1, hy'2, hy'12⟩ :=
            exists_square_in_dense_half (hdDef ▸ hDGe1) hU'Sub (by rw [← hdDef]; omega)
          have hPairLe : (goodCD U target).card * 8 ≤ 5 * 2 ^ (2 * m) :=
            (Nat.mul_le_mul_right 8 <| Finset.card_le_card fun _ hcd =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                det_zero_of_goodCD_square hcd hy' hy'1 hy'2 hy'12⟩).trans
              (card_det_zero_pair u1 u2 hu1 hu2 hne)
          nlinarith
        · have hDGe3 : 3 ≤ d := by_contra fun hLt => by
            have : 2 ^ d ≤ 4 :=
              (Nat.pow_le_pow_right (by decide) (by omega : d ≤ 2)).trans (by decide)
            omega
          have hBasisLe : (goodCD U target).card * 2 ^ d ≤ 3 * 2 ^ (2 * m) :=
            (Nat.mul_le_mul_right _ <| Finset.card_le_card fun cd hcd =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => by
                obtain ⟨y', hy', hy'1, hy'2, hy'12⟩ := exists_square_for_every_pair hU'Sub
                  (by rw [← hdDef]; omega) (spanBasis_mem V i) (spanBasis_mem V j)
                exact det_zero_of_goodCD_square hcd hy' hy'1 hy'2 hy'12⟩).trans
              (card_det_zero_basis V)
          have h8 : 8 ≤ 2 ^ d :=
            le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hDGe3)
          refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide) : 0 < 2 ^ d)
          calc (2 * (U.card - 1) * (goodCD U target).card) * 2 ^ d
              = 2 * (U.card - 1) * ((goodCD U target).card * 2 ^ d) := by ring
            _ ≤ 2 * 2 ^ d * (3 * 2 ^ (2 * m)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hBasisLe
            _ = 6 * (2 ^ d * 2 ^ (2 * m)) := by ring
            _ ≤ 2 ^ d * (2 ^ d * 2 ^ (2 * m)) := Nat.mul_le_mul_right _ (by omega)
            _ = (2 ^ d * 2 ^ (2 * m)) * 2 ^ d := by ring
    calc 4 * (U.card - 1) * (constQuad U target).card
        = (2 * (U.card - 1) * (goodCD U target).card) * (2 * 2 ^ (m - d)) := by
          rw [card_constQuad_eq U target, card_constAffines_false U x0 hx0]
          ring
      _ ≤ (2 ^ d * 2 ^ (2 * m)) * (2 * 2 ^ (m - d)) := Nat.mul_le_mul_right _ hGoodTarget
      _ = 2 ^ (3 * m + 1) := by
          rw [show (2 ^ d * 2 ^ (2 * m)) * (2 * 2 ^ (m - d)) =
              2 * (2 ^ d * 2 ^ (m - d)) * 2 ^ (2 * m) by ring,
            ← pow_add, Nat.add_sub_cancel' hd, mul_assoc, ← pow_add, ← pow_succ',
            show m + 2 * m = 3 * m by omega]

/-! ### Quadratic forest averaging and improved `mcspSquare 32` lower bounds -/

open scoped Classical in
private theorem exists_quad_probe_avg {n m s : ℕ} (e : Fin n ↪ BitString m)
    (T : Bool → Finset (Fin s)) (I : Bool → Fin s → Finset (Fin n)) :
    ∃ q : (BitString m × Bool) × (BitString m × BitString m),
      4 * ∑ b : Bool, ∑ r ∈ T b,
          (if q ∈ constQuad ((I b r).image e) b then (I b r).card - 1 else 0) ≤
        ∑ b : Bool, (T b).card := by
  let fail b q := ∑ r ∈ T b, if q ∈ constQuad ((I b r).image e) b then (I b r).card - 1 else 0
  have hSum (b : Bool) : (∑ q, 4 * fail b q) ≤ (T b).card * 2 ^ (3 * m + 1) := by
    simp only [fail, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun r _ => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    have hCard := card_quad_const_mul_le ((I b r).image e) b
    rw [Finset.card_image_of_injective _ e.injective] at hCard
    simpa only [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_comm ((constQuad _ _).card), ← mul_assoc] using hCard
  have hUniv : (Finset.univ : Finset ((BitString m × Bool) × (BitString m × BitString m))).card =
      2 ^ (3 * m + 1) := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, BitString.card, ← pow_add,
      ← pow_succ]
    congr 1
    omega
  let g q := 4 * ∑ b : Bool, fail b q
  obtain ⟨q, _, hq⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hUpper : g q * 2 ^ (3 * m + 1) ≤ (∑ b : Bool, (T b).card) * 2 ^ (3 * m + 1) :=
    calc g q * 2 ^ (3 * m + 1)
        = ∑ _q', g q := by rw [Finset.sum_const, hUniv, smul_eq_mul, mul_comm]
      _ ≤ ∑ q', g q' := Finset.sum_le_sum fun q' _ => hq q' (Finset.mem_univ _)
      _ = ∑ b : Bool, ∑ q', 4 * fail b q' := by
          simp only [g, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ b : Bool, (T b).card * 2 ^ (3 * m + 1) := Finset.sum_le_sum fun b _ => hSum b
      _ = (∑ b : Bool, (T b).card) * 2 ^ (3 * m + 1) := (Finset.sum_mul ..).symm
  exact ⟨q, Nat.le_of_mul_le_mul_right hUpper (Nat.pow_pos (by decide))⟩

open scoped Classical in
/-- A quadratic probe mask pays at most one leaf per forest root plus the probe's failure cost. -/
private theorem exists_reindexed_quad_forest_mask {n m : ℕ} {f : BooleanFunction n}
    (e : Fin n ↪ BitString m)
    (c : Circuit signature n 1)
    (hQuad : ∀ (a : BitString m) (b0 : Bool) (qc qd : BitString m),
      f (fun i => rankOneQuad a b0 qc qd (e i)) = true) :
    ∃ (x : BitString n) (P : Finset (Fin n)),
      4 * P.card ≤ 5 * ((ORRoot c.program (c.outputs 0)).card +
        (ANDRoot c.program (c.outputs 0)).card) ∧
      IsForestMask c.program (c.outputs 0) x P ∧ f x = true := by
  let p := c.program
  let root := c.outputs 0
  obtain ⟨q, hqLe⟩ := exists_quad_probe_avg e (forestRoots p root) (forestInputs p root)
  let x : BitString n := fun i => rankOneQuad q.1.1 q.1.2 q.2.1 q.2.2 (e i)
  let mask (I : Finset (Fin n)) (b : Bool) : Finset (Fin n) :=
    if h : ∃ i ∈ I, x i = b then {Classical.choose h} else I
  let branch (b : Bool) :=
    (forestRoots p root b).biUnion fun r => mask (forestInputs p root b r) (!b)
  let Mask := branch false ∪ branch true
  have hBranchCard (b : Bool) :
      (branch b).card ≤ (forestRoots p root b).card +
        ∑ r ∈ forestRoots p root b,
          if q ∈ constQuad ((forestInputs p root b r).image e) b then
            (forestInputs p root b r).card - 1 else 0 := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hEx : ∃ i ∈ forestInputs p root b r, x i = !b
    · simp only [mask, hEx, ↓reduceDIte, Finset.card_singleton]
      omega
    · have hMem : q ∈ constQuad ((forestInputs p root b r).image e) b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          have : x i ≠ !b := fun hEq => hEx ⟨i, hi, hEq⟩
          cases hxi : x i <;> cases b <;> simp_all [x]⟩
      simp only [mask, hEx, ↓reduceDIte, hMem, ↓reduceIte]
      omega
  have hMaskCard : Mask.card ≤ (branch false).card + (branch true).card := Finset.card_union_le ..
  have hF := hBranchCard false
  have hT := hBranchCard true
  refine ⟨x, Mask, ?_, fun b r hr => ?_, hQuad q.1.1 q.1.2 q.2.1 q.2.2⟩
  · simp only [Fintype.sum_bool] at hqLe
    dsimp only [p, root, ORRoot, ANDRoot] at hF hT hqLe ⊢
    omega
  have hSub : branch b ⊆ Mask := by
    cases b
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hInc {i : Fin n} (hi : i ∈ mask (forestInputs p root b r) (!b)) : i ∈ Mask :=
    hSub (Finset.mem_biUnion.mpr ⟨r, hr, hi⟩)
  by_cases hEx : ∃ i ∈ forestInputs p root b r, x i = !b
  · obtain ⟨hw, hbit⟩ := Classical.choose_spec hEx
    exact Or.inl ⟨Classical.choose hEx, hw, hInc (by simp [mask, hEx]), hbit⟩
  · exact Or.inr fun i hi => hInc (by simpa [mask, hEx] using hi)

/-- A sparse Boolean function accepting every reindexed rank-one quadratic probe requires
a De Morgan circuit with at least `(2 + 1 / 105) * n` gates up to the description-size loss. -/
theorem quad_reindexed_forest_size_ports {n m B : ℕ} {f : BooleanFunction n}
    (e : Fin n ↪ BitString m) (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hQuad : ∀ (a : BitString m) (b0 : Bool) (qc qd : BitString m),
      f (fun i => rankOneQuad a b0 qc qd (e i)) = true) :
    210 * (2 * n) + 2 * n ≤
      210 * (complexity interpretation (single f) + 2 * B + 1) + 17 * B := by
  obtain ⟨c, hc, hSize⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  have hfCorner (b : Bool) : f (fun _ => b) = true := by
    simpa only [rankOneQuad, zero_dotProduct, Bool.zero_eq_false, Bool.xor_false, Bool.false_and]
      using hQuad 0 b 0 0
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc _) 0).trans (hfCorner false)
  have h1 : cornerValue p true root = true := (congrFun (hc _) 0).trans (hfCorner true)
  obtain ⟨x, P, hP, hMask, hx⟩ := exists_reindexed_quad_forest_mask e c hQuad
  have hAccept (y : BitString n) (hy : ∀ i ∈ P ∪ stopInputs p root, y i = x i) : f y = true :=
    (congrFun (hc y) 0).symm.trans <|
      (hMask.trace_eq h0 h1 (fun _ _ => rfl)
        (fun i hi => hy i (Finset.mem_union_left _ hi))
        (fun _ hk => Or.inl fun a i ha =>
          hy i (Finset.mem_union_right _ (stopInput_mem_of_wire hk a ha)))).trans <|
        (congrFun (hc x) 0).trans hx
  have hMasked := card_univ_sdiff_le_of_accepts_agreeing hSparse x _ hAccept
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hMasked
  have hUnion := Finset.card_union_le P (stopInputs p root)
  have hBudget := card_stopInputs_and_roots_le_ports c hc hSparse (hfCorner false) (hfCorner true)
  have hN0 := card_needInputs_ge_of_sparse c hc hSparse false (hfCorner false)
  have hN1 := card_needInputs_ge_of_sparse c hc hSparse true (hfCorner true)
  have hAcct := needInputs_add_slack_eq p root h0 h1
  dsimp only [p, root] at hMasked hUnion hAcct
  omega

/-- The improved leading coefficient for the exact quadratic-cutoff slice. -/
theorem mcspSquare_quad_super_twoN_ports (m : ℕ) (hm : 13 ≤ m) :
    210 * (2 * 2 ^ m) + 2 * 2 ^ m ≤
      210 * (complexity interpretation (single (mcspSquare m)) +
        2 * descriptionBitBound m + 1) + 17 * descriptionBitBound m :=
  quad_reindexed_forest_size_ports (BitString.equivFin m).symm.toEmbedding
    (card_accepting_mcspSquare_le m) (fun a b qc qd => by
      change mcspSquare m (MCSP.truthTable m (rankOneQuad a b qc qd)) = true
      exact mcspSquare_accepts_rankOneQuad m hm a b qc qd)

/-- Concrete unconditional De Morgan circuit lower bound at `m = 32` (`N = 2 ^ 32`):
`8,630,785,718 ≤ complexity (mcspSquare 32)`. -/
theorem mcspSquare_32_super_twoN :
    8630785718 ≤ complexity interpretation (single (mcspSquare 32)) := by
  have h := mcspSquare_quad_super_twoN_ports 32 (by decide)
  rw [show descriptionBitBound 32 = 25625 by decide] at h
  omega

end Cslib.MCSP.SuperTwoN
