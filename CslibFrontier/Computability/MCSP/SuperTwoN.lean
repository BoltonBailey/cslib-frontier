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
import CslibFrontier.Foundations.Data.Finset.Average
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import CslibFrontier.Probability.BitString.AffineHash.ThreeWise
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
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

/-- Every `m`-variable rank-1 quadratic probe has De Morgan circuit complexity at most `12m + 8`. -/
private theorem complexity_rankOneQuad_le {m : ℕ} (a : BitString m) (b0 : Bool)
    (c d : BitString m) :
    complexity interpretation (single (rankOneQuad a b0 c d)) ≤ 12 * m + 8 := by
  have hDot (v : BitString m) : complexity interpretation (single fun z => v ⬝ᵥ z) ≤ 4 * m + 1 := by
    simpa only [Bool.false_xor] using complexity_affine_dot_le v false
  have hAnd : complexity interpretation (single fun z => c ⬝ᵥ z && d ⬝ᵥ z) ≤ 8 * m + 3 :=
    (complexity_and_le (fun z => c ⬝ᵥ z) (fun z => d ⬝ᵥ z)).trans
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (hDot c) (hDot d)) 1) (by omega))
  have hAff := complexity_affine_dot_le a b0
  have hXor := complexity_xor_le (fun z => b0 ^^ (a ⬝ᵥ z)) (fun z => c ⬝ᵥ z && d ⬝ᵥ z)
  exact hXor.trans
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hAff hAnd) 4) (by omega))

/-- For `m ≥ 13`, every rank-1 quadratic truth table is accepted by `mcspSquare m`. -/
theorem mcspSquare_accepts_rankOneQuad (m : ℕ) (hm : 13 ≤ m) (a : BitString m) (b0 : Bool)
    (c d : BitString m) :
    mcspSquare m (MCSP.truthTable m (rankOneQuad a b0 c d)) = true := by
  rw [mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  exact (complexity_rankOneQuad_le a b0 c d).trans (by nlinarith)

/-- Each forest root has either an absorbing witness or all of its direct
input leaves fixed to the reference table. -/
private def IsForestMask {n g : ℕ} (p : Program signature n g) (root : Wire n g)
    (x : BitString n) (P : Finset (Fin n)) : Prop :=
  (∀ r ∈ ORRoot p root,
    (∃ i ∈ orInputs p root r, i ∈ P ∧ x i = true) ∨ orInputs p root r ⊆ P) ∧
  (∀ r ∈ ANDRoot p root,
    (∃ i ∈ andInputs p root r, i ∈ P ∧ x i = false) ∨ andInputs p root r ⊆ P)

private theorem IsForestMask.trace_eq {n g : ℕ} {p : Program signature n g} {root : Wire n g}
    {x y z : BitString n} {P : Finset (Fin n)} (h : IsForestMask p root x P)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (hy : ∀ i ∈ P, y i = x i) (hz : ∀ i ∈ P, z i = x i)
    (hStop : ∀ k ∈ StopGate p root,
      (∀ a i, (p.lines k).wires a = .input i → z i = y i) ∨
      p.trace interpretation z (.gate k) = p.trace interpretation y (.gate k)) :
    p.trace interpretation z root = p.trace interpretation y root := by
  have hFixed {I : Finset (Fin n)} {b : Bool}
      (hMask : (∃ i ∈ I, i ∈ P ∧ x i = b) ∨ I ⊆ P) :
      (∃ i ∈ I, y i = b ∧ z i = b) ∨ (∀ i ∈ I, z i = y i) := by
    rcases hMask with ⟨i, hi, hiP, hxi⟩ | hsub
    · exact Or.inl ⟨i, hi, (hy i hiP).trans hxi, (hz i hiP).trans hxi⟩
    · exact Or.inr fun i hi => (hz i (hsub hi)).trans (hy i (hsub hi)).symm
  apply stopReaders_perturbation_invariant h0 h1 y z hStop
  intro b r hr
  cases b
  · exact hFixed (h.1 r hr)
  · exact hFixed (h.2 r hr)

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
  let f (ab : BitString m × Bool) (x : BitString m) := e ab ⬝ᵥ Fin.cons true x
  let q (x : BitString m) := (c ⬝ᵥ x) && (d ⬝ᵥ x)
  have he (ab : BitString m × Bool) (x : BitString m) :
      f ab x = (ab.2 ^^ (ab.1 ⬝ᵥ x)) := by
    change Matrix.vecCons ab.2 ab.1 ⬝ᵥ Matrix.vecCons true x = _
    rw [Matrix.cons_dotProduct_cons, Bool.mul_eq_and, Bool.and_true, Bool.add_eq_xor]
  have hxor (a b z : Bool) : (a ^^ b) = z ↔ a = (z ^^ b) := by
    cases a <;> cases b <;> cases z <;> decide
  have eq (ab : BitString m × Bool) :
      U.restrict (rankOneQuad ab.1 ab.2 c d) = y ↔
        U.restrict (f ab) = fun x => y x ^^ q x := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun x => ?_
    change rankOneQuad ab.1 ab.2 c d x = y x ↔ f ab x = (y x ^^ q x)
    rw [he]
    exact hxor _ _ _
  have h := ((BitString.LinearHash.isKWiseIndependentHash_dotProduct_cons_true m).comp_seedEquiv
    e).dens_filter_restrict_eq hU (fun x => y x ^^ q x)
  rw [Finset.dens_eq_card_div_card, Fintype.card_prod, Fintype.card_bool, BitString.card,
    ← pow_succ, inv_eq_one_div] at h
  have h' := (div_eq_div_iff (by positivity) (by positivity)).mp h
  simp only [one_mul] at h'
  have hset : (Finset.univ.filter fun ab : BitString m × Bool =>
      U.restrict (rankOneQuad ab.1 ab.2 c d) = y) =
      Finset.univ.filter fun ab => U.restrict (f ab) = fun x => y x ^^ q x :=
    Finset.filter_congr fun ab _ => eq ab
  rw [hset]
  exact_mod_cast h'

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
  have hSum : (rankOneQuad a b0 c d y ^^ rankOneQuad a b0 c d (y + u1) ^^
      rankOneQuad a b0 c d (y + u2) ^^ rankOneQuad a b0 c d (y + u1 + u2)) = false := by
    rw [h0, h1, h2, h3]
    cases target <;> decide
  simp only [rankOneQuad, dotProduct_add] at hSum
  have hLin (x y0 y1 y2 : Bool) :
      ((x ^^ y0) ^^ (x ^^ y0 + y1) ^^ (x ^^ y0 + y2) ^^ (x ^^ y0 + y1 + y2)) = false := by
    cases x <;> cases y0 <;> cases y1 <;> cases y2 <;> decide
  have hQuad (cy cu1 cu2 dy du1 du2 : Bool) :
      ((cy && dy) ^^ (cy + cu1 && dy + du1) ^^
       (cy + cu2 && dy + du2) ^^ (cy + cu1 + cu2 && dy + du1 + du2)) =
        ((cu1 && du2) ^^ (cu2 && du1)) := by
    cases cy <;> cases cu1 <;> cases cu2 <;> cases dy <;> cases du1 <;> cases du2 <;> decide
  have hSplit (l0 l1 l2 l3 q0 q1 q2 q3 : Bool) :
      (((l0 ^^ q0) ^^ (l1 ^^ q1)) ^^ (l2 ^^ q2) ^^ (l3 ^^ q3)) =
        (((l0 ^^ l1 ^^ l2 ^^ l3) ^^ (q0 ^^ q1 ^^ q2 ^^ q3))) := by
    cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;>
      cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> decide
  rw [hSplit, hLin, hQuad, Bool.false_xor] at hSum
  exact hSum

/-- A basis of a `Bool`-submodule `V` of `BitString m` indexed by `Fin (finrank Bool V)`. -/
private noncomputable def spanBasis {m : ℕ} (V : Submodule Bool (BitString m)) :
    Fin (Module.finrank Bool V) → BitString m :=
  let b := (Module.finBasis (ZMod 2) (Cslib.BitString.submoduleZModIso (Fin m) V)).reindex
    (finCongr (Cslib.BitString.finrank_submoduleZModIso V))
  fun i => (Cslib.BitString.toZModSpace (Fin m)).symm (b i).val

private theorem spanBasis_mem {m : ℕ} (V : Submodule Bool (BitString m))
    (i : Fin (Module.finrank Bool V)) : spanBasis V i ∈ V := by
  let b := (Module.finBasis (ZMod 2) (Cslib.BitString.submoduleZModIso (Fin m) V)).reindex
    (finCongr (Cslib.BitString.finrank_submoduleZModIso V))
  exact Cslib.BitString.mem_submoduleZModIso.mp (b i).property

private theorem mem_orthogonal_iff_spanBasis {m : ℕ} (V : Submodule Bool (BitString m))
    (y : BitString m) :
    y ∈ Cslib.BitString.orthogonal V ↔ ∀ i, y ⬝ᵥ spanBasis V i = false := by
  let b := (Module.finBasis (ZMod 2) (Cslib.BitString.submoduleZModIso (Fin m) V)).reindex
    (finCongr (Cslib.BitString.finrank_submoduleZModIso V))
  rw [Cslib.BitString.mem_orthogonal]
  refine ⟨fun hy i => by rw [dotProduct_comm]; exact hy _ (spanBasis_mem V i), fun hy x hx => ?_⟩
  have hxZ : Cslib.BitString.toZModSpace (Fin m) x ∈ Cslib.BitString.submoduleZModIso (Fin m) V :=
    Cslib.BitString.toZModSpace_mem_submoduleZModIso.mpr hx
  have hrepr : Cslib.BitString.toZModSpace (Fin m) x =
      ∑ i, b.repr ⟨Cslib.BitString.toZModSpace (Fin m) x, hxZ⟩ i • (b i).val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (b.sum_repr ⟨Cslib.BitString.toZModSpace (Fin m) x, hxZ⟩).symm
  apply Cslib.BitString.bitEquiv.symm.injective
  rw [← Cslib.BitString.toZModSpace_dotProduct, hrepr, sum_dotProduct, map_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_dotProduct, dotProduct_comm]
  have hi := congrArg Cslib.BitString.bitEquiv.symm (hy i)
  rw [← Cslib.BitString.toZModSpace_dotProduct,
    show Cslib.BitString.bitEquiv.symm false = 0 from rfl] at hi
  change Cslib.BitString.toZModSpace (Fin m) y ⬝ᵥ
    Cslib.BitString.toZModSpace (Fin m)
      ((Cslib.BitString.toZModSpace (Fin m)).symm (b i).val) = 0 at hi
  rw [(Cslib.BitString.toZModSpace (Fin m)).apply_symm_apply] at hi
  rw [hi, smul_zero]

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
  ext y
  rw [LinearMap.mem_ker, funext_iff, mem_orthogonal_iff_spanBasis]
  exact forall_congr' fun i => by rw [evalBasis_apply]; rfl

open scoped Classical in
private theorem card_evalBasis_fiber {m : ℕ} (V : Submodule Bool (BitString m))
    (t : Fin (Module.finrank Bool V) → Bool) :
    (Finset.univ.filter fun c : BitString m => evalBasis V c = t).card =
      2 ^ (m - Module.finrank Bool V) := by
  have hDim := Cslib.BitString.finrank_orthogonal_add_finrank_bool V
  have hRN := Cslib.BitString.finrank_range_add_finrank_ker_bool (evalBasis V)
  rw [Fintype.card_fin] at hDim hRN
  rw [ker_evalBasis] at hRN
  have hRangeDim : Module.finrank Bool (LinearMap.range (evalBasis V)) = Module.finrank Bool V := by
    linarith [hDim, hRN]
  have hRangeCard : (Finset.univ.filter fun y => y ∈ LinearMap.range (evalBasis V)).card =
      (Finset.univ : Finset (Fin (Module.finrank Bool V) → Bool)).card := by
    rw [show (Finset.univ.filter fun y => y ∈ LinearMap.range (evalBasis V)).card =
        Fintype.card (LinearMap.range (evalBasis V)) from (Fintype.card_subtype _).symm,
      ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool, hRangeDim,
      Finset.card_univ, BitString.card]
  have hSurj : Function.Surjective (evalBasis V) := by
    intro y
    have hUniv : Finset.univ.filter (fun y => y ∈ LinearMap.range (evalBasis V)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hRangeCard, Finset.card_univ])
    have hy : y ∈ Finset.univ.filter (fun y => y ∈ LinearMap.range (evalBasis V)) := by
      rw [hUniv]; exact Finset.mem_univ y
    exact (Finset.mem_filter.mp hy).2
  rw [LinearMap.card_filter_eq_card_ker (evalBasis V) (hSurj t),
    ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool, ker_evalBasis]
  congr 1
  omega

open scoped Classical in
private theorem card_constAffines_false {m : ℕ} (U : Finset (BitString m)) (x0 : BitString m)
    (hx0 : x0 ∈ U) :
    (constAffines U false).card =
      2 ^ (m - Module.finrank Bool (Submodule.span Bool ((U.image (x0 + ·) : Finset (BitString m)) :
        Set (BitString m)))) := by
  let V := Submodule.span Bool ((U.image (x0 + ·) : Finset (BitString m)) : Set (BitString m))
  have hDim := Cslib.BitString.finrank_orthogonal_add_finrank_bool V
  rw [Fintype.card_fin] at hDim
  have hOrthCard :
      (Finset.univ.filter fun a : BitString m => a ∈ Cslib.BitString.orthogonal V).card =
        2 ^ (m - Module.finrank Bool V) := by
    rw [show (Finset.univ.filter fun a : BitString m => a ∈ Cslib.BitString.orthogonal V).card =
        Fintype.card (Cslib.BitString.orthogonal V) from (Fintype.card_subtype _).symm,
      ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool,
      Nat.eq_sub_of_add_eq hDim]
  rw [← hOrthCard]
  refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
  · intro ⟨a, b0⟩ hab
    have hOn := (Finset.mem_filter.mp hab).2
    have hb0 : b0 = a ⬝ᵥ x0 := by
      have hx := hOn x0 hx0
      cases b0 <;> cases hDot : a ⬝ᵥ x0 <;> simp_all
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Cslib.BitString.mem_orthogonal.mpr fun w hw => ?_⟩
    refine ForMathlib.dotProduct_eq_zero_of_mem_span_left (fun z hz => ?_) hw
    rw [dotProduct_comm]
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have hOnZ := hOn z' hz'
    rw [dotProduct_add, hb0]
    cases h1 : a ⬝ᵥ x0 <;> cases h2 : a ⬝ᵥ z' <;> simp_all [Bool.add_eq_xor] <;> rfl
  · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
    change a1 = a2 at hEq; subst hEq
    have hx1 := (Finset.mem_filter.mp h1).2 x0 hx0
    have hx2 := (Finset.mem_filter.mp h2).2 x0 hx0
    exact Prod.ext rfl (by cases b1 <;> cases b2 <;> cases hDot : a1 ⬝ᵥ x0 <;> simp_all)
  · intro a ha
    have hOrth := Cslib.BitString.mem_orthogonal.mp (Finset.mem_filter.mp ha).2
    refine ⟨(a, a ⬝ᵥ x0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩, rfl⟩
    have hSpan : x0 + z ∈ V :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    have hDot := hOrth (x0 + z) hSpan
    rw [dotProduct_comm, dotProduct_add] at hDot
    cases h1 : a ⬝ᵥ x0 <;> cases h2 : a ⬝ᵥ z <;> simp_all [Bool.add_eq_xor]

open scoped Classical in
/-- For distinct nonzero `u1, u2`, at most `5/8` of pairs `(c, d)` have zero determinant on
`(u1, u2)`. -/
private theorem card_det_zero_pair {m : ℕ} (u1 u2 : BitString m)
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hne : u1 ≠ u2) :
    (Finset.univ.filter fun cd : BitString m × BitString m =>
      ((cd.1 ⬝ᵥ u1 && cd.2 ⬝ᵥ u2) ^^ (cd.1 ⬝ᵥ u2 && cd.2 ⬝ᵥ u1)) = false).card * 8 ≤
      5 * 2 ^ (2 * m) := by
  have hu12 : u1 + u2 ≠ 0 := fun h => hne <| by
    have := congrArg (· + u2) h
    simpa [BitString.add_cancel_right] using this
  have hmPos : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'; exact hu1 (Subsingleton.elim _ _)
  let fiber (c : BitString m) : Finset (BitString m) :=
    Finset.univ.filter fun d => ((c ⬝ᵥ u1 && d ⬝ᵥ u2) ^^ (c ⬝ᵥ u2 && d ⬝ᵥ u1)) = false
  have hFibCard (c : BitString m) :
      2 * (fiber c).card =
        2 ^ m + if c ⬝ᵥ u1 = false ∧ c ⬝ᵥ u2 = false then 2 ^ m else 0 := by
    have hPow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hmPos, Nat.pow_succ, mul_comm]
    by_cases h1 : c ⬝ᵥ u1 = false <;> by_cases h2 : c ⬝ᵥ u2 = false
    · have hAll : fiber c = Finset.univ := Finset.filter_true_of_mem fun _ _ => by simp [h1, h2]
      simp [hAll, h1, h2, two_mul]
    · have hEq : fiber c = Finset.univ.filter fun d => d ⬝ᵥ u1 = false := by
        ext d; simp [fiber, h1, Bool.eq_true_of_not_eq_false h2]
      rw [hEq, Cslib.BitString.card_dotProduct_eq_false hu1, hPow]; simp [h1, h2]
    · have hEq : fiber c = Finset.univ.filter fun d => d ⬝ᵥ u2 = false := by
        ext d; simp [fiber, Bool.eq_true_of_not_eq_false h1, h2]
      rw [hEq, Cslib.BitString.card_dotProduct_eq_false hu2, hPow]; simp [h1, h2]
    · have hEq : fiber c = Finset.univ.filter fun d => d ⬝ᵥ (u1 + u2) = false := by
        ext d; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, dotProduct_add,
          Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2, Bool.true_and]
        cases d ⬝ᵥ u1 <;> cases d ⬝ᵥ u2 <;> decide
      rw [hEq, Cslib.BitString.card_dotProduct_eq_false hu12, hPow]; simp [h1, h2]
  have hSplit :
      (Finset.univ.filter fun cd : BitString m × BitString m =>
        ((cd.1 ⬝ᵥ u1 && cd.2 ⬝ᵥ u2) ^^ (cd.1 ⬝ᵥ u2 && cd.2 ⬝ᵥ u1)) = false).card =
        ∑ c : BitString m, (fiber c).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun cd _ => ⟨cd.1, cd.2⟩)
      (fun cd h => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
      (fun ⟨c, d⟩ h => ⟨(c, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, rfl⟩)
  have hBoth := Cslib.BitString.card_dotProduct_eq_false_and_eq_false hu1 hu2 hne
  have hSum : 8 * (Finset.univ.filter fun cd : BitString m × BitString m =>
      ((cd.1 ⬝ᵥ u1 && cd.2 ⬝ᵥ u2) ^^ (cd.1 ⬝ᵥ u2 && cd.2 ⬝ᵥ u1)) = false).card =
      5 * 2 ^ (2 * m) := by
    rw [hSplit, show 8 * ∑ c : BitString m, (fiber c).card =
        4 * ∑ c : BitString m, 2 * (fiber c).card by sum_ring]
    simp_rw [hFibCard, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, BitString.card,
      smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [two_mul, pow_add]]
    nlinarith [hBoth]
  linarith

open scoped Classical in
private theorem card_det_zero_fin_le (d : ℕ) :
    (Finset.univ.filter fun t : (Fin d → Bool) × (Fin d → Bool) =>
      ∀ i j : Fin d, ((t.1 i && t.2 j) ^^ (t.1 j && t.2 i)) = false).card ≤ 3 * 2 ^ d := by
  have hGCov : (Finset.univ.filter fun t : (Fin d → Bool) × (Fin d → Bool) =>
      ∀ i j : Fin d, ((t.1 i && t.2 j) ^^ (t.1 j && t.2 i)) = false) ⊆
      ({0} ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ {0}) ∪
      Finset.univ.image (fun v : Fin d → Bool => (v, v)) := by
    intro ⟨tc, td⟩ hMem
    have hDet := (Finset.mem_filter.mp hMem).2
    dsimp only at hDet
    by_cases htc : tc = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr htc, Finset.mem_univ _⟩))
    · obtain ⟨i, hi⟩ : ∃ i, tc i = true := by
        by_contra h; simp only [not_exists, Bool.not_eq_true] at h; exact htc (funext h)
      have hRel (j : Fin d) : td j = (tc j && td i) := by
        have hij := hDet i j
        rw [hi, Bool.true_and] at hij
        cases htdj : td j <;> cases htcj : tc j <;> cases htdi : td i <;> simp_all
      cases htdi : td i
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_singleton.mpr
            (funext fun j => by simp [hRel j, htdi]; rfl)⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨tc, Finset.mem_univ _, Prod.ext rfl (funext fun j => by simp [hRel j, htdi])⟩)
  refine (Finset.card_le_card hGCov).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (({0} ×ˢ (Finset.univ : Finset (Fin d → Bool))) ∪
      ((Finset.univ : Finset (Fin d → Bool)) ×ˢ {0})).card ≤ 2 ^ d + 2 ^ d :=
    (Finset.card_union_le _ _).trans (by simp)
  have h2 : (Finset.univ.image (fun v : Fin d → Bool => (v, v))).card ≤ 2 ^ d :=
    Finset.card_image_le.trans (by simp)
  omega

open scoped Classical in
/-- Among all pairs `(c, d)`, those with zero determinant on `spanBasis V` occupy at most
`3 / 2 ^ (finrank Bool V)` fraction. -/
private theorem card_det_zero_basis {m : ℕ} (V : Submodule Bool (BitString m)) :
    (Finset.univ.filter fun cd : BitString m × BitString m =>
      ∀ i j : Fin (Module.finrank Bool V),
        ((cd.1 ⬝ᵥ spanBasis V i && cd.2 ⬝ᵥ spanBasis V j) ^^
         (cd.1 ⬝ᵥ spanBasis V j && cd.2 ⬝ᵥ spanBasis V i)) = false).card *
      2 ^ Module.finrank Bool V ≤ 3 * 2 ^ (2 * m) := by
  set d := Module.finrank Bool V
  have hd : d ≤ m := by
    have hDim := Cslib.BitString.finrank_orthogonal_add_finrank_bool V
    rw [Fintype.card_fin] at hDim
    change Module.finrank Bool (Cslib.BitString.orthogonal V) + d = m at hDim
    omega
  let G : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
    Finset.univ.filter fun t => ∀ i j : Fin d, ((t.1 i && t.2 j) ^^ (t.1 j && t.2 i)) = false
  let fiber (t : (Fin d → Bool) × (Fin d → Bool)) : Finset (BitString m × BitString m) :=
    (Finset.univ.filter fun c => evalBasis V c = t.1) ×ˢ
      (Finset.univ.filter fun c => evalBasis V c = t.2)
  have hSub : (Finset.univ.filter fun cd : BitString m × BitString m =>
      ∀ i j : Fin d, ((cd.1 ⬝ᵥ spanBasis V i && cd.2 ⬝ᵥ spanBasis V j) ^^
        (cd.1 ⬝ᵥ spanBasis V j && cd.2 ⬝ᵥ spanBasis V i)) = false) ⊆ G.biUnion fiber := by
    intro cd hcd
    refine Finset.mem_biUnion.mpr ⟨(evalBasis V cd.1, evalBasis V cd.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => by
        simpa [evalBasis_apply] using (Finset.mem_filter.mp hcd).2 i j⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hFibCard (t : (Fin d → Bool) × (Fin d → Bool)) : (fiber t).card = 2 ^ (2 * (m - d)) := by
    simp only [fiber, Finset.card_product, card_evalBasis_fiber, ← pow_add, two_mul]; rfl
  have hCardLe : (Finset.univ.filter fun cd : BitString m × BitString m =>
      ∀ i j : Fin d, ((cd.1 ⬝ᵥ spanBasis V i && cd.2 ⬝ᵥ spanBasis V j) ^^
        (cd.1 ⬝ᵥ spanBasis V j && cd.2 ⬝ᵥ spanBasis V i)) = false).card ≤
      3 * 2 ^ d * 2 ^ (2 * (m - d)) :=
    (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans (by
      simp_rw [hFibCard, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_det_zero_fin_le d)))
  have hPow : 2 ^ d * 2 ^ d * 2 ^ (2 * (m - d)) = 2 ^ (2 * m) := by
    rw [← pow_add, ← pow_add, show d + d + 2 * (m - d) = 2 * m by omega]
  calc
    _ * 2 ^ d ≤ (3 * 2 ^ d * 2 ^ (2 * (m - d))) * 2 ^ d := Nat.mul_le_mul_right _ hCardLe
    _ = 3 * (2 ^ d * 2 ^ d * 2 ^ (2 * (m - d))) := by ring
    _ = 3 * 2 ^ (2 * m) := by rw [hPow]

open scoped Classical in
/-- Every `goodCD` pair has exactly `|constAffines U false|` extensions `(a, b0)`. -/
private theorem card_constQuad_eq {m : ℕ} (U : Finset (BitString m)) (target : Bool) :
    (constQuad U target).card = (goodCD U target).card * (constAffines U false).card := by
  let fib (cd : BitString m × BitString m) := (constQuad U target).filter fun p => p.2 = cd
  have hPart : constQuad U target = (goodCD U target).biUnion fib := by
    ext ⟨ab, cd⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      constQuad, goodCD, fib]
    exact ⟨fun h => ⟨cd, ⟨ab, h⟩, h, rfl⟩, fun ⟨_, _, h, heq⟩ => heq ▸ h⟩
  have hDisj : ∀ c1 ∈ goodCD U target, ∀ c2 ∈ goodCD U target, c1 ≠ c2 →
      Disjoint (fib c1) (fib c2) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hQuadDiff (a a0 : BitString m) (b0 b00 : Bool) (c d z : BitString m) :
      ((b0 ^^ b00) ^^ ((a + a0) ⬝ᵥ z)) =
        (rankOneQuad a b0 c d z ^^ rankOneQuad a0 b00 c d z) := by
    simp only [rankOneQuad, add_dotProduct]
    cases b0 <;> cases b00 <;> cases a ⬝ᵥ z <;> cases a0 ⬝ᵥ z <;>
      cases c ⬝ᵥ z && d ⬝ᵥ z <;> decide
  have hFibCard (cd : BitString m × BitString m) (hcd : cd ∈ goodCD U target) :
      (fib cd).card = (constAffines U false).card := by
    obtain ⟨⟨a0, b00⟩, hWitness⟩ := (Finset.mem_filter.mp hcd).2
    refine Finset.card_bij (fun p _ => (p.1.1 + a0, p.1.2 ^^ b00)) ?_ ?_ ?_
    · intro ⟨⟨a, b0⟩, cd'⟩ hp
      have hpQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hEqCD : cd' = cd := (Finset.mem_filter.mp hp).2
      subst hEqCD
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩
      have hP := hpQ z hz; have hW := hWitness z hz; dsimp only at hP hW ⊢
      rw [hQuadDiff a a0 b0 b00 cd'.1 cd'.2 z, hP, hW, Bool.xor_self]
    · intro ⟨⟨a1, b1⟩, cd1⟩ h1 ⟨⟨a2, b2⟩, cd2⟩ h2 hEq
      have hcd1 : cd1 = cd := (Finset.mem_filter.mp h1).2
      have hcd2 : cd2 = cd := (Finset.mem_filter.mp h2).2
      subst hcd1; subst hcd2
      have hA : a1 = a2 := add_right_cancel (congrArg Prod.fst hEq)
      have hB : (b1 ^^ b00) = (b2 ^^ b00) := congrArg Prod.snd hEq
      exact Prod.ext (Prod.ext hA (by cases b1 <;> cases b2 <;> cases b00 <;> simp_all)) rfl
    · intro ⟨a', b'⟩ ha'
      refine ⟨((a' + a0, b' ^^ b00), cd), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun z hz => ?_⟩, rfl⟩, ?_⟩
      · have hD := hQuadDiff (a' + a0) a0 (b' ^^ b00) b00 cd.1 cd.2 z
        rw [BitString.add_cancel_right,
          show ((b' ^^ b00) ^^ b00) = b' by cases b' <;> cases b00 <;> rfl] at hD
        have hW := hWitness z hz; have hA := (Finset.mem_filter.mp ha').2 z hz
        dsimp only at hW hA ⊢
        rw [hW, hA] at hD
        cases hT : target <;> cases hR : rankOneQuad (a' + a0) (b' ^^ b00) cd.1 cd.2 z <;>
          simp only [hT, hR] at hD ⊢
        · exact absurd hD (by decide)
        · exact absurd hD (by decide)
      · exact Prod.ext (BitString.add_cancel_right a' a0) (by cases b' <;> cases b00 <;> rfl)
  rw [hPart, Finset.card_biUnion hDisj, Finset.sum_congr rfl hFibCard,
    Finset.sum_const, smul_eq_mul]

open scoped Classical in
/-- Any subset of a `Bool`-submodule `V` strictly exceeding half plus 1 contains a non-degenerate
2-plane square `{y, y + u1, y + u2, y + u1 + u2}`. -/
private theorem exists_square_in_dense_half {m : ℕ} {V : Submodule Bool (BitString m)}
    {U' : Finset (BitString m)} {v : BitString m} (hv : v ∈ V) (hv0 : v ≠ 0)
    (hSub : ∀ w ∈ U', w ∈ V) (hLarge : 2 ^ (Module.finrank Bool V - 1) + 2 ≤ U'.card) :
    ∃ y ∈ U', ∃ u1 u2 : BitString m,
      u1 ≠ 0 ∧ u2 ≠ 0 ∧ u1 ≠ u2 ∧ y + u1 ∈ U' ∧ y + u2 ∈ U' ∧ y + u1 + u2 ∈ U' := by
  have hdPos : 1 ≤ Module.finrank Bool V := by
    by_contra h0; have hd0 : Module.finrank Bool V = 0 := by omega
    have hCard1 : Nat.card V = 1 := by rw [Cslib.BitString.natCard_submodule_bool, hd0, pow_zero]
    have hSub1 : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hCard1.le
    exact hv0 (congrArg Subtype.val (@Subsingleton.elim _ hSub1 ⟨v, hv⟩ 0))
  let Uv := U'.image (· + v)
  have hUnionCard : (U' ∪ Uv).card ≤ 2 ^ Module.finrank Bool V := by
    have hVCard : (Finset.univ.filter fun w : BitString m => w ∈ V).card =
        2 ^ Module.finrank Bool V := by
      rw [show (Finset.univ.filter fun w : BitString m => w ∈ V).card =
          Fintype.card V from (Fintype.card_subtype _).symm,
        ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool]
    rw [← hVCard]
    refine Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hw with hw' | hwv
    · exact hSub w hw'
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hwv
      exact V.add_mem (hSub u hu) hv
  have hInterCard : 4 ≤ (U' ∩ Uv).card := by
    have hPow : 2 ^ Module.finrank Bool V = 2 * 2 ^ (Module.finrank Bool V - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hdPos, Nat.pow_succ, mul_comm]
    finset_card [U', Uv, add_left_injective v]
  let Pv := U'.filter fun y => y + v ∈ U'
  have hInterSub : U' ∩ Uv ⊆ Pv := fun y hy => by
    obtain ⟨hyU, hyUv⟩ := Finset.mem_inter.mp hy
    obtain ⟨z, hzU, hzEq⟩ := Finset.mem_image.mp hyUv
    exact Finset.mem_filter.mpr ⟨hyU, by rw [← hzEq, BitString.add_cancel_right]; exact hzU⟩
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 ∈ Pv := by finset_card [U' ∩ Uv, Pv]
  obtain ⟨y2, hy2Pv, hy2Not⟩ : ∃ y2 ∈ Pv, y2 ∉ ({y1, y1 + v} : Finset (BitString m)) := by
    finset_card [U' ∩ Uv, Pv, {y1}, {y1 + v}]
  refine ⟨y1, (Finset.mem_filter.mp hy1).1, v, y1 + y2, hv0,
    fun h => hy2Not (by simp [show y2 = y1 by
      simpa [BitString.add_cancel_left] using congrArg (y1 + ·) h]),
    fun h => hy2Not (by simp [show y2 = y1 + v by rw [h, BitString.add_cancel_left]]),
    (Finset.mem_filter.mp hy1).2,
    by simpa [BitString.add_cancel_left] using (Finset.mem_filter.mp hy2Pv).1, ?_⟩
  have hSq : y1 + v + (y1 + y2) = y2 + v := by
    funext i; change (y1 i ^^ v i ^^ (y1 i ^^ y2 i)) = (y2 i ^^ v i)
    cases y1 i <;> cases v i <;> cases y2 i <;> rfl
  rw [hSq]
  exact (Finset.mem_filter.mp hy2Pv).2

open scoped Classical in
/-- Any subset exceeding `3/4` of `V` contains a 2-plane square in every pair of directions. -/
private theorem exists_square_for_every_pair {m : ℕ} {V : Submodule Bool (BitString m)}
    {U' : Finset (BitString m)} (hSub : ∀ w ∈ U', w ∈ V)
    (hDense : 3 * 2 ^ Module.finrank Bool V < 4 * U'.card)
    {u1 u2 : BitString m} (hu1 : u1 ∈ V) (hu2 : u2 ∈ V) :
    ∃ y ∈ U', y + u1 ∈ U' ∧ y + u2 ∈ U' ∧ y + u1 + u2 ∈ U' := by
  let Vfin := Finset.univ.filter fun w : BitString m => w ∈ V
  have hVCard : Vfin.card = 2 ^ Module.finrank Bool V := by
    rw [show Vfin.card = Fintype.card V from (Fintype.card_subtype _).symm,
      ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool]
  have hSubFin : U' ⊆ Vfin := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub w hw⟩
  let bad := Vfin \ U'
  have hBad : 4 * bad.card < Vfin.card := by finset_card [Vfin, U']
  let covered := bad ∪ bad.image (· + u1) ∪ bad.image (· + u2) ∪ bad.image (· + (u1 + u2))
  obtain ⟨y, hyVfin, hyNot⟩ : ∃ y ∈ Vfin, y ∉ covered := by
    have hCovCard : covered.card < Vfin.card := by
      finset_card [bad, bad.image (· + u1), bad.image (· + u2), bad.image (· + (u1 + u2))]
    finset_card [Vfin, covered]
  have hyV : y ∈ V := (Finset.mem_filter.mp hyVfin).2
  have hNotBad (w : BitString m) (hwV : w ∈ V) (hNotCov : w ∉ bad) : w ∈ U' := by
    by_contra hNotU
    exact hNotCov (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwV⟩, hNotU⟩)
  have hNotImg (v : BitString m) (hvCov : bad.image (· + v) ⊆ covered) (hImg : y + v ∈ bad) :
      False := by
    apply hyNot
    apply hvCov
    rw [← BitString.add_cancel_right y v]
    exact Finset.mem_image_of_mem (fun x : BitString m => x + v) hImg
  refine ⟨y, hNotBad y hyV fun h => hyNot (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
    hNotBad (y + u1) (V.add_mem hyV hu1)
      (hNotImg u1 (Finset.subset_union_right.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))),
    hNotBad (y + u2) (V.add_mem hyV hu2)
      (hNotImg u2 (Finset.subset_union_right.trans Finset.subset_union_left)), ?_⟩
  rw [add_assoc]
  exact hNotBad (y + (u1 + u2)) (V.add_mem hyV (V.add_mem hu1 hu2))
    (hNotImg (u1 + u2) Finset.subset_union_right)

open scoped Classical in
private theorem det_zero_of_goodCD_square {m : ℕ} {U : Finset (BitString m)} {target : Bool}
    {x0 : BitString m} {cd : BitString m × BitString m} (hcd : cd ∈ goodCD U target)
    {y' u1 u2 : BitString m}
    (hy' : y' ∈ U.image (x0 + ·)) (hy'1 : y' + u1 ∈ U.image (x0 + ·))
    (hy'2 : y' + u2 ∈ U.image (x0 + ·)) (hy'12 : y' + u1 + u2 ∈ U.image (x0 + ·)) :
    ((cd.1 ⬝ᵥ u1 && cd.2 ⬝ᵥ u2) ^^ (cd.1 ⬝ᵥ u2 && cd.2 ⬝ᵥ u1)) = false := by
  obtain ⟨⟨a, b0⟩, hab⟩ := (Finset.mem_filter.mp hcd).2
  have hPull (z : BitString m) (hz : z ∈ U.image (x0 + ·)) : x0 + z ∈ U := by
    obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp hz
    rwa [← hwEq, BitString.add_cancel_left]
  refine det_zero_of_quad_const_on_square
    (hab (x0 + y') (hPull y' hy'))
    (hab (x0 + y' + u1) (by simpa only [add_assoc] using hPull (y' + u1) hy'1))
    (hab (x0 + y' + u2) (by simpa only [add_assoc] using hPull (y' + u2) hy'2))
    (hab (x0 + y' + u1 + u2) (by simpa only [add_assoc] using hPull (y' + u1 + u2) hy'12))

open scoped Classical in
private theorem goodCD_mul_le_case2 {m : ℕ} (U : Finset (BitString m)) (target : Bool)
    (x0 : BitString m) (V : Submodule Bool (BitString m))
    (hU'Sub : ∀ w ∈ U.image (x0 + ·), w ∈ V)
    (hVCard : (Finset.univ.filter fun w : BitString m => w ∈ V).card = 2 ^ Module.finrank Bool V)
    (hDGe1 : 1 ≤ Module.finrank Bool V)
    (hLarge : 2 ^ (Module.finrank Bool V - 1) + 2 ≤ (U.image (x0 + ·)).card)
    (hCase2 : 4 * (U.card - 1) ≤ 3 * 2 ^ Module.finrank Bool V) :
    2 * (U.card - 1) * (goodCD U target).card ≤ 2 ^ Module.finrank Bool V * 2 ^ (2 * m) := by
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ V, v ≠ 0 := by
    by_contra hAll0
    simp only [not_exists, not_and, not_ne_iff] at hAll0
    have hCard1 : 2 ^ Module.finrank Bool V ≤ 1 := by
      rw [← hVCard]
      exact Finset.card_le_one.mpr fun a ha b hb =>
        (hAll0 a (Finset.mem_filter.mp ha).2).trans (hAll0 b (Finset.mem_filter.mp hb).2).symm
    have h2d : 2 ≤ 2 ^ Module.finrank Bool V := Nat.pow_le_pow_right (by decide : 0 < 2) hDGe1
    omega
  obtain ⟨y', hy', u1, u2, hu1, hu2, hne, hy'1, hy'2, hy'12⟩ :=
    exists_square_in_dense_half hv hv0 hU'Sub hLarge
  have hSubPair : goodCD U target ⊆ Finset.univ.filter fun cd : BitString m × BitString m =>
      ((cd.1 ⬝ᵥ u1 && cd.2 ⬝ᵥ u2) ^^ (cd.1 ⬝ᵥ u2 && cd.2 ⬝ᵥ u1)) = false :=
    fun _ hcd => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      det_zero_of_goodCD_square hcd hy' hy'1 hy'2 hy'12⟩
  have hPairLe : (goodCD U target).card * 8 ≤ 5 * 2 ^ (2 * m) :=
    (Nat.mul_le_mul_right 8 (Finset.card_le_card hSubPair)).trans
      (card_det_zero_pair u1 u2 hu1 hu2 hne)
  nlinarith

open scoped Classical in
private theorem goodCD_mul_le_case3 {m : ℕ} (U : Finset (BitString m)) (target : Bool)
    (x0 : BitString m) (V : Submodule Bool (BitString m))
    (hU'Sub : ∀ w ∈ U.image (x0 + ·), w ∈ V) (hULe : U.card ≤ 2 ^ Module.finrank Bool V)
    (hDGe3 : 3 ≤ Module.finrank Bool V)
    (hDense : 3 * 2 ^ Module.finrank Bool V < 4 * (U.image (x0 + ·)).card) :
    2 * (U.card - 1) * (goodCD U target).card ≤ 2 ^ Module.finrank Bool V * 2 ^ (2 * m) := by
  set d := Module.finrank Bool V
  have hSubBasis :
      goodCD U target ⊆ Finset.univ.filter fun cd : BitString m × BitString m =>
      ∀ i j : Fin d, ((cd.1 ⬝ᵥ spanBasis V i && cd.2 ⬝ᵥ spanBasis V j) ^^
        (cd.1 ⬝ᵥ spanBasis V j && cd.2 ⬝ᵥ spanBasis V i)) = false := by
    intro cd hcd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩
    obtain ⟨y', hy', hy'1, hy'2, hy'12⟩ := exists_square_for_every_pair hU'Sub hDense
      (spanBasis_mem V i) (spanBasis_mem V j)
    exact det_zero_of_goodCD_square hcd hy' hy'1 hy'2 hy'12
  have hBasisLe : (goodCD U target).card * 2 ^ d ≤ 3 * 2 ^ (2 * m) :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card hSubBasis)).trans (card_det_zero_basis V)
  have h8 : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hDGe3
  have hMulPow : (2 * (U.card - 1) * (goodCD U target).card) * 2 ^ d ≤
      (2 ^ d * 2 ^ (2 * m)) * 2 ^ d := by
    calc (2 * (U.card - 1) * (goodCD U target).card) * 2 ^ d
        = 2 * (U.card - 1) * ((goodCD U target).card * 2 ^ d) := by ring
      _ ≤ 2 * 2 ^ d * (3 * 2 ^ (2 * m)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hBasisLe
      _ = 6 * (2 ^ d * 2 ^ (2 * m)) := by ring
      _ ≤ 2 ^ d * (2 ^ d * 2 ^ (2 * m)) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 ^ d * 2 ^ (2 * m)) * 2 ^ d := by ring
  exact Nat.le_of_mul_le_mul_right hMulPow (show 0 < 2 ^ d from Nat.pow_pos (by decide))

open scoped Classical in
/-- Uniform `1/4` vanishing bound for rank-1 quadratic probes on any `U : Finset (BitString m)`. -/
private theorem card_quad_const_mul_le {m : ℕ} (U : Finset (BitString m)) (target : Bool) :
    4 * (U.card - 1) * (constQuad U target).card ≤ 2 ^ (3 * m + 1) := by
  by_cases hU2 : U.card ≤ 1
  · rw [show U.card - 1 = 0 by omega, mul_zero, zero_mul]; exact Nat.zero_le _
  · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let U' := U.image (x0 + ·)
    let V := Submodule.span Bool (U' : Set (BitString m))
    set d := Module.finrank Bool V
    have hd : d ≤ m := by
      have hDim := Cslib.BitString.finrank_orthogonal_add_finrank_bool V
      rw [Fintype.card_fin] at hDim
      change Module.finrank Bool (Cslib.BitString.orthogonal V) + d = m at hDim; omega
    have hU'Card : U'.card = U.card := Finset.card_image_of_injective _ (add_right_injective x0)
    have hU'Sub : ∀ w ∈ U', w ∈ V := fun _ hw => Submodule.subset_span (Finset.mem_coe.mpr hw)
    have hVCard : (Finset.univ.filter fun w : BitString m => w ∈ V).card = 2 ^ d := by
      rw [show (Finset.univ.filter fun w : BitString m => w ∈ V).card =
          Fintype.card V from (Fintype.card_subtype _).symm,
        ← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool]
    have hULeSpan : U.card ≤ 2 ^ d := by
      rw [← hU'Card, ← hVCard]
      exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'Sub w hw⟩
    have hGoodTarget : 2 * (U.card - 1) * (goodCD U target).card ≤ 2 ^ d * 2 ^ (2 * m) := by
      by_cases hCase1 : 2 * (U.card - 1) ≤ 2 ^ d
      · exact Nat.mul_le_mul hCase1 ((Finset.card_le_univ _).trans (by
          rw [Fintype.card_prod, BitString.card, ← pow_add, two_mul]))
      · have hDGe1 : 1 ≤ d := by
          by_contra h0; have hd0 : d = 0 := by omega
          rw [hd0] at hULeSpan; omega
        by_cases hCase2 : 4 * (U.card - 1) ≤ 3 * 2 ^ d
        · have hPow : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hDGe1, Nat.pow_succ, mul_comm]
          exact goodCD_mul_le_case2 U target x0 V hU'Sub hVCard hDGe1
            (show 2 ^ (Module.finrank Bool V - 1) + 2 ≤ U'.card by
              change 2 ^ (d - 1) + 2 ≤ U'.card; omega)
            hCase2
        · have hDGe3 : 3 ≤ d := by
            by_contra hLt
            have hPow : 2 ^ d ≤ 4 :=
              (Nat.pow_le_pow_right (by decide) (by omega : d ≤ 2)).trans (by decide)
            omega
          exact goodCD_mul_le_case3 U target x0 V hU'Sub hULeSpan hDGe3
            (show 3 * 2 ^ Module.finrank Bool V < 4 * U'.card by
              change 3 * 2 ^ d < 4 * U'.card; omega)
    have hPowComb : (2 ^ d * 2 ^ (2 * m)) * (2 * 2 ^ (m - d)) = 2 ^ (3 * m + 1) := by
      have hMD : 2 ^ d * 2 ^ (m - d) = 2 ^ m := by rw [← Nat.pow_add, Nat.add_sub_cancel' hd]
      calc (2 ^ d * 2 ^ (2 * m)) * (2 * 2 ^ (m - d))
          = 2 * (2 ^ d * 2 ^ (m - d)) * 2 ^ (2 * m) := by ring
        _ = 2 * (2 ^ m * 2 ^ (2 * m)) := by rw [hMD]; ring
        _ = 2 ^ (3 * m + 1) := by rw [← pow_add, mul_comm 2 _, ← pow_succ]; congr 1; omega
    calc 4 * (U.card - 1) * (constQuad U target).card
        = (2 * (U.card - 1) * (goodCD U target).card) * (2 * 2 ^ (m - d)) := by
          rw [card_constQuad_eq U target, card_constAffines_false U x0 hx0]; ring
      _ ≤ (2 ^ d * 2 ^ (2 * m)) * (2 * 2 ^ (m - d)) := Nat.mul_le_mul_right _ hGoodTarget
      _ = 2 ^ (3 * m + 1) := hPowComb

/-! ### Quadratic forest averaging and improved `mcspSquare 32` lower bounds -/

open scoped Classical in
private theorem exists_quad_probe_avg {n m s : ℕ} (e : Fin n ↪ BitString m)
    (T_OR T_AND : Finset (Fin s)) (I_OR I_AND : Fin s → Finset (Fin n)) :
    ∃ q : (BitString m × Bool) × (BitString m × BitString m),
      4 * ((∑ r ∈ T_OR,
          if q ∈ constQuad ((I_OR r).image e) false then (I_OR r).card - 1 else 0) +
           (∑ r ∈ T_AND,
          if q ∈ constQuad ((I_AND r).image e) true then (I_AND r).card - 1 else 0)) ≤
        T_OR.card + T_AND.card := by
  let fail (T : Finset (Fin s)) (I : Fin s → Finset (Fin n)) (target : Bool)
      (q : (BitString m × Bool) × (BitString m × BitString m)) : ℕ :=
    ∑ r ∈ T, if q ∈ constQuad ((I r).image e) target then (I r).card - 1 else 0
  have hSum (T : Finset (Fin s)) (I : Fin s → Finset (Fin n)) (target : Bool) :
      (∑ q, 4 * fail T I target q) ≤ T.card * 2 ^ (3 * m + 1) := by
    simp only [fail, Finset.mul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun r _ => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    have hCard := card_quad_const_mul_le ((I r).image e) target
    rw [Finset.card_image_of_injective (I r) e.injective] at hCard
    calc (∑ q, 4 * if q ∈ constQuad ((I r).image e) target then (I r).card - 1 else 0)
        = 4 * ((I r).card - 1) * (constQuad ((I r).image e) target).card := by
          sum_ring [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ 2 ^ (3 * m + 1) := hCard
  have hUnivCard :
      (Finset.univ : Finset ((BitString m × Bool) × (BitString m × BitString m))).card =
        2 ^ (3 * m + 1) := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, BitString.card]
    rw [show 2 ^ m * 2 * (2 ^ m * 2 ^ m) = 2 ^ (m + m + m + 1) by ring]; congr 1; omega
  obtain ⟨q, _, hqMin⟩ := Finset.exists_forall_mul_card_le_mul_sum
    (Finset.univ_nonempty :
      (Finset.univ : Finset ((BitString m × Bool) × (BitString m × BitString m))).Nonempty)
    1 (fun _ q => 4 * (fail T_OR I_OR false q + fail T_AND I_AND true q))
  refine ⟨q, ?_⟩
  have hAvg := hqMin 0
  simp only [one_mul, hUnivCard, Nat.mul_add, Finset.sum_add_distrib] at hAvg
  have hUpper := hAvg.trans (add_le_add (hSum T_OR I_OR false) (hSum T_AND I_AND true))
  rw [← Nat.mul_add] at hUpper
  exact (Nat.mul_le_mul_right_iff (show 0 < 2 ^ (3 * m + 1) from Nat.pow_pos (by decide))).mp
    (by simpa only [← Nat.add_mul] using hUpper)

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
  let p := c.program; let root := c.outputs 0
  let T_OR := ORRoot p root; let T_AND := ANDRoot p root
  let I_OR (r : Fin c.size) := orInputs p root r; let I_AND (r' : Fin c.size) := andInputs p root r'
  obtain ⟨q, hqLe⟩ := exists_quad_probe_avg e T_OR T_AND I_OR I_AND
  let fail (T : Finset (Fin c.size)) (I : Fin c.size → Finset (Fin n)) (target : Bool)
      (q : (BitString m × Bool) × (BitString m × BitString m)) : ℕ :=
    ∑ r ∈ T, if q ∈ constQuad ((I r).image e) target then (I r).card - 1 else 0
  let x : BitString n := fun i => rankOneQuad q.1.1 q.1.2 q.2.1 q.2.2 (e i)
  let mask (I : Finset (Fin n)) (b : Bool) : Finset (Fin n) :=
    if h : ∃ i ∈ I, x i = b then {Classical.choose h} else I
  let Mask := T_OR.biUnion (fun r => mask (I_OR r) true) ∪
    T_AND.biUnion (fun r' => mask (I_AND r') false)
  have hMaskCardBranch (T : Finset (Fin c.size)) (I : Fin c.size → Finset (Fin n)) (b : Bool) :
      (T.biUnion (fun r => mask (I r) b)).card ≤ T.card + fail T I (!b) q := by
    refine Finset.card_biUnion_le.trans ?_
    rw [show T.card + fail T I (!b) q = ∑ r ∈ T, (1 +
        if q ∈ constQuad ((I r).image e) (!b) then (I r).card - 1 else 0) by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hEx : ∃ i ∈ I r, x i = b
    · simp only [mask, hEx, ↓reduceDIte, Finset.card_singleton]; omega
    · have hMem : q ∈ constQuad ((I r).image e) (!b) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        have hNe : x i ≠ b := fun hEq => hEx ⟨i, hi, hEq⟩
        cases hxi : x i <;> cases b <;> simp_all [x]
      simp only [mask, hEx, ↓reduceDIte, hMem, ↓reduceIte]
      rcases Finset.eq_empty_or_nonempty (I r) with he | hne
      · simp [he]
      · have := hne.card_pos; omega
  have hMaskCard : Mask.card ≤ T_OR.card + T_AND.card +
      (fail T_OR I_OR false q + fail T_AND I_AND true q) := by
    have h1 := Finset.card_union_le (T_OR.biUnion (fun r => mask (I_OR r) true))
      (T_AND.biUnion (fun r' => mask (I_AND r') false))
    have hOR := hMaskCardBranch T_OR I_OR true; have hAND := hMaskCardBranch T_AND I_AND false
    simp only [Bool.not_true, Bool.not_false] at hOR hAND
    dsimp only [Mask]; omega
  have hMaskSpec (T : Finset (Fin c.size)) (I : Fin c.size → Finset (Fin n)) (b : Bool)
      (hSubset : T.biUnion (fun r => mask (I r) b) ⊆ Mask) (r : Fin c.size) (hr : r ∈ T) :
      (∃ i ∈ I r, i ∈ Mask ∧ x i = b) ∨ I r ⊆ Mask := by
    have hInclude {i : Fin n} (hi : i ∈ mask (I r) b) : i ∈ Mask :=
      hSubset (Finset.mem_biUnion.mpr ⟨r, hr, hi⟩)
    by_cases hEx : ∃ i ∈ I r, x i = b
    · obtain ⟨hw, hbit⟩ := Classical.choose_spec hEx
      exact Or.inl ⟨Classical.choose hEx, hw, hInclude (by simp [mask, hEx]), hbit⟩
    · exact Or.inr fun i hi => hInclude (by simpa [mask, hEx] using hi)
  refine ⟨x, Mask, ?_, ⟨hMaskSpec T_OR I_OR true Finset.subset_union_left,
    hMaskSpec T_AND I_AND false Finset.subset_union_right⟩, hQuad q.1.1 q.1.2 q.2.1 q.2.2⟩
  dsimp only [T_OR, T_AND, p, root, fail] at hMaskCard hqLe
  omega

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
    have hEq : (fun i : Fin n => rankOneQuad 0 b 0 0 (e i)) = fun _ => b := by
      funext i
      simp only [rankOneQuad, zero_dotProduct]
      cases b <;> rfl
    simpa only [hEq] using hQuad 0 b 0 0
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc _) 0).trans (hfCorner false)
  have h1 : cornerValue p true root = true := (congrFun (hc _) 0).trans (hfCorner true)
  obtain ⟨x, P, hP, hMask, hx⟩ := exists_reindexed_quad_forest_mask e c hQuad
  have hAccept (y : BitString n) (hy : ∀ i ∈ P ∪ stopInputs p root, y i = x i) : f y = true := by
    have he := hMask.trace_eq h0 h1 (fun _ _ => rfl)
      (fun i hi => hy i (Finset.mem_union_left _ hi))
      (fun _ hk =>
        Or.inl fun a i ha => hy i (Finset.mem_union_right _ (stopInput_mem_of_wire hk a ha)))
    exact (congrFun (hc y) 0).symm.trans (he.trans ((congrFun (hc x) 0).trans hx))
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
  change 210 * (2 * 4294967296) + 2 * 4294967296 ≤
    210 * (complexity interpretation (single (mcspSquare 32)) + 2 * 25625 + 1) + 17 * 25625 at h
  omega

end Cslib.MCSP.SuperTwoN
