/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigma
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Multiplying by a `ΠΣ` circuit of large rank

A nonzero `ΠΣ` circuit `f = ∏ L_j` over `𝔽₂` is the indicator of the affine subspace
`A = {L_1 = ⋯ = L_s = 1}` of the cube. Multiplying by `f` only sees the restriction to `A`, and
`A` has an affine parametrisation by a cube of dimension at most `n - rank f`, under which
functions of degree at most `k` pull back to functions of degree at most `k`. Hence multiplication
by `f` maps the functions of degree at most `k` onto a space of dimension at most the number of
sets of at most `k` of `n - rank f` coordinates (`PiSigma.finrank_map_mulLeft_lowDegree_le`).

This is the per-circuit constraint count in the proof of Lemma 3.6 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (p. 21), where the affine subspace is written
as `{a + A z}`. Here the parametrisation comes from a basis of the kernel of the matrix of linear
parts of the forms; its dimension is at most `n - rank f` because, `f` being nonzero, a relation
among the linear parts gives the same relation among the functions `L_j + 1`.

Adding these costs over a finite set `S` of circuits of rank at least `r` gives common annihilators:
if `L` is a linear map on a space `U` of functions of degree at most `k` and the rank of `L` exceeds
`|S|` times the cost of one circuit, some `f ∈ U` with `L f ≠ 0` annihilates every circuit in `S`.
This is Lemma 4.7 of the source (`Cslib.Logic.PL.SemanticPC.exists_annihilator_of_le_rank`), stated
over any such `U`; with the pigeon-linear functions and the identity it is the counting step of
Lemma 3.6.

## Main results

* `Cslib.Logic.PL.SemanticPC.PiSigma.finrank_map_mulLeft_lowDegree_le`.
* `Cslib.Logic.PL.SemanticPC.exists_annihilator_of_finrank_map_le`: Lemma 4.8, the common
  annihilator.
* `Cslib.Logic.PL.SemanticPC.exists_annihilator_of_le_rank`,
  `Cslib.Logic.PL.SemanticPC.exists_annihilator_of_two_mul_choose_lt`: the two forms of Lemma 4.7.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  proof of Lemma 3.6 (pp. 21–22), Lemma 4.7 and Lemma 4.8.
-/

@[expose] public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Matrix Cslib.BitString

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The bits of a point of the cube, read as a vector over `𝔽₂`. -/
def bits (x : V → Bool) : V → ZMod 2 := fun v => bitVal (ZMod 2) (x v)

/-- The linear part of an affine form, as a vector over `𝔽₂`. -/
def AffineForm.row (L : AffineForm V) : V → ZMod 2 := fun v => if v ∈ L.support then 1 else 0

theorem AffineForm.eval_eq_dotProduct (L : AffineForm V) (x : V → Bool) :
    L.eval x = L.row ⬝ᵥ bits x + L.const := by
  simp only [AffineForm.eval, AffineForm.row, dotProduct, bits, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, univ_inter]

/-- The matrix of linear parts of the forms of a `ΠΣ` circuit. -/
def PiSigma.mat (f : PiSigma V) : Matrix (Fin f.length) V (ZMod 2) := fun j => (f.get j).row

/-- A point lies in the affine subspace of a `ΠΣ` circuit exactly when the linear parts take the
prescribed values. -/
theorem PiSigma.eval_eq_one_iff (f : PiSigma V) (x : V → Bool) :
    f.eval x = 1 ↔ f.mat *ᵥ bits x = fun j => 1 + (f.get j).const := by
  have key : ∀ a c : ZMod 2, a + c = 1 ↔ a = 1 + c := by decide
  rw [PiSigma.eval_eq_one_iff_forall, funext_iff]
  refine ⟨fun h j =>
      (key _ _).1 (AffineForm.eval_eq_dotProduct (f.get j) x ▸ h _ (List.get_mem f j)),
    fun h L hL => ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hL
  exact (AffineForm.eval_eq_dotProduct (f.get j) x).symm ▸ (key _ _).2 (h j)

omit [Fintype V] in
/-- **Rank against the matrix of linear parts.** For a nonzero `ΠΣ` circuit, a relation among the
linear parts is a relation among the functions `L + 1`, so its rank is at most the rank of the
matrix of linear parts. -/
theorem PiSigma.rank_le_rank_mat [Finite V] (f : PiSigma V) (hf : f.eval ≠ 0) :
    f.rank ≤ Matrix.rank f.mat := by
  have key : ∀ u w c : ZMod 2, u + w = u + c + (w + c) := by decide
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
  -- Every `L + 1` is the image of `L.row` under `r ↦ (x ↦ (bits x + bits a) ⬝ᵥ r)`.
  let Ψ := (Matrix.of fun x : V → Bool => bits x + bits a).mulVecLin
  rw [show f.rank = finrank (ZMod 2) (Submodule.span (ZMod 2) {g | ∃ L ∈ f, g = L.eval + 1}) by
    simp only [PiSigma.rank, hf, ↓reduceIte]]
  refine (Submodule.finrank_mono (t := (LinearMap.range f.matᵀ.mulVecLin).map Ψ) ?_).trans <|
    (Submodule.finrank_map_le Ψ _).trans_eq (by rw [finrank_range_mulVecLin, rank_transpose])
  refine Submodule.span_le.2 fun _ ⟨L, hL, hLeq⟩ => hLeq ▸ ?_
  obtain ⟨j, rfl⟩ := List.get_of_mem hL
  exact ⟨(f.get j).row, ⟨Pi.single j 1, funext fun v => by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, single_dotProduct,
        one_mul]
      rfl⟩, funext fun x => by
    simpa only [Ψ, Matrix.mulVecLin_apply, mulVec, Matrix.of_apply, dotProduct_comm _ (f.get j).row,
      Pi.add_apply, Pi.one_apply, ← Pi.add_def, dotProduct_add,
      ← (PiSigma.eval_eq_one_iff_forall f a).1 (eq_one_of_ne_zero _ ha) _ hL,
      AffineForm.eval_eq_dotProduct] using
      key ((f.get j).row ⬝ᵥ bits x) ((f.get j).row ⬝ᵥ bits a) (f.get j).const⟩

omit [DecidableEq V] in
/-- **Multiplying by a `ΠΣ` circuit has small rank on low-degree functions.** Multiplication by
`f` maps the functions of degree at most `k` onto a space of dimension at most the number of sets
of at most `k` of `n - rank f` coordinates. -/
theorem PiSigma.finrank_map_mulLeft_lowDegree_le (f : PiSigma V) (k : ℕ) :
    finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) f.eval)) ≤
      #{T : Finset (Fin (Fintype.card V - f.rank)) | #T ≤ k} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hf : f.eval = 0
  · rw [show (lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) f.eval) = ⊥ from
      eq_bot_iff.2 fun _ ⟨_, _, h⟩ => by simp [← h, hf], finrank_bot]
    exact Nat.zero_le _
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
  set Kr := LinearMap.ker f.mat.mulVecLin with hKr
  set d := finrank (ZMod 2) Kr with hd
  let bK := Module.finBasis (ZMod 2) Kr
  have hmem (x : V → Bool) (hx : f.eval x ≠ 0) : bits x - bits a ∈ Kr := by
    rw [hKr, LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      (PiSigma.eval_eq_one_iff f x).1 (eq_one_of_ne_zero _ hx),
      (PiSigma.eval_eq_one_iff f a).1 (eq_one_of_ne_zero _ ha), sub_self]
  let ψ (x : V → Bool) : Fin d → Bool :=
    if hx : f.eval x = 0 then fun _ => false
    else fun i => bitEquiv (bK.repr ⟨bits x - bits a, hmem x hx⟩ i)
  -- Each coordinate on `{f = 1}` is an affine function of the `d` basis coordinates.
  let coord (v : V) : (Fin d → Bool) → ZMod 2 :=
    (fun _ => bits a v) + ∑ i, (bK i : V → ZMod 2) v • fun z => bitVal (ZMod 2) (z i)
  have hcoord v x (hx : f.eval x ≠ 0) : coord v (ψ x) = bits x v := by
    simpa only [coord, ψ, hx, ↓reduceDIte, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← bitEquiv_symm_apply, RingEquiv.symm_apply_apply, Submodule.coe_sum,
      Submodule.coe_smul, Pi.sub_apply, mul_comm ((bK _ : V → ZMod 2) v), add_sub_cancel] using
      congrArg (bits a v + ·) (congrFun (congrArg Subtype.val
        (bK.sum_repr ⟨bits x - bits a, hmem x hx⟩)) v)
  let Ψ := (LinearMap.mulLeft (ZMod 2) f.eval).comp (LinearMap.funLeft (ZMod 2) (ZMod 2) ψ)
  refine (Submodule.finrank_mono (t := (lowDegree (ZMod 2) (Fin d) k).map Ψ) ?_).trans <|
    (Submodule.finrank_map_le Ψ _).trans <| (finrank_lowDegree_le k).trans <|
      card_filter_card_le_mono (Nat.le_sub_of_add_le' <|
        (Nat.add_le_add_right (f.rank_le_rank_mat hf) d).trans_eq
          (hd.symm ▸ hKr.symm ▸ Matrix.rank_add_finrank_ker_mulVecLin f.mat)) k
  exact Submodule.map_le_iff_le_comap.2 <| Submodule.span_le.2 fun _ ⟨S, hS, hSeq⟩ => hSeq ▸
    ⟨∏ v ∈ S, coord v, lowDegree_mono (by simpa using hS : #S * 1 ≤ k)
      (prod_mem_lowDegree (a := 1) S fun v _ => Submodule.add_mem _ (const_mem_lowDegree 1 _)
        (sum_mem_lowDegree _ fun i _ => Submodule.smul_mem _ _ (bitVal_mem_lowDegree i))),
      funext fun x => if hx : f.eval x = 0 then by simp [Ψ, hx]
        else by simp [Ψ, monomial, hcoord _ x hx, bits]⟩

/-- The rank of a linear map into a finite product is at most the sum of the ranks of its
components. -/
private theorem finrank_range_pi_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] {ι N : Type*} [Fintype ι] [AddCommGroup N] [Module K N]
    (g : ι → M →ₗ[K] N) :
    finrank K (LinearMap.range (LinearMap.pi g)) ≤
      ∑ i, finrank K (LinearMap.range (g i)) :=
  (LinearMap.finrank_le_finrank_of_injective
    (f := { toFun := fun x i => ⟨x.val i, x.property.imp fun _ hm => congrFun hm i⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl })
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))).trans_eq
    (finrank_pi_fintype K)

omit [Fintype V] [DecidableEq V] in
/-- **The common annihilator**, Lemma 4.8 of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
for any finite set `S` of functions. Let `U` be a space of functions and `L` a linear map on `U`,
and let the multiples by `U` of every function in `S` span a space of dimension at most `c`. If the
rank of `L` exceeds `|S| c`, then some `f ∈ U` with `L f ≠ 0` annihilates every function in `S`.
Each function of `S` imposes at most `c` linear conditions. The source applies this to the errors
`T + a_T` of approximations of product terms, with `U` the functions of degree at most `k`. -/
theorem exists_annihilator_of_finrank_map_le [Finite V]
    {U : Submodule (ZMod 2) ((V → Bool) → ZMod 2)}
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (L : U →ₗ[ZMod 2] W)
    (S : Finset ((V → Bool) → ZMod 2)) {c : ℕ}
    (hS : ∀ g ∈ S, finrank (ZMod 2) (U.map (LinearMap.mulLeft (ZMod 2) g)) ≤ c)
    (h : #S * c < finrank (ZMod 2) (LinearMap.range L)) :
    ∃ f : U, L f ≠ 0 ∧ ∀ g ∈ S, g * (f : (V → Bool) → ZMod 2) = 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ (g : S) := (LinearMap.mulLeft (ZMod 2) g.val).domRestrict U
  have hrank : finrank (ZMod 2) (LinearMap.range (LinearMap.pi φ)) ≤ #S * c :=
    (finrank_range_pi_le φ).trans <| (sum_le_sum (g := fun _ => c) fun g _ =>
      (LinearMap.range_domRestrict U (LinearMap.mulLeft (ZMod 2) g.val)).symm ▸
        hS g.val g.property).trans_eq <| by simp
  exact (not_le_iff_exists_mem_notMem.1 fun hle : LinearMap.ker (LinearMap.pi φ) ≤
      LinearMap.ker L => by
    linarith [(LinearMap.pi φ).finrank_range_add_finrank_ker, L.finrank_range_add_finrank_ker,
      Submodule.finrank_mono hle]).imp fun _ ⟨hf, hLf⟩ =>
    ⟨hLf, fun g hg => congrFun (LinearMap.mem_ker.1 hf) ⟨g, hg⟩⟩

omit [DecidableEq V] in
/-- **Lemma 4.7** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], the annihilator count.
Let `S` be a finite set of functions computed by `ΠΣ` circuits of rank at least `r` on `n`
variables, `U` a space of functions of degree at most `k`, and `L` a linear map on `U` whose rank
exceeds `|S|` times the number of sets of at most `k` of `n - r` coordinates. Then some `f ∈ U`
with `L f ≠ 0` annihilates every function in `S`. The source takes for `U` all functions of degree
at most `k`. -/
theorem exists_annihilator_of_le_rank {k r : ℕ} (S : Finset ((V → Bool) → ZMod 2))
    (hS : ∀ g ∈ S, ∃ T : PiSigma V, T.eval = g ∧ r ≤ T.rank)
    {U : Submodule (ZMod 2) ((V → Bool) → ZMod 2)} (hU : U ≤ lowDegree (ZMod 2) V k)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (L : U →ₗ[ZMod 2] W)
    (h : #S * #{T : Finset (Fin (Fintype.card V - r)) | #T ≤ k} <
      finrank (ZMod 2) (LinearMap.range L)) :
    ∃ f : U, L f ≠ 0 ∧ ∀ g ∈ S, g * (f : (V → Bool) → ZMod 2) = 0 :=
  exists_annihilator_of_finrank_map_le L S (fun g hg =>
    let ⟨T, hT, hr⟩ := hS g hg
    hT ▸ ((Submodule.finrank_mono (Submodule.map_mono hU)).trans <|
      (T.finrank_map_mulLeft_lowDegree_le k).trans
        (card_filter_card_le_mono (Nat.sub_le_sub_left hr _) k))) h

omit [DecidableEq V] in
/-- The second form of **Lemma 4.7** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: for
`3 k ≤ n - r` it suffices that the rank of `L` exceeds `2 |S| C(n - r, k)`. -/
theorem exists_annihilator_of_two_mul_choose_lt {k r : ℕ} (hk : 3 * k ≤ Fintype.card V - r)
    (S : Finset ((V → Bool) → ZMod 2))
    (hS : ∀ g ∈ S, ∃ T : PiSigma V, T.eval = g ∧ r ≤ T.rank)
    {U : Submodule (ZMod 2) ((V → Bool) → ZMod 2)} (hU : U ≤ lowDegree (ZMod 2) V k)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (L : U →ₗ[ZMod 2] W)
    (h : 2 * #S * (Fintype.card V - r).choose k < finrank (ZMod 2) (LinearMap.range L)) :
    ∃ f : U, L f ≠ 0 ∧ ∀ g ∈ S, g * (f : (V → Bool) → ZMod 2) = 0 :=
  exists_annihilator_of_le_rank S hS hU L <| lt_of_le_of_lt (by
    rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin, Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (sum_range_choose_le_two_mul_choose hk)) h

end Cslib.Logic.PL.SemanticPC
