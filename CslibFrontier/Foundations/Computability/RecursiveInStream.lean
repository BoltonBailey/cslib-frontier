/-
Copyright (c) 2026 Matthew Doty, viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, viniciusdepadua
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.RecursiveInContinuous
import CslibFrontier.Foundations.Computability.TuringJoin
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Type-2 computability on Baire space

A partial map `F : (ℕ → ℕ) →. (ℕ → ℕ)` on Baire space is *computable relative to the oracle `p`*
when one oracle code `c` computes every output entry from the join of `p` with the input:
`(F x) n = Φ_c^{p ⊕ x}(n)` for every `x` in the domain of `F` and every `n`
(`Nat.RecursiveIn.Code.ComputesStream`). Nothing is required outside the domain. A map is
*computable* when it is computable relative to the oracle that is constantly `0`, that is, relative
to no information (`Nat.RecursiveIn.StreamComputable`); equivalently, relative to some computable
oracle.

* *Composition.* If `c` computes `F` and `d` computes `G` relative to `p`, then the code
  `streamComp d c = d.subst (join joinLeft c)` computes `G ∘ F` relative to `p`: it runs `d`
  relative to `p ⊕ y`, where `y` is the output of `c` relative to `p ⊕ x`. The map
  `(d, c) ↦ streamComp d c` is primitive recursive. Maps computable relative to `p` and to `q`
  compose to a map computable relative to `p ⊕ q`.
* *Continuity.* By the use principle (`Nat.RecursiveIn.Code.exists_cylinder_of_mem_eval_join`), a
  map computable relative to a total oracle is continuous on its domain. Its code computes it on
  the set of inputs on which the code converges at every entry, a Gδ set that contains the domain.
  Conversely, one fixed search code computes every partial map that is continuous on its domain
  relative to an oracle encoding a neighbourhood function restricted to prefixes extended by points
  of the domain (`Nat.RecursiveIn.Code.exists_code_continuous_get`), yielding the full
  characterization `Nat.RecursiveIn.continuous_get_iff_streamComputableIn` and Gδ extension
  `Nat.RecursiveIn.exists_gδ_extension_of_continuous_get`. For total maps, this specializes to
  `Continuous F ↔ ∃ p, StreamComputableIn p F`.
* *The effective form.* A total map is computable exactly when it has a computable associate
  (`Nat.RecursiveIn.Code.IsAssociate`). One direction runs the fixed search code of
  `Nat.RecursiveIn.Code.exists_code_isAssociate` relative to the associate; for the other, the
  associate answers `⟨n, σ⟩` with `v + 1` when the stage-`|σ|` evaluation of the code against the
  finite oracle prefix `σ` returns `v`.

## Main definitions

* `Cslib.ForMathlib.Nat.RecursiveIn.Code.ComputesStream`: a code computes a partial map relative
  to an oracle.
* `Cslib.ForMathlib.Nat.RecursiveIn.Code.evalStream`: the partial map that a code computes
  relative to an oracle.
* `Cslib.ForMathlib.Nat.RecursiveIn.Code.streamComp`: the code of a composite.
* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn`,
  `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputable`: computability of a partial map relative to
  an oracle, and without one.
* `Cslib.ForMathlib.Nat.RecursiveIn.limStream`: the limit operator on Baire space, with interface
  lemma `Cslib.ForMathlib.Nat.RecursiveIn.mem_limStream`.

## Main results

* `Cslib.ForMathlib.Nat.RecursiveIn.Code.ComputesStream.comp`,
  `Cslib.ForMathlib.Nat.RecursiveIn.Code.primrec₂_streamComp`,
  `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn.comp`,
  `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputable.comp`: closure under composition, with the
  composite's code a primitive recursive function of the two codes.
* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn.of_turingReducible`: computability relative
  to `p` passes to every oracle that computes `p`.
* `Cslib.ForMathlib.Nat.RecursiveIn.streamComputable_iff_exists_computable`: computability without
  an oracle is computability relative to a computable oracle.
* `Cslib.ForMathlib.Nat.RecursiveIn.Code.continuous_get_iff_forall_exists_cylinder`: continuity of
  a partial map on its domain as local constancy of each output entry on cylinders.
* `Cslib.ForMathlib.Nat.RecursiveIn.Code.exists_code_continuous_get`: one fixed code computes every
  partial map continuous on its domain relative to an oracle encoding it.
* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn.continuous_get`: a map computable relative
  to a total oracle is continuous on its domain.
* `Cslib.ForMathlib.Nat.RecursiveIn.Code.isGδ_dom_evalStream`: the domain of `evalStream` is a Gδ
  set.
* `Cslib.ForMathlib.Nat.RecursiveIn.continuous_get_iff_streamComputableIn`: the continuity theorem
  for partial maps.
* `Cslib.ForMathlib.Nat.RecursiveIn.exists_gδ_extension_of_continuous_get`: every continuous
  partial map extends to a computable continuous partial map with a Gδ domain.
* `Cslib.ForMathlib.Nat.RecursiveIn.continuous_iff_streamComputableIn`: the continuity theorem for
  total maps.
* `Cslib.ForMathlib.Nat.RecursiveIn.streamComputable_iff_exists_isAssociate`: a total map is
  computable exactly when it has a computable associate.
* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn.turingReducible_of_mem`,
  `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputable.computable_of_mem`,
  `Cslib.ForMathlib.Nat.RecursiveIn.streamComputableIn_const_iff`: Turing-degree bounds on outputs
  and characterization of computable points as computable constant maps.
* `Cslib.ForMathlib.Nat.RecursiveIn.not_continuous_get_limStream`,
  `Cslib.ForMathlib.Nat.RecursiveIn.not_streamComputableIn_limStream`: the limit operator is
  discontinuous on its domain and not computable relative to any total oracle.

## Implementation notes

Oracles are partial functions `ℕ →. ℕ`, as in `Nat.RecursiveIn.Code.eval`, so that the oracles
of a composite are joined by `Partrec.join`. The continuity results take a total oracle, since the
use principle `Nat.RecursiveIn.Code.exists_use` is stated for total oracles. A total map
`F : (ℕ → ℕ) → ℕ → ℕ` enters through the coercion to `(ℕ → ℕ) →. (ℕ → ℕ)`, and
`Nat.RecursiveIn.Code.computesStream_coe_iff` turns `ComputesStream` into the entrywise equations
of `RecursiveInContinuous`.

The definition is the relative form of the type-2 machines of Weihrauch: a code reads its input
through the oracle and produces its output entry by entry, instead of writing an infinite output
tape. The associate is Kleene's neighbourhood function in a form that only asks for consistency on
prefixes of each input, not monotonicity in the prefix.

## References

* [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*
  ][BrattkaGherardiPauly2018]: the limit map on Baire space (Section 6, p. 16).
* [K. Weihrauch, *Computable Analysis: An Introduction*][Weihrauch2000]: background on type-2
  machines, composition, and the continuity of computable functions and their domains.
* [S. C. Kleene and R. E. Vesley, *The Foundations of Intuitionistic
  Mathematics*][KleeneVesley1965]: background on neighbourhood functions and associates.
* [J. van Oosten, *Realizability: An Introduction to its Categorical Side*][vanOosten2008]:
  background on Kleene's second model and its computable submodel.
-/

public section

open Encodable Denumerable PiNat
open _root_.Nat.RecursiveIn (Code)
open _root_.Nat.RecursiveIn.Code
open scoped Cslib.ForMathlib.Partrec Computability

namespace Cslib.ForMathlib.Nat.RecursiveIn

namespace Code

/-- The code `c` *computes the partial map `F`* on Baire space *relative to the oracle `p`*: for
every input `x` in the domain of `F`, the code run relative to the join `p ⊕ x` computes the output
`F x` entry by entry. Outside the domain of `F` nothing is required. -/
@[expose] def ComputesStream (p : ℕ →. ℕ) (c : Code) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∀ x, ∀ y ∈ F x, eval (p ⊕ (x : ℕ →. ℕ)) c = (y : ℕ →. ℕ)

/-- The partial map on Baire space that the code `c` computes relative to the oracle `p`: it is
defined at `x` when the code converges relative to `p ⊕ x` at every entry. -/
def evalStream (p : ℕ →. ℕ) (c : Code) : (ℕ → ℕ) →. (ℕ → ℕ) := fun x =>
  ⟨∀ n, (eval (p ⊕ (x : ℕ →. ℕ)) c n).Dom, fun h n => (eval (p ⊕ (x : ℕ →. ℕ)) c n).get (h n)⟩

@[simp]
theorem dom_evalStream {p : ℕ →. ℕ} {c : Code} {x : ℕ → ℕ} :
    (evalStream p c x).Dom ↔ ∀ n, (eval (p ⊕ (x : ℕ →. ℕ)) c n).Dom :=
  Iff.rfl

theorem mem_evalStream {p : ℕ →. ℕ} {c : Code} {x y : ℕ → ℕ} :
    y ∈ evalStream p c x ↔ eval (p ⊕ (x : ℕ →. ℕ)) c = (y : ℕ →. ℕ) := by
  refine ⟨fun ⟨h, hy⟩ => funext fun n => ?_, fun h => ⟨fun n => ?_, funext fun n => ?_⟩⟩
  · exact hy ▸ (Part.some_get (h n)).symm
  · exact (h ▸ Part.mem_some (y n) : y n ∈ eval (p ⊕ (x : ℕ →. ℕ)) c n).fst
  · exact Part.get_eq_of_mem (h ▸ Part.mem_some (y n)) _

/-- A code computes the partial map it evaluates to. -/
theorem computesStream_evalStream (p : ℕ →. ℕ) (c : Code) :
    ComputesStream p c (evalStream p c) :=
  fun _ _ => mem_evalStream.1

/-- A code computing `F` converges at every entry on the domain of `F`, so `F` is a restriction
of `evalStream p c`. -/
theorem ComputesStream.mem_evalStream {p : ℕ →. ℕ} {c : Code} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h : ComputesStream p c F) {x y : ℕ → ℕ} (hy : y ∈ F x) : y ∈ evalStream p c x :=
  Code.mem_evalStream.2 (h x y hy)

/-- For a total map, `ComputesStream` is the entrywise equation of `RecursiveInContinuous`. -/
theorem computesStream_coe_iff {p : ℕ →. ℕ} {c : Code} {F : (ℕ → ℕ) → ℕ → ℕ} :
    ComputesStream p c F ↔ ∀ (x : ℕ → ℕ) n, eval (p ⊕ (x : ℕ →. ℕ)) c n = Part.some (F x n) := by
  simp only [ComputesStream, PFun.coe_val, Part.mem_some_iff, forall_eq]
  exact forall_congr' fun x => funext_iff

/-! ### Composition -/

/-- The code of the composite of two maps computed relative to the same oracle `p`: it runs `d`
relative to `p ⊕ y`, where `y` is the output of `c` relative to `p ⊕ x`. -/
noncomputable def streamComp (d c : Code) : Code :=
  subst d (join joinLeft c)

/-- The code of the composite is a primitive recursive function of the two codes. -/
theorem primrec₂_streamComp : Primrec₂ streamComp :=
  primrec₂_subst.comp Primrec.fst (primrec₂_join.comp (Primrec.const _) Primrec.snd)

/-- **Closure under composition.** If `c` computes `F` and `d` computes `G` relative to `p`, then
`streamComp d c` computes `G ∘ F` relative to `p`. -/
theorem ComputesStream.comp {p : ℕ →. ℕ} {c d : Code} {F G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hd : ComputesStream p d G) (hc : ComputesStream p c F) :
    ComputesStream p (streamComp d c) (G.comp F) := by
  intro x z hz
  obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.1 (PFun.comp_apply G F x ▸ hz)
  rw [streamComp, eval_subst, eval_join, eval_joinLeft, hc x y hy, hd y z hz]

/-- A code computing `F` relative to `p` gives one computing `F` relative to `q`, given a code `a`
that computes `p` relative to `q`. -/
theorem ComputesStream.subst {p q : ℕ →. ℕ} {a c : Code} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (ha : eval q a = p) (hc : ComputesStream p c F) :
    ComputesStream q (Code.subst c (join (Code.subst a joinLeft) joinRight)) F := by
  intro x y hy
  rw [eval_subst, eval_join, eval_subst, eval_joinLeft, ha, eval_joinRight, hc x y hy]

/-! ### Continuity on the domain -/

/-- **Computable maps are continuous on their domain**, entrywise: each output entry is constant on
the inputs of the domain in some cylinder around `x`. -/
theorem ComputesStream.exists_cylinder {p : ℕ → ℕ} {c : Code} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h : ComputesStream p c F) {x y : ℕ → ℕ} (hy : y ∈ F x) (n : ℕ) :
    ∃ N, ∀ x' ∈ cylinder x N, ∀ y' ∈ F x', y' n = y n := by
  obtain ⟨N, hN⟩ := exists_cylinder_of_mem_eval_join (c := c) (n := n) (v := y n)
    (by rw [h x y hy]; exact Part.mem_some _)
  refine ⟨N, fun x' hx' y' hy' => Part.mem_unique ?_ (hN x' hx')⟩
  rw [h x' y' hy']
  exact Part.mem_some _

/-- **The domain of a computation is a Gδ set**: the inputs on which a code converges at every
entry, relative to a total oracle, form a countable intersection of open sets. -/
theorem isGδ_dom_evalStream (p : ℕ → ℕ) (c : Code) : IsGδ (evalStream p c).Dom := by
  have hdom : (evalStream p c).Dom =
      ⋂ n, {x : ℕ → ℕ | (eval ((p : ℕ →. ℕ) ⊕ (x : ℕ →. ℕ)) c n).Dom} :=
    Set.ext fun _ => by simp [PFun.Dom, evalStream]
  rw [hdom]
  refine IsGδ.iInter_of_isOpen fun n => isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨N, hN⟩ := exists_cylinder_of_mem_eval_join (Part.get_mem hx)
  exact ⟨cylinder x N, fun y hy => Part.dom_iff_mem.2 ⟨_, hN y hy⟩, isOpen_cylinder _ x N,
    self_mem_cylinder x N⟩

/-- A partial map on Baire space is continuous on its domain if and only if each output entry is
constant on the inputs of the domain in some cylinder around each point of the domain. -/
theorem continuous_get_iff_forall_exists_cylinder {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    (Continuous fun x : F.Dom => (F x).get x.property) ↔
      ∀ x, ∀ y ∈ F x, ∀ n, ∃ k, ∀ x' ∈ cylinder x k, ∀ y' ∈ F x', y' n = y n := by
  refine ⟨fun hF x y hy n => ?_, fun h => continuous_pi fun n => IsLocallyConstant.continuous <|
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_⟩
  · have hx : x ∈ F.Dom := Part.dom_iff_mem.2 ⟨y, hy⟩
    have hopen : IsOpen ((fun z : F.Dom => (F z).get z.property n) ⁻¹' {y n}) :=
      (isOpen_discrete _).preimage (continuous_pi_iff.1 hF n)
    obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 hopen
    have hxU : x ∈ U := by
      have hx' : (⟨x, hx⟩ : F.Dom) ∈ Subtype.val ⁻¹' U := by
        rw [hpre]
        exact Set.mem_preimage.2 (congrFun (Part.get_eq_of_mem hy hx) n)
      exact hx'
    obtain ⟨_, ⟨z, k, rfl⟩, hxz, hsub⟩ := (isTopologicalBasis_cylinders fun _ : ℕ => ℕ)
      |>.exists_subset_of_mem_open hxU hU
    refine ⟨k, fun x' hx' y' hy' => ?_⟩
    have hx'dom : x' ∈ F.Dom := Part.dom_iff_mem.2 ⟨y', hy'⟩
    have hx'U : (⟨x', hx'dom⟩ : F.Dom) ∈ Subtype.val ⁻¹' U :=
      hsub (by rwa [← mem_cylinder_iff_eq.1 hxz])
    rw [hpre] at hx'U
    exact (congrFun (Part.get_eq_of_mem hy' hx'dom) n).symm.trans hx'U
  · obtain ⟨k, hk⟩ := h x.val ((F x.val).get x.property) (Part.get_mem x.property) n
    have hU : cylinder x.val k ∈ nhds x.val :=
      (isOpen_cylinder _ x.val k).mem_nhds (self_mem_cylinder x.val k)
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hU] with z hz
    exact hk z.val hz _ (Part.get_mem z.property)

private noncomputable def partialNbhd (F : (ℕ → ℕ) →. (ℕ → ℕ)) (n : ℕ) (σ : List ℕ) : ℕ :=
  open Classical in
  if h : (∃ x ∈ F.Dom, prefixOf x σ.length = σ) ∧
      ∃ v, ∀ x, ∀ y ∈ F x, prefixOf x σ.length = σ → y n = v
  then h.2.choose + 1 else 0

private theorem partialNbhd_eq {F : (ℕ → ℕ) →. (ℕ → ℕ)} {x y : ℕ → ℕ} {n k : ℕ}
    (hy : y ∈ F x) (h : partialNbhd F n (prefixOf x k) ≠ 0) :
    partialNbhd F n (prefixOf x k) = y n + 1 := by
  unfold partialNbhd at h ⊢
  split_ifs at h ⊢ with hv
  · rw [hv.2.choose_spec x y hy (by rw [length_prefixOf])]
  · exact absurd rfl h

private theorem partialNbhd_ne_zero {F : (ℕ → ℕ) →. (ℕ → ℕ)} {x y : ℕ → ℕ} {n k : ℕ}
    (hy : y ∈ F x) (hk : ∀ x' ∈ cylinder x k, ∀ y' ∈ F x', y' n = y n) :
    partialNbhd F n (prefixOf x k) ≠ 0 := by
  unfold partialNbhd
  split_ifs with hv
  · exact Nat.succ_ne_zero _
  · refine absurd ⟨⟨x, Part.dom_iff_mem.2 ⟨y, hy⟩, by rw [length_prefixOf]⟩,
      y n, fun x' y' hy' hpre => hk x' (prefixOf_eq_iff.1 (by rwa [length_prefixOf] at hpre))
        y' hy'⟩ hv

/-- **Continuous partial maps are computable through one fixed code.** A single oracle code `e`
computes every partial map `F` on Baire space that is continuous on its domain, relative to the
join of an oracle `p` encoding `F` with the input. -/
theorem exists_code_continuous_get :
    ∃ e : Code, ∀ F : (ℕ → ℕ) →. (ℕ → ℕ),
      (Continuous fun x : F.Dom => (F x).get x.property) →
      ∃ p : ℕ → ℕ, ComputesStream (p : ℕ →. ℕ) e F := by
  obtain ⟨e, he⟩ := exists_code_search
  refine ⟨e, fun F hF => ⟨fun m => partialNbhd F m.unpair.1 (ofNat (List ℕ) m.unpair.2),
    fun x y hy => funext fun n => ?_⟩⟩
  obtain ⟨k, hk⟩ := continuous_get_iff_forall_exists_cylinder.1 hF x y hy n
  exact he _ x n (y n)
    ⟨k, by simpa using partialNbhd_ne_zero hy hk⟩
    fun j hj => by simpa using partialNbhd_eq hy (by simpa using hj)

end Code

/-! ### Computability relative to an oracle -/

/-- The partial map `F` on Baire space is *computable relative to the oracle `p`* when some code
computes it relative to `p`. -/
@[expose] def StreamComputableIn (p : ℕ →. ℕ) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∃ c, Code.ComputesStream p c F

/-- The partial map `F` on Baire space is *computable* when some code computes it relative to the
oracle that is constantly `0`, that is, without oracle information
(`streamComputable_iff_exists_computable`). -/
@[expose] def StreamComputable (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  StreamComputableIn ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ) F

/-- Computability relative to `p` passes to every oracle `q` that computes `p`. -/
theorem StreamComputableIn.of_turingReducible {p q : ℕ →. ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hpq : p ≤ᵀ q) (hF : StreamComputableIn p F) : StreamComputableIn q F := by
  obtain ⟨a, ha⟩ := turingReducible_iff_exists_code.1 hpq
  obtain ⟨c, hc⟩ := hF
  exact ⟨_, hc.subst ha⟩

/-- **Closure under composition.** Maps computable relative to `p` and to `q` compose to a map
computable relative to `p ⊕ q`. -/
theorem StreamComputableIn.comp {p q : ℕ →. ℕ} {F G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hG : StreamComputableIn q G) (hF : StreamComputableIn p F) :
    StreamComputableIn (p ⊕ q) (G.comp F) := by
  obtain ⟨d, hd⟩ := hG.of_turingReducible (Cslib.ForMathlib.right_le_join p q)
  obtain ⟨c, hc⟩ := hF.of_turingReducible (Cslib.ForMathlib.left_le_join p q)
  exact ⟨_, hd.comp hc⟩

/-- **Closure under composition** of computable maps. -/
theorem StreamComputable.comp {F G : (ℕ → ℕ) →. (ℕ → ℕ)} (hG : StreamComputable G)
    (hF : StreamComputable F) : StreamComputable (G.comp F) := by
  rcases hG, hF with ⟨⟨_, hd⟩, ⟨_, hc⟩⟩
  exact ⟨_, hd.comp hc⟩

/-- A map is computable exactly when it is computable relative to some computable oracle. -/
theorem streamComputable_iff_exists_computable {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    StreamComputable F ↔ ∃ p : ℕ → ℕ, Computable p ∧ StreamComputableIn p F := by
  refine ⟨fun h => ⟨fun _ => 0, Computable.const 0, h⟩, fun ⟨p, hp, c, hc⟩ => ?_⟩
  obtain ⟨a, ha⟩ := Code.HasUniformCode.of_computable
    (o := fun _ : Unit => ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ)) hp
  exact ⟨_, hc.subst (ha ())⟩

/-- **Computable maps are continuous on their domain.** A map computable relative to a total
oracle, restricted to its domain, is continuous. -/
theorem StreamComputableIn.continuous_get {p : ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : StreamComputableIn p F) : Continuous fun x : F.Dom => (F x).get x.property := by
  obtain ⟨c, hc⟩ := hF
  exact Code.continuous_get_iff_forall_exists_cylinder.2 fun _ _ hy n => hc.exists_cylinder hy n

/-- **The continuity theorem for partial maps.** A partial map on Baire space is continuous on its
domain if and only if it is computable relative to some total oracle. -/
theorem continuous_get_iff_streamComputableIn {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    (Continuous fun x : F.Dom => (F x).get x.property) ↔ ∃ p : ℕ → ℕ, StreamComputableIn p F := by
  refine ⟨fun hF => ?_, fun ⟨_, hF⟩ => hF.continuous_get⟩
  obtain ⟨e, he⟩ := Code.exists_code_continuous_get
  obtain ⟨p, hp⟩ := he F hF
  exact ⟨p, e, hp⟩

/-- **Gδ extension of continuous partial maps.** Every partial map on Baire space that is
continuous on its domain extends to a partial map with a Gδ domain that is computable relative to
a total oracle and continuous on its extended domain. -/
theorem exists_gδ_extension_of_continuous_get {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : Continuous fun x : F.Dom => (F x).get x.property) :
    ∃ (p : ℕ → ℕ) (F' : (ℕ → ℕ) →. (ℕ → ℕ)),
      IsGδ F'.Dom ∧
      (∀ x, ∀ y ∈ F x, y ∈ F' x) ∧
      StreamComputableIn p F' ∧
      Continuous fun x : F'.Dom => (F' x).get x.property := by
  obtain ⟨p, c, hc⟩ := continuous_get_iff_streamComputableIn.1 hF
  exact ⟨p, Code.evalStream p c, Code.isGδ_dom_evalStream p c, fun _ _ hy => hc.mem_evalStream hy,
    ⟨c, Code.computesStream_evalStream p c⟩,
    StreamComputableIn.continuous_get ⟨c, Code.computesStream_evalStream p c⟩⟩

/-- **The continuity theorem.** A total map on Baire space is continuous if and only if it is
computable relative to some oracle. -/
theorem continuous_iff_streamComputableIn {F : (ℕ → ℕ) → ℕ → ℕ} :
    Continuous F ↔ ∃ p : ℕ → ℕ, StreamComputableIn p F := by
  simp only [StreamComputableIn, Code.computesStream_coe_iff]
  exact Code.continuous_iff_exists_code

/-! ### The effective form -/

namespace Code

/-- The associate read off a code `c` relative to the input alone: it answers `⟨n, σ⟩` with
`v + 1` when the stage-`|σ|` evaluation of `c` at `n` against the oracle prefix `σ` returns `v`,
and with `0` otherwise. -/
private def associate (c : Code) (m : ℕ) : ℕ :=
  ((evaln (ofNat (List ℕ) m.unpair.2) (ofNat (List ℕ) m.unpair.2).length c m.unpair.1).map
    (· + 1)).getD 0

private theorem computable_associate (c : Code) : Computable (associate c) := by
  have hσ : Primrec fun m : ℕ => ofNat (List ℕ) m.unpair.2 :=
    (_root_.Primrec.ofNat (List ℕ)).comp (_root_.Primrec.snd.comp _root_.Primrec.unpair)
  open _root_.Primrec in
  exact (option_getD.comp (option_map (primrec_evaln.comp (hσ.pair
    (((list_length.comp hσ).pair (const c)).pair (fst.comp _root_.Primrec.unpair))))
    (_root_.Primrec.succ.comp snd).to₂) (const 0)).to_comp

private theorem associate_apply (c : Code) (x : ℕ → ℕ) (n k : ℕ) :
    associate c (Nat.pair n (encode (prefixOf x k))) =
      ((evaln (prefixOf x k) k c n).map (· + 1)).getD 0 := by
  simp [associate, length_prefixOf]

/-- The associate read off a code that computes `F` relative to the input alone is an associate
of `F`. -/
private theorem isAssociate_associate {c : Code} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hc : ∀ (x : ℕ → ℕ) n, eval (x : ℕ →. ℕ) c n = Part.some (F x n)) :
    IsAssociate (associate c) F where
  exists_ne_zero x n := by
    obtain ⟨s, hs⟩ := mem_eval_iff_exists_evaln.1 (hc x n ▸ Part.mem_some (F x n))
    exact ⟨s, by simp [associate_apply, Option.mem_def.1 hs]⟩
  eq_of_ne_zero x n k h := by
    rw [associate_apply] at h ⊢
    cases hv : evaln (prefixOf x k) k c n with
    | none => simp [hv] at h
    | some w =>
      simp [Part.mem_some_iff.1 (hc x n ▸ evaln_sound (prefixOf_mem x k) (Option.mem_def.2 hv))]

end Code

/-- **The effective continuity theorem.** A total map on Baire space is computable exactly when it
has a computable associate. -/
theorem streamComputable_iff_exists_isAssociate {F : (ℕ → ℕ) → ℕ → ℕ} :
    StreamComputable F ↔ ∃ α : ℕ → ℕ, Computable α ∧ Code.IsAssociate α F := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨α, hα, hF⟩ => ?_⟩
  · -- Run `c` relative to the input alone, reading the constant oracle `0` from `Code.zero`.
    refine ⟨_, Code.computable_associate (Code.subst c (Code.join zero oracle)),
      Code.isAssociate_associate fun x n => ?_⟩
    rw [Code.eval_subst, Code.eval_join]
    exact Code.computesStream_coe_iff.1 hc x n
  · obtain ⟨e, he⟩ := Code.exists_code_isAssociate
    exact streamComputable_iff_exists_computable.2
      ⟨α, hα, e, Code.computesStream_coe_iff.2 (he F α hF)⟩

end Cslib.ForMathlib.Nat.RecursiveIn

namespace Cslib.ForMathlib.Nat.RecursiveIn

/-! ### Turing degrees of outputs and constant maps -/

/-- **Computable maps do not raise the Turing degree beyond the join of oracle and input.** If `F`
is computable relative to `p` and `y ∈ F x`, then `y` is Turing reducible to `p ⊕ x`. -/
theorem StreamComputableIn.turingReducible_of_mem {p : ℕ →. ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : StreamComputableIn p F) {x y : ℕ → ℕ} (hy : y ∈ F x) :
    (y : ℕ →. ℕ) ≤ᵀ (p ⊕ (x : ℕ →. ℕ)) := by
  obtain ⟨c, hc⟩ := hF
  exact turingReducible_iff_exists_code.2 ⟨c, hc x y hy⟩

/-- If `F` is computable relative to `p`, the input `x` is Turing reducible to `p` and
`y ∈ F x`, then `y` is Turing reducible to `p`. -/
private theorem StreamComputableIn.turingReducible_of_mem_of_le {p : ℕ →. ℕ}
    {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : StreamComputableIn p F) {x y : ℕ → ℕ}
    (hx : (x : ℕ →. ℕ) ≤ᵀ p) (hy : y ∈ F x) : (y : ℕ →. ℕ) ≤ᵀ p :=
  (hF.turingReducible_of_mem hy).trans (Cslib.ForMathlib.join_le p x p .rfl hx)

/-- **Computable maps send computable points to computable points.** -/
theorem StreamComputable.computable_of_mem {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : StreamComputable F)
    {x y : ℕ → ℕ} (hx : Computable x) (hy : y ∈ F x) : Computable y :=
  TuringReducible.partrec_of_const
    (hF.turingReducible_of_mem_of_le (Partrec.turingReducible hx) hy)

/-- **Computable points are the computable constant maps.** The constant map with value `y` is
computable relative to `p` exactly when `y` is Turing reducible to `p`. For `p` constantly `0` this
says that `y` is computable if and only if the constant map with value `y` is
(`StreamComputable`). No totality of `p` is needed. -/
theorem streamComputableIn_const_iff {p : ℕ →. ℕ} {y : ℕ → ℕ} :
    StreamComputableIn p (fun _ => Part.some y) ↔ (y : ℕ →. ℕ) ≤ᵀ p := by
  refine ⟨fun hF => hF.turingReducible_of_mem_of_le (x := fun _ => 0)
    (Partrec.turingReducible (Computable.const 0)) (Part.mem_some y), fun h => ?_⟩
  obtain ⟨a, ha⟩ := turingReducible_iff_exists_code.1 h
  refine ⟨Code.subst a Code.joinLeft, fun x z hz => ?_⟩
  rw [Code.eval_subst, Code.eval_joinLeft, ha, Part.mem_some_iff.1 hz]

/-! ### The limit operator on Baire space -/

section Limit

open Filter

/-- The *limit operator* on Baire space, as a partial map. An input `z : ℕ → ℕ` is read as the
double sequence `s ↦ z (Nat.pair n s)` for each `n`. The input is in the domain when, for every
`n`, this sequence is eventually constant, and the value at `n` is its eventual value. -/
noncomputable def limStream : (ℕ → ℕ) →. (ℕ → ℕ) := fun z =>
  ⟨∀ n, ∃ v, ∀ᶠ s in atTop, z (Nat.pair n s) = v, fun h n => (h n).choose⟩

/-- `y` is the limit of `z` exactly when every row `s ↦ z (Nat.pair n s)` is eventually `y n`. -/
theorem mem_limStream {z y : ℕ → ℕ} :
    y ∈ limStream z ↔ ∀ n, ∀ᶠ s in atTop, z (Nat.pair n s) = y n := by
  refine ⟨fun ⟨h, hy⟩ n => ?_, fun h => ⟨fun n => ⟨y n, h n⟩, funext fun n => ?_⟩⟩
  · rw [← hy]
    exact (h n).choose_spec
  · have hc : ∃ v, ∀ᶠ s in atTop, z (Nat.pair n s) = v := ⟨y n, h n⟩
    obtain ⟨s, hs, hs'⟩ := (hc.choose_spec.and (h n)).exists
    exact hs.symm.trans hs'

/-- The limit is defined on, and computes the expected value at, the sequences that do not depend
on the stage: the limit of `fun m => y m.unpair.1` is `y`. -/
private theorem limStream_const (y : ℕ → ℕ) : y ∈ limStream fun m => y m.unpair.1 :=
  mem_limStream.2 fun n => Eventually.of_forall fun s => by simp only [Nat.unpair_pair]

/-- The sequence whose row `0` is `0` before stage `k` and `1` from stage `k` on, and whose other
rows are `0`. -/
private def stepSeq (k m : ℕ) : ℕ := if m.unpair.1 = 0 ∧ k ≤ m.unpair.2 then 1 else 0

private theorem stepSeq_mem_cylinder (k : ℕ) : stepSeq k ∈ cylinder (fun _ => 0) k := by
  refine mem_cylinder_iff.2 fun i hi => ?_
  have : ¬ k ≤ i.unpair.2 := fun h => absurd (h.trans (Nat.unpair_right_le i)) (by omega)
  simp only [stepSeq, this, and_false, ite_false]

private theorem stepSeq_mem_limStream (k : ℕ) :
    (fun n => if n = 0 then 1 else 0) ∈ limStream (stepSeq k) := by
  refine mem_limStream.2 fun n => ?_
  rw [eventually_atTop]
  exact ⟨k, fun s hs => by by_cases hn : n = 0 <;> simp [stepSeq, hn, hs]⟩

/-- **The limit operator is discontinuous.** Restricted to its domain, `limStream` is not
continuous: the inputs `stepSeq k` converge to the zero input, which has limit `0`, while their
limits have entry `0` equal to `1`. -/
theorem not_continuous_get_limStream :
    ¬ Continuous fun x : limStream.Dom => (limStream x).get x.property := by
  intro h
  have h0 : (fun _ => 0 : ℕ → ℕ) ∈ limStream fun _ => 0 := limStream_const fun _ => 0
  obtain ⟨k, hk⟩ := Code.continuous_get_iff_forall_exists_cylinder.1 h _ _ h0 0
  exact one_ne_zero (hk _ (stepSeq_mem_cylinder k) _ (stepSeq_mem_limStream k))

/-- **The limit operator is not computable relative to any total oracle.** For every total
oracle `p`, the limit operator `limStream` is not computable relative to `p`: computable maps are
continuous on its domain, and `limStream` is not. This is the type-2 analogue of the jump: the
limit is not computable, however much total oracle information is supplied. -/
theorem not_streamComputableIn_limStream (p : ℕ → ℕ) :
    ¬ StreamComputableIn (p : ℕ →. ℕ) limStream :=
  fun h => not_continuous_get_limStream h.continuous_get

end Limit

end Cslib.ForMathlib.Nat.RecursiveIn
