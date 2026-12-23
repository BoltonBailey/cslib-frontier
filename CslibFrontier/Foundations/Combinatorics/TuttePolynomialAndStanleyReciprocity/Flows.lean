/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.TuttePoly
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tutte's nowhere-zero `H`-flow and integer `k`-flow theorems

Develops Tutte's algebraic flow theory on finite edge-indexed multigraphs `EdgeGraph V E`:

* Nowhere-zero abelian group flows `IsNowhereZeroFlow` and integer `k`-flows
  `IsIntNowhereZeroKFlow`, represented as documented `Prop`-valued structures.
* **Tutte's (1954) group-independent flow theorem** (`card_nowhereZeroFlows_eq_tuttePoly`):
  over any finite abelian group `H`, the number of nowhere-zero `H`-flows depends only on `|H|`
  and equals `(-1) ^ n(G) * T_G(0, 1 - |H|)`, derived from the universal Tutte–Grothendieck
  recipe (`eq_tutteRecipeEval`).
* **Tutte's (1950) integer `k`-flow equivalence** (`exists_intNowhereZeroKFlow_iff`):
  for every `k ≥ 2`, `G` admits an integer nowhere-zero `k`-flow (`0 < |f e| < k`) iff
  `0 < (-1) ^ n(G) * T_G(0, 1 - k)`, proved by lifting a `ZMod k`-flow to `ℤ` and pushing `k`
  units of flow along simple residual chains until total vertex excess reaches `0`.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.IsNowhereZeroFlow`: nowhere-zero `H`-flow with Kirchhoff
  conservation at every vertex (`Prop`-valued structure with `kirchhoff` and `nowhereZero`).
* `Cslib.Combinatorics.TuttePolynomial.IsIntNowhereZeroKFlow`: integer nowhere-zero `k`-flow
  (`Prop`-valued structure with `kirchhoff`, `nowhereZero`, and `abs_lt`).

## Main results

* `Cslib.Combinatorics.TuttePolynomial.card_nowhereZeroFlows_eq_tuttePoly`: Tutte's
  group-independent nowhere-zero `H`-flow counting theorem.
* `Cslib.Combinatorics.TuttePolynomial.exists_intNowhereZeroKFlow_iff`: Tutte's equivalence
  between integer nowhere-zero `k`-flows and positivity of the flow polynomial at `k`.

## Implementation notes

* Kirchhoff outflow/inflow sums are unified through the private `flowEnd` helper so cut,
  deletion, contraction, and single-edge update identities are proved once for both endpoints.
* The integer-flow lifting argument factors out `exists_nodup_isChain_of_reflTransGen` (extracting
  a simple path in any binary relation) and `intFlow_push_edge` / `intFlow_push_chain` (shifting
  `k` units of excess along a simple residual path while maintaining `0 < |f e| < k`).
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* W. T. Tutte (1950, 1954)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u v

variable {V E : Type u} {H : Type v}

/-- Nowhere-zero `H`-flow on `G` with Kirchhoff conservation at every vertex. -/
structure IsNowhereZeroFlow [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) : Prop where
  /-- Kirchhoff conservation: outflow equals inflow at every vertex. -/
  kirchhoff : ∀ v : V,
    ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
      ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e
  /-- Every edge carries a nonzero group element. -/
  nowhereZero : ∀ e : E, f e ≠ 0

instance instDecidableIsNowhereZeroFlow [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup H] [DecidableEq H] (G : EdgeGraph V E) (f : E → H) :
    Decidable (IsNowhereZeroFlow G f) :=
  decidable_of_iff
    ((∀ v : V, ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
      ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e) ∧
      ∀ e : E, f e ≠ 0)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

section TutteFlows

private def flowEnd [DecidableEq V] [Fintype E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  ∑ e ∈ univ.filter (fun e => endFn (G.ends e) = v), f e

private def flowOut [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  flowEnd Prod.fst G f v

private def flowIn [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  flowEnd Prod.snd G f v

private theorem sum_flowEnd [DecidableEq V] [Fintype E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (f : E → H) (S : Finset V) :
    ∑ v ∈ S, flowEnd endFn G f v =
      ∑ e ∈ univ.filter (fun e => endFn (G.ends e) ∈ S), f e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun e => endFn (G.ends e) ∈ S)
    (t := S) (g := fun e => endFn (G.ends e)) (f := f) (fun e he => (mem_filter.mp he).right)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [flowEnd]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hv, h⟩, And.right⟩

private theorem flowEnd_deleteEdge_split [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : V × V → V) (G : EdgeGraph V E) (e : E) (f : E → H) (v : V) :
    flowEnd endFn G f v = (if endFn (G.ends e) = v then f e else 0) +
      flowEnd endFn (deleteEdge G e) (fun e' => f e'.val) v := by
  rw [flowEnd, flowEnd, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_eq_add_sum_subtype_ne _ e]
  refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
  ext x
  simp

private theorem flowEnd_contractEdge_other [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : ∀ {W : Type u}, W × W → W)
    (hend_map : ∀ {W₁ W₂ : Type u} (φ : W₁ → W₂) (p : W₁ × W₁),
      endFn (φ p.fst, φ p.snd) = φ (endFn p))
    (G : EdgeGraph V E) {e : E} (f' : {e' : E // e' ≠ e} → H)
    {w : V} (hwu : w ≠ (G.ends e).fst) (hwv : w ≠ (G.ends e).snd) :
    flowEnd endFn (contractEdge G e) f' (Quotient.mk _ w) =
      flowEnd endFn (deleteEdge G e) f' w := by
  rw [flowEnd, flowEnd]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  simp only [contractEdge_ends, deleteEdge_ends, hend_map]
  constructor
  · intro h
    rcases (edgeConn_singleton_iff G e _ _).mp (Quotient.exact h) with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h0
    · exact absurd h2 hwv
    · exact absurd h2 hwu
  · exact congrArg _

private theorem flowEnd_contractEdge_uv [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : ∀ {W : Type u}, W × W → W)
    (hend_map : ∀ {W₁ W₂ : Type u} (φ : W₁ → W₂) (p : W₁ × W₁),
      endFn (φ p.fst, φ p.snd) = φ (endFn p))
    (G : EdgeGraph V E) {e : E} (huv : (G.ends e).fst ≠ (G.ends e).snd)
    (f' : {e' : E // e' ≠ e} → H) :
    flowEnd endFn (contractEdge G e) f' (Quotient.mk _ (G.ends e).fst) =
      flowEnd endFn (deleteEdge G e) f' (G.ends e).fst +
        flowEnd endFn (deleteEdge G e) f' (G.ends e).snd := by
  rw [flowEnd, flowEnd, flowEnd, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [contractEdge_ends, deleteEdge_ends, hend_map]
  have hiff : Quotient.mk (connSetoid G {e}) (endFn (G.ends x.val)) =
      Quotient.mk (connSetoid G {e}) (G.ends e).fst ↔
      endFn (G.ends x.val) = (G.ends e).fst ∨ endFn (G.ends x.val) = (G.ends e).snd := by
    rw [Quotient.eq]
    change EdgeConn G {e} _ _ ↔ _
    rw [edgeConn_singleton_iff]
    grind
  rw [if_congr hiff rfl rfl]
  by_cases h1 : endFn (G.ends x.val) = (G.ends e).fst
  · simp [h1, huv]
  · by_cases h2 : endFn (G.ends x.val) = (G.ends e).snd
    · simp [h2, huv.symm]
    · simp [h1, h2]

private theorem flowEnd_update_sub [DecidableEq V] [Fintype E] [DecidableEq E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (g' : E → H) (e : E) (val : H) (w : V) :
    flowEnd endFn G (Function.update g' e val) w - flowEnd endFn G g' w =
      if endFn (G.ends e) = w then val - g' e else 0 := by
  rw [flowEnd, flowEnd, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single e]
  · simp only [Function.update_self]
    split_ifs <;> simp
  · intro x _ hxe
    simp [Function.update_of_ne hxe]
  · intro h
    exact absurd (mem_univ e) h

private theorem sum_flowOut_sub_flowIn [DecidableEq V] [Fintype E]
    [AddCommGroup H] (G : EdgeGraph V E) (f : E → H) (S : Finset V) :
    ∑ v ∈ S, (flowOut G f v - flowIn G f v) =
      (∑ e ∈ univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∉ S), f e) -
      (∑ e ∈ univ.filter (fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S), f e) := by
  classical
  rw [Finset.sum_sub_distrib]
  have hout := sum_flowEnd Prod.fst G f S
  have hin := sum_flowEnd Prod.snd G f S
  change ∑ v ∈ S, flowOut G f v = _ at hout
  change ∑ v ∈ S, flowIn G f v = _ at hin
  rw [hout, hin,
    ← Finset.sum_filter_add_sum_filter_not (univ.filter fun e => (G.ends e).fst ∈ S)
      (fun e => (G.ends e).snd ∈ S),
    ← Finset.sum_filter_add_sum_filter_not (univ.filter fun e => (G.ends e).snd ∈ S)
      (fun e => (G.ends e).fst ∈ S)]
  simp only [filter_filter]
  have hcomm : univ.filter (fun e => (G.ends e).snd ∈ S ∧ (G.ends e).fst ∈ S) =
      univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, and_comm]
  have hcomm2 : univ.filter (fun e => (G.ends e).snd ∈ S ∧ (G.ends e).fst ∉ S) =
      univ.filter (fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, and_comm]
  rw [hcomm, hcomm2]
  abel

private theorem sum_univ_flowOut_sub_flowIn [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup H] (G : EdgeGraph V E) (f : E → H) :
    ∑ v : V, (flowOut G f v - flowIn G f v) = 0 := by
  rw [sum_flowOut_sub_flowIn]
  simp

private theorem card_nowhereZeroFlows_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H] [IsEmpty E]
    (G : EdgeGraph V E) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) = 1 := by
  have huniv : univ.filter (IsNowhereZeroFlow (H := H) G) = {isEmptyElim} := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ => funext isEmptyElim, fun h => h ▸
      ⟨fun v => by simp [eq_empty_of_isEmpty], fun e => isEmptyElim e⟩⟩
  rw [huniv, card_singleton, Nat.cast_one]

private theorem card_nowhereZeroFlows_isLoop [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      ((Fintype.card H : ℤ) - 1) *
        ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) := by
  have hiff (f : E → H) :
      IsNowhereZeroFlow G f ↔
        f e ≠ 0 ∧ IsNowhereZeroFlow (deleteEdge G e) (fun e' => f e'.val) := by
    constructor
    · rintro ⟨hkir, hnz⟩
      refine ⟨hnz e, ⟨fun v => ?_, fun e' => hnz e'.val⟩⟩
      have hv : flowOut G f v = flowIn G f v := hkir v
      rw [flowOut, flowIn, flowEnd_deleteEdge_split Prod.fst, flowEnd_deleteEdge_split Prod.snd,
        he] at hv
      exact add_left_cancel hv
    · rintro ⟨hne, ⟨hkir, hnz⟩⟩
      refine ⟨fun v => ?_, fun x => if hx : x = e then hx ▸ hne else hnz ⟨x, hx⟩⟩
      change flowOut G f v = flowIn G f v
      rw [flowOut, flowIn, flowEnd_deleteEdge_split Prod.fst, flowEnd_deleteEdge_split Prod.snd, he]
      exact congrArg _ (hkir v)
  let eqv : {f : E → H // IsNowhereZeroFlow G f} ≃
      {a : H // a ≠ 0} × {f' : {e' : E // e' ≠ e} → H // IsNowhereZeroFlow (deleteEdge G e) f'} :=
    { toFun := fun ⟨f, hf⟩ => ⟨⟨f e, ((hiff f).mp hf).1⟩, ⟨fun e' => f e'.val, ((hiff f).mp hf).2⟩⟩
      invFun := fun ⟨⟨a, ha⟩, ⟨f', hf'⟩⟩ =>
        ⟨fun x => if hx : x = e then a else f' ⟨x, hx⟩, (hiff _).mpr ⟨by simp [ha], by
          convert hf' using 1
          funext ⟨x, hx⟩
          simp [hx]⟩⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun x => by by_cases h : x = e <;> simp [h])
      right_inv := fun ⟨⟨a, _⟩, ⟨f', _⟩⟩ =>
        Prod.ext (Subtype.ext (by simp)) (Subtype.ext (funext fun ⟨x, hx⟩ => by simp [hx])) }
  have hcard : (univ.filter (IsNowhereZeroFlow (H := H) G)).card =
      (Fintype.card H - 1) * (univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype]
  have hH1 : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  rw [hcard, Nat.cast_mul, Nat.cast_sub hH1, Nat.cast_one]

private theorem card_nowhereZeroFlows_isBridge [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsBridge G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) = 0 := by
  have hemp : univ.filter (IsNowhereZeroFlow (H := H) G) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hkir, hnz⟩ := (mem_filter.mp hf).right
    let S : Finset V := univ.filter fun w => EdgeConn G (univ.erase e) w (G.ends e).fst
    have hsum0 : ∑ v ∈ S, (flowOut G f v - flowIn G f v) = 0 :=
      Finset.sum_eq_zero fun v _ => sub_eq_zero.mpr (hkir v)
    rw [sum_flowOut_sub_flowIn] at hsum0
    have hcross_out : univ.filter (fun x : E => (G.ends x).fst ∈ S ∧ (G.ends x).snd ∉ S) = {e} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, S]
      refine ⟨fun ⟨h1, h2⟩ => by_contra fun hxe => h2 (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (edgeConn_of_mem (mem_erase.mpr ⟨hxe, mem_univ x⟩))) h1),
        by
          rintro rfl
          exact ⟨Relation.EqvGen.refl _, fun hc => he (Relation.EqvGen.symm _ _ hc)⟩⟩
    have hcross_in : univ.filter (fun x : E => (G.ends x).fst ∉ S ∧ (G.ends x).snd ∈ S) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).right
      simp only [mem_filter, mem_univ, true_and, S] at h1 h2
      by_cases hxe : x = e
      · exact h1 (hxe ▸ Relation.EqvGen.refl _)
      · exact h1 (Relation.EqvGen.trans _ _ _
          (edgeConn_of_mem (mem_erase.mpr ⟨hxe, mem_univ x⟩)) h2)
    rw [hcross_out, hcross_in, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hsum0
    exact hnz e hsum0
  rw [hemp, card_empty, Nat.cast_zero]

private theorem card_nowhereZeroFlows_isOrdinary [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsOrdinary G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (-1 : ℤ) * ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) +
      (1 : ℤ) * ((univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card : ℤ) := by
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have huv : u ≠ v := he.not_loop
  have hkir_con_iff (f' : {e' : E // e' ≠ e} → H) :
      (∀ q, flowOut (contractEdge G e) f' q = flowIn (contractEdge G e) f' q) ↔
        (flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v =
          flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v) ∧
        (∀ w : V, w ≠ u → w ≠ v →
          flowOut (deleteEdge G e) f' w = flowIn (deleteEdge G e) f' w) := by
    have hqvu : Quotient.mk (connSetoid G {e}) v = Quotient.mk (connSetoid G {e}) u :=
      Quotient.sound ((edgeConn_singleton_iff G e v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have hcon_o {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
        flowOut (contractEdge G e) f' (Quotient.mk _ w) = flowOut (deleteEdge G e) f' w ∧
        flowIn (contractEdge G e) f' (Quotient.mk _ w) = flowIn (deleteEdge G e) f' w :=
      ⟨flowEnd_contractEdge_other (fun p => p.fst) (fun _ _ => rfl) G f' hwu hwv,
       flowEnd_contractEdge_other (fun p => p.snd) (fun _ _ => rfl) G f' hwu hwv⟩
    have hcon_uv :
        flowOut (contractEdge G e) f' (Quotient.mk _ u) =
          flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v ∧
        flowIn (contractEdge G e) f' (Quotient.mk _ u) =
          flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v :=
      ⟨flowEnd_contractEdge_uv (fun p => p.fst) (fun _ _ => rfl) G huv f',
       flowEnd_contractEdge_uv (fun p => p.snd) (fun _ _ => rfl) G huv f'⟩
    constructor
    · intro hkir
      exact ⟨by simpa [hcon_uv] using hkir (Quotient.mk _ u),
        fun w hwu hwv => by simpa [hcon_o hwu hwv] using hkir (Quotient.mk _ w)⟩
    · rintro ⟨huv_k, hother⟩ q
      refine Quotient.inductionOn q fun w => ?_
      by_cases hwu : w = u
      · simpa [hwu, hcon_uv] using huv_k
      · by_cases hwv : w = v
        · simpa [hwv, hqvu, hcon_uv] using huv_k
        · simpa [hcon_o hwu hwv] using hother w hwu hwv
  let δ (f' : {e' : E // e' ≠ e} → H) : H :=
    flowIn (deleteEdge G e) f' u - flowOut (deleteEdge G e) f' u
  have hsum_split := Finset.card_filter_add_card_filter_not
    (s := univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))) (p := fun f' => δ f' = 0)
  simp only [filter_filter] at hsum_split
  have hdel_eq :
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' = 0) =
        univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e)) := by
    ext f'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hkir, hnz⟩, hδ⟩
      obtain ⟨huv_k, hother⟩ := (hkir_con_iff f').mp hkir
      have hu : flowOut (deleteEdge G e) f' u = flowIn (deleteEdge G e) f' u :=
        (sub_eq_zero.mp hδ).symm
      refine ⟨fun w => ?_, hnz⟩
      by_cases hwu : w = u
      · exact hwu ▸ hu
      · by_cases hwv : w = v
        · rw [hu] at huv_k
          exact hwv ▸ add_left_cancel huv_k
        · exact hother w hwu hwv
    · rintro ⟨hkir, hnz⟩
      exact ⟨⟨(hkir_con_iff f').mpr ⟨congrArg₂ (· + ·) (hkir u) (hkir v),
          fun w _ _ => hkir w⟩, hnz⟩, sub_eq_zero.mpr (hkir u).symm⟩
  have hext_iff (f' : {e' : E // e' ≠ e} → H) (a : H) :
      IsNowhereZeroFlow G (fun x => if hx : x = e then a else f' ⟨x, hx⟩) ↔
        IsNowhereZeroFlow (contractEdge G e) f' ∧ a = δ f' ∧ a ≠ 0 := by
    let f : E → H := fun x => if hx : x = e then a else f' ⟨x, hx⟩
    have hres : (fun x : {e' : E // e' ≠ e} => f x.val) = f' :=
      funext fun ⟨_, hx⟩ => by simp [f, hx]
    have hkw (w : V) : flowOut G f w = flowIn G f w ↔
        (if u = w then a else 0) + flowOut (deleteEdge G e) f' w =
          (if v = w then a else 0) + flowIn (deleteEdge G e) f' w := by
      rw [flowOut, flowIn, flowEnd_deleteEdge_split Prod.fst G e f w,
        flowEnd_deleteEdge_split Prod.snd G e f w, hres]
      simp [flowOut, flowIn, f, u, v]
    constructor
    · rintro ⟨hkir, hnz⟩
      have hu := (hkw u).mp (hkir u)
      have hv := (hkw v).mp (hkir v)
      simp only [↓reduceIte, huv, huv.symm, zero_add] at hu hv
      refine ⟨⟨(hkir_con_iff f').mpr ⟨?_, fun w hwu hwv => ?_⟩,
          fun x => by simpa [f, x.property] using hnz x.val⟩,
        eq_sub_of_add_eq hu, by simpa [f] using hnz e⟩
      · calc flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v
            = (a + flowOut (deleteEdge G e) f' u) + flowIn (deleteEdge G e) f' v := by
              rw [hv]
              abel
          _ = flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v := by rw [hu]
      · simpa only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte, zero_add] using (hkw w).mp (hkir w)
    · rintro ⟨⟨hkir, hnz⟩, rfl, hδ⟩
      obtain ⟨huv_k, hother⟩ := (hkir_con_iff f').mp hkir
      refine ⟨fun w => (hkw w).mpr ?_,
        fun x => if hx : x = e then by simp [hx, hδ] else by simp [hx, hnz ⟨x, hx⟩]⟩
      by_cases hwu : w = u
      · subst hwu
        simp only [↓reduceIte, huv.symm, zero_add, δ]
        abel
      · by_cases hwv : w = v
        · subst hwv
          simp only [huv, ↓reduceIte, zero_add, δ]
          have hsub : flowOut (deleteEdge G e) f' v - flowIn (deleteEdge G e) f' v =
              flowIn (deleteEdge G e) f' u - flowOut (deleteEdge G e) f' u := by
            rw [sub_eq_sub_iff_add_eq_add]
            simpa [add_comm] using huv_k
          exact eq_add_of_sub_eq hsub
        · simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte, zero_add]
          exact hother w hwu hwv
  have hG_card :
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' ≠ 0).card =
        (univ.filter (IsNowhereZeroFlow (H := H) G)).card :=
    Finset.card_bij (fun f' _ => fun x : E => if hx : x = e then δ f' else f' ⟨x, hx⟩)
      (fun f' hf' => mem_filter.mpr ⟨mem_univ _,
        (hext_iff f' (δ f')).mpr ⟨(mem_filter.mp hf').2.1, rfl, (mem_filter.mp hf').2.2⟩⟩)
      (fun _ _ _ _ h => funext fun ⟨x, hx⟩ => by simpa [hx] using congrFun h x)
      (fun f hf => by
        have hfeq : (fun x : E => if hx : x = e then f e else f x) = f :=
          funext fun x => by split_ifs with hx <;> simp [hx]
        obtain ⟨hcon, hfe, hnz⟩ := (hext_iff (fun x => f x.val) (f e)).mp
          (hfeq.symm ▸ (mem_filter.mp hf).2)
        exact ⟨fun x => f x.val, mem_filter.mpr ⟨mem_univ _, hcon, hfe ▸ hnz⟩,
          funext fun x => by split_ifs with hx <;> simp [hx, hfe]⟩)
  rw [hdel_eq, hG_card] at hsum_split
  have hcast : ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) +
      ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      ((univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card : ℤ) := by
    exact_mod_cast hsum_split
  linarith

/-- **Tutte's (1954) group-independent nowhere-zero `H`-flow theorem**: over every finite abelian
group `H`, the number of nowhere-zero `H`-flows depends only on `|H|` and equals
`(-1) ^ n(G) * T_G(0, 1 - |H|)`. -/
theorem card_nowhereZeroFlows_eq_tuttePoly [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (G : EdgeGraph V E) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (-1 : ℤ) ^ edgeNullity G univ *
        MvPolynomial.eval ![0, 1 - (Fintype.card H : ℤ)] (tuttePoly G) := by
  have hL := eq_tutteRecipeEval (R := ℤ) (-1) 1 0 ((Fintype.card H : ℤ) - 1)
    (fun {W F} _ _ _ _ G' => ((univ.filter (IsNowhereZeroFlow (H := H) G')).card : ℤ))
    (fun G' => card_nowhereZeroFlows_isEmpty (H := H) G')
    (fun G' _ h => card_nowhereZeroFlows_isLoop (H := H) G' h)
    (fun G' _ h => by rw [card_nowhereZeroFlows_isBridge (H := H) G' h, zero_mul])
    (fun G' _ h => card_nowhereZeroFlows_isOrdinary (H := H) G' h)
    G
  have hR := eq_tutteRecipeEval (R := ℤ) (-1) 1 0 ((Fintype.card H : ℤ) - 1)
    (fun {W F} _ _ _ _ G' =>
      (-1 : ℤ) ^ edgeNullity G' univ *
        MvPolynomial.eval ![0, 1 - (Fintype.card H : ℤ)] (tuttePoly G'))
    (fun G' => by simp [eq_empty_of_isEmpty])
    (fun G' e h => by
      rw [← edgeNullity_deleteEdge_univ_of_edgeConn G' (edgeConn_of_isLoop h),
        tuttePoly_of_isLoop G' h, map_mul, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pow_succ]
      ring)
    (fun G' e h => by
      rw [tuttePoly_of_isBridge G' h, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
      ring)
    (fun G' e h => by
      rw [tuttePoly_of_isOrdinary G' h, map_add, mul_add,
        edgeNullity_contractEdge_univ G' h.not_loop,
        ← edgeNullity_deleteEdge_univ_of_edgeConn G' (by_contra h.not_bridge), pow_succ]
      ring)
    G
  exact hL.trans hR.symm

/-! ### Integer Nowhere-Zero `k`-Flows -/

/-- Integer nowhere-zero `k`-flow (`0 < |f e| < k` and Kirchhoff conservation in `ℤ`). -/
structure IsIntNowhereZeroKFlow [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (f : E → ℤ) : Prop where
  /-- Kirchhoff conservation in `ℤ`: outflow equals inflow at every vertex. -/
  kirchhoff : ∀ v : V,
    ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
      ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e
  /-- Every edge carries a nonzero integer value. -/
  nowhereZero : ∀ e : E, f e ≠ 0
  /-- Every edge value has absolute value strictly less than `k`. -/
  abs_lt : ∀ e : E, (f e).natAbs < k

private theorem exists_nodup_isChain_of_reflTransGen {α : Type*}
    {R : α → α → Prop} {s v : α} (hrt : Relation.ReflTransGen R s v) :
    ∃ vs : List α, vs.head? = some s ∧ vs.getLast? = some v ∧ vs.Nodup ∧ vs.IsChain R := by
  classical
  induction hrt with
  | refl => exact ⟨[s], rfl, rfl, List.nodup_singleton s, List.isChain_singleton s⟩
  | @tail b c _ hbc ih =>
    obtain ⟨vs, hhd, hlt, hnd, hch⟩ := ih
    by_cases hc : c ∈ vs
    · obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hc
      refine ⟨vs.take (i + 1), by simp [List.head?_take, hhd], ?_, hnd.take, hch.take (i + 1)⟩
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hi,
        Nat.succ_sub_one, List.getElem?_take_of_lt (Nat.lt_succ_self i),
        List.getElem?_eq_getElem hi, hvi]
    · refine ⟨vs ++ [c], ?_, by simp, List.nodup_append.mpr ⟨hnd, List.nodup_singleton c,
          fun x hx y hy => (List.mem_singleton.mp hy) ▸ fun h => hc (h ▸ hx)⟩,
        List.isChain_append.mpr ⟨hch, List.isChain_singleton c, fun x hx y hy => ?_⟩⟩
      · cases vs with
        | nil => simp at hhd
        | cons _ _ => simpa using hhd
      · rw [hlt, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hx ▸ hy ▸ hbc

/-- Net excess `outflow - inflow` of an integer edge assignment at vertex `v`. -/
@[local grind =] private def intFlowExcess [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (f : E → ℤ) (v : V) : ℤ :=
  flowOut G f v - flowIn G f v

/-- Shift flow value on a single residual edge `e` by `±k`, preserving `0 < |f e| < k` and
transferring `k` units of excess from `a` to `b`. -/
@[local grind =] private def pushEdgeVal (k : ℕ) (fwd : Bool) (x : ℤ) : ℤ :=
  if fwd then x - (k : ℤ) else x + (k : ℤ)

private theorem intFlow_push_edge [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (k : ℕ) (g' : E → ℤ) (e : E) (a b : V) (fwd : Bool)
    (hends : if fwd then G.ends e = (a, b) else G.ends e = (b, a))
    (hsign : if fwd then 0 < g' e else g' e < 0)
    (hbd : (g' e).natAbs < k) :
    (pushEdgeVal k fwd (g' e) ≠ 0 ∧ (pushEdgeVal k fwd (g' e)).natAbs < k) ∧
      ∀ w : V, intFlowExcess G (Function.update g' e (pushEdgeVal k fwd (g' e))) w =
        intFlowExcess G g' w - (if w = a then (k : ℤ) else 0) +
          (if w = b then (k : ℤ) else 0) := by
  let val := pushEdgeVal k fwd (g' e)
  refine ⟨by
      cases fwd <;> simp only [pushEdgeVal, ↓reduceIte, Bool.false_eq_true] at hsign ⊢ <;> omega,
    fun w => ?_⟩
  have hdiff_out := flowEnd_update_sub Prod.fst G g' e val w
  have hdiff_in := flowEnd_update_sub Prod.snd G g' e val w
  have hstep : intFlowExcess G (Function.update g' e val) w - intFlowExcess G g' w =
      (flowOut G (Function.update g' e val) w - flowOut G g' w) -
        (flowIn G (Function.update g' e val) w - flowIn G g' w) := by
    rw [intFlowExcess, intFlowExcess]
    abel
  change flowOut G _ w - flowOut G g' w = _ at hdiff_out
  change flowIn G _ w - flowIn G g' w = _ at hdiff_in
  rw [hdiff_out, hdiff_in] at hstep
  cases fwd <;> simp only [val, pushEdgeVal, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left,
    sub_sub_cancel_left] at hends hstep
  · rw [(Prod.ext_iff.mp hends).1, (Prod.ext_iff.mp hends).2] at hstep
    split_ifs at hstep ⊢ <;> grind
  · rw [(Prod.ext_iff.mp hends).1, (Prod.ext_iff.mp hends).2] at hstep
    split_ifs at hstep ⊢ <;> grind

/-- Residual digraph relation for an integer assignment `f`: `a → b` if some edge can shift `k`
units of excess from `a` to `b` while keeping its flow value in `(-k, k) \ {0}`. -/
private def ResidualEdge (G : EdgeGraph V E) (f : E → ℤ) (a b : V) : Prop :=
  ∃ e : E, (G.ends e = (a, b) ∧ 0 < f e) ∨ (G.ends e = (b, a) ∧ f e < 0)

private theorem intFlow_push_chain [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (f : E → ℤ)
    (hf_bd : ∀ e : E, f e ≠ 0 ∧ (f e).natAbs < k) :
    ∀ (vs : List V) (a b : V),
      vs.head? = some a → vs.getLast? = some b → vs.Nodup → vs.IsChain (ResidualEdge G f) →
      ∃ f' : E → ℤ,
        (∀ e : E, f' e ≠ 0 ∧ (f' e).natAbs < k) ∧
        (∀ e : E, ((G.ends e).fst ∉ vs ∨ (G.ends e).snd ∉ vs) → f' e = f e) ∧
        (∀ w : V, intFlowExcess G f' w =
          intFlowExcess G f w - (if w = a then (k : ℤ) else 0) +
            (if w = b then (k : ℤ) else 0)) := by
  classical
  intro vs
  induction vs with
  | nil =>
    intro _ _ h
    simp at h
  | cons x rest ih =>
    intro a b hhead hlast hnd hch
    obtain rfl : x = a := by simpa using hhead
    cases rest with
    | nil =>
      obtain rfl : x = b := by simpa using hlast
      exact ⟨f, hf_bd, fun _ _ => rfl, fun _ => by abel⟩
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons] at hch
      obtain ⟨f₁, hf1_bd, hf1_eq, hf1_exc⟩ := ih y b rfl (by simpa using hlast) hnd.2 hch.2
      obtain ⟨e, he_res⟩ := hch.1
      have he_untouched : f₁ e = f e := hf1_eq e (he_res.elim
        (fun h => Or.inl ((Prod.ext_iff.mp h.1).1 ▸ hnd.1))
        (fun h => Or.inr ((Prod.ext_iff.mp h.1).2 ▸ hnd.1)))
      obtain ⟨fwd, hends, hsign⟩ : ∃ fwd : Bool,
          (if fwd then G.ends e = (x, y) else G.ends e = (y, x)) ∧
          (if fwd then 0 < f₁ e else f₁ e < 0) :=
        he_res.elim
          (fun ⟨h, hp⟩ => ⟨true, h, by simpa [he_untouched] using hp⟩)
          (fun ⟨h, hn⟩ => ⟨false, h, by simpa [he_untouched] using hn⟩)
      obtain ⟨hbd_e, hexc⟩ := intFlow_push_edge G k f₁ e x y fwd hends hsign (hf1_bd e).2
      refine ⟨Function.update f₁ e (pushEdgeVal k fwd (f₁ e)),
        fun e' => by
          by_cases h : e' = e
          · subst h
            simpa using hbd_e
          · simp [h, hf1_bd],
        fun e' he' => ?_, fun w => by
          rw [hexc w, hf1_exc w]
          abel⟩
      have hne : e' ≠ e := by
        rintro rfl
        cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hends
        · rw [(Prod.ext_iff.mp hends).1, (Prod.ext_iff.mp hends).2] at he'
          simp at he'
        · rw [(Prod.ext_iff.mp hends).1, (Prod.ext_iff.mp hends).2] at he'
          simp at he'
      rw [Function.update_of_ne hne]
      exact hf1_eq e' (he'.imp (fun h hm => h (List.mem_cons_of_mem x hm))
        (fun h hm => h (List.mem_cons_of_mem x hm)))

/-- **Tutte's (1950) integer `k`-flow equivalence**: for `k ≥ 2`, `G` admits an integer
nowhere-zero `k`-flow iff `0 < (-1) ^ n(G) * T_G(0, 1 - k)`. -/
theorem exists_intNowhereZeroKFlow_iff [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (hk : 2 ≤ k) :
    (∃ f : E → ℤ, IsIntNowhereZeroKFlow G k f) ↔
      0 < (-1 : ℤ) ^ edgeNullity G univ * MvPolynomial.eval ![0, 1 - (k : ℤ)] (tuttePoly G) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hcard_zmod := card_nowhereZeroFlows_eq_tuttePoly (H := ZMod k) G
  rw [ZMod.card k] at hcard_zmod
  rw [← hcard_zmod, Int.natCast_pos, Finset.card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨f, hkir, hnz, hlt⟩
    refine ⟨fun e => (f e : ZMod k), ⟨fun v => ?_, fun e he0 => ?_⟩⟩
    · simpa only [map_sum, Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod k)) (hkir v)
    · have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (hnz e))
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (f e) k).mp he0))
      have := hlt e
      omega
  · rintro ⟨g, hkir_g, hnz_g⟩
    let Valid (f : E → ℤ) : Prop :=
      (∀ e : E, f e ≠ 0 ∧ (f e).natAbs < k) ∧ (∀ v : V, (k : ℤ) ∣ intFlowExcess G f v)
    let totExc (f : E → ℤ) : ℕ := ∑ v : V, (intFlowExcess G f v).natAbs
    let f₀ : E → ℤ := fun e => ((g e).val : ℤ)
    have hf₀_valid : Valid f₀ := by
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have hpos : 0 < (g e).val := Nat.pos_of_ne_zero fun h0 => hnz_g e (by
          rw [← ZMod.natCast_zmod_val (g e), h0]
          simp)
        have hlt := ZMod.val_lt (g e)
        refine ⟨Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos), ?_⟩
        simpa only [f₀, Int.natAbs_natCast] using hlt
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [intFlowExcess, flowOut, flowIn, flowEnd, Int.cast_sub, Int.cast_sum, f₀,
          Int.cast_natCast, ZMod.natCast_zmod_val]
        exact sub_eq_zero.mpr (hkir_g v)
    obtain ⟨f, hf_valid, hfm⟩ :=
      Nat.find_spec (⟨totExc f₀, f₀, hf₀_valid, rfl⟩ : ∃ m, ∃ f, Valid f ∧ totExc f = m)
    have hf_min : ∀ f', Valid f' → totExc f ≤ totExc f' := fun f' hf' =>
      hfm ▸ Nat.find_min' _ ⟨f', hf', rfl⟩
    by_cases hzero : totExc f = 0
    · refine ⟨f, fun v => sub_eq_zero.mp (Int.natAbs_eq_zero.mp
          (Finset.sum_eq_zero_iff.mp hzero v (mem_univ v))),
        fun e => (hf_valid.1 e).1, fun e => (hf_valid.1 e).2⟩
    · exfalso
      have hsum_exc : ∑ v : V, intFlowExcess G f v = 0 := sum_univ_flowOut_sub_flowIn G f
      have hex_pos : ∃ s : V, 0 < intFlowExcess G f s := by
        by_contra hall
        push Not at hall
        have hall0 := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => hall v).mp hsum_exc
        exact hzero (Finset.sum_eq_zero fun v hv => by
          rw [hall0 v hv]
          rfl)
      obtain ⟨s, hs_pos⟩ := hex_pos
      let R : Finset V := univ.filter fun v => Relation.ReflTransGen (ResidualEdge G f) s v
      have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ s, Relation.ReflTransGen.refl⟩
      have hex_neg : ∃ t ∈ R, intFlowExcess G f t < 0 := by
        by_contra hnone
        push Not at hnone
        have hpos_sum : 0 < ∑ v ∈ R, intFlowExcess G f v := by
          have hrest : 0 ≤ ∑ v ∈ R.erase s, intFlowExcess G f v :=
            Finset.sum_nonneg fun v hv => hnone v (mem_of_mem_erase hv)
          rw [← Finset.add_sum_erase R (intFlowExcess G f) hsR]
          linarith
        have hcut : ∑ v ∈ R, intFlowExcess G f v = _ := sum_flowOut_sub_flowIn G f R
        have hout_le : ∑ e ∈ univ.filter (fun e => (G.ends e).fst ∈ R ∧ (G.ends e).snd ∉ R),
            f e ≤ 0 := Finset.sum_nonpos fun e he => by
          obtain ⟨h1, h2⟩ := (mem_filter.mp he).right
          by_contra hgt
          push Not at hgt
          exact h2 (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail
            (mem_filter.mp h1).right ⟨e, Or.inl ⟨Prod.mk.eta.symm, hgt⟩⟩⟩)
        have hin_ge : 0 ≤ ∑ e ∈ univ.filter (fun e => (G.ends e).fst ∉ R ∧ (G.ends e).snd ∈ R),
            f e := Finset.sum_nonneg fun e he => by
          obtain ⟨h1, h2⟩ := (mem_filter.mp he).right
          by_contra hlt
          push Not at hlt
          exact h1 (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail
            (mem_filter.mp h2).right ⟨e, Or.inr ⟨Prod.mk.eta.symm, hlt⟩⟩⟩)
        linarith
      obtain ⟨t, htR, ht_neg⟩ := hex_neg
      obtain ⟨vs, hhd, hlt, hnd, hch⟩ :=
        exists_nodup_isChain_of_reflTransGen (mem_filter.mp htR).right
      obtain ⟨f', hf'_bd, _, hf'_exc⟩ :=
        intFlow_push_chain G k f hf_valid.left vs s t hhd hlt hnd hch
      have hf'_valid : Valid f' := ⟨hf'_bd, fun w => by
        rw [hf'_exc w]
        split_ifs <;> simp [hf_valid.2 w]⟩
      have hs_ge : (k : ℤ) ≤ intFlowExcess G f s := Int.le_of_dvd hs_pos (hf_valid.2 s)
      have ht_le : intFlowExcess G f t ≤ -(k : ℤ) := by
        have := Int.le_of_dvd (neg_pos.mpr ht_neg) (dvd_neg.mpr (hf_valid.2 t))
        omega
      have hst_ne : s ≠ t := fun h => by
        subst h
        omega
      have hlt_tot : totExc f' < totExc f := Finset.sum_lt_sum
        (fun w _ => by
          rw [hf'_exc w]
          by_cases hws : w = s
          · subst hws
            simp only [↓reduceIte, hst_ne, add_zero]
            omega
          · by_cases hwt : w = t
            · subst hwt
              simp only [hws, ↓reduceIte, sub_zero]
              omega
            · simp [hws, hwt])
        ⟨s, mem_univ s, by
          rw [hf'_exc s]
          simp only [↓reduceIte, hst_ne, add_zero]
          omega⟩
      exact absurd (hf_min f' hf'_valid) (not_le.mpr hlt_tot)

end TutteFlows

end Cslib.Combinatorics.TuttePolynomial
