/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Basic

import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Arborescence
import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Internal
import CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Data.ZMod.Defs

/-!
# Flye Sainte-Marie–de Bruijn Universal Cycle Counts

Establishes the exact zero-anchored and unanchored cyclic de Bruijn sequence counts
(`card_isZeroAnchoredDeBruijnSeq`, `card_isCyclicDeBruijnSeq`) by bridging zero-anchored de Bruijn
sequences to Eulerian circuits of `deBruijnDigraph k n` via
`Cslib.Multidigraph.natCard_isEulerianCircuit` (the BEST theorem) and the spanning in-arborescence
count `deBruijnDigraph_inArbCount`.

## Main results

* `Cslib.Combinatorics.DeBruijnUniversalCycles.card_isZeroAnchoredDeBruijnSeq`: Flye
  Sainte-Marie–de Bruijn exact zero-anchored universal-cycle count.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.card_isCyclicDeBruijnSeq`: Flye
  Sainte-Marie–de Bruijn exact unanchored cyclic de Bruijn sequence count.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.DeBruijnUniversalCycles

open scoped BigOperators
open Internal

private theorem eulerCircuit_head_getElem {V E : Type*} {src tgt : E → V} {e₀ : E}
    {l : List E} (hl : Cslib.Multidigraph.IsEulerianCircuit src tgt e₀ l) (hpos : 0 < l.length) :
    l[0] = e₀ := by
  have h := hl.head
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), Option.some.injEq] at h
  simpa only [List.head_eq_getElem_zero] using h

private theorem eulerCircuit_step_getElem (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {l : List (Fin (k ^ n))}
    (hl : Cslib.Multidigraph.IsEulerianCircuit (deBruijnDigraph k n hk hn).tail
      (deBruijnDigraph k n hk hn).head (finWordBaseEquiv k n hk fun _ => ⟨0, hk⟩) l)
    (hlen : l.length = k ^ n) (i : Fin (k ^ n)) :
    (deBruijnDigraph k n hk hn).head (l[i.val]'(lt_of_lt_of_eq i.is_lt hlen.symm)) =
      (deBruijnDigraph k n hk hn).tail
        (l[(i.val + 1) % k ^ n]'(lt_of_lt_of_eq (Nat.mod_lt _ (Nat.pow_pos hk)) hlen.symm)) := by
  by_cases hlast : i.val + 1 < k ^ n
  · simpa only [Nat.mod_eq_of_lt hlast] using
      (List.isChain_iff_getElem.mp hl.isChain) i.val (by omega)
  · have hi_eq : i.val = k ^ n - 1 := by omega
    have hmod : (i.val + 1) % k ^ n = 0 := by
      rw [hi_eq, Nat.sub_add_cancel (Nat.pow_pos hk), Nat.mod_self]
    have hgl := hl.getLast l[l.length - 1] (by
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
        Option.mem_def, Option.some.injEq, List.getLast_eq_getElem])
    simp only [hmod, eulerCircuit_head_getElem hl (by omega)]
    simpa only [hlen, hi_eq] using hgl

private theorem deBruijn_anchored_equiv_eulerCircuit (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Nonempty
      ({ w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } ≃
        { l : List (Fin (k ^ n)) //
          Cslib.Multidigraph.IsEulerianCircuit
            (deBruijnDigraph k n hk hn).tail (deBruijnDigraph k n hk hn).head
            (finWordBaseEquiv k n hk fun _ => ⟨0, hk⟩) l }) := by
  set D := deBruijnDigraph k n hk hn
  set e₀ : Fin (k ^ n) := finWordBaseEquiv k n hk fun _ => ⟨0, hk⟩
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  have hlen_eq : ∀ {l : List (Fin (k ^ n))},
      Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l → l.length = k ^ n := fun hl =>
    (hl.nodup.length_eq_card_of_forall_mem hl.mem).trans (Fintype.card_fin (k ^ n))
  let toList : { w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } →
      { l : List (Fin (k ^ n)) // Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l } :=
    fun ⟨w, hw_cyc, hw_zero⟩ =>
      let f : Fin (k ^ n) → Fin (k ^ n) := fun i =>
        finWordBaseEquiv k n hk (cyclicWindow k n hk w i)
      have hf_inj : Function.Injective f := (finWordBaseEquiv k n hk).injective.comp hw_cyc
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
      have hne : List.ofFn f ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_ofFn]
        exact hkn_pos
      ⟨List.ofFn f, List.nodup_ofFn.mpr hf_inj, fun e => by
          obtain ⟨i, rfl⟩ := hf_bij.surjective e
          exact List.mem_ofFn.mpr ⟨i, rfl⟩,
        by
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, Option.some.injEq]
          simp only [List.getElem_ofFn, f, hw_zero, e₀],
        List.isChain_iff_getElem.mpr fun i hi => by
          simp only [List.length_ofFn] at hi
          apply (finWordBaseEquiv k (n - 1) hk).symm.injective
          funext j
          simp only [D, List.getElem_ofFn, f, wordOf_head, wordOf_tail, Equiv.symm_apply_apply,
            cyclicWindow]
          exact congrArg w (Fin.ext (by
            dsimp only
            rw [show i + (j.val + 1) = (i + 1) + j.val by omega])),
        fun e he => by
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at he
          subst he
          rw [List.getLast_eq_getElem]
          apply (finWordBaseEquiv k (n - 1) hk).symm.injective
          funext j
          simp only [D, List.length_ofFn, List.getElem_ofFn, f, wordOf_head, wordOf_tail, e₀,
            Equiv.symm_apply_apply]
          have hmod : (k ^ n - 1 + (j.val + 1)) % k ^ n = (0 + j.val) % k ^ n := by
            rw [show k ^ n - 1 + (j.val + 1) = k ^ n + j.val by omega, Nat.add_mod_left, zero_add]
          simpa only [cyclicWindow, hmod] using congrFun hw_zero ⟨j.val, by omega⟩⟩
  have hofWin : ∀ (l : List (Fin (k ^ n)))
      (hl : Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l)
      (hlen : l.length = k ^ n) (m : ℕ) (hm : m < n) (i : Fin (k ^ n)),
      cyclicWindow k n hk (fun x => (finWordBaseEquiv k n hk).symm l[x.val] ⟨0, hn⟩) i ⟨m, hm⟩ =
        (finWordBaseEquiv k n hk).symm l[i.val] ⟨m, hm⟩ := by
    intro l hl hlen m
    induction m with
    | zero =>
      intro _ i
      simp only [cyclicWindow, add_zero, Nat.mod_eq_of_lt i.is_lt]
    | succ m ih =>
      intro hm i
      let i' : Fin (k ^ n) := ⟨(i.val + 1) % k ^ n, Nat.mod_lt _ hkn_pos⟩
      have hcoord := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm
        (eulerCircuit_step_getElem k n hk hn hl hlen i)) ⟨m, by omega⟩
      simp only [wordOf_head, wordOf_tail] at hcoord
      have hmod : (i'.val + m) % k ^ n = (i.val + (m + 1)) % k ^ n := by
        simp only [i', Nat.mod_add_mod]
        exact congrArg (· % k ^ n) (by omega)
      exact (show cyclicWindow k n hk _ i ⟨m + 1, hm⟩ = cyclicWindow k n hk _ i' ⟨m, by omega⟩ by
          simp only [cyclicWindow, hmod]).trans ((ih (by omega) i').trans hcoord.symm)
  let ofList :
      { l : List (Fin (k ^ n)) // Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l } →
      { w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } := fun ⟨l, hl⟩ =>
    have hlen : l.length = k ^ n := hlen_eq hl
    ⟨fun i => (finWordBaseEquiv k n hk).symm l[i.val] ⟨0, hn⟩,
      ⟨fun i₁ i₂ h => by
          have heq : l[i₁.val] = l[i₂.val] :=
            (finWordBaseEquiv k n hk).symm.injective (funext fun ⟨j, hj⟩ =>
              (hofWin l hl hlen j hj i₁).symm.trans
                ((congrFun h ⟨j, hj⟩).trans (hofWin l hl hlen j hj i₂)))
          exact Fin.ext ((List.Nodup.getElem_inj_iff hl.nodup).mp heq),
        funext fun ⟨j, hj⟩ => by
          rw [hofWin l hl hlen j hj ⟨0, hkn_pos⟩]
          simp only [eulerCircuit_head_getElem hl (by omega), e₀, Equiv.symm_apply_apply]⟩⟩
  refine ⟨⟨toList, ofList, ?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    exact Subtype.ext (funext fun i => by
      simp only [toList, ofList, List.getElem_ofFn, Equiv.symm_apply_apply, cyclicWindow, add_zero,
        Nat.mod_eq_of_lt i.is_lt])
  · rintro ⟨l, hl⟩
    have hlen : l.length = k ^ n := hlen_eq hl
    refine Subtype.ext (List.ext_getElem (by simp only [toList, ofList, List.length_ofFn, hlen])
      fun i _ h2 => ?_)
    have hi_lt : i < k ^ n := by rw [← hlen]; exact h2
    simp only [toList, ofList, List.getElem_ofFn]
    rw [show cyclicWindow k n hk (fun x : Fin (k ^ n) => (finWordBaseEquiv k n hk).symm l[x.val]
        ⟨0, hn⟩) ⟨i, hi_lt⟩ = (finWordBaseEquiv k n hk).symm l[i] from
      funext fun ⟨j, hj⟩ => hofWin l hl hlen j hj ⟨i, hi_lt⟩, Equiv.apply_symm_apply]

private theorem deBruijn_cyclic_rot_card (k n : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter (IsCyclicDeBruijnSeq k n hk)).card =
      k ^ n *
        ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
          (IsZeroAnchoredDeBruijnSeq k n hk)).card := by
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  have : NeZero (k ^ n) := ⟨hkn_pos.ne'⟩
  let rot : Fin (k ^ n) → (Fin (k ^ n) → Fin k) → (Fin (k ^ n) → Fin k) :=
    fun s w i => w (i + s)
  have hrot_win : ∀ (s : Fin (k ^ n)) (w : Fin (k ^ n) → Fin k) (i : Fin (k ^ n)),
      cyclicWindow k n hk (rot s w) i = cyclicWindow k n hk w (i + s) := fun s w i =>
    funext fun j => by
      simp only [cyclicWindow, rot]
      exact congrArg w (Fin.ext (by
        simp only [Fin.val_add, Nat.mod_add_mod]
        rw [show i.val + j.val + s.val = i.val + s.val + j.val by omega]))
  have hrot_cyc : ∀ (s : Fin (k ^ n)) (w : Fin (k ^ n) → Fin k),
      IsCyclicDeBruijnSeq k n hk w → IsCyclicDeBruijnSeq k n hk (rot s w) := fun s w hw _ _ h => by
    rw [hrot_win, hrot_win] at h
    exact add_right_cancel (hw h)
  let zeroSet : (Fin (k ^ n) → Fin k) → Finset (Fin (k ^ n)) := fun w =>
    Finset.univ.filter fun i => cyclicWindow k n hk w i = fun _ => ⟨0, hk⟩
  have hzeroSet_ne : ∀ w, IsCyclicDeBruijnSeq k n hk w → (zeroSet w).Nonempty := fun w hw =>
    let ⟨s, hs, _⟩ :=
      (isCyclicDeBruijnSeq_iff_existsUnique_window k n hk w).mp hw (fun _ => ⟨0, hk⟩)
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let e : { w : Fin (k ^ n) → Fin k // IsCyclicDeBruijnSeq k n hk w } ≃
      Fin (k ^ n) × { w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } :=
    { toFun := fun ⟨w, hw⟩ =>
        let s := (zeroSet w).min' (hzeroSet_ne w hw)
        (s, ⟨rot s w, hrot_cyc s w hw, by
          rw [hrot_win, show (⟨0, hkn_pos⟩ : Fin (k ^ n)) + s = s from zero_add s]
          exact (Finset.mem_filter.mp (Finset.min'_mem _ (hzeroSet_ne w hw))).right⟩)
      invFun := fun ⟨s, ⟨w₀, hw₀_cyc, _⟩⟩ => ⟨rot (-s) w₀, hrot_cyc (-s) w₀ hw₀_cyc⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext (funext fun i => by
        simp only [rot, neg_add_cancel_right])
      right_inv := fun ⟨s, ⟨w₀, hw₀_cyc, hw₀_zero⟩⟩ => by
        have hwin_s : cyclicWindow k n hk (rot (-s) w₀) s = fun _ => ⟨0, hk⟩ := by
          rw [hrot_win, add_neg_cancel]
          exact hw₀_zero
        have hmin_eq : (zeroSet (rot (-s) w₀)).min'
            (hzeroSet_ne _ (hrot_cyc (-s) w₀ hw₀_cyc)) = s := by
          have hmem := (Finset.mem_filter.mp (Finset.min'_mem (zeroSet (rot (-s) w₀))
            (hzeroSet_ne _ (hrot_cyc (-s) w₀ hw₀_cyc)))).right
          exact hrot_cyc (-s) w₀ hw₀_cyc (hmem.trans hwin_s.symm)
        refine Prod.ext hmin_eq (Subtype.ext (funext fun i => ?_))
        change rot ((zeroSet (rot (-s) w₀)).min' (hzeroSet_ne _ (hrot_cyc (-s) w₀ hw₀_cyc)))
          (rot (-s) w₀) i = w₀ i
        rw [hmin_eq]
        simp only [rot, add_neg_cancel_right] }
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fin] using hcard

/-- **C. Flye Sainte-Marie (1894) and N. G. de Bruijn's (1946) Exact Zero-Anchored Universal Cycle
Count for All `1 ≤ k, 1 ≤ n`.** -/
theorem card_isZeroAnchoredDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
      (IsZeroAnchoredDeBruijnSeq k n hk)).card =
      (k - 1).factorial ^ (k ^ (n - 1)) * k ^ (k ^ (n - 1) - n) := by
  set D := deBruijnDigraph k n hk hn
  set e₀ : Fin (k ^ n) := finWordBaseEquiv k n hk fun _ => ⟨0, hk⟩
  have hbal : ∀ v : Fin (k ^ (n - 1)),
      (Finset.univ.filter fun e => D.tail e = v).card =
        (Finset.univ.filter fun e => D.head e = v).card := fun v =>
    (deBruijn_outDeg_eq k n hk hn v).trans (deBruijn_inDeg_eq k n hk hn v).symm
  have hpos : ∀ v : Fin (k ^ (n - 1)), ∃ e : Fin (k ^ n), D.tail e = v := fun v =>
    ⟨deBruijnAppendArc k n hn v ⟨0, hk⟩, deBruijn_tail_appendArc k n hk hn v ⟨0, hk⟩⟩
  obtain ⟨e⟩ := deBruijn_anchored_equiv_eulerCircuit k n hk hn
  have h1 :
      ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
        (IsZeroAnchoredDeBruijnSeq k n hk)).card =
        Nat.card { l : List (Fin (k ^ n)) //
          Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l } := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  rw [h1, Cslib.Multidigraph.natCard_isEulerianCircuit D.tail D.head hbal hpos e₀,
    deBruijnDigraph_natCard_isInArborescence k n hk hn (D.tail e₀)]
  have hprod :
      (∏ v : Fin (k ^ (n - 1)), ((Finset.univ.filter fun e => D.tail e = v).card - 1).factorial) =
        (k - 1).factorial ^ (k ^ (n - 1)) := by
    have hconst : ∀ v : Fin (k ^ (n - 1)),
        ((Finset.univ.filter fun e => D.tail e = v).card - 1).factorial = (k - 1).factorial :=
      fun v => congrArg (fun m => (m - 1).factorial) (deBruijn_outDeg_eq k n hk hn v)
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, mul_comm]

/-- **C. Flye Sainte-Marie (1894) and N. G. de Bruijn's (1946) Exact Unanchored Cyclic De Bruijn
Sequence Count `(k!) ^ (k ^ (n - 1))` for All `1 ≤ k, 1 ≤ n`.** -/
theorem card_isCyclicDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
      (IsCyclicDeBruijnSeq k n hk)).card =
      k.factorial ^ (k ^ (n - 1)) := by
  have halg :
      k.factorial ^ (k ^ (n - 1)) =
        k ^ n * ((k - 1).factorial ^ (k ^ (n - 1)) * k ^ (k ^ (n - 1) - n)) := by
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have hle : n ≤ k ^ (n - 1) := deBruijn_n_le_pow k n (by omega)
      rw [(Nat.mul_factorial_pred (Nat.ne_of_gt hk)).symm, mul_pow]
      calc
        k ^ (k ^ (n - 1)) * (k - 1).factorial ^ (k ^ (n - 1))
            = k ^ (n + (k ^ (n - 1) - n)) * (k - 1).factorial ^ (k ^ (n - 1)) := by
              rw [Nat.add_sub_of_le hle]
        _ = k ^ n * k ^ (k ^ (n - 1) - n) * (k - 1).factorial ^ (k ^ (n - 1)) := by rw [pow_add]
        _ = k ^ n * ((k - 1).factorial ^ (k ^ (n - 1)) * k ^ (k ^ (n - 1) - n)) := by ring
  rw [deBruijn_cyclic_rot_card k n hk, card_isZeroAnchoredDeBruijnSeq k n hk hn, ← halg]

end Cslib.Combinatorics.DeBruijnUniversalCycles
