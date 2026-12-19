/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Pebbling.Map
import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni.Recursive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paul–Tarjan–Celoni tight `Ω(N / log₂ N)` black-pebbling lower bound

For every `k ≥ 8`, this module constructs a finite bounded-in-degree directed acyclic graph
`ptcSinkDAG k` on `N_k` vertices (`2 ^ (k + 8) ≤ N_k < 488 * k * 2 ^ k`) with maximum in-degree
at most `2` whose distinguished target vertex `ptcSink k` has no-sliding black pebbling price at
least `2 ^ (k - 8) > N_k / (124928 * log₂ N_k)` ([PaulTarjanCeloni1977]). Together with the
matching Hopcroft–Paul–Valiant upper bound `blackPebblingPrice G w ≤ 28 * N / log₂ N`
(`Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant_fanInTwo`, [HopcroftPaulValiant1977]), this
establishes tightness of the `Θ(N / log₂ N)` black-pebbling bound for bounded-in-degree DAGs.

The construction is factored under `CslibFrontier.Computability.Pebbling.PaulTarjanCeloni`:
`FanIn` (`AvoidingPath`, binary fan-in trees, accessibility and in-degree helpers),
`Superconcentrator` (Pinsker concentrators [Pinsker1973], Valiant superconcentrators [Valiant1976],
and scaled bipartite expanders), `Trace` (indexed `PebblingTrace`, `placedSet`, trace restriction,
and placement propagation), `Recursive` (`ptcData d` and the `(14/256, 3/256, 42/256, 1/256)`
interval-placement induction, cf. [Savage1998]), and this module (capping `ptcData (k - 8)` with a
binary target tree to form `ptcSinkDAG k` and deriving the `Ω(N / log₂ N)` lower bound).

## Scope

* All pebbling bounds use Nordström's no-sliding `BlackStep` model (`Cslib.Pebbling.BlackStep`,
  [Nordstrom2015Survey]); under [Savage1998]'s sliding rule, prices differ by at most `1`.
* `ptcSinkDAG k` establishes the lower bound along the family `N_k = ptcSize k` (`k ≥ 8`) at
  `ptcSink k` without padding with isolated vertices or asserting uniqueness of sinks.
* Maximum in-degree is bounded by `2` without bounding out-degree (matching [Nordstrom2015Survey]
  and `HopcroftPaulValiant.lean`, whereas [Savage1998] §10.7 p. 482 also bounds out-degree).
* The superconcentrator layer is non-explicit ([Pinsker1973]) and kept in private-import submodules
  under `Cslib.Pebbling.PaulTarjanCeloni`; `ptcSize 8 = 65791` is exact.

## Main definitions

* `Cslib.Pebbling.ptcSize`: vertex count of `ptcSinkDAG k` (`1` for `k < 8`;
  `(ptcData (k - 8)).nV + (2 ^ k - 1)` for `k ≥ 8`).
* `Cslib.Pebbling.ptcSinkDAG`: finite acyclic directed graph on `Fin (ptcSize k)` of in-degree
  at most `2`.
* `Cslib.Pebbling.ptcSink`: distinguished target vertex of `ptcSinkDAG k`.

## Main results

* `Cslib.Pebbling.ptcSize_eq_one_of_lt`, `Cslib.Pebbling.ptcSize_eight_eq`,
  `Cslib.Pebbling.two_pow_add_eight_le_ptcSize`, `Cslib.Pebbling.ptcSize_lt`: exact boundary
  values and `Θ(k · 2 ^ k)` size bounds for `ptcSize k`.
* `Cslib.Pebbling.wellFounded_ptcSinkDAG`, `Cslib.Pebbling.ncard_pred_ptcSinkDAG_le_two`:
  acyclicity and maximum in-degree `≤ 2` of `ptcSinkDAG k`.
* `Cslib.Pebbling.ptcSink_blackPebblingPrice_ge`, `Cslib.Pebbling.ptcSink_blackPebblingPrice_gt`,
  `Cslib.Pebbling.exists_ptcSink_blackPebblingPrice_gt`: `2 ^ (k - 8)` and explicit
  `N / (124928 * log₂ N)` black-pebbling lower bounds.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 1.1,
  Proposition 2.5, and Section 7 (pp. 51–52, Definition 7.2, Proposition 7.3, Figure 15).
* [W. J. Paul, R. E. Tarjan, J. R. Celoni,
  *Space bounds for a game on graphs*][PaulTarjanCeloni1977].
* [M. S. Pinsker, *On the complexity of a concentrator*][Pinsker1973].
* [J. E. Savage, *Models of Computation: Exploring the Power of Computing*][Savage1998],
  Section 10.7 (p. 482) and Section 10.8 (pp. 484–488).
* [L. G. Valiant, *Graph-theoretic properties in computational complexity*][Valiant1976].
-/

public section

namespace Cslib.Pebbling

open PaulTarjanCeloni

private lemma two_pow_eq_256_mul {k : ℕ} (hk : 8 ≤ k) : 2 ^ k = 256 * 2 ^ (k - 8) := by
  rw [show k = 8 + (k - 8) by omega, pow_add]
  norm_num

/-- Number of vertices in `ptcSinkDAG k`. For `k ≥ 8`, this combines `(ptcData (k - 8)).nV`
recursive DAG vertices with `2 ^ k - 1` binary sink-tree vertices; for `k < 8`, it is `1`. -/
noncomputable def ptcSize (k : ℕ) : ℕ :=
  if k < 8 then 1 else (ptcData (k - 8)).nV + (2 ^ k - 1)

private lemma ptcSize_pos (k : ℕ) : 0 < ptcSize k := by
  dsimp only [ptcSize]
  split_ifs with hk
  · exact Nat.one_pos
  · have hge := (ptcData (k - 8)).nV_ge
    have hpow : 0 < 2 ^ (k - 8 + 8) := by positivity
    omega

/-- For `k < 8`, `ptcSize k` is the trivial `1`-vertex size. -/
theorem ptcSize_eq_one_of_lt {k : ℕ} (hk : k < 8) : ptcSize k = 1 := by
  simp only [ptcSize, hk, ↓reduceIte]

/-- At the base level `k = 8`, `ptcSize 8 = 65791` (`65536` DAG vertices plus `255` sink-tree
vertices). -/
theorem ptcSize_eight_eq : ptcSize 8 = 65791 := by
  have h0 : (ptcData (8 - 8)).nV = 65536 := ptcData_zero_nV
  simp only [ptcSize, show ¬ 8 < 8 by decide, ↓reduceIte, h0]
  norm_num

/-- Lower bound `2 ^ (k + 8) ≤ ptcSize k` for `k ≥ 8`. -/
theorem two_pow_add_eight_le_ptcSize {k : ℕ} (hk : 8 ≤ k) : 2 ^ (k + 8) ≤ ptcSize k := by
  simp only [ptcSize, show ¬ k < 8 by omega, ↓reduceIte]
  have hge := ptcData_nV_ge_two_pow (k - 8)
  rw [show k - 8 + 16 = k + 8 by omega] at hge
  omega

/-- Strict linear-logarithmic vertex upper bound `ptcSize k < 488 * k * 2 ^ k` for `k ≥ 8`. -/
theorem ptcSize_lt {k : ℕ} (hk : 8 ≤ k) : ptcSize k < 488 * k * 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle := (ptcData (k - 8)).nV_le
  rw [show k - 8 + 8 = k by omega] at hle
  simp only [ptcSize, show ¬ k < 8 by omega, ↓reduceIte]
  have hcoef : 256 + 488 * (k - 8) + 1 ≤ 488 * k := by omega
  have hsub : 2 ^ k - 1 < 2 ^ k := by omega
  nlinarith

private noncomputable def ptcSinkEquiv (k : ℕ) (hk : 8 ≤ k) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) ≃ Fin (ptcSize k) :=
  let hsz : (ptcData (k - 8)).nV + (2 ^ k - 1) = ptcSize k := by
    simp only [ptcSize, show ¬ k < 8 by omega, ↓reduceIte]
  finSumFinEquiv.trans (finCongr hsz)

private noncomputable def ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) →
      Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) → Prop
  | u, .inr h => ∃ bit : Bool, u = fanInTarget (2 ^ k) Sum.inr
      (fun l => .inl ((ptcData (k - 8)).outV (Fin.cast (two_pow_eq_256_mul hk) l))) h bit
  | .inl u, .inl v => (ptcData (k - 8)).adj u v
  | .inr _, .inl _ => False

private lemma wf_ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) : WellFounded (ptcSinkSumAdj k hk) := by
  let D := ptcData (k - 8)
  have h_inl : ∀ x : Fin D.nV, Acc (ptcSinkSumAdj k hk) (.inl x) :=
    acc_of_embed D.wf Sum.inl fun u _ hu => by
      cases u with
      | inl u' => exact Or.inl ⟨u', rfl, hu⟩
      | inr _ => exact False.elim hu
  have h_inr : ∀ h : Fin (2 ^ k - 1), Acc (ptcSinkSumAdj k hk) (.inr h) :=
    acc_fanIn (ptcSinkSumAdj k hk) (2 ^ k) Sum.inr
      (fun l => .inl (D.outV (Fin.cast (two_pow_eq_256_mul hk) l)))
      (fun _ _ => id) fun _ => h_inl _
  exact ⟨fun | .inl x => h_inl x | .inr h => h_inr h⟩

private lemma indeg_ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) :
    ∀ v, {u | ptcSinkSumAdj k hk u v}.ncard ≤ 2 := by
  let D := ptcData (k - 8)
  intro v
  cases v with
  | inl v =>
    refine ncard_image_subset_le Sum.inl Sum.inl_injective _ {u' | D.adj u' v}
      (fun u hu => match u with | .inl u' => ⟨u', hu, rfl⟩ | .inr _ => False.elim hu)
      (D.indeg_le v)
  | inr h =>
    exact ncard_fanInTarget_le_two Sum.inr
      (fun l => .inl (D.outV (Fin.cast (two_pow_eq_256_mul hk) l))) h _ fun _ => id

/-- Distinguished-target Paul–Tarjan–Celoni DAG `ptcSinkDAG k` on `Fin (ptcSize k)`.
For `k ≥ 8`, it caps `(ptcData (k - 8)).adj` with a binary target tree over its `2 ^ k` outputs;
for `k < 8`, it is the edgeless `1`-vertex graph. -/
noncomputable def ptcSinkDAG (k : ℕ) : Digraph (Fin (ptcSize k)) where
  Adj u v :=
    if hk : 8 ≤ k then
      ptcSinkSumAdj k hk ((ptcSinkEquiv k hk).symm u) ((ptcSinkEquiv k hk).symm v)
    else
      False

/-- Distinguished target vertex of `ptcSinkDAG k` (root `0` of the target tree when `8 ≤ k`). -/
noncomputable def ptcSink (k : ℕ) : Fin (ptcSize k) :=
  if hk : 8 ≤ k then
    ptcSinkEquiv k hk (.inr ⟨0, by
      have : 256 ≤ 2 ^ k := le_trans (by norm_num : 256 ≤ 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) hk)
      omega⟩)
  else
    ⟨0, ptcSize_pos k⟩

private noncomputable def ptcSinkRelIso (k : ℕ) (hk : 8 ≤ k) :
    (⟨ptcSinkSumAdj k hk⟩ : Digraph _).Adj ≃r (ptcSinkDAG k).Adj where
  toEquiv := ptcSinkEquiv k hk
  map_rel_iff' := by
    intro a b
    simp only [ptcSinkDAG, hk, ↓reduceDIte, Equiv.symm_apply_apply]

/-- `ptcSinkDAG k` is acyclic (well-founded) for all `k`. -/
theorem wellFounded_ptcSinkDAG (k : ℕ) : WellFounded (ptcSinkDAG k).Adj := by
  by_cases hk : 8 ≤ k
  · exact Subrelation.wf
      (fun h => by
        dsimp only [InvImage]
        simpa only [ptcSinkDAG, hk, ↓reduceDIte] using h)
      (InvImage.wf (ptcSinkEquiv k hk).symm (wf_ptcSinkSumAdj k hk))
  · exact ⟨fun v => ⟨v, fun u h => by simp only [ptcSinkDAG, hk, ↓reduceDIte] at h⟩⟩

/-- Every vertex in `ptcSinkDAG k` has in-degree at most `2`. -/
theorem ncard_pred_ptcSinkDAG_le_two (k : ℕ) (v : Fin (ptcSize k)) :
    {u | (ptcSinkDAG k).Adj u v}.ncard ≤ 2 := by
  by_cases hk : 8 ≤ k
  · simpa only [ptcSinkDAG, hk, ↓reduceDIte] using
      ncard_equiv_preimage_le (ptcSinkEquiv k hk) (ptcSinkSumAdj k hk) v
        (indeg_ptcSinkSumAdj k hk ((ptcSinkEquiv k hk).symm v))
  · exact ncard_pred_eq_empty_le fun _ h => by simp only [ptcSinkDAG, hk, ↓reduceDIte] at h

private lemma ptcSink_blackPebbling_ge_of_blackPebblable {k s : ℕ} (hk : 8 ≤ k)
    (hpb : BlackPebblable (ptcSinkDAG k) s (ptcSink k)) : 2 ^ (k - 8) ≤ s := by
  by_contra hlt
  have h256 : 2 ^ k = 256 * 2 ^ (k - 8) := two_pow_eq_256_mul hk
  have hk_ge2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk)
  let iso := ptcSinkRelIso k hk
  let sinkSum : Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) := .inr ⟨0, by omega⟩
  have hsink_eq : iso sinkSum = ptcSink k := by
    simp only [iso, ptcSinkRelIso, RelIso.coe_fn_mk, ptcSink, hk, ↓reduceDIte, sinkSum]
  rw [← hsink_eq, blackPebblable_relIso_iff iso] at hpb
  rcases hpb with ⟨ms, c_end, hmTr, hmem⟩
  obtain ⟨tr, _, hcfg0, hcfg_end, hcard⟩ :=
    PebblingTrace.ofMTr (by simp only [Finset.card_empty, Nat.zero_le]) hmTr
  have hsink_pl : IsPlaced tr 0 tr.len sinkSum :=
    (mem_cfg_or_isPlaced_le tr (Nat.zero_le _) le_rfl (hcfg_end ▸ hmem)).resolve_left
      (by simp [hcfg0])
  have h_all_out :
      placedSet tr 0 tr.len (fun i => .inl ((ptcData (k - 8)).outV i)) = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => by
      rw [mem_placedSet]
      let l : Fin (2 ^ k) := Fin.cast h256.symm i
      have hpath := fanInAvoiding (G := ⟨ptcSinkSumAdj k hk⟩) (U := tr.cfg 0) hk_ge2 Sum.inr
        (fun l' => .inl ((ptcData (k - 8)).outV (Fin.cast h256 l'))) (fun _ b => ⟨b, rfl⟩)
        (fun _ => by simp [hcfg0]) l (by simp [hcfg0])
      rw [show Fin.cast h256 l = i from Fin.ext rfl] at hpath
      exact avoidingPath_isPlaced tr le_rfl hpath hsink_pl
  have hadj_inl : ∀ u v, (ptcData (k - 8)).adj u v → ptcSinkSumAdj k hk (.inl u) (.inl v) :=
    fun _ _ huv => huv
  let subTr : PebblingTrace ⟨(ptcData (k - 8)).adj⟩ :=
    tr.restrict Sum.inl Sum.inl_injective hadj_inl
  have hsl_out : 14 * 2 ^ (k - 8) ≤ (placedSet subTr 0 subTr.len (ptcData (k - 8)).outV).card := by
    simp only [subTr, PebblingTrace.restrict_len, PebblingTrace.restrict_placedSet,
      Function.comp_def, h_all_out, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨_, t2, _, ht12, ht2, hhold, _⟩ :=
    (ptcData (k - 8)).interval_prop subTr (Nat.zero_le _) le_rfl (by simp [subTr, hcfg0]) hsl_out
  have hge_t2 : 2 ^ (k - 8) ≤ (tr.cfg t2 ∩ Finset.univ.image Sum.inl).card := by
    simpa [subTr] using hhold t2 ht12 le_rfl
  have hle_t2 : (tr.cfg t2 ∩ Finset.univ.image Sum.inl).card ≤ (tr.cfg t2).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hcard_t2 := hcard t2 (by simpa [subTr] using ht2)
  omega

/-- No-sliding black pebbling price of `ptcSinkDAG k` at `ptcSink k` is at least `2 ^ (k - 8)`
for `k ≥ 8` ([PaulTarjanCeloni1977]). -/
theorem ptcSink_blackPebblingPrice_ge {k : ℕ} (hk : 8 ≤ k) :
    2 ^ (k - 8) ≤ blackPebblingPrice (ptcSinkDAG k) (ptcSink k) :=
  le_blackPebblingPrice_iff.2 fun _ h => by
    exact_mod_cast ptcSink_blackPebbling_ge_of_blackPebblable hk h

/-- Asymptotic `Ω(N / log₂ N)` black pebbling lower bound with explicit constant `1 / 124928`
for `k ≥ 8` ([PaulTarjanCeloni1977]). -/
theorem ptcSink_blackPebblingPrice_gt {k : ℕ} (hk : 8 ≤ k) :
    (ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k)) <
      ((blackPebblingPrice (ptcSinkDAG k) (ptcSink k)).toNat : ℝ) := by
  have hN_pos : (0 : ℝ) < (ptcSize k : ℝ) := by exact_mod_cast ptcSize_pos k
  have hlog_ge : (k : ℝ) + 8 ≤ Real.logb 2 (ptcSize k : ℝ) := by
    rw [show (k : ℝ) + 8 = ((k + 8 : ℕ) : ℝ) by simp,
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hN_pos, Real.rpow_natCast]
    exact_mod_cast two_pow_add_eight_le_ptcSize hk
  have hlog_pos : 0 < Real.logb 2 (ptcSize k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hN_lt : (ptcSize k : ℝ) < 488 * (k : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast ptcSize_lt hk
  have h256 : (2 : ℝ) ^ k = 256 * (2 : ℝ) ^ (k - 8) := by exact_mod_cast two_pow_eq_256_mul hk
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 8) := by positivity
  have hfrac : (ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k : ℝ)) < (2 : ℝ) ^ (k - 8) := by
    rw [div_lt_iff₀ (by positivity)]
    calc (ptcSize k : ℝ) < 488 * (k : ℝ) * (2 : ℝ) ^ k := hN_lt
      _ = 124928 * (k : ℝ) * (2 : ℝ) ^ (k - 8) := by
          rw [h256]
          ring
      _ < 124928 * Real.logb 2 (ptcSize k : ℝ) * (2 : ℝ) ^ (k - 8) := by nlinarith
      _ = (2 : ℝ) ^ (k - 8) * (124928 * Real.logb 2 (ptcSize k : ℝ)) := by ring
  have hne : blackPebblingPrice (ptcSinkDAG k) (ptcSink k) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (blackPebblingPrice_le_fintypeCard (wellFounded_ptcSinkDAG k) (ptcSink k))
  have hge_nat : 2 ^ (k - 8) ≤ (blackPebblingPrice (ptcSinkDAG k) (ptcSink k)).toNat := by
    have hge := ptcSink_blackPebblingPrice_ge hk
    rw [← ENat.natCast_toNat hne] at hge
    exact_mod_cast hge
  exact lt_of_lt_of_le hfrac (by exact_mod_cast hge_nat)

/-- Arbitrarily large bounded-in-degree DAGs (`in-degree ≤ 2`) with a distinguished target vertex
witnessing the `Ω(N / log₂ N)` black pebbling lower bound ([PaulTarjanCeloni1977]). -/
theorem exists_ptcSink_blackPebblingPrice_gt (n₀ : ℕ) :
    ∃ (N : ℕ) (G : Digraph (Fin N)) (w : Fin N),
      n₀ ≤ N ∧ 2 ≤ N ∧ WellFounded G.Adj ∧ (∀ v, {u | G.Adj u v}.ncard ≤ 2) ∧
        (N : ℝ) / (124928 * Real.logb 2 N) < ((blackPebblingPrice G w).toNat : ℝ) := by
  let k := max 8 n₀
  have hk8 : 8 ≤ k := le_max_left 8 n₀
  have hkn : n₀ ≤ k := le_max_right 8 n₀
  have hk_pow : k + 8 < 2 ^ (k + 8) := Nat.lt_two_pow_self
  have hN_ge_pow := two_pow_add_eight_le_ptcSize hk8
  have h2_pow : 2 ≤ 2 ^ (k + 8) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨ptcSize k, ptcSinkDAG k, ptcSink k, by omega, by omega,
    wellFounded_ptcSinkDAG k, ncard_pred_ptcSinkDAG_le_two k,
    ptcSink_blackPebblingPrice_gt hk8⟩

end Cslib.Pebbling
