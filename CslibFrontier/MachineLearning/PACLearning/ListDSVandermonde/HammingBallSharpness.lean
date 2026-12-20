/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Exact Sharpness of Generalized Hamming Balls for `L`-List DS Dimension

Establishes exact combinatorial identities and sharpness witnesses for the generalized Hamming
ball `listHammingBall m q d L = {f : Fin m → Fin q | |{i | L ≤ f i}| ≤ d}` in the `L`-list
Daniely–Shalev-Shwartz (DS) framework ([DanielyShalevShwartz2014];
[BrukhimCarmonDinurMoranYehudayoff2022]; Charikar and Pabst 2023).

## Main results

- `card_support_eq_subset`: exact count `(q - L) ^ |A| * L ^ (m - |A|)` of functions
  `Fin m → Fin q` whose above-threshold support `{i | L ≤ f i}` equals `A`.
- `card_listHammingBall`: exact cardinality
  `∑_{r ≤ d} C(m, r) * (q - L) ^ r * L ^ (m - r)` of `listHammingBall m q d L`, attaining the
  uniform `q`-ary list-DS growth bound with equality.
- `excess_listHammingBall`: exact `L`-list one-inclusion hypergraph excess
  `∑_{r ≤ d} r * C(m, r) * (q - L) ^ r * L ^ (m - r)` of `listHammingBall m q d L`.
- `listHammingBall_exact_sharpness` (**Theorem 9**): `listHammingBall m q d L` has exact
  `L`-list DS dimension `d`, attains the exact growth and excess identities, and for `1 ≤ d`
  and `L + d * L * 2 ^ m ≤ q` forces at least `d` leave-one-out mistakes under every
  deterministic `L`-list orientation.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem card_filter_fin_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
  have hEq : (Finset.univ.filter fun i : Fin n => i.val < k) =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem filter_listHammingBall_support_eq {m q d L : ℕ} {A : Finset (Fin m)}
    (hA : A.card ≤ d) :
    (listHammingBall m q d L).filter
      (fun f => Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A) =
      Finset.univ.filter
        (fun f => Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A) :=
  Finset.ext fun f => by
    simp only [listHammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hA, h⟩⟩

/-- Exact count of functions `Fin m → Fin q` whose set of coordinates with label at least `L`
equals a prescribed subset `A : Finset (Fin m)`. -/
theorem card_support_eq_subset {m q L : ℕ} (hq : L ≤ q) (A : Finset (Fin m)) :
    ((Finset.univ : Finset (Fin m → Fin q)).filter
      fun f => Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A).card =
    (q - L) ^ A.card * L ^ (m - A.card) := by
  classical
  let hiSet : Finset (Fin q) := Finset.univ.filter fun y : Fin q => L ≤ y.val
  let loSet : Finset (Fin q) := Finset.univ.filter fun y : Fin q => y.val < L
  have hlo : loSet.card = L := card_filter_fin_lt hq
  have hhi : hiSet.card = q - L := by
    have hEq : hiSet = loSetᶜ := Finset.ext fun _ => by simp [hiSet, loSet, not_lt]
    rw [hEq, Finset.card_compl, Fintype.card_fin, hlo]
  have hEq : (Finset.univ.filter fun f : Fin m → Fin q =>
      Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A) =
      Fintype.piFinset fun i : Fin m => if i ∈ A then hiSet else loSet :=
    Finset.ext fun f => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.ext_iff, hiSet, loSet]
      exact ⟨fun h i => by grind, fun h i => by
        have := h i
        grind⟩
  rw [hEq, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hhi, hlo,
    show (Finset.univ.filter fun x : Fin m => x ∉ A) = Aᶜ from Finset.ext fun _ => by simp,
    Finset.card_compl, Fintype.card_fin]

/-- Weight-enumerator sum over `listHammingBall m q d L` grouped by support size `r ≤ d`. -/
private theorem sum_listHammingBall_support_eq (m q d L : ℕ) (hq : L ≤ q) (g : ℕ → ℕ) :
    ∑ c ∈ listHammingBall m q d L, g (Finset.univ.filter fun i : Fin m => L ≤ (c i : ℕ)).card =
      ∑ r ∈ Finset.range (d + 1), m.choose r * (g r * ((q - L) ^ r * L ^ (m - r))) := by
  classical
  let wt (f : Fin m → Fin q) : Finset (Fin m) := Finset.univ.filter fun i => L ≤ (f i : ℕ)
  let subD : Finset (Finset (Fin m)) := Finset.univ.filter fun A : Finset (Fin m) => A.card ≤ d
  rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (s := listHammingBall m q d L) (t := subD)
    fun _ hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩]
  refine (Finset.sum_congr rfl fun A hA =>
    (Finset.sum_congr rfl fun _ hc =>
      congrArg (g ∘ Finset.card) (Finset.mem_filter.mp hc).2).trans <| by
        rw [Finset.sum_const, smul_eq_mul, mul_comm,
          filter_listHammingBall_support_eq (Finset.mem_filter.mp hA).2,
          card_support_eq_subset hq A]).trans ?_
  simpa only [subD, Function.comp_apply, Fintype.card_fin] using
    sum_filter_card_le_eq_sum_range (ι := Fin m) d fun r => g r * ((q - L) ^ r * L ^ (m - r))

/-- Exact cardinality of the generalized Hamming ball `listHammingBall m q d L`. -/
theorem card_listHammingBall (m q d L : ℕ) (hq : L ≤ q) :
    (listHammingBall m q d L).card =
      ∑ r ∈ Finset.range (d + 1), m.choose r * (q - L) ^ r * L ^ (m - r) := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, one_mul, mul_assoc] using
    sum_listHammingBall_support_eq m q d L hq (fun _ => 1)

private theorem excess_listHammingBall_fiber_eq {m q d L : ℕ} (hq : L ≤ q) (i : Fin m)
    {u : {j : Fin m // j ≠ i} → Fin q}
    (hu : u ∈ (listHammingBall m q d L).image (dropCoord i)) :
    ((listHammingBall m q d L).filter fun c => dropCoord i c = u).card - L =
      (((listHammingBall m q d L).filter fun c => dropCoord i c = u).filter
        fun c => L ≤ (c i : ℕ)).card := by
  let B := listHammingBall m q d L
  let fib := B.filter fun c => dropCoord i c = u
  have hlo_card : (fib.filter fun c => ¬ L ≤ (c i : ℕ)).card = L := by
    obtain ⟨c₀, hc₀B, hc₀u⟩ := Finset.mem_image.mp hu
    refine (Finset.card_bij
      (fun (c : Fin m → Fin q) hc => (⟨(c i).val, not_le.mp (Finset.mem_filter.mp hc).2⟩ : Fin L))
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ h => eq_of_eval_eq_of_dropCoord_eq (Fin.ext (Fin.mk.inj h))
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2.symm))
      fun r _ => ?_).trans (by simp only [Finset.card_univ, Fintype.card_fin])
    let c' : Fin m → Fin q := Function.update c₀ i ⟨r.val, lt_of_lt_of_le r.isLt hq⟩
    refine ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            have hlj := (Finset.mem_filter.mp hj).2
            by_cases hji : j = i
            · subst hji
              exact absurd r.isLt (not_lt.mpr (by simpa only [c', Function.update_self] using hlj))
            · simpa only [c', Function.update_of_ne hji] using hlj⟩).trans
          (Finset.mem_filter.mp hc₀B).2⟩,
        funext fun j => (Function.update_of_ne j.property _ c₀).trans (congrFun hc₀u j)⟩,
      by simpa only [c', Function.update_self, not_le] using r.isLt⟩,
      Fin.ext (by simp only [c', Function.update_self])⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := fib) (p := fun c => L ≤ (c i : ℕ))
  rw [hlo_card] at hsplit
  dsimp only [fib, B] at hsplit
  omega

/-- Exact `L`-list one-inclusion hypergraph excess of `listHammingBall m q d L`. -/
theorem excess_listHammingBall (m q d L : ℕ) (hq : L ≤ q) :
    listOneInclusionExcess L (listHammingBall m q d L) =
      ∑ r ∈ Finset.range (d + 1), r * m.choose r * (q - L) ^ r * L ^ (m - r) := by
  classical
  let B := listHammingBall m q d L
  have hex_eq_wt : listOneInclusionExcess L B =
      ∑ c ∈ B, (Finset.univ.filter fun i : Fin m => L ≤ (c i : ℕ)).card := by
    rw [listOneInclusionExcess_eq]
    trans ∑ i : Fin m, (B.filter fun c => L ≤ (c i : ℕ)).card
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [B]
      rw [Finset.sum_congr rfl fun u hu => by
        rw [excess_listHammingBall_fiber_eq hq i hu, Finset.filter_comm]]
      exact (Finset.card_eq_sum_card_fiberwise (f := dropCoord i)
        (s := (listHammingBall m q d L).filter fun c : Fin m → Fin q => L ≤ (c i : ℕ))
        (t := (listHammingBall m q d L).image (dropCoord i))
        fun _ hc => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hc).1).symm
    · simp_rw [Finset.card_filter]
      exact Finset.sum_comm
  rw [hex_eq_wt]
  dsimp only [B]
  rw [sum_listHammingBall_support_eq m q d L hq fun r => r]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem hasListDSDimLe_listHammingBall (m q d L : ℕ) :
    HasListDSDimLe L d (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) := by
  classical
  intro W ⟨P, ⟨hPne, hPfib⟩, hPmem⟩
  let wP (f : W → Fin q) : ℕ := (Finset.univ.filter fun x : W => L ≤ (f x : ℕ)).card
  obtain ⟨f, hfP, hfmax⟩ := Finset.exists_max_image P wP hPne
  have hall (x : W) : L ≤ (f x : ℕ) := by_contra fun hlt => by
    obtain ⟨S, hSP, hScard, hSeq⟩ := hPfib f hfP x
    have hinj : Set.InjOn (fun g : W → Fin q => g x) (S : Set (W → Fin q)) :=
      fun g₁ hg₁ g₂ hg₂ hEq => eq_of_eval_eq_of_ne hEq fun y hyx =>
        (hSeq g₁ hg₁ y hyx).trans (hSeq g₂ hg₂ y hyx).symm
    obtain ⟨g, hgS, hgx⟩ : ∃ g ∈ S, L ≤ (g x : ℕ) := by_contra fun hno => by
      have hsub : (S.image fun g => g x) ⊆ Finset.univ.filter fun y : Fin q => y.val < L :=
        fun _ hy => by
          rcases Finset.mem_image.mp hy with ⟨g, hgS, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_of_not_ge fun hge => hno ⟨g, hgS, hge⟩⟩
      have hleL : S.card ≤ L := (Finset.card_image_of_injOn hinj).symm.trans_le <|
        (Finset.card_le_card hsub).trans <|
          if hLq : L ≤ q then (card_filter_fin_lt hLq).le
          else (Finset.card_le_univ _).trans (by
            rw [Fintype.card_fin]
            omega)
      omega
    have hgt : wP f < wP g := Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
      ⟨fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_cases hyx : y = x
          · exact hyx ▸ hgx
          · exact (hSeq g hgS y hyx).symm ▸ (Finset.mem_filter.mp hy).2⟩,
       fun hEq => hlt
         (Finset.mem_filter.mp (show x ∈ Finset.univ.filter fun y : W => L ≤ (f y : ℕ) from
           hEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx⟩)).2⟩
    exact absurd (hfmax g (hSP hgS)) (not_le.mpr hgt)
  obtain ⟨c, hcB, hcf⟩ := hPmem f hfP
  exact (Finset.card_le_card fun i hiW =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcf ⟨i, hiW⟩).symm ▸ hall ⟨i, hiW⟩⟩).trans
    (Finset.mem_filter.mp (Finset.mem_coe.mp hcB)).2

private theorem exists_listDSShatters_listHammingBall (m q d L : ℕ) (hL : 1 ≤ L) (hLq : L < q)
    (hdm : d ≤ m) :
    ∃ W : Finset (Fin m), W.card = d ∧
      ListDSShatters L (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) W := by
  classical
  let W : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < d
  have hWcard : W.card = d := card_filter_fin_lt hdm
  have hqpos : 0 < q := by omega
  refine ⟨W, hWcard, Finset.univ, isListPseudoCube_univ (by
      rw [Fintype.card_fin]
      omega), fun f _ => ?_⟩
  let c : Fin m → Fin q := fun i => if h : i ∈ W then f ⟨i, h⟩ else ⟨0, hqpos⟩
  refine ⟨c, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
    fun x => by simp only [c, x.property, ↓reduceDIte]⟩
  refine (Finset.card_le_card fun i hi => by_contra fun hni => ?_).trans hWcard.le
  have hli := (Finset.mem_filter.mp hi).2
  simp only [c, hni, ↓reduceDIte] at hli
  omega

private theorem excess_le_sum_orientation_mistakes {m q L : ℕ} (B : Finset (Fin m → Fin q))
    (ϕ : (i : Fin m) → (({j : Fin m // j ≠ i} → Fin q) → Finset (Fin q)))
    (hϕ : ∀ i u, (ϕ i u).card ≤ L) :
    listOneInclusionExcess L B ≤
      ∑ c ∈ B, (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card := by
  classical
  rw [listOneInclusionExcess_eq,
    show (∑ c ∈ B, (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card) =
        ∑ i : Fin m, (B.filter fun c => c i ∉ ϕ i (dropCoord i c)).card by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := dropCoord i)
    (s := B.filter fun c => c i ∉ ϕ i (dropCoord i c)) (t := B.image (dropCoord i))
    fun _ hc => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hc).1]
  refine Finset.sum_le_sum fun u _ => ?_
  let fib := B.filter fun c => dropCoord i c = u
  have hhit : (fib.filter fun c => c i ∈ ϕ i u).card ≤ L :=
    (card_filter_eval_mem_le_of_dropCoord_eq
      (fun _ hc => (Finset.mem_filter.mp hc).2) (ϕ i u)).trans (hϕ i u)
  have hsplit := Finset.card_filter_add_card_filter_not (s := fib) (p := fun c => c i ∈ ϕ i u)
  rw [show (B.filter fun c => c i ∉ ϕ i (dropCoord i c)).filter (fun c => dropCoord i c = u) =
      fib.filter fun c => ¬ c i ∈ ϕ i u by
    ext c
    simp only [fib, Finset.mem_filter]
    grind]
  change fib.card - L ≤ (fib.filter fun c => ¬ c i ∈ ϕ i u).card
  omega

private theorem mul_card_lt_excess_listHammingBall {m q d L : ℕ}
    (hL : 1 ≤ L) (hdm : d ≤ m) (hd1 : 1 ≤ d) (hqbig : L + d * L * 2 ^ m ≤ q) :
    (d - 1) * (listHammingBall m q d L).card <
      listOneInclusionExcess L (listHammingBall m q d L) := by
  have hq : L ≤ q := by omega
  rw [card_listHammingBall m q d L hq, excess_listHammingBall m q d L hq,
    Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add, Finset.mul_sum]
  let term (r : ℕ) : ℕ := m.choose r * (q - L) ^ r * L ^ (m - r)
  have hle_diff : ∑ r ∈ Finset.range d, (d - 1) * term r ≤
      (∑ r ∈ Finset.range d, r * term r) + ∑ r ∈ Finset.range d, (d - 1 - r) * term r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r hr => le_of_eq <| by
      have := Finset.mem_range.mp hr
      rw [← Nat.add_mul, show r + (d - 1 - r) = d - 1 by omega]
  have hL_le_qL : L ≤ q - L := by
    have : L ≤ d * L * 2 ^ m :=
      (Nat.le_mul_of_pos_left L hd1).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
    omega
  have hchoose_lt : ∑ r ∈ Finset.range d, m.choose r < 2 ^ m := by
    simpa only [Nat.sub_add_cancel hd1] using
      sum_range_choose_lt_two_pow (n := m) (k := d - 1) (by omega)
  have hpos_pow : 0 < (q - L) ^ (d - 1) * L ^ (m - d) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hlow_lt : ∑ r ∈ Finset.range d, (d - 1 - r) * term r < term d :=
    calc ∑ r ∈ Finset.range d, (d - 1 - r) * term r
        ≤ ∑ r ∈ Finset.range d, d * m.choose r * ((q - L) ^ (d - 1) * L ^ (m - d + 1)) :=
          Finset.sum_le_sum fun r hr => by
            have hlt := Finset.mem_range.mp hr
            have hpow_le : (q - L) ^ r * L ^ (m - r) ≤ (q - L) ^ (d - 1) * L ^ (m - d + 1) := by
              rw [show m - r = (d - 1 - r) + (m - d + 1) by omega, pow_add, ← mul_assoc]
              exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_left hL_le_qL _))).trans_eq <| by
                  rw [← pow_add, show r + (d - 1 - r) = d - 1 by omega]
            exact (show (d - 1 - r) * term r =
              (d - 1 - r) * m.choose r * ((q - L) ^ r * L ^ (m - r)) by
                dsimp only [term]
                ring).trans_le
              (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hpow_le)
      _ = (∑ r ∈ Finset.range d, m.choose r) * (d * L * ((q - L) ^ (d - 1) * L ^ (m - d))) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by
            rw [pow_succ]
            ring
      _ < 2 ^ m * (d * L * ((q - L) ^ (d - 1) * L ^ (m - d))) :=
          Nat.mul_lt_mul_of_pos_right hchoose_lt (Nat.mul_pos (Nat.mul_pos hd1 hL) hpos_pow)
      _ ≤ (q - L) * ((q - L) ^ (d - 1) * L ^ (m - d)) :=
          (by ring : _ = (d * L * 2 ^ m) * ((q - L) ^ (d - 1) * L ^ (m - d))).trans_le
            (Nat.mul_le_mul_right _ (by omega))
      _ = (q - L) ^ d * L ^ (m - d) := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
      _ ≤ term d :=
          (Nat.le_mul_of_pos_left _ (Nat.choose_pos hdm)).trans_eq (by
            dsimp only [term]
            ring)
  have hd_term : (d - 1) * term d + term d = d * term d := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hd1]
  simp_rw [show ∀ r, r * m.choose r * (q - L) ^ r * L ^ (m - r) = r * term r from fun _ => by
    dsimp only [term]
    ring]
  change (∑ r ∈ Finset.range d, (d - 1) * term r) + (d - 1) * term d <
    (∑ r ∈ Finset.range d, r * term r) + d * term d
  omega

/-- **Theorem 9 (Exact Sharpness & Non-Vacuity Witness — Generalized Hamming Ball):**
For all `m, q, d, L : ℕ` with `1 ≤ L < q` and `d ≤ m`, `listHammingBall m q d L` has exact
`L`-list DS dimension `d`, attains the uniform `q`-ary list-DS growth bound with exact equality,
has exact excess `∑_{r ≤ d} r * C(m, r) * (q - L)^r * L^(m - r)`, and for `1 ≤ d` and
`L + d * L * 2 ^ m ≤ q` forces at least `d` leave-one-out mistakes under every deterministic
`L`-list orientation. -/
theorem listHammingBall_exact_sharpness (m q d L : ℕ) (hL : 1 ≤ L) (hLq : L < q) (hdm : d ≤ m) :
    HasListDSDimLe L d (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) ∧
    (∃ W : Finset (Fin m), W.card = d ∧
      ListDSShatters L (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) W) ∧
    (listHammingBall m q d L).card =
      ∑ r ∈ Finset.range (d + 1), m.choose r * (q - L) ^ r * L ^ (m - r) ∧
    listOneInclusionExcess L (listHammingBall m q d L) =
      ∑ r ∈ Finset.range (d + 1), r * m.choose r * (q - L) ^ r * L ^ (m - r) ∧
    (1 ≤ d → L + d * L * 2 ^ m ≤ q →
      ∀ ϕ : (i : Fin m) → (({j : Fin m // j ≠ i} → Fin q) → Finset (Fin q)),
        (∀ i u, (ϕ i u).card ≤ L) →
        ∃ c ∈ listHammingBall m q d L,
          d ≤ (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card) := by
  have hq : L ≤ q := Nat.le_of_lt hLq
  refine ⟨hasListDSDimLe_listHammingBall m q d L,
    exists_listDSShatters_listHammingBall m q d L hL hLq hdm,
    card_listHammingBall m q d L hq, excess_listHammingBall m q d L hq,
    fun hd1 hqbig ϕ hϕ => ?_⟩
  let B := listHammingBall m q d L
  have hsum_ge := excess_le_sum_orientation_mistakes B ϕ hϕ
  have hstrict := mul_card_lt_excess_listHammingBall hL hdm hd1 hqbig
  by_contra hall_lt
  have hsum_le : ∑ c ∈ B, (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card ≤
      (d - 1) * B.card :=
    (Finset.sum_le_sum (g := fun _ => d - 1) fun c hc =>
        by_contra fun hgt => hall_lt ⟨c, hc, by omega⟩).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  dsimp only [B] at hsum_ge hsum_le
  omega

end Cslib.MachineLearning.PACLearning
