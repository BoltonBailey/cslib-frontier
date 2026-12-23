/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.TopoDAG
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Fin.SumChooseTwo
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

/-!
# Exact degree-only extremal law `phiDegStar`

Defines the triangular-number ceiling `triCeil`, the greedy top-heavy closed form `phiDegStar t E`,
and the achieving degree sequence `greedyDegSeq t E`, proving exact attainment
(`exists_degSeq_phiDegStar`) and the sharp degree-only upper bound `sum_two_pow_le_phiDegStar` /
`TopoDAG.phiDeg_le_phiDegStar`.

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.triCeil`: least `q ≥ 1` with `m ≤ Nat.choose q 2`.
* `Cslib.Circuits.Boolean.KtTournament.phiDegStar`: exact greedy top-heavy maximum of
  `1 + ∑ 2 ^ dᵢ`.
* `Cslib.Circuits.Boolean.KtTournament.greedyDegSeq`: greedy top-heavy degree sequence attaining
  `phiDegStar t E`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.triCeil_spec`, `triCeil_eq_of_bounds`,
  `triCeil_le_of_le_choose`: specification of `triCeil`.
* `Cslib.Circuits.Boolean.KtTournament.phiDegStar_choose`, `phiDegStar_of_le_sub_one`: closed-form
  boundary evaluations.
* `Cslib.Circuits.Boolean.KtTournament.exists_degSeq_phiDegStar`: exact attainment of `phiDegStar`.
* `Cslib.Circuits.Boolean.KtTournament.sum_two_pow_le_phiDegStar`,
  `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiDeg_le_phiDegStar`: exact upper bound for
  topological degree sequences and DAGs.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### Triangular-number ceiling `triCeil` -/

private def triCeilAux (m cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | fuel + 1 => if m ≤ Nat.choose cur 2 then cur else triCeilAux m (cur + 1) fuel

/-- Least `q ≥ 1` such that `m ≤ Nat.choose q 2`. -/
def triCeil (m : ℕ) : ℕ :=
  triCeilAux m 1 (m + 2)

private theorem choose_two_ge_sub_one (q : ℕ) (hq : 2 ≤ q) : q - 1 ≤ Nat.choose q 2 := by
  rcases q with _ | _ | k
  · omega
  · omega
  · induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_two_succ]
      omega

private theorem triCeilAux_spec (m cur fuel : ℕ) (hcur : 1 ≤ cur)
    (hprev : ∀ p, 1 ≤ p → p < cur → Nat.choose p 2 < m)
    (hfuel : m ≤ Nat.choose (cur + fuel) 2) :
    let q := triCeilAux m cur fuel
    1 ≤ q ∧ m ≤ Nat.choose q 2 ∧ (∀ p, 1 ≤ p → p < q → Nat.choose p 2 < m) := by
  induction fuel generalizing cur with
  | zero =>
    simp only [triCeilAux, add_zero] at hfuel ⊢
    exact ⟨hcur, hfuel, hprev⟩
  | succ fuel ih =>
    simp only [triCeilAux]
    split_ifs with hle
    · exact ⟨hcur, hle, hprev⟩
    · refine ih (cur + 1) (by omega) (fun p hp1 hp2 => ?_) (by rwa [Nat.add_right_comm])
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp2) with rfl | hlt
      · omega
      · exact hprev p hp1 hlt

theorem triCeil_spec (m : ℕ) :
    let q := triCeil m
    1 ≤ q ∧ m ≤ Nat.choose q 2 ∧ (∀ p, 1 ≤ p → p < q → Nat.choose p 2 < m) := by
  refine triCeilAux_spec m 1 (m + 2) le_rfl (fun _ _ _ => by omega) ?_
  have := choose_two_ge_sub_one (1 + (m + 2)) (by omega)
  omega

theorem triCeil_zero : triCeil 0 = 1 := by decide

theorem triCeil_eq_of_bounds {m q : ℕ} (hq : 1 ≤ q) (hle : m ≤ Nat.choose q 2)
    (hlt : ∀ p, 1 ≤ p → p < q → Nat.choose p 2 < m) : triCeil m = q := by
  rcases triCeil_spec m with ⟨h1, h2, h3⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (hlt (triCeil m) h1 h) (not_lt_of_ge h2)
  · exact absurd (h3 q hq h) (not_lt_of_ge hle)

theorem triCeil_le_of_le_choose {m t : ℕ} (ht : 1 ≤ t) (h : m ≤ Nat.choose t 2) :
    triCeil m ≤ t := by
  by_contra hgt
  exact absurd ((triCeil_spec m).2.2 t ht (by omega)) (not_lt_of_ge h)

/-! ### Closed form `phiDegStar` and greedy attainment `greedyDegSeq` -/

/-- Exact greedy top-heavy maximum of `1 + ∑_{i < t} 2 ^ dᵢ` over `0 ≤ dᵢ ≤ i` and `∑ dᵢ = E`. -/
@[expose] def phiDegStar (t E : ℕ) : ℕ :=
  let mMiss := Nat.choose t 2 - E
  let q := triCeil mMiss
  let r := Nat.choose q 2 - mMiss
  2 ^ t + 2 ^ r + q - 2 ^ q

@[simp]
theorem phiDegStar_choose (t : ℕ) : phiDegStar t (Nat.choose t 2) = 2 ^ t := by
  unfold phiDegStar
  have hc : Nat.choose 1 2 = 0 := by decide
  have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  simp only [Nat.sub_self, triCeil_zero, hc, pow_zero, pow_one]
  omega

/-- Greedy top-heavy degree sequence attaining `phiDegStar t E`. -/
def greedyDegSeq (t E : ℕ) (i : Fin t) : ℕ :=
  let mMiss := Nat.choose t 2 - E
  let q := triCeil mMiss
  let r := Nat.choose q 2 - mMiss
  if i.val + 1 < q then 0
  else if i.val + 1 = q then r
  else i.val

private theorem greedy_rem_lt {t E : ℕ} :
    let mMiss := Nat.choose t 2 - E
    let q := triCeil mMiss
    Nat.choose q 2 - mMiss ≤ q - 1 := by
  intro mMiss q
  rcases triCeil_spec mMiss with ⟨hq1, hq2, hq3⟩
  change 1 ≤ q at hq1
  change mMiss ≤ Nat.choose q 2 at hq2
  change ∀ p, 1 ≤ p → p < q → Nat.choose p 2 < mMiss at hq3
  cases hq : q with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have hc : Nat.choose 1 2 = 0 := by decide
      simp only [Nat.zero_add, hc] at hq2 ⊢
      omega
    | succ k' =>
      have hprev := hq3 (k' + 1) (by omega) (by omega)
      have hstep : Nat.choose (k' + 1 + 1) 2 = Nat.choose (k' + 1) 2 + (k' + 1) :=
        Nat.choose_two_succ (k' + 1)
      omega

private theorem sum_greedyDegSeq_comp {t E : ℕ} (ht : 1 ≤ t) (F : ℕ → ℕ) :
    let q := triCeil (Nat.choose t 2 - E)
    let r := Nat.choose q 2 - (Nat.choose t 2 - E)
    ∑ i : Fin t, F (greedyDegSeq t E i) =
      (q - 1) * F 0 + F r + ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬(i.val < q)), F i.val := by
  intro q r
  have hq1 : 1 ≤ q := (triCeil_spec _).1
  have hqt : q ≤ t := triCeil_le_of_le_choose ht (Nat.sub_le _ _)
  let qIdx : Fin t := ⟨q - 1, by omega⟩
  have hmem : qIdx ∈ Finset.univ.filter (fun i : Fin t => i.val < q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, show q - 1 < q by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < q),
    ← Finset.add_sum_erase _ (fun i => F (greedyDegSeq t E i)) hmem]
  rw [Finset.sum_congr (g := fun _ => F 0) rfl fun i hi => by
    rcases Finset.mem_erase.mp hi with ⟨hne, hf⟩
    have hlt := (Finset.mem_filter.mp hf).2
    have hne_val : i.val ≠ q - 1 := fun h => hne (Fin.ext h)
    simp [greedyDegSeq, q, show i.val + 1 < q by omega]]
  rw [Finset.sum_congr (s₁ := Finset.univ.filter (fun i : Fin t => ¬(i.val < q)))
      (g := fun i : Fin t => F i.val) rfl fun i hi => by
    have hge := (Finset.mem_filter.mp hi).2
    simp [greedyDegSeq, q, show ¬(i.val + 1 < q) by omega, show ¬(i.val + 1 = q) by omega]]
  rw [show greedyDegSeq t E qIdx = r by
    simp [greedyDegSeq, q, r, show qIdx.val + 1 = q by simp only [qIdx]; omega],
    Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_erase_of_mem hmem,
    Fin.card_filter_lt hqt]
  omega

private theorem greedyDegSeq_spec {t E : ℕ} (hE : E ≤ Nat.choose t 2) :
    (∀ i : Fin t, greedyDegSeq t E i ≤ i.val) ∧
    (∑ i : Fin t, greedyDegSeq t E i = E) ∧
    (1 + ∑ i : Fin t, 2 ^ greedyDegSeq t E i = phiDegStar t E) := by
  cases t with
  | zero =>
    simp only [Nat.choose_zero_succ, Nat.le_zero] at hE
    subst hE
    exact ⟨fun i => i.elim0, by simp, by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      decide⟩
  | succ t' =>
    set t := t' + 1
    have ht : 1 ≤ t := Nat.succ_pos t'
    let mMiss := Nat.choose t 2 - E
    let q := triCeil mMiss
    let r := Nat.choose q 2 - mMiss
    rcases triCeil_spec mMiss with ⟨hq1, hq2, _⟩
    have hqt : q ≤ t := triCeil_le_of_le_choose ht (Nat.sub_le _ _)
    have hr : r ≤ q - 1 := greedy_rem_lt
    have hbd : ∀ i : Fin t, greedyDegSeq t E i ≤ i.val := fun i => by
      dsimp only [greedyDegSeq]
      dsimp only [q, r, mMiss] at hr
      split_ifs <;> omega
    have hsumE : ∑ i : Fin t, greedyDegSeq t E i = E := by
      have hcomp := sum_greedyDegSeq_comp (E := E) ht id
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < q)
        (fun i : Fin t => i.val)
      rw [Fin.sum_filter_lt_eq_sum_fin hqt (fun i : Fin t => i.val),
        Cslib.ForMathlib.Fin.sum_val_eq_choose_two,
        Cslib.ForMathlib.Fin.sum_val_eq_choose_two] at htot
      have hqle := Nat.choose_le_choose 2 hqt
      dsimp only [q, r, mMiss] at hcomp htot hq1 hq2 hqle ⊢
      simp only [id_eq, mul_zero, zero_add] at hcomp
      omega
    have hpow : 1 + ∑ i : Fin t, 2 ^ greedyDegSeq t E i = phiDegStar t E := by
      have hcomp := sum_greedyDegSeq_comp (E := E) ht (2 ^ ·)
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < q)
        (fun i : Fin t => 2 ^ i.val)
      rw [Fin.sum_filter_lt_eq_sum_fin hqt (fun i : Fin t => 2 ^ i.val),
        Nat.sum_fin_two_pow, Nat.sum_fin_two_pow] at htot
      have hpowle : 2 ^ q ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hqt
      have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      dsimp only [q, r, mMiss] at hcomp htot hpowle h1q hq1 ⊢
      simp only [pow_zero, mul_one] at hcomp
      unfold phiDegStar
      dsimp only
      omega
    exact ⟨hbd, hsumE, hpow⟩

/-- Exact attainment of `phiDegStar t E` for every `0 ≤ E ≤ Nat.choose t 2`. -/
theorem exists_degSeq_phiDegStar {t E : ℕ} (hE : E ≤ Nat.choose t 2) :
    ∃ d : Fin t → ℕ, (∀ i : Fin t, d i ≤ i.val) ∧ (∑ i : Fin t, d i = E) ∧
      1 + ∑ i : Fin t, 2 ^ d i = phiDegStar t E :=
  ⟨greedyDegSeq t E, greedyDegSeq_spec hE⟩

/-! ### Degree-only edge-density upper bound and low-edge closed form -/

private theorem sum_update₂_add {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → α → ℕ) (f : ι → α) {j i : ι} (hne : j ≠ i) (a b : α) :
    (∑ k, F k (Function.update (Function.update f j a) i b k)) + F j (f j) + F i (f i) =
      (∑ k, F k (f k)) + F j a + F i b := by
  have h1 := Finset.sum_apply_update_add_of_mem (Finset.mem_univ i) F (Function.update f j a) b
  have h2 := Finset.sum_apply_update_add_of_mem (Finset.mem_univ j) F f a
  rw [Function.update_of_ne hne.symm] at h1
  omega

private theorem noGap_le_of_sum_eq {t : ℕ} {u v : Fin t → ℕ}
    (hu_bd : ∀ i, u i ≤ i.val) (hv_bd : ∀ i, v i ≤ i.val) (hsum : ∑ i, u i = ∑ i, v i)
    (hu_gap : ∀ j i : Fin t, j.val < i.val → ¬(0 < u j ∧ u i < i.val))
    (hv_gap : ∀ j i : Fin t, j.val < i.val → ¬(0 < v j ∧ v i < i.val)) :
    ∀ k : Fin t, u k ≤ v k := by
  intro k₀
  by_contra hlt
  have hlt' : v k₀ < u k₀ := Nat.lt_of_not_ge hlt
  have hle_all : ∀ m : Fin t, v m ≤ u m := fun m => by
    rcases lt_trichotomy m.val k₀.val with hmk | hmk | hmk
    · by_contra hpos
      exact hv_gap m k₀ hmk ⟨by omega, lt_of_lt_of_le hlt' (hu_bd k₀)⟩
    · exact Fin.ext hmk ▸ le_of_lt hlt'
    · by_contra hmlt
      have := hv_bd m
      exact hu_gap k₀ m hmk ⟨by omega, lt_of_le_of_ne (hu_bd m) (by omega)⟩
  have hsumlt : ∑ m : Fin t, v m < ∑ m : Fin t, u m :=
    Finset.sum_lt_sum (fun m _ => hle_all m) ⟨k₀, Finset.mem_univ k₀, hlt'⟩
  omega

private theorem greedyDegSeq_noGap (t E : ℕ) (j i : Fin t) (hji : j.val < i.val) :
    ¬(0 < greedyDegSeq t E j ∧ greedyDegSeq t E i < i.val) := by
  simp only [greedyDegSeq]
  split_ifs <;> omega

private theorem one_add_sum_two_pow_eq_phiDegStar_of_noGap {t : ℕ} (u : Fin t → ℕ)
    (hu_bd : ∀ i, u i ≤ i.val)
    (hu_gap : ∀ j i : Fin t, j.val < i.val → ¬(0 < u j ∧ u i < i.val)) :
    1 + ∑ i : Fin t, 2 ^ u i = phiDegStar t (∑ i : Fin t, u i) := by
  set E := ∑ i : Fin t, u i
  have hE : E ≤ Nat.choose t 2 :=
    (Cslib.ForMathlib.Fin.sum_val_eq_choose_two t) ▸ Finset.sum_le_sum fun i _ => hu_bd i
  have hgre := greedyDegSeq_spec hE
  have hfeq : ∀ k : Fin t, u k = greedyDegSeq t E k := fun k =>
    le_antisymm
      (noGap_le_of_sum_eq hu_bd hgre.1 hgre.2.1.symm hu_gap (greedyDegSeq_noGap t E) k)
      (noGap_le_of_sum_eq hgre.1 hu_bd hgre.2.1 (greedyDegSeq_noGap t E) hu_gap k)
  rw [Finset.sum_congr rfl fun i _ => by rw [hfeq i], hgre.2.2]

theorem phiDegStar_of_le_sub_one {t E : ℕ} (ht : 1 ≤ t) (hE : E ≤ t - 1) :
    phiDegStar t E = t + 2 ^ E := by
  let top : Fin t := ⟨t - 1, by omega⟩
  let d : Fin t → ℕ := fun i => if i = top then E else 0
  have hd_bd : ∀ i : Fin t, d i ≤ i.val := fun i => by
    dsimp only [d]
    split_ifs with h
    · exact h ▸ hE
    · exact Nat.zero_le _
  have hd_sum : ∑ i : Fin t, d i = E := by simp [d]
  have hd_gap : ∀ j i : Fin t, j.val < i.val → ¬(0 < d j ∧ d i < i.val) := fun j i hji => by
    have hjne : j ≠ top := fun h => by
      have := congrArg Fin.val h
      dsimp only [top] at this
      omega
    simp [d, hjne]
  have heq := one_add_sum_two_pow_eq_phiDegStar_of_noGap d hd_bd hd_gap
  rw [hd_sum] at heq
  rw [← heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ top)]
  have hrest : ∑ i ∈ Finset.univ.erase top, 2 ^ d i = t - 1 := by
    rw [Finset.sum_congr (g := fun _ => (1 : ℕ)) rfl fun i hi => by
      simp [d, (Finset.mem_erase.mp hi).1]]
    simp
  simp only [d, ↓reduceIte, hrest]
  omega

/-- **Degree-only edge-density law.** Every valid topological degree sequence
`0 ≤ dᵢ ≤ i` satisfies `1 + ∑ 2 ^ dᵢ ≤ phiDegStar t (∑ dᵢ)`. -/
theorem sum_two_pow_le_phiDegStar {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i : Fin t, d i ≤ i.val) :
    1 + ∑ i : Fin t, 2 ^ d i ≤ phiDegStar t (∑ i : Fin t, d i) := by
  set E := ∑ i : Fin t, d i
  let score (f : Fin t → Fin t) : ℕ ×ₗ ℕ :=
    toLex (∑ i : Fin t, 2 ^ (f i).val, ∑ i : Fin t, (i.val + 1) * (f i).val)
  let valid : Finset (Fin t → Fin t) :=
    Finset.univ.filter (fun f => (∀ i : Fin t, (f i).val ≤ i.val) ∧ ∑ i : Fin t, (f i).val = E)
  let df : Fin t → Fin t := fun i => ⟨d i, Nat.lt_of_le_of_lt (hd i) i.isLt⟩
  have hdf : df ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, rfl⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image valid score ⟨df, hdf⟩
  rcases (Finset.mem_filter.mp hf).2 with ⟨hf_bd, hf_sum⟩
  have hno_gap : ∀ j i : Fin t, j.val < i.val → ¬(0 < (f j).val ∧ (f i).val < i.val) := by
    intro j i hji ⟨hjpos, hilt⟩
    have hne : j ≠ i := fun h => lt_irrefl _ (h ▸ hji)
    have hupd_mem {a b : Fin t} (ha : a.val ≤ j.val) (hb : b.val ≤ i.val)
        (hsum : a.val + b.val = (f j).val + (f i).val) :
        Function.update (Function.update f j a) i b ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_, ?_⟩
      · rcases eq_or_ne k i with rfl | hki
        · simpa using hb
        · rcases eq_or_ne k j with rfl | hkj
          · simpa [hki] using ha
          · simpa [hki, hkj] using hf_bd k
      · have := sum_update₂_add (fun _ x => x.val) f hne a b
        omega
    by_cases hcmp : (f j).val ≤ (f i).val
    · let a : Fin t := ⟨(f j).val - 1, by omega⟩
      let b : Fin t := ⟨(f i).val + 1, by omega⟩
      have hupd := sum_update₂_add (fun _ x => 2 ^ x.val) f hne a b
      have hb : 2 ^ (f j).val = 2 * 2 ^ ((f j).val - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hjpos]
      have hlt_pow : 2 ^ ((f j).val - 1) < 2 ^ (f i).val :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have ha_val : a.val = (f j).val - 1 := rfl
      have hb_val : b.val = (f i).val + 1 := rfl
      rw [ha_val, hb_val, pow_succ] at hupd
      exact not_lt_of_ge
        (hmax _ (hupd_mem (a := a) (b := b) (by have := hf_bd j; omega) (by omega) (by omega)))
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by omega)))
    · have hgt : (f i).val < (f j).val := by omega
      have hpow_upd := sum_update₂_add (fun _ x => 2 ^ x.val) f hne (f i) (f j)
      have hwt_upd := sum_update₂_add (fun k x => (k.val + 1) * x.val) f hne (f i) (f j)
      obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_lt hji
      obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_lt hgt
      have hpos : 0 < (d₁ + 1) * (d₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hmul : (j.val + 1) * (f j).val + (i.val + 1) * (f i).val + (d₁ + 1) * (d₂ + 1) =
          (j.val + 1) * (f i).val + (i.val + 1) * (f j).val := by
        rw [hd₁, hd₂]
        ring
      exact not_lt_of_ge
        (hmax _ (hupd_mem (a := f i) (b := f j) (by have := hf_bd j; omega)
          (by have := hf_bd j; omega) (by omega)))
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by omega, by omega⟩))
  have hpow_le : ∑ i : Fin t, 2 ^ (df i).val ≤ ∑ i : Fin t, 2 ^ (f i).val := by
    rcases Prod.Lex.toLex_le_toLex.mp (hmax df hdf) with h | ⟨h, _⟩ <;> omega
  have heq := one_add_sum_two_pow_eq_phiDegStar_of_noGap (fun k => (f k).val) hf_bd hno_gap
  rw [hf_sum] at heq
  change 1 + ∑ i : Fin t, 2 ^ (df i).val ≤ phiDegStar t E
  omega

theorem TopoDAG.phiDeg_le_phiDegStar {t : ℕ} (G : TopoDAG t) :
    G.phiDeg ≤ phiDegStar t G.edgeCount := by
  rw [phiDeg_eq_one_add_sum, edgeCount_eq_sum_inDeg]
  exact sum_two_pow_le_phiDegStar G.inDeg G.inDeg_le

end Cslib.Circuits.Boolean.KtTournament
