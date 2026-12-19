/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Encodings
import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Internal.PhaseCounting
import CslibFrontier.Foundations.Data.Matrix.Card
import Mathlib.Tactic.Positivity

/-!
# Unlabeled Ordered Row-Major Stream Time–Space Lower Bounds

Proves all-finite-field unlabeled ordered row-major stream lower bounds (`C = 144`) for
`MultiOutputBranchingProgram`s emitting `rowMajorList (A * B)` ([Grigoriev1976], [Yesha1984],
[Abrahamson1991]): `matMul_ordered_rect_timeSpace_lower_bound` and
`matMul_ordered_timeSpace_lower_bound`.
-/

public section

namespace Cslib.BranchingPrograms

open Finset _root_.Matrix MatrixMultiplicationTimeSpace.Internal
open scoped BigOperators

private def labelSlice {n p : ℕ} {F : Type*} (off : ℕ) (L : List F)
    (h : off + L.length ≤ n * p) : List ((Fin n × Fin p) × F) :=
  List.ofFn fun idx : Fin L.length =>
    have hlt : off + idx.val < n * p := by omega
    have hp : 0 < p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt)
    ((⟨(off + idx.val) / p, Nat.div_lt_of_lt_mul (by
        rw [mul_comm]
        exact hlt)⟩,
      ⟨(off + idx.val) % p, Nat.mod_lt _ hp⟩), L[idx.val])

private theorem card_labelSlice_fst {n p : ℕ} {F : Type*} (off : ℕ) (L : List F)
    (h : off + L.length ≤ n * p) :
    ((labelSlice (n := n) (p := p) off L h).map Prod.fst).toFinset.card = L.length := by
  classical
  have hnd : ((labelSlice (n := n) (p := p) off L h).map Prod.fst).Nodup := by
    simp only [labelSlice, List.map_ofFn, Function.comp_def]
    refine (List.nodup_ofFn).mpr fun i j hij => Fin.ext ?_
    have h1 : (off + i.val) / p = (off + j.val) / p := congrArg (fun x => x.1.val) hij
    have h2 : (off + i.val) % p = (off + j.val) % p := congrArg (fun x => x.2.val) hij
    have hi := Nat.div_add_mod (off + i.val) p
    have hj := Nat.div_add_mod (off + j.val) p
    rw [h1, h2] at hi
    omega
  rw [List.toFinset_card_of_nodup hnd, List.length_map, labelSlice, List.length_ofFn]

open scoped Classical in
private theorem card_subcube_ordered_mul_pow_le {n p h c K : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c) (hc : 1 ≤ c)
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h) (off : ℕ) (L : List F) :
    ((subcube ρ).filter fun B =>
        c * K ≤ L.length ∧
        ∃ hb : off + L.length ≤ n * p,
          ∀ idx : Fin L.length,
            L[idx.val] = (rowMajorList (A * B))[off + idx.val]'(by
              rw [length_rowMajorList]
              omega)).card * (Fintype.card F) ^ K ≤
      (subcube ρ).card := by
  by_cases hcond : c * K ≤ L.length ∧ off + L.length ≤ n * p
  · obtain ⟨hsz, hbound⟩ := hcond
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun B hB => ?_)).trans
      (card_subcube_sound_mul_pow_le hA hc ρ hdom (labelSlice off L hbound) (by
        rw [card_labelSlice_fst]
        exact hsz))
    rcases Finset.mem_filter.mp hB with ⟨hBρ, _, _, hget⟩
    refine Finset.mem_filter.mpr ⟨hBρ, fun i j v hp => ?_⟩
    rcases List.mem_ofFn.mp hp with ⟨idx, heq⟩
    cases heq
    exact (hget idx).trans (getElem_rowMajorList (A * B) (off + idx.val) (by omega))
  · rw [Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩]
    simp

private theorem rowMajorList_injective {n p : ℕ} {α : Type*}
    {C₁ C₂ : Matrix (Fin n) (Fin p) α} (h : rowMajorList C₁ = rowMajorList C₂) :
    C₁ = C₂ := Matrix.ext fun i j => by
  have hp : 0 < p := Fin.pos j
  have hidx : i.val * p + j.val < n * p :=
    (Nat.add_lt_add_left j.isLt _).trans_le
      ((Nat.succ_mul i.val p).symm ▸ Nat.mul_le_mul_right p i.isLt)
  have hget := (List.ext_getElem_iff.mp h).2 (i.val * p + j.val)
    (by simpa using hidx) (by simpa using hidx)
  rw [getElem_rowMajorList _ _ hidx, getElem_rowMajorList _ _ hidx] at hget
  have hdiv : (i.val * p + j.val) / p = i.val := by
    rw [mul_comm i.val p, Nat.mul_add_div hp, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * p + j.val) % p = j.val := by
    rw [mul_comm i.val p, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simpa [hdiv, hmod, Fin.eta] using hget

private theorem slice_len_le_of_notMem_badVO {n p h K : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F}
    {P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F F}
    {B : Matrix (Fin n) (Fin p) F} {slices : List (List F)}
    (hflat : slices.flatten = rowMajorList (A * B))
    (hsl : ∀ L ∈ slices, L = [] ∨ ∃ v : Fin P.size,
      L = P.emitFromState (matPairInput A B) (v, false) h)
    (hB : ∀ vo : Fin P.size × Fin (n * p + 1),
      ¬ (5 * K ≤ (P.emitFromState (matPairInput A B) (vo.1, false) h).length ∧
        ∃ hb : vo.2.val + (P.emitFromState (matPairInput A B) (vo.1, false) h).length ≤ n * p,
          ∀ idx : Fin (P.emitFromState (matPairInput A B) (vo.1, false) h).length,
            (P.emitFromState (matPairInput A B) (vo.1, false) h)[idx.val] =
              (rowMajorList (A * B))[vo.2.val + idx.val]'(by
                rw [length_rowMajorList]
                omega))) :
    ∀ L ∈ slices, L.length ≤ 5 * K - 1 := by
  intro L hL
  rcases hsl L hL with rfl | ⟨v, rfl⟩
  · simp
  obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hL
  set off := pre.flatten.length
  have hcat : pre.flatten ++ P.emitFromState (matPairInput A B) (v, false) h ++ suf.flatten =
      rowMajorList (A * B) := by
    simpa [hsplit, List.append_assoc] using hflat
  have hbound : off + (P.emitFromState (matPairInput A B) (v, false) h).length ≤ n * p := by
    have := congrArg List.length hcat
    simp only [List.length_append, length_rowMajorList] at this
    omega
  by_contra hge
  have hlen : 5 * K ≤ (P.emitFromState (matPairInput A B) (v, false) h).length := by omega
  refine hB (v, ⟨off, by omega⟩) ⟨hlen, hbound, fun idx => ?_⟩
  simp only [← hcat]
  rw [List.getElem_append_left (by
        simp only [List.length_append, off]
        omega),
    List.getElem_append_right (by omega)]
  simp [off]

/-- **All-finite-field unlabeled ordered row-major stream lower bound (`C = 144`)**
([Grigoriev1976], [Yesha1984], [Abrahamson1991]): for all `n, p : ℕ` and every finite field `F`,
any `MultiOutputBranchingProgram` emitting `rowMajorList (A * B)` in time `T` obeys
`n ^ 2 * p ≤ 144 * T * Nat.clog |F| P.size` (absorbing the phase-offset count `n * p + 1 ≤ P.size`
from `evalTime_lt_size`). -/
theorem matMul_ordered_rect_timeSpace_lower_bound {n p T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F F)
    (hT : P.RunsInTime T)
    (hspec : ∀ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin p) F),
      P.eval (matPairInput A B) = rowMajorList (A * B)) :
    n ^ 2 * p ≤ 144 * T * Nat.clog (Fintype.card F) P.size := by
  classical
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  refine matMul_rect_reduce (q := q) (Ncut := 64) hq1 (by decide)
    (fun _ _ => time_and_size_ge_of_success (A := (1 : Matrix (Fin n) (Fin n) F))
      (fun k => ⟨k, by simp⟩) P Finset.univ pow_lt_card_mul_univ (fun _ _ => hT _)
      fun B₁ _ B₂ _ heq => rowMajorList_injective (by rw [← hspec 1 B₁, ← hspec 1 B₂, heq]))
    fun hn64 hp hS1 hT_ge hsz_ge => ?_
  set S := Nat.clog q P.size
  obtain ⟨A, hA_rk⟩ := exists_hasSubmatrixRankProperty (F := F) (by omega : 24 ≤ n)
  set h := n / 8
  set K := 2 * S + 1
  have hpair_lt : Fintype.card (Fin P.size × Fin (n * p + 1)) < q ^ K := by
    have hPq : P.size ≤ q ^ S := Nat.le_pow_clog hq1 P.size
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc P.size * (n * p + 1) ≤ P.size * P.size := Nat.mul_le_mul_left _ hsz_ge
      _ ≤ q ^ S * q ^ S := Nat.mul_le_mul hPq hPq
      _ = q ^ (2 * S) := by rw [← pow_add, two_mul]
      _ < q ^ K := Nat.pow_lt_pow_right hq1 (Nat.lt_succ_self _)
  let Ok (off : ℕ) (L : List F) (B : Matrix (Fin n) (Fin p) F) : Prop :=
    5 * K ≤ L.length ∧
    ∃ hb : off + L.length ≤ n * p, ∀ idx : Fin L.length,
      L[idx.val] = (rowMajorList (A * B))[off + idx.val]'(by
        rw [length_rowMajorList]
        omega)
  have hmass : Fintype.card (Fin P.size × Fin (n * p + 1)) * q ^ (n * p) <
      (Finset.univ : Finset (Matrix (Fin n) (Fin p) F)).card * q ^ K := by
    rw [Finset.card_univ, Cslib.Matrix.card_eq_pow, Fintype.card_fin, Fintype.card_fin,
      mul_comm _ (q ^ K)]
    exact Nat.mul_lt_mul_of_pos_right hpair_lt (by positivity)
  obtain ⟨B, _, hB⟩ := exists_notMem_biUnion_of_card_mul_lt Finset.univ hmass
    (fun vo : Fin P.size × Fin (n * p + 1) =>
      Finset.univ.filter fun B =>
        Ok vo.2.val (P.emitFromState (matPairInput A B) (vo.1, false) h) B)
    fun vo => card_emitFromState_bad_univ_of_leaf A P (Ok vo.2.val)
      (fun ρ hdom L => by
        convert card_subcube_ordered_mul_pow_le hA_rk (by decide) ρ hdom vo.2.val L) vo.1
  obtain ⟨hflat, hlen, hsl⟩ :=
    eval_eq_flatten_phaseSlices (h := h) P (matPairInput A B) (by omega) (hT _)
  rw [hspec A B] at hflat
  set slices := (List.range (T / h + 1)).map fun idx =>
    P.emitFromState (matPairInput A B)
      (P.iterState (matPairInput A B) (idx * h) (P.start, false)) h
  have hslice_le := slice_len_le_of_notMem_badVO hflat hsl fun vo hok =>
    hB vo (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok⟩)
  have hphase : n * p ≤ (T / h + 1) * (5 * K - 1) :=
    calc n * p = (rowMajorList (A * B)).length := (length_rowMajorList _).symm
      _ = slices.flatten.length := by rw [hflat]
      _ = (slices.map List.length).sum := List.length_flatten
      _ ≤ slices.length * (5 * K - 1) := by
          simpa [smul_eq_mul] using
            List.sum_le_length_nsmul (slices.map List.length) (5 * K - 1) fun k hk => by
              rcases List.mem_map.mp hk with ⟨L, hL, rfl⟩
              exact hslice_le L hL
      _ = (T / h + 1) * (5 * K - 1) := by rw [hlen]
  have hnp_ge : n ≤ n * p := Nat.le_mul_of_pos_right n hp
  exact scale_phase_tradeoff (a := 1) (b := 9) (d := 8) (e := 9)
    (by omega) (by omega) hphase (by omega) (by omega) (by
      dsimp only [K]
      omega)

/-- **Square `n × n` all-finite-field unlabeled ordered row-major stream lower bound (`C = 144`)**
([Grigoriev1976], [Yesha1984], [Abrahamson1991]): for every `n : ℕ` and finite field `F`, any
`MultiOutputBranchingProgram` emitting `rowMajorList (A * B)` in time `T` obeys
`n ^ 3 ≤ 144 * T * Nat.clog |F| P.size`. -/
theorem matMul_ordered_timeSpace_lower_bound {n T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F F)
    (hT : P.RunsInTime T)
    (hspec : ∀ A B : Matrix (Fin n) (Fin n) F,
      P.eval (matPairInput A B) = rowMajorList (A * B)) :
    n ^ 3 ≤ 144 * T * Nat.clog (Fintype.card F) P.size := by
  simpa [pow_succ] using matMul_ordered_rect_timeSpace_lower_bound (p := n) P hT hspec

end Cslib.BranchingPrograms
