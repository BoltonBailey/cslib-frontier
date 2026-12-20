/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.GeneralEscape

/-!
# Graph reachability, escape certification, and inductive counting on `ptmTreeSub`

Provides the pure combinatorial matrix-reachability equivalences shared by the parameterized
catalytic space simulations of Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025],
arXiv:2504.08444v1, §1.3 & §3.1, Theorems 3, 4, and 6):

1. **Matrix-power reachability & shortest-path pumping**:
   - `matPow_pos_zero`, `matPow_pos_succ`, `matPow_pos_add`: characterization of `0 < (C ^ r) u v`.
   - `exists_matPow_pos_lt_of_pos`: every walk in a `K`-vertex graph compresses to length `< K`.
2. **Escape certification & accepting self-loops on `ptmTreeSub`**:
   - `matPow_rowSum_le`: row sums of `C ^ m` are bounded by `2 ^ m` when `C` has row sums `≤ 2`.
   - `stayCount_eq_full_iff_no_escape_lt`, `stayCount_eq_full_iff_no_escape`: for any `K × K`
     matrix with row sums `≤ 2`, `((C ^ m) *ᵥ 1) iStart = 2 ^ m` holds iff every vertex reachable
     from `iStart` in `< K` steps has row sum `2`.
   - `ptmTreeSub_diag_of_accept`, `ptmTreeSub_accept_pos_iff_exists_reach`: every accepting vertex
     of `ptmTreeSub` has a weight-2 self-loop, so `0 < ((C ^ m) *ᵥ e) iStart` (for `K ≤ m`) holds
     iff some accepting vertex is reachable from `iStart` in `< K` steps.
3. **Immerman–Szelepcsényi inductive reachability sets (`reachFinset`)**:
   - `mem_reachFinset_iff`, `mem_reachFinset_succ_iff`, `mem_reachFinset_of_ge_iff`, and exact
     characterization of full stay count and rejection in terms of `reachFinset C (K - 1) iStart`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorems 3, 4, and 6, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Matrix-power reachability and shortest-path pumping -/

/-- Zero-step reachability in a natural-valued adjacency matrix `C`. -/
private theorem matPow_pos_zero {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (u v : Fin K) :
    0 < (C ^ 0) u v ↔ u = v := by
  by_cases h : u = v
  · subst h; simp
  · simp [h]

/-- One-step decomposition of positive entries in `C ^ (r + 1)`. -/
private theorem matPow_pos_succ {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (r : ℕ) (u v : Fin K) :
    0 < (C ^ (r + 1)) u v ↔ ∃ w : Fin K, 0 < (C ^ r) u w ∧ 0 < C w v := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, Nat.pos_of_mul_pos_right hw, Nat.pos_of_mul_pos_left hw⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, Nat.mul_pos h1 h2⟩

/-- Splitting positive entries of `C ^ (r₁ + r₂)` at an intermediate vertex `w`. -/
private theorem matPow_pos_add {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (r₁ r₂ : ℕ) (u v : Fin K) :
    0 < (C ^ (r₁ + r₂)) u v ↔ ∃ w : Fin K, 0 < (C ^ r₁) u w ∧ 0 < (C ^ r₂) w v := by
  rw [pow_add, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, Nat.pos_of_mul_pos_right hw, Nat.pos_of_mul_pos_left hw⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, Nat.mul_pos h1 h2⟩

/-- If `v` has a positive self-loop in `C`, reachability in `r` steps implies reachability in any
`m ≥ r` steps. -/
private theorem matPow_pos_of_selfLoop {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) {u v : Fin K}
    (hloop : 0 < C v v) {r m : ℕ} (hrm : r ≤ m) (hpos : 0 < (C ^ r) u v) :
    0 < (C ^ m) u v := by
  have hself : ∀ d : ℕ, 0 < (C ^ d) v v := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => exact (matPow_pos_succ C d v v).mpr ⟨v, ih, hloop⟩
  rw [show m = r + (m - r) by omega]
  exact (matPow_pos_add C r (m - r) u v).mpr ⟨v, hpos, hself (m - r)⟩

/-- Extract a vertex walk of length `r` witnessing `0 < (C ^ r) u v`. -/
private theorem exists_walk_of_matPow_pos {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) :
    ∀ (r : ℕ) (u v : Fin K), 0 < (C ^ r) u v →
      ∃ f : Fin (r + 1) → Fin K, f ⟨0, Nat.succ_pos r⟩ = u ∧ f ⟨r, Nat.lt_succ_self r⟩ = v ∧
        ∀ i : Fin r, 0 < C (f i.castSucc) (f i.succ)
  | 0, u, v, h => by
    have huv : u = v := (matPow_pos_zero C u v).mp h
    subst huv
    exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | r + 1, u, v, h => by
    obtain ⟨w, h1, h2'⟩ := (matPow_pos_succ C r u v).mp h
    obtain ⟨f, hf0, hfr, hstep⟩ := exists_walk_of_matPow_pos C r u w h1
    refine ⟨fun i => if h : i.val ≤ r then f ⟨i.val, by omega⟩ else v, ?_, ?_, fun i => ?_⟩
    · simp only [Nat.zero_le, ↓reduceDIte]; exact hf0
    · simp only [show ¬(r + 1 ≤ r) by omega, ↓reduceDIte]
    · by_cases hi : i.val < r
      · have h1 : i.castSucc.val ≤ r := by simp; omega
        have h2 : i.succ.val ≤ r := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        simpa using hstep ⟨i.val, hi⟩
      · have h1 : i.castSucc.val ≤ r := by simp; omega
        have h2 : ¬(i.succ.val ≤ r) := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have heq : (⟨i.castSucc.val, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hfr]
        exact h2'

/-- Reassemble `0 < (C ^ d) (f a) (f b)` from a walk segment `f` with `a + d = b`. -/
private theorem matPow_pos_of_walk_seg {K r : ℕ} (C : Matrix (Fin K) (Fin K) ℕ)
    (f : Fin (r + 1) → Fin K) (hstep : ∀ i : Fin r, 0 < C (f i.castSucc) (f i.succ)) :
    ∀ (d a : ℕ) (ha : a + d ≤ r),
      0 < (C ^ d) (f ⟨a, by omega⟩) (f ⟨a + d, by omega⟩)
  | 0, a, _ => by simp
  | d + 1, a, ha => by
    have ih := matPow_pos_of_walk_seg C f hstep d a (by omega)
    have hlast := hstep ⟨a + d, by omega⟩
    exact (matPow_pos_succ C d _ _).mpr ⟨f ⟨a + d, by omega⟩, ih, hlast⟩

/-- **Shortest-path pumping**: if `v` is reachable from `u` in `C` in any number of steps, then `v`
is reachable from `u` in strictly fewer than `K` steps. -/
private theorem exists_matPow_pos_lt_of_pos {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) {u v : Fin K}
    {r : ℕ} (h : 0 < (C ^ r) u v) : ∃ r' < K, 0 < (C ^ r') u v := by
  classical
  let P : ℕ → Prop := fun m => 0 < (C ^ m) u v
  have hex : ∃ m, P m := ⟨r, h⟩
  set r₀ := Nat.find hex with hr₀_def
  have hr₀ : 0 < (C ^ r₀) u v := Nat.find_spec hex
  by_contra hnone
  push Not at hnone
  have hK : K ≤ r₀ := by
    by_contra hlt
    exact Nat.not_lt.mpr (hnone r₀ (not_le.mp hlt)) hr₀
  obtain ⟨f, hf0, hfr, hstep⟩ := exists_walk_of_matPow_pos C r₀ u v hr₀
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (r₀ + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hshort : ∀ (a b : Fin (r₀ + 1)), a.val < b.val → f a = f b → False := by
    intro a b hab hfab
    have h1 := matPow_pos_of_walk_seg C f hstep a.val 0 (by omega)
    have h2 := matPow_pos_of_walk_seg C f hstep (r₀ - b.val) b.val (by omega)
    have h1' : 0 < (C ^ a.val) u (f a) := by
      simpa only [Nat.zero_add, hf0, Fin.eta] using h1
    have h2' : 0 < (C ^ (r₀ - b.val)) (f b) v := by
      have hfin : (⟨b.val + (r₀ - b.val), by omega⟩ : Fin (r₀ + 1)) = ⟨r₀, Nat.lt_succ_self r₀⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin, hfr] at h2
      simpa only [Fin.eta] using h2
    have hcomb : 0 < (C ^ (a.val + (r₀ - b.val))) u v :=
      (matPow_pos_add C a.val (r₀ - b.val) u v).mpr ⟨f a, h1', hfab ▸ h2'⟩
    have hbLe : b.val ≤ r₀ := Nat.lt_succ_iff.mp b.isLt
    have hlt' : a.val + (r₀ - b.val) < Nat.find hex := by rw [← hr₀_def]; omega
    exact Nat.find_min hex hlt' hcomb
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hshort i j hlt hfeq
  · exact hshort j i hgt hfeq.symm

/-! ### Row-sum no-escape equivalence and accepting self-loops -/

/-- If every row of `C` sums to at most `2`, then every row of `C ^ m` sums to at most `2 ^ m`. -/
theorem matPow_rowSum_le {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) :
    ∀ m (u : Fin K), (C ^ m *ᵥ fun _ => 1) u ≤ 2 ^ m
  | 0, u => by simp
  | m + 1, u => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    calc (C *ᵥ (C ^ m *ᵥ fun _ => 1)) u
        = ∑ v : Fin K, C u v * (C ^ m *ᵥ fun _ => 1) v := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ v : Fin K, C u v * 2 ^ m :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (matPow_rowSum_le hrow m v)
      _ = (∑ v : Fin K, C u v) * 2 ^ m := (Finset.sum_mul ..).symm
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_right _ (hrow u)

/-- For any `K × K` matrix with row sums `≤ 2`, `((C ^ m) *ᵥ 1) iStart = 2 ^ m` holds iff every
vertex reachable from `iStart` in strictly fewer than `m` steps has row sum `2`. -/
private theorem stayCount_eq_full_iff_no_escape_lt {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (iStart : Fin K) (m : ℕ) :
    ((C ^ m) *ᵥ fun _ => 1) iStart = 2 ^ m ↔
      ∀ u : Fin K, (∃ r < m, 0 < (C ^ r) iStart u) → ∑ v : Fin K, C u v = 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    have hmul : (C ^ m *ᵥ (C *ᵥ fun _ => 1)) iStart =
        ∑ x : Fin K, (C ^ m) iStart x * (∑ v : Fin K, C x v) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul]
    constructor
    · intro hfull u ⟨r, hr, hpos⟩
      have hsum_le : ∑ x : Fin K, (C ^ m) iStart x * (∑ v : Fin K, C x v) ≤
          ((C ^ m) *ᵥ fun _ => 1) iStart * 2 := by
        calc ∑ x : Fin K, (C ^ m) iStart x * (∑ v : Fin K, C x v)
            ≤ ∑ x : Fin K, (C ^ m) iStart x * 2 :=
              Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hrow x)
          _ = ((C ^ m) *ᵥ fun _ => 1) iStart * 2 := by
              simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
      have hm_eq : ((C ^ m) *ᵥ fun _ => 1) iStart = 2 ^ m := by
        have h1 := matPow_rowSum_le hrow m iStart
        rw [pow_succ] at hfull
        omega
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | hrEq
      · exact ih.mp hm_eq u ⟨r, hlt, hpos⟩
      · subst hrEq
        by_contra hne
        have hstrict : ∑ x : Fin K, (C ^ r) iStart x * (∑ v : Fin K, C x v) <
            ∑ x : Fin K, (C ^ r) iStart x * 2 :=
          Finset.sum_lt_sum (fun x _ => Nat.mul_le_mul_left _ (hrow x))
            ⟨u, Finset.mem_univ u, Nat.mul_lt_mul_of_pos_left
              (lt_of_le_of_ne (hrow u) hne) hpos⟩
        have hrhs : ∑ x : Fin K, (C ^ r) iStart x * 2 = 2 ^ r * 2 := by
          simp [← Finset.sum_mul, ← hm_eq, Matrix.mulVec, dotProduct]
        rw [hrhs, ← pow_succ] at hstrict
        omega
    · intro hall
      have hm_eq : ((C ^ m) *ᵥ fun _ => 1) iStart = 2 ^ m :=
        ih.mpr fun u ⟨r, hr, hp⟩ => hall u ⟨r, Nat.lt_succ_of_lt hr, hp⟩
      have hterm : ∀ x : Fin K, (C ^ m) iStart x * (∑ v : Fin K, C x v) =
          (C ^ m) iStart x * 2 := by
        intro x
        rcases Nat.eq_zero_or_pos ((C ^ m) iStart x) with h0 | hp
        · simp [h0]
        · rw [hall x ⟨m, Nat.lt_succ_self m, hp⟩]
      simp_rw [hterm, ← Finset.sum_mul]
      have hsum : ∑ x : Fin K, (C ^ m) iStart x = 2 ^ m := by
        simpa [Matrix.mulVec, dotProduct] using hm_eq
      rw [hsum, pow_succ]

/-- For `K ≤ m` and any `K × K` matrix with row sums `≤ 2`, full `m`-step stay count is equivalent
to every vertex reachable from `iStart` in `< K` steps having row sum `2`. -/
theorem stayCount_eq_full_iff_no_escape {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (iStart : Fin K) {m : ℕ} (hm : K ≤ m) :
    ((C ^ m) *ᵥ fun _ => 1) iStart = 2 ^ m ↔
      ∀ u : Fin K, (∃ r < K, 0 < (C ^ r) iStart u) → ∑ v : Fin K, C u v = 2 := by
  rw [stayCount_eq_full_iff_no_escape_lt C hrow iStart m]
  constructor
  · intro h u ⟨r, hr, hp⟩
    exact h u ⟨r, lt_of_lt_of_le hr hm, hp⟩
  · intro h u ⟨r, _, hp⟩
    exact h u (exists_matPow_pos_lt_of_pos C hp)

/-- Every accepting vertex `u` in `ptmTreeSub` (when `|treeFinset τFn| < K`) has a weight-2
self-loop (`C u u = 2`). -/
private theorem ptmTreeSub_diag_of_accept {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (τFn : Fin c → Bool) {K : ℕ}
    (hsmall : ((ptmForest M eS w s' c).treeFinset τFn).card < K) {u : Fin K}
    (hacc : 0 < ptmTreeAcceptVec M eS w s' c τFn K u) :
    ptmTreeSub M eS w s' c τFn K u u = 2 := by
  classical
  set F := ptmForest M eS w s' c
  have hsmall' : (F.treeFinset τFn).card < K := hsmall
  dsimp only [ptmTreeAcceptVec, ptmTreeMatrix] at hacc
  simp only [Matrix.of_apply, Fin.val_castSucc, Fin.val_last, u.isLt, ↓reduceIte,
    lt_irrefl] at hacc
  cases hrv : rankVertex F τFn u.val with
  | none => rw [hrv] at hacc; simp at hacc
  | some x =>
    rw [hrv] at hacc
    dsimp only at hacc
    cases hx1 : x.1 with
    | none => rw [hx1] at hacc; simp at hacc
    | some wCode =>
      rw [hx1] at hacc
      have hst0 : wState (Fintype.card State) wCode.val = 0 := by
        by_contra hne
        simp [hne] at hacc
      have huCard : u.val < (F.treeFinset τFn).card := by
        by_contra hge
        simp [rankVertex, hge] at hrv
      have hch := Classical.choose_spec (F.existsUnique_tourStep_of_rank τFn huCard).exists
      have hxEq : (F.tourNext^[Classical.choose (F.existsUnique_tourStep_of_rank τFn huCard).exists]
          ((none, τFn), true)).1 = x := by
        simp only [rankVertex, huCard, ↓reduceDIte, Option.some.injEq] at hrv
        exact hrv
      have hbr : boundedRank F K x = some u.val :=
        boundedRank_eq_some_of_mem F hch.1 (by omega)
          (Prod.ext hxEq hch.2.1) hch.2.2
      have hhit (bit : Bool) : ptmStepHitsRank M eS w s' c K bit x u.val = true := by
        unfold ptmStepHitsRank
        rw [hx1]
        dsimp only
        have hsc : ptmStepCode M eS w.length s' c (pow3Window s') false bit wCode.val
            (Turing.inputAt w (wInPos (Fintype.card State) w.length wCode.val))
            ((F.catCell wCode).map x.2) = some (some wCode.val, false) := by
          unfold ptmStepCode
          simp only [hst0, ↓reduceIte, Bool.false_eq_true]
        rw [hsc]
        dsimp only
        rw [dite_eq_left wCode.isLt]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        have hpair : (some wCode, x.2) = x := Prod.ext hx1.symm rfl
        rw [hpair, hbr]
      dsimp only [ptmTreeSub, ptmTreeMatrix]
      simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, ↓reduceIte]
      change (match rankVertex F τFn u.val with
        | none => 0
        | some x => (ptmStepHitsRank M eS w s' c K false x u.val).toNat +
            (ptmStepHitsRank M eS w s' c K true x u.val).toNat) = 2
      rw [hrv]
      dsimp only
      rw [hhit false, hhit true]
      rfl

/-- Reachability characterization of `0 < (C ^ m *ᵥ e) iStart` for `ptmTreeSub` whenever
`|treeFinset τFn| < K` and `K ≤ m`. -/
theorem ptmTreeSub_accept_pos_iff_exists_reach {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (τFn : Fin c → Bool) {K m : ℕ}
    (hsmall : ((ptmForest M eS w s' c).treeFinset τFn).card < K) (hm : K ≤ m) (iStart : Fin K) :
    let C := ptmTreeSub M eS w s' c τFn K
    let e := ptmTreeAcceptVec M eS w s' c τFn K
    0 < ((C ^ m) *ᵥ e) iStart ↔ ∃ u : Fin K, (∃ r < K, 0 < (C ^ r) iStart u) ∧ 0 < e u := by
  intro C e
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, exists_matPow_pos_lt_of_pos C (Nat.pos_of_mul_pos_right hu),
      Nat.pos_of_mul_pos_left hu⟩
  · rintro ⟨u, ⟨r, hr, hpos⟩, hacc⟩
    have hdiag : C u u = 2 := ptmTreeSub_diag_of_accept M eS w s' c τFn hsmall hacc
    exact ⟨u, Nat.mul_pos (matPow_pos_of_selfLoop C (by omega) (by omega) hpos) hacc⟩

/-- Every vertex reachable from `iStart` in `ptmTreeSub` has row sum `2` at `s' = s`. -/
private theorem rowSum_eq_two_of_valid {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS w s c).treeFinset
      (encodeCatTape c (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS w s c).tourNext^[tStart]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w τ) (cleanInWindow_init M.toNTM w τ s)
        (hval.1 []).2, true))
    (hcntStart : (ptmForest M eS w s c).enterCount
        ((none, encodeCatTape c (catalyticTape τ)), true) tStart = iStart.val) :
    let C := ptmTreeSub M eS w s c (encodeCatTape c (catalyticTape τ)) K
    ∀ r (u : Fin K), 0 < (C ^ r) iStart u → ∑ v : Fin K, C u v = 2 := by
  intro C r u hu
  have hfull : ∀ m, (C ^ m *ᵥ fun _ => 1) iStart = 2 ^ m := fun m =>
    stayCount_full_of_valid M eS hval hsmall htStart heqStart hcntStart
  have hrow_le : ∀ x : Fin K, ∑ v : Fin K, C x v ≤ 2 :=
    ptmTreeSub_rowSum_le_two M eS w s c (encodeCatTape c (catalyticTape τ)) K
  have h1 := hfull (r + 1)
  have h0 := hfull r
  rw [pow_succ, ← Matrix.mulVec_mulVec] at h1
  have heq : ∑ x : Fin K, (C ^ r) iStart x * (∑ v : Fin K, C x v) =
      ∑ x : Fin K, (C ^ r) iStart x * 2 := by
    have hl : (C ^ r *ᵥ (C *ᵥ fun _ => 1)) iStart =
        ∑ x : Fin K, (C ^ r) iStart x * (∑ v : Fin K, C x v) := by
      simp [Matrix.mulVec, dotProduct]
    have hr : (C ^ r *ᵥ fun _ => 1) iStart * 2 = ∑ x : Fin K, (C ^ r) iStart x * 2 := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [← hl, h1, pow_succ, ← h0, hr]
  by_contra hne
  have hlt : ∑ v : Fin K, C u v < 2 := lt_of_le_of_ne (hrow_le u) hne
  have hstrict : ∑ x : Fin K, (C ^ r) iStart x * (∑ v : Fin K, C x v) <
      ∑ x : Fin K, (C ^ r) iStart x * 2 :=
    Finset.sum_lt_sum (fun x _ => Nat.mul_le_mul_left _ (hrow_le x))
      ⟨u, Finset.mem_univ u, Nat.mul_lt_mul_of_pos_left hlt hu⟩
  omega

/-! ### Immerman–Szelepcsényi inductive reachability sets -/

/-- Set of vertices reachable from `iStart` in at most `t` steps in `C`. -/
@[expose] noncomputable def reachFinset {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ)
    (iStart : Fin K) (t : ℕ) : Finset (Fin K) :=
  open scoped Classical in
  Finset.univ.filter fun u => ∃ r ≤ t, 0 < (C ^ r) iStart u

/-- Membership specification for `reachFinset`. -/
@[simp, scoped grind =]
theorem mem_reachFinset_iff {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (iStart : Fin K)
    (t : ℕ) (u : Fin K) :
    u ∈ reachFinset C iStart t ↔ ∃ r ≤ t, 0 < (C ^ r) iStart u := by
  classical
  simp [reachFinset]

/-- At `t = 0`, `reachFinset` is the singleton `{iStart}`. -/
@[simp]
theorem reachFinset_zero {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (iStart : Fin K) :
    reachFinset C iStart 0 = {iStart} := by
  ext u
  simp only [mem_reachFinset_iff, Nat.le_zero, exists_eq_left, matPow_pos_zero,
    Finset.mem_singleton]
  exact eq_comm

/-- Inductive one-step characterization of `reachFinset C iStart (t + 1)`: `v` is reachable in
`≤ t + 1` steps iff either `v ∈ reachFinset C iStart t` or some `u ∈ reachFinset C iStart t` has
`0 < C u v`. -/
theorem mem_reachFinset_succ_iff {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (iStart : Fin K)
    (t : ℕ) (v : Fin K) :
    v ∈ reachFinset C iStart (t + 1) ↔
      ∃ u ∈ reachFinset C iStart t, u = v ∨ 0 < C u v := by
  simp only [mem_reachFinset_iff]
  constructor
  · rintro ⟨r, hr, hp⟩
    cases r with
    | zero =>
      exact ⟨v, ⟨0, Nat.zero_le t, hp⟩, Or.inl rfl⟩
    | succ r =>
      obtain ⟨u, h1, h2⟩ := (matPow_pos_succ C r iStart v).mp hp
      exact ⟨u, ⟨r, by omega, h1⟩, Or.inr h2⟩
  · rintro ⟨u, ⟨r, hr, h1⟩, rfl | h2⟩
    · exact ⟨r, by omega, h1⟩
    · exact ⟨r + 1, by omega, (matPow_pos_succ C r iStart v).mpr ⟨u, h1, h2⟩⟩

/-- For `K ≤ t + 1` (e.g. `t = K - 1` when `0 < K`, or `t = K`), `reachFinset C iStart t` equals
the full reachable set. -/
theorem mem_reachFinset_of_ge_iff {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (iStart : Fin K)
    {t : ℕ} (ht : K ≤ t + 1) (u : Fin K) :
    u ∈ reachFinset C iStart t ↔ ∃ r < K, 0 < (C ^ r) iStart u := by
  rw [mem_reachFinset_iff]
  constructor
  · rintro ⟨r, _, hp⟩
    exact exists_matPow_pos_lt_of_pos C hp
  · rintro ⟨r, hr, hp⟩
    exact ⟨r, by omega, hp⟩

/-- If `s' = s` and `σ = encodeCatTape c (catalyticTape τ)`, then every vertex in
`reachFinset (ptmTreeSub M eS w s' c σ K) iStart t` has row sum `2`. -/
theorem rowSum_eq_two_of_valid_reach {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s' s c T K t : ℕ} {σ : Fin c → Bool}
    (hsEq : s' = s) (hσ : encodeCatTape c (catalyticTape τ) = σ)
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s' c).treeFinset σ).card < K) {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS w s' c).treeFinset σ).card)
    (heqStart : (ptmForest M eS w s' c).tourNext^[tStart] ((none, σ), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w τ)
        (cleanInWindow_init M.toNTM w τ s') (hval.1 []).2, true))
    (hcntStart : (ptmForest M eS w s' c).enterCount ((none, σ), true) tStart = iStart.val)
    {u : Fin K} (hu : u ∈ reachFinset (ptmTreeSub M eS w s' c σ K) iStart t) :
    ∑ v : Fin K, ptmTreeSub M eS w s' c σ K u v = 2 := by
  subst hsEq; subst hσ
  obtain ⟨r, _, hpos⟩ := (mem_reachFinset_iff _ iStart t u).mp hu
  exact rowSum_eq_two_of_valid M eS hval hsmall htStart heqStart hcntStart r u hpos

end Cslib.Complexity.CatalyticStep
