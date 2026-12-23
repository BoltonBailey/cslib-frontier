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
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.RankProperty
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Internal.PhaseCounting
import CslibFrontier.Foundations.Data.Matrix.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Order Labeled, Randomized, and Totally Regular Time–Space Lower Bounds

Proves arbitrary-order labeled `MultiOutputBranchingProgram` time–space lower bounds over every
finite field `F` ([Grigoriev1976], [Yesha1984], [Abrahamson1991]): phase-counting bounds
(`fixedMatMul_labeled_phase_bound_of_success`, `fixedMatMul_labeled_phase_bound`), finite-coin
randomized and deterministic all-field bounds (`C = 96`), and the totally regular sharpening
(`C = 12`, [Valiant1977]).
-/

public section

namespace Cslib.BranchingPrograms

open Finset _root_.Matrix MatrixMultiplicationTimeSpace.Internal
open scoped BigOperators

open scoped Classical in
private theorem card_subcube_labeled_mul_pow_le {n p h c K : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c) (hc : 1 ≤ c)
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h) (L : List ((Fin n × Fin p) × F)) :
    ((subcube ρ).filter fun B =>
        c * K ≤ (L.map Prod.fst).toFinset.card ∧
        ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j).card * (Fintype.card F) ^ K ≤
      (subcube ρ).card := by
  by_cases hsz : c * K ≤ (L.map Prod.fst).toFinset.card
  · refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun B hB => ?_)).trans
      (card_subcube_sound_mul_pow_le hA hc ρ hdom L hsz)
    rcases Finset.mem_filter.mp hB with ⟨hBρ, _, hok⟩
    exact Finset.mem_filter.mpr ⟨hBρ, hok⟩
  · simp [hsz]

/-- Original success-set phase bound for a fixed rank-expanding matrix. A fraction
strictly above `1 / |F|` of right factors must yield the entire labeled product within
the time budget. Both errors and slower executions are allowed on the remaining inputs. -/
theorem fixedMatMul_labeled_phase_bound_of_success {n p h c T : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c)
    (hh : 1 ≤ h)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (good : Finset (Matrix (Fin n) (Fin p) F))
    (hmass : Fintype.card F ^ (n * p) < Fintype.card F * good.card)
    (hT : ∀ B ∈ good, P.evalTime (matPairInput A B) ≤ T)
    (hspec : ∀ B ∈ good, ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n * p ≤ (T / h + 1) * (c * (Nat.clog (Fintype.card F) P.size + 1) - 1) := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hn0 : n = 0 := by
      simpa using (hasSubmatrixRankProperty_iff A h 0).mp hA Finset.univ Finset.univ (by simp)
    simp [hn0]
  set q := Fintype.card F
  set K := Nat.clog q P.size + 1
  have hP_lt : Fintype.card (Fin P.size) * q ^ (n * p) < good.card * q ^ K := by
    rw [Fintype.card_fin]
    calc P.size * q ^ (n * p) ≤ q ^ Nat.clog q P.size * q ^ (n * p) :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog Fintype.one_lt_card _)
      _ < q ^ Nat.clog q P.size * (q * good.card) :=
          Nat.mul_lt_mul_of_pos_left hmass (by positivity)
      _ = good.card * q ^ K := by
          rw [show K = Nat.clog q P.size + 1 from rfl, pow_succ]
          ring
  let Ok (L : List ((Fin n × Fin p) × F)) (B : Matrix (Fin n) (Fin p) F) : Prop :=
    c * K ≤ (L.map Prod.fst).toFinset.card ∧ ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j
  obtain ⟨B, hg, hB⟩ := exists_notMem_biUnion_of_card_mul_lt good hP_lt
    (fun v : Fin P.size =>
      Finset.univ.filter fun B => Ok (P.emitFromState (matPairInput A B) (v, false) h) B)
    (fun v => card_emitFromState_bad_univ_of_leaf A P Ok
      (fun ρ hdom L => card_subcube_labeled_mul_pow_le hA hc ρ hdom L) v)
  obtain ⟨hflat, hlen, hsl⟩ := eval_eq_flatten_phaseSlices P (matPairInput A B) hh (hT B hg)
  set slices := (List.range (T / h + 1)).map fun idx =>
    P.emitFromState (matPairInput A B)
      (P.iterState (matPairInput A B) (idx * h) (P.start, false)) h
  have hcover : (Finset.univ : Finset (Fin n × Fin p)) ⊆
      slices.toFinset.biUnion fun L => (L.map Prod.fst).toFinset := by
    intro ⟨i, j⟩ _
    obtain ⟨L, hL, hpair⟩ := List.mem_flatten.mp (hflat.symm ▸ (hspec B hg i j _).mpr rfl)
    exact Finset.mem_biUnion.mpr ⟨L, List.mem_toFinset.mpr hL,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨((i, j), (A * B) i j), hpair, rfl⟩)⟩
  have hslice_lt : ∀ L ∈ slices, (L.map Prod.fst).toFinset.card ≤ c * K - 1 := by
    intro L hL
    rcases hsl L hL with rfl | ⟨v, rfl⟩
    · simp
    · have : ¬ (c * K ≤
          ((P.emitFromState (matPairInput A B) (v, false) h).map Prod.fst).toFinset.card) :=
        fun hge => hB v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, fun i j val hp =>
          (hspec B hg i j val).mp (hflat ▸ List.mem_flatten.mpr ⟨_, hL, hp⟩)⟩)
      omega
  calc n * p = (Finset.univ : Finset (Fin n × Fin p)).card := by simp
    _ ≤ (slices.toFinset.biUnion fun L => (L.map Prod.fst).toFinset).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ L ∈ slices.toFinset, (L.map Prod.fst).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ slices.toFinset, (c * K - 1) :=
        Finset.sum_le_sum fun L hL => hslice_lt L (List.mem_toFinset.mp hL)
    _ = slices.toFinset.card * (c * K - 1) := by simp
    _ ≤ slices.length * (c * K - 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le slices)
    _ = (T / h + 1) * (c * K - 1) := by rw [hlen]

/-- **Abstract arbitrary-order phase-counting tradeoff**: for any fixed matrix `A` satisfying
`HasSubmatrixRankProperty A h c` (`1 ≤ h`), every labeled `MultiOutputBranchingProgram`
`P` computing `B ↦ A * B` in time `T` satisfies
`n * p ≤ (T / h + 1) * (c * (Nat.clog |F| P.size + 1) - 1)`. -/
theorem fixedMatMul_labeled_phase_bound {n p h c T : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c)
    (hh : 1 ≤ h)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ B : Matrix (Fin n) (Fin p) F, ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n * p ≤ (T / h + 1) * (c * (Nat.clog (Fintype.card F) P.size + 1) - 1) :=
  fixedMatMul_labeled_phase_bound_of_success hA hh P Finset.univ pow_lt_card_mul_univ
    (fun _ _ => hT _) (fun B _ => hspec B)

open scoped Classical in
private theorem exists_coin_good_of_success {n p : ℕ} {F Ω : Type*} [Fintype F] [Nonempty F]
    [Fintype Ω] {coins : Matrix (Fin n) (Fin p) F → Finset Ω}
    (hmass : ∀ B, Fintype.card Ω < Fintype.card F * (coins B).card) :
    ∃ r : Ω, Fintype.card F ^ (n * p) <
      Fintype.card F * (Finset.univ.filter fun B => r ∈ coins B).card := by
  set q := Fintype.card F
  let good (r : Ω) := Finset.univ.filter fun B => r ∈ coins B
  have hsum : ∑ _ : Ω, q ^ (n * p) < ∑ r : Ω, q * (good r).card := by
    have hne : (Finset.univ : Finset (Matrix (Fin n) (Fin p) F)).Nonempty :=
      ⟨fun _ _ => Classical.arbitrary F, Finset.mem_univ _⟩
    have lo := Finset.sum_lt_sum_of_nonempty hne fun B _ => hmass B
    have heq : (∑ r, (good r).card) = ∑ B, (coins B).card := by
      simp only [good, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Cslib.Matrix.card_eq_pow,
      Fintype.card_fin, ← Finset.mul_sum] at lo ⊢
    rw [heq, Nat.mul_comm (Fintype.card Ω)]
    exact lo
  obtain ⟨r, _, hr⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨r, hr⟩

/-- Original finite-coin randomized `T · S = Ω(n² · p)` lower bound for arbitrary-order labeled
`MultiOutputBranchingProgram`s: for all `n, p : ℕ` and every finite field `F` (`q := |F|`), if a
finite family `P : Ω → ...` of branching programs has strictly more than a `1 / q` fraction of coins
on every input `(A, B)` that simultaneously have size at most `M`, finish within `T` steps, and emit
the exact labeled product `A * B`, then `n ^ 2 * p ≤ 96 * T * Nat.clog q M`. Errors, slow runs, and
larger programs are allowed outside each input's successful coin set. -/
theorem matMul_labeled_rect_timeSpace_lower_bound_of_randomized {n p T M : ℕ} {F Ω : Type*}
    [Field F] [Fintype F] [Fintype Ω]
    (P : Ω → MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hsuccess : ∀ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin p) F),
      ∃ coins : Finset Ω, Fintype.card Ω < Fintype.card F * coins.card ∧
        ∀ r ∈ coins, (P r).size ≤ M ∧ (P r).evalTime (matPairInput A B) ≤ T ∧
          ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 2 * p ≤ 96 * T * Nat.clog (Fintype.card F) M := by
  classical
  have extract (A : Matrix (Fin n) (Fin n) F) :
      ∃ (r : Ω) (good : Finset (Matrix (Fin n) (Fin p) F)),
        Fintype.card F ^ (n * p) < Fintype.card F * good.card ∧
        (P r).size ≤ M ∧
        (∀ B ∈ good, (P r).evalTime (matPairInput A B) ≤ T) ∧
        (∀ B ∈ good, ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j) := by
    choose coins hmass hspec using hsuccess A
    obtain ⟨r, hr⟩ := exists_coin_good_of_success hmass
    obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hr))
    exact ⟨r, Finset.univ.filter fun B => r ∈ coins B, hr,
      (hspec B₀ r (Finset.mem_filter.mp hB₀).2).1,
      fun B h => (hspec B r (Finset.mem_filter.mp h).2).2.1,
      fun B h => (hspec B r (Finset.mem_filter.mp h).2).2.2⟩
  refine matMul_rect_reduce (q := Fintype.card F) (Ncut := 64) Fintype.one_lt_card (by decide)
    (fun _ _ => by
      obtain ⟨r, good, hr, hsz, hT, hspec⟩ := extract 1
      have ⟨hT', hP⟩ := time_and_size_ge_of_success (fun k => ⟨k, by simp⟩) (P r) good hr hT
        fun B₁ h1 B₂ h2 heq => Matrix.ext fun i j =>
          (hspec B₂ h2 i j _).mp (heq ▸ (hspec B₁ h1 i j _).mpr rfl)
      exact ⟨hT', hP.trans hsz⟩)
    fun hn64 hp hS1 hT_ge _ => ?_
  obtain ⟨A, hA⟩ := exists_hasSubmatrixRankProperty (F := F) (by omega : 24 ≤ n)
  obtain ⟨r, good, hr, hsz, hT, hspec⟩ := extract A
  have hphase := fixedMatMul_labeled_phase_bound_of_success (T := T) hA (by omega : 1 ≤ n / 8)
    (P r) good hr hT hspec
  have hphaseM : n * p ≤ (T / (n / 8) + 1) * (5 * (Nat.clog (Fintype.card F) M + 1) - 1) :=
    hphase.trans (Nat.mul_le_mul_left _ (by
      have := Nat.clog_mono_right (Fintype.card F) hsz
      omega))
  have hnp_ge : n ≤ n * p := Nat.le_mul_of_pos_right n hp
  exact scale_phase_tradeoff (a := 1) (b := 9) (d := 8) (e := 9)
    (by omega) (by omega) hphaseM (by omega) (by omega) (by omega)

/-- **All-finite-field arbitrary-order labeled `MultiOutputBranchingProgram` lower bound**
(rectangular `n × n` times `n × p`, after [Grigoriev1976], [Yesha1984], [Abrahamson1991]):
for all `n, p : ℕ` and every finite field `F` (including `ZMod 2`), any labeled
`MultiOutputBranchingProgram` computing `A * B` in time `T` obeys
`n ^ 2 * p ≤ 96 * T * Nat.clog |F| P.size`. -/
theorem matMul_labeled_rect_timeSpace_lower_bound {n p T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin p) F) i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 2 * p ≤ 96 * T * Nat.clog (Fintype.card F) P.size :=
  matMul_labeled_rect_timeSpace_lower_bound_of_randomized (Ω := Unit) (fun _ => P) fun A B =>
    ⟨Finset.univ, by simpa using Fintype.one_lt_card (α := F),
      fun _ _ => ⟨le_rfl, hT _, hspec A B⟩⟩

-- Boundary witness: strict `<` in `fixedMatMul_labeled_phase_bound_of_success` is sharp;
-- at equality `|F|^(n*p) = |F| * good.card` (`F = ZMod 2`, `n = 2`, `p = 1`, `h = 1`, `c = 2`,
-- `A = all-ones`), a 1-node sink succeeds on half of `B` while `n * p ≤ c - 1` (`2 ≤ 1`) fails.
private example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ _ => 1
    let P : MultiOutputBranchingProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 1)) (ZMod 2)
        ((Fin 2 × Fin 1) × ZMod 2) :=
      ⟨.node .empty (.sink [((0, 0), 0), ((1, 0), 0)]), 0⟩
    let good : Finset (Matrix (Fin 2) (Fin 1) (ZMod 2)) :=
      Finset.univ.filter fun B => B 0 0 = B 1 0
    HasSubmatrixRankProperty A 1 2 ∧
    Fintype.card (ZMod 2) ^ (2 * 1) = Fintype.card (ZMod 2) * good.card ∧
    (∀ B ∈ good, P.evalTime (matPairInput A B) ≤ 0 ∧
      ∀ i j v, ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) ∧
    ¬ (2 * 1 ≤ (0 / 1 + 1) * (2 * (Nat.clog (Fintype.card (ZMod 2)) P.size + 1) - 1)) := by
  intro A P good
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  refine ⟨?_, ?_, ?_, by
      rw [ZMod.card 2]
      decide⟩
  · rw [hasSubmatrixRankProperty_iff]
    intro E U hU
    by_cases hE : E.card = 0
    · omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hrk : 1 ≤ (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank :=
      calc 1 = (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => k)).rank := by
            rw [Matrix.rank_of_det_ne_zero (by
              simp only [Matrix.det_fin_one, A]
              exact one_ne_zero), Fintype.card_fin]
        _ ≤ _ := Matrix.rank_submatrix_le_of_finite_width
            (A.submatrix (fun i : E => i.val) (fun k : U => k.val))
            (fun _ => ⟨i, hi⟩) (fun _ => ⟨k, hk⟩)
    have hE2 : E.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ E
    omega
  · have hgood : good.card = 2 := by
      rw [← Fintype.card_coe, Fintype.card_congr
        { toFun := fun ⟨B, _⟩ => B 0 0
          invFun := fun c => ⟨fun _ _ => c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          left_inv := fun ⟨B, hB⟩ => Subtype.ext <| Matrix.ext fun i j => by
            have h01 := (Finset.mem_filter.mp hB).2
            fin_cases i <;> fin_cases j <;> simp [h01]
          right_inv := fun _ => rfl }, ZMod.card 2]
    rw [hgood, ZMod.card 2]
    rfl
  · intro B hB
    have h01 : B 0 0 = B 1 0 := (Finset.mem_filter.mp hB).2
    refine ⟨by
      simp only [P, MultiOutputBranchingProgram.evalTime]
      rw [h0, MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink], fun i j v => ?_⟩
    simp only [P, MultiOutputBranchingProgram.eval]
    rw [h0, MultiOutputBranchingProgram.Nodes.eval_node_last_sink]
    have hsum : B 0 0 + B 1 0 = 0 := by
      rw [h01]
      generalize B 1 0 = z
      fin_cases z <;> decide
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, hsum]

-- Boundary witness: strict `<` in `matMul_labeled_rect_timeSpace_lower_bound_of_randomized` is
-- sharp; at equality `|Ω| = |F| * coins.card` (`F = Ω = ZMod 2`, `n = p = 1`, `T = 0`, `M = 1`),
-- constant 1-node sinks achieve probability `1 / 2` while `1^2 * 1 ≤ 96 * 0 * Nat.clog 2 1` fails.
private example :
    let P : ZMod 2 → MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
        ((Fin 1 × Fin 1) × ZMod 2) := fun r =>
      ⟨.node .empty (.sink [((0, 0), r)]), 0⟩
    (∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)),
      ∃ coins : Finset (ZMod 2), Fintype.card (ZMod 2) = Fintype.card (ZMod 2) * coins.card ∧
        ∀ r ∈ coins, (P r).size ≤ 1 ∧ (P r).evalTime (matPairInput A B) ≤ 0 ∧
          ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j) ∧
    ¬ (1 ^ 2 * 1 ≤ 96 * 0 * Nat.clog (Fintype.card (ZMod 2)) 1) := by
  intro P
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  refine ⟨fun A B => ⟨{(A * B) 0 0}, by simp, fun r hr => ?_⟩, by decide⟩
  rcases Finset.mem_singleton.mp hr with rfl
  refine ⟨le_rfl, by
    simp only [P, MultiOutputBranchingProgram.evalTime]
    rw [h0, MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink], fun i j v => ?_⟩
  simp only [P, MultiOutputBranchingProgram.eval]
  rw [h0, MultiOutputBranchingProgram.Nodes.eval_node_last_sink]
  fin_cases i
  fin_cases j
  simp

-- Non-vacuity witness: over `ZMod 2` with `Ω = Fin 3`, a genuine randomized family (two exact
-- 3-node programs and one broken 1-node sink emitting `[]`) satisfies the `2 / 3 > 1 / 2` success
-- hypothesis of `matMul_labeled_rect_timeSpace_lower_bound_of_randomized`.
private example :
    ∃ P : Fin 3 → MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
        ((Fin 1 × Fin 1) × ZMod 2),
      (∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)),
        ∃ coins : Finset (Fin 3), Fintype.card (Fin 3) < Fintype.card (ZMod 2) * coins.card ∧
          ∀ r ∈ coins, (P r).size ≤ 3 ∧ (P r).evalTime (matPairInput A B) ≤ 2 ∧
            ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j) ∧
      (∀ A B, (P 2).eval (matPairInput A B) = []) ∧
      1 ^ 2 * 1 ≤ 96 * 2 * Nat.clog (Fintype.card (ZMod 2)) 3 := by
  let BP := MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
    ((Fin 1 × Fin 1) × ZMod 2)
  let exact1 : BP :=
    ⟨.node (.node (.node .empty (.sink []))
        (.branch (.inr (0, 0)) (fun b => [((0, 0), b)]) fun _ => 0))
      (.branch (.inl (0, 0)) (fun a => if a = 0 then [((0, 0), 0)] else [])
        fun a => if a = 0 then 0 else 1), 2⟩
  let broken : BP := ⟨.node .empty (.sink []), 0⟩
  let P : Fin 3 → BP := fun r => if r = 2 then broken else exact1
  have h0_1 : (0 : Fin 1) = Fin.last 0 := rfl
  have h0_2 : (0 : Fin 2) = (Fin.last 0).castSucc := rfl
  have h1_2 : (1 : Fin 2) = Fin.last 1 := rfl
  have h2_3 : (2 : Fin 3) = Fin.last 2 := rfl
  have hsucc : ∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)),
      ∃ coins : Finset (Fin 3), Fintype.card (Fin 3) < Fintype.card (ZMod 2) * coins.card ∧
        ∀ r ∈ coins, (P r).size ≤ 3 ∧ (P r).evalTime (matPairInput A B) ≤ 2 ∧
          ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j := fun A B => by
    have ha : A 0 0 = 0 ∨ A 0 0 = 1 := by
      generalize A 0 0 = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨{0, 1}, by simp [ZMod.card], fun r hr => ?_⟩
    have hr2 : r ≠ 2 := by fin_cases r <;> simp_all
    simp only [P, hr2, ↓reduceIte]
    refine ⟨le_rfl, ?_, fun i j v => ?_⟩
    · dsimp only [exact1, MultiOutputBranchingProgram.evalTime]
      rw [h2_3, MultiOutputBranchingProgram.Nodes.evalTime_node_last_branch]
      rcases ha with ha0 | ha1
      · simp only [matPairInput_inl, ha0, ↓reduceIte]
        rw [h0_2, MultiOutputBranchingProgram.Nodes.evalTime_node_castSucc,
          MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink]
        omega
      · simp only [matPairInput_inl, ha1, one_ne_zero, ↓reduceIte]
        rw [h1_2, MultiOutputBranchingProgram.Nodes.evalTime_node_last_branch, h0_1,
          MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink]
    · fin_cases i
      fin_cases j
      dsimp only [exact1, MultiOutputBranchingProgram.eval]
      rw [h2_3, MultiOutputBranchingProgram.Nodes.eval_node_last_branch]
      rcases ha with ha0 | ha1
      · simp only [matPairInput_inl, ha0, ↓reduceIte]
        rw [h0_2, MultiOutputBranchingProgram.Nodes.eval_node_castSucc,
          MultiOutputBranchingProgram.Nodes.eval_node_last_sink]
        simp [Matrix.mul_apply, ha0, Prod.ext_iff]
      · simp only [matPairInput_inl, ha1, one_ne_zero, ↓reduceIte]
        rw [h1_2, MultiOutputBranchingProgram.Nodes.eval_node_last_branch, h0_1,
          MultiOutputBranchingProgram.Nodes.eval_node_last_sink]
        simp [Matrix.mul_apply, ha1, Prod.ext_iff]
  exact ⟨P, hsucc, fun A B => by
    change broken.eval (matPairInput A B) = []
    simp only [broken, MultiOutputBranchingProgram.eval]
    rw [h0_1, MultiOutputBranchingProgram.Nodes.eval_node_last_sink],
    matMul_labeled_rect_timeSpace_lower_bound_of_randomized P hsucc⟩

-- Quantitative regime witness: over `ZMod 2` at `n = p = 4096` with schoolbook streaming DAG size
-- `M = 1 + 4096 ^ 3 * (2 + 2 ^ 2)` (matching `exists_schoolbook_matMul_program`), the admitted
-- size floor `n * p + 1 ≤ M` holds and `Nat.clog 2 M = 39` (`96 * 39 = 3744 < 4096`), so the
-- lower bound `4096 ^ 2 * 4096 ≤ 96 * T * Nat.clog 2 M` forces `4096 * 4096 < T` strictly above
-- the `n * p` input-reading floor.
private example :
    let q := Fintype.card (ZMod 2)
    let M := 1 + 4096 ^ 3 * (q + q ^ 2)
    4096 * 4096 + 1 ≤ M ∧
    Nat.clog q M = 39 ∧
    (∀ T : ℕ, 4096 ^ 2 * 4096 ≤ 96 * T * Nat.clog q M → 4096 * 4096 < T) := by
  intro q M
  have hq : q = 2 := ZMod.card 2
  have hclog : Nat.clog q M = 39 := by
    dsimp only [M]
    rw [hq]
    exact le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by norm_num))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num)))
  refine ⟨by
    dsimp only [M]
    rw [hq]
    norm_num, hclog, fun T hT => by
    rw [hclog] at hT
    omega⟩

/-- **Square `n × n` all-finite-field arbitrary-order `T · S = Ω(n³)` lower bound**
([Grigoriev1976], [Yesha1984], [Abrahamson1991]): for every `n : ℕ` and finite field `F`, any
labeled `MultiOutputBranchingProgram` computing `A * B` in time `T` obeys
`n ^ 3 ≤ 96 * T * Nat.clog |F| P.size`. -/
theorem matMul_labeled_timeSpace_lower_bound {n T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F
      ((Fin n × Fin n) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ (A B : Matrix (Fin n) (Fin n) F) i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 3 ≤ 96 * T * Nat.clog (Fintype.card F) P.size := by
  simpa [pow_succ] using matMul_labeled_rect_timeSpace_lower_bound (p := n) P hT hspec

/-- **Totally regular fixed-matrix sharpening (`C = 12`) over any finite field `F`**
([Yesha1984], [Valiant1977]): for any totally regular `n × n` matrix `A` over a finite field `F`
(for example `Matrix.cauchyNat (ZMod q) n` via `Matrix.isTotallyRegular_cauchyNat_zmod` when `q`
is prime and `2 * n ≤ q`), any labeled `MultiOutputBranchingProgram` computing `B ↦ A * B` in
time `T` obeys `n ^ 2 * p ≤ 12 * T * Nat.clog |F| P.size` with no probabilistic matrix selection. -/
theorem fixedMatMul_labeled_timeSpace_lower_bound_of_isTotallyRegular {n p T : ℕ}
    {F : Type*} [Field F] [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    (hA : A.IsTotallyRegular)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ B : Matrix (Fin n) (Fin p) F, ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 2 * p ≤ 12 * T * Nat.clog (Fintype.card F) P.size := by
  refine matMul_rect_reduce (q := Fintype.card F) (Ncut := 12) Fintype.one_lt_card le_rfl
    (fun hn _ => time_and_size_ge_of_success (fun k => ⟨⟨0, hn⟩, hA.apply_ne_zero _ k⟩)
      P Finset.univ pow_lt_card_mul_univ (fun _ _ => hT _) fun B₁ _ B₂ _ heq =>
        Matrix.ext fun i j => (hspec B₂ i j _).mp (heq ▸ (hspec B₁ i j _).mpr rfl))
    fun hn12 hp hS1 hT_ge _ => ?_
  have hphase := fixedMatMul_labeled_phase_bound
    (hasSubmatrixRankProperty_of_isTotallyRegular hA) (by omega) P hT hspec
  have hnp_ge : n ≤ n * p := Nat.le_mul_of_pos_right n hp
  exact scale_phase_tradeoff (a := 6) (b := 13) (d := 2) (e := 3)
    (by omega) (by omega) hphase (by omega) (by omega) (by omega)

end Cslib.BranchingPrograms
