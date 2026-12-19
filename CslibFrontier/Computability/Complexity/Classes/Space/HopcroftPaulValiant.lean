/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Parameters
public import CslibFrontier.Computability.Pebbling.Descending
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverCorrect
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearchCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Pebbling.HopcroftPaulValiant
import
  CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Internal.DescendingEval
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Internal.Evaluator
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverComputable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time-versus-space via Hopcroft–Paul–Valiant pebbling (`DTIME(t) ⊆ DSPACE(t / log₂ t)`)

Native `MultiTapeTM` consumers of the Hopcroft–Paul–Valiant black-pebbling upper bound
[HopcroftPaulValiant1977], connecting `Cslib.Pebbling.HopcroftPaulValiant`,
`Cslib.Pebbling.Descending`, `Cslib.Reachability.Walk` [Savitch1970], and
`Turing.MultiTapePTM.BlockComputation` without time-constructibility or Tree Evaluation
([Williams2025]).

## Submodule layout

* `HopcroftPaulValiant.Parameters`: pebble budget (`hpvPebbleBudget`), dyadic `T^(2/3)` block
  parameters (`hpvBlockWidth`, `hpvHorizon`, `hpvParameters`), `hpvAllowance`, and `t / log₂ t`
  arithmetic bounds.
* `HopcroftPaulValiant.Internal.DescendingEval`: coupled Savitch walk-and-table invariants and
  budget-parameterized descending-DAG evaluator.
* `HopcroftPaulValiant.Internal.Evaluator`: four-phase `QueryMachine` schedule evaluator,
  `enc_structure` encodings, linear-space certificates, and `hpvAllowance` trace bounds.

## Main definitions

* `Cslib.Complexity.hpvPebbleBudget`: pure integer pebble budget for descending DAGs.
* `Cslib.Complexity.hpvBlockWidth`, `Cslib.Complexity.hpvHorizon`,
  `Cslib.Complexity.hpvParameters`: dyadic block width `2 ^ (2 * T.size / 3)` and horizon `⌈T / b⌉`.
* `Cslib.Complexity.hpvEvaluator`: `ScheduleSearch.Evaluator` replaying block intervals along a
  Hopcroft–Paul–Valiant pebbling walk.

## Main results

* `Cslib.Complexity.blackPebblable_descending_hpvPebbleBudget`: every vertex of a descending
  in-degree-`≤ d` DAG is black-pebblable with `hpvPebbleBudget d N` pebbles.
* `Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant`: native
  `ComputableInSpaceWithOutput` evaluation of descending DAGs in Hopcroft–Paul–Valiant space.
* `Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log`: explicit
  `N / (Nat.log2 N + 1)` form of the descending-DAG evaluator space bound.
* `Cslib.Complexity.hpvEvaluator_correct`: `hpvEvaluator` decides every in-range schedule within
  `hpvAllowance`.
* `Cslib.Complexity.hpvDriver_space_le_div_log`: driver workspace is `O(x / (Nat.log2 x + 1))`.
* `Cslib.Complexity.DTIME_subset_DSPACE_div_log_via_pebbling`: pure-pebbling simulation
  `DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1))` whenever `∀ n, n ≤ t n`.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970].
* [R. R. Williams, *Simulating Time With Square-Root Space*][Williams2025].
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.MultiTapePTM.BlockComputation

namespace Cslib.Complexity

open Cslib.Pebbling Cslib.Reachability HopcroftPaulValiant.Internal
open scoped HopcroftPaulValiant.Internal ScheduleSearch RootDecision

attribute [local fun_prop] Descending.budget_lookup

/-! ### Hopcroft–Paul–Valiant bridge and descending-DAG evaluation -/

/-- Bridge from Hopcroft–Paul–Valiant's real-valued bound to `BlackPebblable` at integer budget
`hpvPebbleBudget d N` on descending in-degree-`≤ d` DAGs (`1 ≤ d`, `2 ≤ N`). -/
theorem blackPebblable_descending_hpvPebbleBudget {d N : ℕ} (hd1 : 1 ≤ d) (hN : 2 ≤ N)
    {child : ℕ → Fin d → ℕ} (hchild : ∀ i, 0 < i → ∀ a, child i a < i) (v : Fin N) :
    BlackPebblable (Descending.graph child) (hpvPebbleBudget d N) v := by
  have hG := Descending.wellFounded_graph (N := N) child hchild
  have ⟨hfin, hreal⟩ := blackPebblingPrice_hopcroftPaulValiant hG hd1
    (Descending.ncard_graph_adj_le child) (by simpa only [Fintype.card_fin] using hN) v
  rw [Fintype.card_fin] at hreal
  have hcap : (blackPebblingPrice (Descending.graph child) v).toNat ≤ N :=
    ENat.toNat_le_of_le_natCast
      (by simpa only [Fintype.card_fin] using blackPebblingPrice_le_fintypeCard hG v)
  have hlog_pos : 1 ≤ Nat.log2 N := Nat.log2_mono_le hN
  have hlog_le : (Nat.log2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < N)),
      Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (by omega : N ≠ 0)
  have hlog_rpos : (0 : ℝ) < Nat.log2 N := by exact_mod_cast hlog_pos
  have hdiv_le := div_le_div_of_nonneg_left (a := ((d * (2 * d + 10) * N : ℕ) : ℝ))
    (by exact_mod_cast Nat.zero_le _) hlog_rpos hlog_le
  have hnat_div : (blackPebblingPrice (Descending.graph child) v).toNat ≤
      d * (2 * d + 10) * N / Nat.log2 N :=
    (Nat.le_div_iff_mul_le hlog_pos).mpr (Nat.cast_le (α := ℝ).mp (by
      push_cast at hdiv_le ⊢
      exact (le_div_iff₀ hlog_rpos).mp (hreal.trans hdiv_le)))
  rw [hpvPebbleBudget_eq]
  exact (blackPebblable_blackPebblingPrice hfin).mono (le_min hcap hnat_div)

/-- Generic Hopcroft–Paul–Valiant native evaluation of a descending in-degree-`≤ d` DAG
with source at `0`, gates at positive indices `i < N p`, values of bit-width at most `B p`,
and gate/child workspace bounded by `(encP p).length + ... + Sg p`.

Time complexity is existentially quantified via Savitch's pebbling walk; space is
`O_d(|p| + (N p)² + hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1)`. -/
theorem computableInSpace_eval_descending_of_hopcroftPaulValiant
    {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (hN_in : ComputableInSpaceWithOutput N encP encNat fun p => (encP p).length + Sg p)
    (htarget_in : ComputableInSpaceWithOutput target encP encNat fun p => (encP p).length + Sg p)
    (hchild_in : ∀ a, ComputableInSpaceWithOutput (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpaceWithOutput source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpaceWithOutput
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpaceWithOutput (fun p => value p (target p)) encP encBits
      fun p => (encP p).length + (N p) ^ 2 +
        hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1 :=
  eval_descending_of_blackPebblable N target hN htarget child hchild gates source value hzero hsucc
    B Sg hval_len hN_in htarget_in hchild_in hsource_in hgates_in
    (hpvPebbleBudget d) (hpvPebbleBudget_le d) (hpvPebbleBudget_inSpace d)
    fun p => blackPebblable_descending_hpvPebbleBudget hd1 (hN p) (hchild p) ⟨target p, htarget p⟩

/-- Corollary of `computableInSpace_eval_descending_of_hopcroftPaulValiant` expanding
`hpvPebbleBudget d (N p)` explicitly in terms of `N p / (Nat.log2 (N p) + 1)`. -/
theorem computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log
    {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (hN_in : ComputableInSpaceWithOutput N encP encNat fun p => (encP p).length + Sg p)
    (htarget_in : ComputableInSpaceWithOutput target encP encNat fun p => (encP p).length + Sg p)
    (hchild_in : ∀ a, ComputableInSpaceWithOutput (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpaceWithOutput source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpaceWithOutput
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpaceWithOutput (fun p => value p (target p)) encP encBits
      fun p => (encP p).length + (N p) ^ 2 +
        (N p / (Nat.log2 (N p) + 1)) * (B p + Nat.log2 (N p) + 1) +
        B p + Nat.log2 (N p) + Sg p + 1 := by
  refine (computableInSpace_eval_descending_of_hopcroftPaulValiant hd1 N target hN htarget
    child hchild gates source value hzero hsucc B Sg hval_len hN_in htarget_in hchild_in
    hsource_in hgates_in).weaken ⟨2 * d * (2 * d + 10) + 1, fun p => ?_⟩
  have hb := Nat.mul_le_mul_right (B p + Nat.log2 (N p) + 1) (hpvPebbleBudget_le_mul_div d (N p))
  nlinarith only [hb, Nat.zero_le (d * (2 * d + 10)), Nat.zero_le (N p / (Nat.log2 (N p) + 1)),
    Nat.zero_le (B p + Nat.log2 (N p) + 1)]

/-! ### Native `QueryMachine` HPV evaluator and correctness -/

/-- Hopcroft–Paul–Valiant `ScheduleSearch.Evaluator` replaying block intervals along a Savitch
pebbling walk over checked replay gates on the read-only input. -/
noncomputable def hpvEvaluator {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) : ScheduleSearch.Evaluator where
  State := HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q)
  encState := hpvEvalEnc (k := k) (Q := Q)
  machine := hpvEvalMachine M e
  start := fun a => .inl (hpvStartState a)
  outcome := fun (a, st) =>
    Sum.elim
      (fun st0 => RootDecision.classify k e ⟨a.blockWidth, (st0.mem.tbl.lookup a.horizon).getD []⟩)
      (fun _ => none) st
  machine_query_inSpace := hpvEvalMachine_query_inSpace M e
  machine_next_inSpace := hpvEvalMachine_next_inSpace M e
  machine_halted_inSpace := hpvEvalMachine_halted_inSpace M e
  start_inSpace := by space [hpvStartState]
  outcome_inSpace := by
    have _ := RootDecision.classify_inSpace (k := k) e
    space

/-- `hpvEvaluator` correctly decides every in-range movement schedule for `M` within exact
Hopcroft–Paul–Valiant pebbling space `hpvAllowance k K`. -/
theorem hpvEvaluator_correct {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ∃ K, (hpvEvaluator M e).Correct M (hpvAllowance k K) :=
  ⟨hpvConstK k s Q, fun w b _ q σ hσ =>
    hpvEvalMachine_run M e (fun {_ _} hd1 hN {_} hchild v =>
      blackPebblable_descending_hpvPebbleBudget hd1 hN hchild v) w b q σ hσ⟩

/-! ### Driver space bound and `DTIME(t) ⊆ DSPACE(t / log₂ t)` via pebbling -/

private theorem hpvAllowance_guess_le (k K N g : ℕ) :
    let d := k * 3 + 1
    let c_peb := d * (2 * d + 10)
    hpvAllowance k K N (hpvParameters.blockWidth g) (hpvParameters.horizon g) +
        (hpvParameters.blockWidth g).size + hpvParameters.horizon g ≤
      (K + 1) * (165 * c_peb + 120) * (g / (Nat.log2 g + 1) + 1) +
        (K + 1) * (Nat.log2 N + 1) := by
  intro d c_peb
  set b := hpvBlockWidth g
  set q := hpvHorizon g
  set G := g / (Nat.log2 g + 1) + 1
  have hb_div : b ≤ 3 * G := (hpvBlockWidth_le_div_log2 g).trans (by omega)
  have hq_sq : (q + 1) ^ 2 ≤ 48 * G := (hpvHorizon_add_one_sq_le_div_log2 g).trans (by omega)
  have hq_le : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) (q + 1)
  have hlog_q : Nat.log2 (q + 1) + 1 ≤ q + 1 :=
    (natLog2_add_one_eq_size (Nat.succ_pos q)).symm ▸ Nat.size_le_self _
  have hmix : ((q + 1) / (Nat.log2 (q + 1) + 1)) * b ≤ 9 * G :=
    (hpvHorizon_div_log2_mul_blockWidth_le g).trans (by omega)
  have hdiv_le : ((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1) ≤ (q + 1) ^ 2 :=
    (Nat.div_mul_le_self _ _).trans hq_le
  have hpeb_tot : hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) ≤ 165 * c_peb * G := by
    have h1 :=
      Nat.mul_le_mul_right (b + Nat.log2 (q + 1) + 1) (hpvPebbleBudget_le_mul_div d (q + 1))
    have h2 : ((q + 1) / (Nat.log2 (q + 1) + 1)) * (b + Nat.log2 (q + 1) + 1) ≤ 57 * G := by
      have : ((q + 1) / (Nat.log2 (q + 1) + 1)) * (b + Nat.log2 (q + 1) + 1) =
          ((q + 1) / (Nat.log2 (q + 1) + 1)) * b +
            ((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1) := by ring
      omega
    have h5 : hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) ≤
        2 * c_peb * (((q + 1) / (Nat.log2 (q + 1) + 1)) * (b + Nat.log2 (q + 1) + 1)) +
          c_peb * (b + Nat.log2 (q + 1) + 1) :=
      (by simpa only [c_peb, Nat.mul_assoc] using h1 : _ ≤ _).trans_eq (by ring)
    nlinarith only [h5, h2, hb_div, hq_sq, hq_le, hlog_q, Nat.zero_le c_peb]
  rw [hpvParameters_blockWidth, hpvParameters_horizon, hpvAllowance_eq, Nat.add_assoc]
  have hbq : b.size + q ≤ (K + 1) * (60 * G) :=
    ((Nat.add_le_add_right (Nat.size_le_self b) q).trans (by omega)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  have hinner : (q + 1) ^ 2 + hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) + b +
      Nat.log2 N + 1 ≤ (165 * c_peb + 60) * G + (Nat.log2 N + 1) := by
    nlinarith only [hq_sq, hb_div, hpeb_tot, (Nat.succ_pos _ : 1 ≤ G)]
  nlinarith only [Nat.mul_le_mul (Nat.le_succ K) hinner, hbq]

/-- The complete simulation driver with Hopcroft–Paul–Valiant parameters and pebbling evaluator
uses `O(x / (log₂ x + 1))` work-tape space for any affine time bound `c₁ * x + c₂` and input
length `N ≤ x`. -/
theorem hpvDriver_space_le_div_log (k K c₁ c₂ : ℕ) :
    ∃ C, ∀ N x : ℕ, N ≤ x →
      MultiTapePTM.BlockComputation.Driver.space k (hpvAllowance k K) hpvParameters N
          (c₁ * x + c₂) ≤
        C * (x / (Nat.log2 x + 1)) + C := by
  let c_peb := (k * 3 + 1) * (2 * (k * 3 + 1) + 10)
  let A_coef := 64 * (k + 2) * (K + 1) * (165 * c_peb + 148)
  refine ⟨A_coef * (2 * (c₁ + 1) + 2 * (c₂ + 1) + 4), fun N x hNx => ?_⟩
  let Y := 2 * (c₁ + 1) * (x / (Nat.log2 x + 1)) + (2 * (c₁ + 1) + 2 * (c₂ + 1) + 4)
  have hmax : max (N + 1) (c₁ * x + c₂) ≤ (c₁ + 1) * x + (c₂ + 1) :=
    max_le (by nlinarith only [hNx, Nat.zero_le c₁, Nat.zero_le c₂])
      (by nlinarith only [Nat.zero_le x])
  have hguess_Y (g : ℕ) (hg : g ≤ max (N + 1) (c₁ * x + c₂)) :
      g / (Nat.log2 g + 1) + 1 ≤ Y := by
    have hg1 := div_log2_le_of_le (hg.trans hmax)
    have hg2 := div_log2_affine_le (c₁ + 1) (c₂ + 1) x
    dsimp only [Y]
    linarith only [hg1, hg2]
  have hN_Y : Nat.log2 N + 1 ≤ 8 * Y := by
    dsimp only [Y]
    nlinarith only [natLog2_add_one_le_div_log2 N, div_log2_le_of_le hNx,
      Nat.zero_le c₁, Nat.zero_le c₂, Nat.zero_le (x / (Nat.log2 x + 1))]
  have hN_sz_Y : N.size ≤ 8 * Y :=
    (length_encNat_eq_size N ▸ length_encNat_le_log2 le_rfl).trans hN_Y
  have hmax_Y : (max (N + 1) (c₁ * x + c₂)).size + 1 ≤ 5 * Y := by
    set Mv := max (N + 1) (c₁ * x + c₂)
    rw [← natLog2_add_one_eq_size (lt_of_lt_of_le (Nat.succ_pos N) (le_max_left _ _))]
    linarith only [natLog2_add_one_le_div_log2 Mv, hguess_Y Mv le_rfl,
      (Nat.le_add_left 1 _ : 1 ≤ Y)]
  let X_g := (K + 1) * (165 * c_peb + 128) * Y
  have hdrv := MultiTapePTM.BlockComputation.Driver.space_le_of_le k (hpvAllowance k K)
    hpvParameters N (c₁ * x + c₂) X_g fun g hg => by
      have h1 := hpvAllowance_guess_le k K N g
      have h2 := Nat.mul_le_mul_left ((K + 1) * (165 * c_peb + 120)) (hguess_Y g hg)
      have h3 := Nat.mul_le_mul_left (K + 1) hN_Y
      dsimp only [X_g, c_peb] at h1 h2 ⊢
      linarith only [h1, h2, h3]
  have hY_le : Y ≤ (2 * (c₁ + 1) + 2 * (c₂ + 1) + 4) * (x / (Nat.log2 x + 1) + 1) := by
    dsimp only [Y]
    nlinarith only [Nat.zero_le (x / (Nat.log2 x + 1)), Nat.zero_le c₂]
  have hsum : X_g + N.size + (max (N + 1) (c₁ * x + c₂)).size + 1 ≤
      (K + 1) * (165 * c_peb + 148) * Y := by
    have h20 : 20 * Y ≤ (K + 1) * (20 * Y) := Nat.le_mul_of_pos_left (20 * Y) (Nat.succ_pos K)
    dsimp only [X_g]
    linarith only [hN_sz_Y, hmax_Y, h20]
  have hA : 64 * (k + 2) * ((K + 1) * (165 * c_peb + 148) * Y) = A_coef * Y := by
    dsimp only [A_coef, c_peb]
    ring
  exact hdrv.trans ((Nat.mul_le_mul_left _ hsum).trans
    (hA.le.trans ((Nat.mul_le_mul_left _ hY_le).trans_eq (by ring))))

/-- Hopcroft–Paul–Valiant deterministic time-to-space inclusion via pure descending-DAG black
pebbling: `DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1))` for every function
`t` satisfying `∀ n, n ≤ t n`, without time-constructibility. -/
theorem DTIME_subset_DSPACE_div_log_via_pebbling {α : Type*} (enc : α ↪ List Bool) (t : ℕ → ℕ)
    (ht : ∀ n, n ≤ t n) :
    DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1)) := by
  classical
  rintro A ⟨c₁, c₂, k, Q, hfin, M, hM⟩
  let : Finite Q := hfin
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨K, hE⟩ := hpvEvaluator_correct M (Fintype.equivFin Q)
  obtain ⟨simTime, simFactor, k', Q', hfin', sim, hsim⟩ :=
    Driver.computableInSpace_decision hE hpvParameters
      (⟨Subtype.val, Subtype.val_injective⟩ : Set.range enc ↪ List Bool)
      (fun w => c₁ * t w.val.length + c₂) fun ⟨val, a, ha⟩ => by
        subst ha
        simpa only [Function.Embedding.coeFn_mk, MultiTapeNTM.initCfg] using
          ((hM a).runFrom_of_le le_rfl).1
  obtain ⟨C, hC⟩ := hpvDriver_space_le_div_log k K c₁ c₂
  refine mem_DSPACE_iff.mpr ⟨simFactor * C, simFactor * C, fun a => simTime ⟨enc a, a, rfl⟩,
    k', Q', hfin', sim, fun a => ?_⟩
  obtain ⟨hcomp, htime, hspace⟩ := hsim ⟨enc a, a, rfl⟩
  have hbit : [decide ((M.runFrom (Cfg.init M.q₀ (enc a))
      (c₁ * t (enc a).length + c₂)).output = [true])] = [indicator A a] := by
    rw [show (M.runFrom (Cfg.init M.q₀ (enc a)) (c₁ * t (enc a).length + c₂)).output =
        [indicator A a] from ((hM a).runFrom_of_le le_rfl).2]
    cases indicator A a <;> rfl
  refine ⟨by
    change sim.Computes (enc a) [indicator A a]
    rwa [← hbit], htime, hspace.mono ?_⟩
  have hle := Nat.mul_le_mul_left simFactor (hC (enc a).length (t (enc a).length) (ht _))
  simpa only [Function.Embedding.coeFn_mk, Nat.mul_add, ← Nat.mul_assoc] using hle

end Cslib.Complexity
