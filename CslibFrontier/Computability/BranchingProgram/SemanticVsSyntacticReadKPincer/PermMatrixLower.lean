/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixUpper
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`ℕ` Exponential Read-Once Lower Bounds for Permutation Matrices

Proves the pure-`ℕ` exponential lower bound for `isPermMatrix n` against syntactic read-once
nondeterministic branching programs (`isPermMatrix_readOne_nbp_lower_bound`, after
Krause–Meinel–Waack 1991 and Jukna 1988) and transfers it via the deterministic read-once
collapse to all-input semantic read-once deterministic branching programs
(`isPermMatrix_semanticReadOne_bp_lower_bound`).

## Main results

* `Cslib.BranchingPrograms.permCount_le_pow_mul_factorial`: elementary `ℕ` sparse-permanent upper
  bound (`r ^ t * (b - t)!`) when at least `t` rows have degree `≤ r`.
* `Cslib.BranchingPrograms.isPermMatrix_readOne_nbp_lower_bound`: for all `n ≥ 16`, every syntactic
  read-once `NBP` recognizing `isPermMatrix n` satisfies
  `9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount` and `2 ^ (n / 72) ≤ P.wireCount`.
* `Cslib.BranchingPrograms.isPermMatrix_semanticReadOne_bp_lower_bound`: transfers the same
  exponential lower bound to all-input semantic read-once deterministic `BP`s computing
  `isPermMatrix n` or `!isPermMatrix n`.

## Implementation notes

* Every accepting walk on `permMat π` tests all `n ^ 2` matrix entries (`permMat_full_reachVars`),
  so each permutation `π` crosses a balanced cut edge `e` splitting variables into `Ae` and
  `Be = Aeᶜ` of sizes `⌊n^2 / 2⌋` and `⌈n^2 / 2⌉`.
* Hybrid gluing on `Ae ∪ Be` forces every permutation in the fiber of `e` to factor into a block
  permutation on `SA → TA` inside `Ae` and `SAᶜ → TAᶜ` inside `Be`
  (`permMatrix_fiber_card_le_prod`).
* Balanced splits (`n / 8 ≤ a ≤ n - n / 8`) lose a binomial factor `C(n, a) ≥ 7 ^ (n / 8)`, while
  skewed splits trigger `permCount_le_pow_mul_factorial` on the larger block
  (`nine_pow_le_eight_pow_mul_skew_perm`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Elementary sparse-permanent upper bound -/

/-- Elementary `ℕ` sparse-permanent upper bound (zero `Real`, zero Brégman): for any relation
`adj : Fin b → Fin b → Bool` with at least `t` rows having at most `r` true entries (`t ≤ b`),
at most `r ^ t * (b - t).factorial` permutations `σ : Equiv.Perm (Fin b)` satisfy
`∀ i, adj i (σ i) = true`. -/
theorem permCount_le_pow_mul_factorial {b r t : ℕ} (htb : t ≤ b) (adj : Fin b → Fin b → Bool)
    (hlight : t ≤ #(univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r)) :
    #{σ : Equiv.Perm (Fin b) | ∀ i : Fin b, adj i (σ i) = true} ≤
      r ^ t * (b - t).factorial := by
  classical
  have _ := htb
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hlight
  let Good : Finset (Equiv.Perm (Fin b)) := univ.filter fun σ => ∀ i : Fin b, adj i (σ i) = true
  let restrict (σ : Equiv.Perm (Fin b)) : S → Fin b := fun i => σ i.val
  let Valid : Finset (S → Fin b) := univ.filter fun f => ∀ i : S, adj i.val (f i) = true
  have him_sub : Good.image restrict ⊆ Valid := fun f hf => by
    rcases Finset.mem_image.mp hf with ⟨σ, hσ, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_univ _, fun i => (Finset.mem_filter.mp hσ).2 i.val⟩
  -- Bound the number of valid assignments on the `t` light rows `S` by `r ^ t`.
  have hcard_Valid : #Valid ≤ r ^ t := by
    let eV : {f : S → Fin b // f ∈ Valid} ≃ (∀ i : S, {j : Fin b // adj i.val j = true}) :=
      { toFun := fun f i => ⟨f.val i, (Finset.mem_filter.mp f.property).2 i⟩
        invFun := fun g =>
          ⟨fun i => (g i).val, Finset.mem_filter.mpr ⟨mem_univ _, fun i => (g i).property⟩⟩
        left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
        right_inv := fun _ => funext fun _ => Subtype.ext rfl }
    have heq : #Valid = ∏ i : S, #{j : Fin b | adj i.val j = true} := by
      rw [← Fintype.card_coe, Fintype.card_congr eV, Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
    rw [heq]
    exact (Finset.prod_le_prod fun i _ => (Finset.mem_filter.mp (hSsub i.property)).2).trans
      (by simp [hScard])
  -- Bound each restriction fiber by `(b - t)!` via `σ ↦ σ₀⁻¹ ∘ σ` on `Sᶜ`.
  have hfib_le : ∀ f ∈ Good.image restrict,
      #(Good.filter fun σ => restrict σ = f) ≤ (b - t).factorial := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨σ₀, _, rfl⟩
    let toSubPerm (σ : Equiv.Perm (Fin b)) (hσ : restrict σ = restrict σ₀) :
        Equiv.Perm ↥(Sᶜ : Finset (Fin b)) :=
      { toFun := fun x =>
          ⟨(σ₀.symm * σ) x.val, Finset.mem_compl.mpr fun hmem => by
            have h1 : σ x.val = σ₀ ((σ₀.symm * σ) x.val) := by simp
            have h3 := σ.injective (h1.trans (congrFun hσ ⟨_, hmem⟩).symm)
            exact Finset.mem_compl.mp x.property (h3 ▸ hmem)⟩
        invFun := fun y =>
          ⟨(σ.symm * σ₀) y.val, Finset.mem_compl.mpr fun hmem => by
            have h1 : σ₀ y.val = σ ((σ.symm * σ₀) y.val) := by simp
            have h3 := σ₀.injective (h1.trans (congrFun hσ ⟨_, hmem⟩))
            exact Finset.mem_compl.mp y.property (h3 ▸ hmem)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    let F := Good.filter fun σ => restrict σ = restrict σ₀
    have hinj : Function.Injective (fun σ : F =>
        toSubPerm σ.val (Finset.mem_filter.mp σ.property).2) := fun σ₁ σ₂ heq =>
      Subtype.ext <| Equiv.ext fun i => by
        by_cases hi : i ∈ S
        · exact (congrFun (Finset.mem_filter.mp σ₁.property).2 ⟨i, hi⟩).trans
            (congrFun (Finset.mem_filter.mp σ₂.property).2 ⟨i, hi⟩).symm
        · exact σ₀.symm.injective <|
            congrArg (fun τ : Equiv.Perm ↥(Sᶜ : Finset (Fin b)) =>
              (τ ⟨i, Finset.mem_compl.mpr hi⟩).val) heq
    have hcard_c : Fintype.card ↥(Sᶜ : Finset (Fin b)) = b - t := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hScard]
    calc #F = Fintype.card F := (Fintype.card_coe F).symm
      _ ≤ Fintype.card (Equiv.Perm ↥(Sᶜ : Finset (Fin b))) := Fintype.card_le_of_injective _ hinj
      _ = (b - t).factorial := by rw [Fintype.card_perm, hcard_c]
  -- Sum over restriction fibers.
  calc #Good = ∑ f ∈ Good.image restrict, #(Good.filter fun σ => restrict σ = f) :=
        Finset.card_eq_sum_card_fiberwise fun _ hσ => Finset.mem_image_of_mem restrict hσ
    _ ≤ ∑ _f ∈ Good.image restrict, (b - t).factorial := Finset.sum_le_sum hfib_le
    _ = #(Good.image restrict) * (b - t).factorial := by simp
    _ ≤ #Valid * (b - t).factorial := Nat.mul_le_mul_right _ (Finset.card_le_card him_sub)
    _ ≤ r ^ t * (b - t).factorial := Nat.mul_le_mul_right _ hcard_Valid

/-! ### Permutation-matrix helpers and cut-fiber bounds -/

/-- Filtering `List.finRange n` by equality with `a : Fin n` yields the singleton `[a]`. -/
theorem filter_finRange_eq_singleton {n : ℕ} (a : Fin n) :
    (List.finRange n).filter (fun x => decide (x = a)) = [a] := by
  have hnd : ((List.finRange n).filter (fun x => decide (x = a))).Nodup :=
    (List.nodup_finRange n).filter _
  have hto : ((List.finRange n).filter (fun x => decide (x = a))).toFinset = {a} := by
    ext x
    simp
  have hlen : ((List.finRange n).filter (fun x => decide (x = a))).length = 1 := by
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_singleton]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
  have hab : a = b := by
    simpa [hb] using (List.mem_filter (p := fun x => decide (x = a))).mpr
      ⟨List.mem_finRange a, decide_eq_true rfl⟩
  exact hb.trans (congrArg (· :: []) hab.symm)

private def permMat {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun c =>
    if h : 0 < n then
      decide (π ⟨c.val / n, (Nat.div_lt_iff_lt_mul h).mpr c.isLt⟩ =
        ⟨c.val % n, Nat.mod_lt c.val h⟩)
    else false

private theorem permMat_cell {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMat π (pmCell n i j) = decide (π i = j) := by
  simp [permMat, Nat.zero_lt_of_lt i.isLt, Fin.ext_iff, pmCell_val_div, pmCell_val_mod]

private theorem isPermMatrix_permMat {n : ℕ} (π : Equiv.Perm (Fin n)) :
    isPermMatrix n (permMat π) = true := by
  rw [isPermMatrix, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, beq_iff_eq]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · change ((List.finRange n).countP fun j => permMat π (pmCell n i j)) = 1
    rw [show (fun j : Fin n => permMat π (pmCell n i j)) = fun j => decide (j = π i) from
      funext fun j => by rw [permMat_cell, decide_eq_decide, eq_comm],
      List.countP_eq_length_filter, filter_finRange_eq_singleton]
    rfl
  · change ((List.finRange n).countP fun i => permMat π (pmCell n i j)) = 1
    rw [show (fun i : Fin n => permMat π (pmCell n i j)) = fun i => decide (i = π.symm j) from
      funext fun i => by rw [permMat_cell, decide_eq_decide, ← Equiv.eq_symm_apply],
      List.countP_eq_length_filter, filter_finRange_eq_singleton]
    rfl

private theorem isPermMatrix_iff_finset {n : ℕ} (x : Fin (n * n) → Bool) :
    isPermMatrix n x = true ↔
      (∀ i : Fin n, #{j : Fin n | x (pmCell n i j) = true} = 1) ∧
      (∀ j : Fin n, #{i : Fin n | x (pmCell n i j) = true} = 1) := by
  have hcount : ∀ f : Fin n → Bool, (List.finRange n).countP f = #{j : Fin n | f j = true} :=
    fun f => by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter f)]
      congr 1
      ext j
      simp
  rw [isPermMatrix, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, beq_iff_eq]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · change ((List.finRange n).countP fun j => x (pmCell n i j)) = 1 ↔ _
    rw [hcount]
  · change ((List.finRange n).countP fun i => x (pmCell n i j)) = 1 ↔ _
    rw [hcount]

private theorem isPermMatrix_update_flip_false {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin (n * n)) :
    isPermMatrix n (Function.update (permMat π) c (!(permMat π c))) = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact Fin.elim0 c
  let i : Fin n := ⟨c.val / n, (Nat.div_lt_iff_lt_mul hn).mpr c.isLt⟩
  let j₀ : Fin n := ⟨c.val % n, Nat.mod_lt c.val hn⟩
  have hceq : pmCell n i j₀ = c := Fin.ext (Nat.div_add_mod' c.val n)
  have hrow := ((isPermMatrix_iff_finset _).mp htrue).1 i
  by_cases hp : π i = j₀
  · have hemp : (univ.filter fun j : Fin n =>
        Function.update (permMat π) c (!(permMat π c)) (pmCell n i j) = true) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      by_cases hjj : j = j₀
      · subst hjj
        rw [hceq, Function.update_self, ← hceq, permMat_cell, hp]
        simp
      · have hne : pmCell n i j ≠ c :=
          fun heq => hjj (pmCell_injective n i j i j₀ (heq.trans hceq.symm)).2
        simp [Function.update_of_ne hne, permMat_cell, hp, Ne.symm hjj]
    rw [hemp, Finset.card_empty] at hrow
    omega
  · have htwo : ({j₀, π i} : Finset (Fin n)) ⊆ univ.filter fun j : Fin n =>
        Function.update (permMat π) c (!(permMat π c)) (pmCell n i j) = true := fun j hj => by
      simp only [mem_filter, mem_univ, true_and]
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [hceq, Function.update_self, ← hceq, permMat_cell]
        simp [hp]
      · rw [Finset.mem_singleton.mp hj']
        have hne : pmCell n i (π i) ≠ c :=
          fun heq => hp (pmCell_injective n i (π i) i j₀ (heq.trans hceq.symm)).2
        simp [Function.update_of_ne hne, permMat_cell]
    have := Finset.card_le_card htwo
    rw [Finset.card_pair (Ne.symm hp)] at this
    omega

private theorem exists_cut_edge_of_source_walk {m V : ℕ} {α : Type*} [DecidableEq α]
    (P : NBP (Fin m) α V) (thr : ℕ) {v : Fin V} (π : NBP.Walk P P.sourceNode v) {x : Fin m → α}
    (hact : π.Active x) (hhi : thr < (P.reachVars P.sourceNode v).card) :
    ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P P.sourceNode e.tail)
      (π₂ : NBP.Walk P e.head v),
      π₁.Active x ∧ e.on x = true ∧ π₂.Active x ∧
      (P.reachVars P.sourceNode e.tail).card ≤ thr ∧
      thr < (P.reachVars P.sourceNode e.head).card := by
  have hrec : ∀ {u v : Fin V} (π : NBP.Walk P u v) (π₀ : NBP.Walk P P.sourceNode u),
      π₀.Active x → π.Active x → (P.reachVars P.sourceNode u).card ≤ thr →
      thr < (P.reachVars P.sourceNode v).card →
      ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P P.sourceNode e.tail) (π₂ : NBP.Walk P e.head v),
        π₁.Active x ∧ e.on x = true ∧ π₂.Active x ∧
        (P.reachVars P.sourceNode e.tail).card ≤ thr ∧
        thr < (P.reachVars P.sourceNode e.head).card := by
    intro u v π
    induction π with
    | nil _ =>
      intro _ _ _ h1 h2
      omega
    | @cons u w v e ht hh rest ih =>
      intro π₀ hπ₀ ⟨he_on, hrest_on⟩ h1 h2
      by_cases hw : thr < (P.reachVars P.sourceNode w).card
      · subst ht hh
        exact ⟨e, π₀, rest, hπ₀, he_on, hrest_on, h1, hw⟩
      · exact ih (π₀.append (.cons e ht hh (.nil w)))
          ((NBP.Walk.active_append x π₀ _).mpr ⟨hπ₀, he_on, trivial⟩) hrest_on (by omega) h2
  exact hrec π (.nil P.sourceNode) trivial hact (by simp [NBP.reachVars_self]) hhi

private theorem pow_seven_le_choose_div_eight {n : ℕ} :
    7 ^ (n / 8) ≤ n.choose (n / 8) := by
  set k := n / 8
  have h8k : 8 * k ≤ n := Nat.mul_div_le n 8
  have hfact : ∀ j : ℕ, j ≤ k → 7 ^ j * j.factorial ≤ n.descFactorial j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      rw [Nat.descFactorial_succ, pow_succ, Nat.factorial_succ]
      calc 7 ^ j * 7 * ((j + 1) * j.factorial)
          = (7 * (j + 1)) * (7 ^ j * j.factorial) := by ring
        _ ≤ (n - j) * n.descFactorial j :=
            Nat.mul_le_mul (by omega) (ih (Nat.le_of_succ_le hj))
  have hdesc := hfact k le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  rw [Nat.mul_comm (7 ^ k)] at hdesc
  exact Nat.le_of_mul_le_mul_left hdesc (Nat.factorial_pos k)

private theorem card_perm_filter_le_factorial {k : ℕ} (adj : Fin k → Fin k → Bool) :
    #{σ : Equiv.Perm (Fin k) | ∀ i, adj i (σ i) = true} ≤ k.factorial := by
  calc _ ≤ Fintype.card (Equiv.Perm (Fin k)) := Finset.card_le_univ _
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Skewed-block case of the fiber bound: when a block of size `b > n - n / 8` contains at most
`(n^2 + 1) / 2` allowed cells, at least `b / 10` rows have degree `≤ 4 * b / 5`, forcing the
exponential `9 ^ (n / 12) / 8 ^ (n / 12)` permanent decay via `permCount_le_pow_mul_factorial`. -/
private theorem nine_pow_le_eight_pow_mul_skew_perm {n b : ℕ} (hn : 16 ≤ n) (hb_le : b ≤ n)
    (hb_ge : n - n / 8 < b) (adj : Fin b → Fin b → Bool)
    (hcnt : ∑ i : Fin b, #{j : Fin b | adj i j = true} ≤ (n * n + 1) / 2) :
    9 ^ (n / 12) * #{σ : Equiv.Perm (Fin b) | ∀ i, adj i (σ i) = true} *
      (n - b).factorial ≤ 8 ^ (n / 12) * n.factorial := by
  set r := 4 * b / 5
  set t := b / 10
  have htb : t ≤ b := Nat.div_le_self b 10
  -- Mark-off counting on heavy rows (`deg > r`) guarantees at least `t` light rows (`deg ≤ r`).
  let Heavy : Finset (Fin b) := univ.filter fun i : Fin b => r < #{j : Fin b | adj i j = true}
  have hheavy_mul : (r + 1) * #Heavy ≤ (n * n + 1) / 2 := by
    calc (r + 1) * #Heavy = ∑ _i ∈ Heavy, (r + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Heavy, #{j : Fin b | adj i j = true} :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).right
      _ ≤ ∑ i : Fin b, #{j : Fin b | adj i j = true} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ (n * n + 1) / 2 := hcnt
  have hheavy_le : #Heavy ≤ b - t := by
    by_contra hgt
    have : 10 * (b - t + 1) ≥ 9 * b := by omega
    have : 5 * (r + 1) ≥ 4 * b := by omega
    have : 8 * b ≥ 7 * n + 1 := by omega
    have : 2 * ((n * n + 1) / 2) ≤ n * n + 1 := Nat.mul_div_le (n * n + 1) 2
    have hmul_lt : (n * n + 1) / 2 < (r + 1) * (b - t + 1) := by nlinarith
    have := Nat.mul_le_mul_left (r + 1) (show b - t + 1 ≤ #Heavy by omega)
    omega
  have hlight : t ≤ #(univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r) := by
    rw [show (univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r) = Heavyᶜ by
      ext i
      simp [Heavy], Finset.card_compl, Fintype.card_fin]
    omega
  have hperm := permCount_le_pow_mul_factorial htb adj hlight
  -- Convert `r ^ t * (b - t)!` into `(8 / 9) ^ t * b!` using `9 * r ≤ 8 * (b - j)` for `j < t`.
  have hratio : ∀ j : ℕ, j ≤ t → 9 ^ j * r ^ j * (b - j).factorial ≤ 8 ^ j * b.factorial := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hbj : b - j = (b - (j + 1)) + 1 := by omega
      have hfact_step : (b - j).factorial = (b - j) * (b - (j + 1)).factorial := by
        conv_lhs => rw [hbj, Nat.factorial_succ, ← hbj]
      calc 9 ^ (j + 1) * r ^ (j + 1) * (b - (j + 1)).factorial
          = (9 * r) * (9 ^ j * r ^ j * (b - (j + 1)).factorial) := by ring
        _ ≤ (8 * (b - j)) * (9 ^ j * r ^ j * (b - (j + 1)).factorial) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 8 * (9 ^ j * r ^ j * (b - j).factorial) := by
            rw [hfact_step]
            ring
        _ ≤ 8 * (8 ^ j * b.factorial) := Nat.mul_le_mul_left 8 (ih (Nat.le_of_succ_le hj))
        _ = 8 ^ (j + 1) * b.factorial := by ring
  have ht_ge : n / 12 ≤ t := by omega
  have hmono : 9 ^ (n / 12) * (r ^ t * (b - t).factorial) ≤ 8 ^ (n / 12) * b.factorial := by
    have hpow9 : 8 ^ (t - n / 12) * 9 ^ (n / 12) ≤ 9 ^ t :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 8 ≤ 9) _)).trans_eq
        (by rw [← pow_add, Nat.sub_add_cancel ht_ge])
    have hmul8 : 8 ^ (t - n / 12) * (9 ^ (n / 12) * (r ^ t * (b - t).factorial)) ≤
        8 ^ (t - n / 12) * (8 ^ (n / 12) * b.factorial) :=
      calc 8 ^ (t - n / 12) * (9 ^ (n / 12) * (r ^ t * (b - t).factorial))
          = (8 ^ (t - n / 12) * 9 ^ (n / 12)) * (r ^ t * (b - t).factorial) := by ring
        _ ≤ 9 ^ t * (r ^ t * (b - t).factorial) := Nat.mul_le_mul_right _ hpow9
        _ ≤ 8 ^ t * b.factorial := by simpa [mul_assoc] using hratio t le_rfl
        _ = 8 ^ (t - n / 12) * (8 ^ (n / 12) * b.factorial) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ht_ge]
    exact Nat.le_of_mul_le_mul_left hmul8 (Nat.pow_pos (by decide))
  have hfact_mul : b.factorial * (n - b).factorial ≤ n.factorial := by
    have h1 : 1 ≤ n.choose b := Nat.choose_pos hb_le
    have := Nat.mul_le_mul_right (b.factorial * (n - b).factorial) h1
    rwa [one_mul, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hb_le] at this
  calc 9 ^ (n / 12) * #{σ : Equiv.Perm (Fin b) | ∀ i, adj i (σ i) = true} * (n - b).factorial
      ≤ (9 ^ (n / 12) * (r ^ t * (b - t).factorial)) * (n - b).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hperm)
    _ ≤ (8 ^ (n / 12) * b.factorial) * (n - b).factorial := Nat.mul_le_mul_right _ hmono
    _ = 8 ^ (n / 12) * (b.factorial * (n - b).factorial) := by ring
    _ ≤ 8 ^ (n / 12) * n.factorial := Nat.mul_le_mul_left _ hfact_mul

private theorem nine_pow_le_eight_pow_mul_perm_fiber {n a : ℕ} (hn : 16 ≤ n) (ha : a ≤ n)
    (adjA : Fin a → Fin a → Bool) (adjC : Fin (n - a) → Fin (n - a) → Bool)
    (hcntA : ∑ i : Fin a, #{j : Fin a | adjA i j = true} ≤ (n * n + 1) / 2)
    (hcntC : ∑ i : Fin (n - a), #{j : Fin (n - a) | adjC i j = true} ≤ (n * n + 1) / 2) :
    9 ^ (n / 12) *
      (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
        #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true}) ≤
      8 ^ (n / 12) * n.factorial := by
  by_cases hbal : n / 8 ≤ a ∧ n / 8 ≤ n - a
  · -- Balanced block split: `n.choose a ≥ 7 ^ (n / 8)` supplies the exponential decay directly.
    have hchoose_ge : n.choose (n / 8) ≤ n.choose a := by
      rcases le_or_gt a (n / 2) with hle | hgt
      · exact Cslib.choose_le_choose_of_le_of_le_half hbal.1 hle
      · rw [← Nat.choose_symm ha]
        exact Cslib.choose_le_choose_of_le_of_le_half hbal.2 (by omega)
    have h9le : 9 ^ (n / 12) ≤ 8 ^ (n / 12) * n.choose a :=
      calc 9 ^ (n / 12) ≤ (8 * 7) ^ (n / 12) := Nat.pow_le_pow_left (by decide) _
        _ = 8 ^ (n / 12) * 7 ^ (n / 12) := Nat.mul_pow 8 7 _
        _ ≤ 8 ^ (n / 12) * 7 ^ (n / 8) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 8 ^ (n / 12) * n.choose a :=
            Nat.mul_le_mul_left _ (pow_seven_le_choose_div_eight.trans hchoose_ge)
    calc 9 ^ (n / 12) * (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
            #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true})
        ≤ (8 ^ (n / 12) * n.choose a) * (a.factorial * (n - a).factorial) :=
          Nat.mul_le_mul h9le (Nat.mul_le_mul (card_perm_filter_le_factorial adjA)
            (card_perm_filter_le_factorial adjC))
      _ = 8 ^ (n / 12) * (n.choose a * a.factorial * (n - a).factorial) := by ring
      _ = 8 ^ (n / 12) * n.factorial := by rw [Nat.choose_mul_factorial_mul_factorial ha]
  · -- Skewed block split: apply the sparse-permanent bound to the larger block.
    by_cases ha_lt : a < n / 8
    · rw [← mul_assoc, mul_right_comm]
      exact (Nat.mul_le_mul_left _ (show #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} ≤
          (n - (n - a)).factorial by
        rw [Nat.sub_sub_self ha]
        exact card_perm_filter_le_factorial adjA)).trans
        (nine_pow_le_eight_pow_mul_skew_perm hn (Nat.sub_le n a) (by omega) adjC hcntC)
    · rw [← mul_assoc]
      exact (Nat.mul_le_mul_left _ (card_perm_filter_le_factorial adjC)).trans
        (nine_pow_le_eight_pow_mul_skew_perm hn ha (by omega) adjA hcntA)

private theorem hybrid_cell_mem_iff {n : ℕ} {Ae : Finset (Fin (n * n))}
    (cellOf : Fin n → Fin (n * n)) (x₁ x₂ : Fin n)
    (hcard : #{k : Fin n | (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true} =
      1) :
    cellOf x₁ ∈ Ae ↔ cellOf x₂ ∈ Ae := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · by_contra h2
    have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ univ.filter fun k : Fin n =>
        (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_filter, mem_univ, true_and] at hk ⊢
      rcases hk with rfl | rfl <;> simp [h1, h2]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun (heq : x₁ = x₂) => h2 (heq ▸ h1))] at this
    omega
  · by_contra h1
    have hemp : (univ.filter fun k : Fin n =>
        (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      by_cases hk : cellOf k ∈ Ae
      · simp only [hk, ↓reduceIte, decide_eq_true_eq]
        exact fun heq => h1 (heq ▸ hk)
      · simp only [hk, ↓reduceIte, decide_eq_true_eq]
        exact fun heq => hk (heq ▸ h2)
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- Total number of `true` cells of a sub-block indexed by subsets `S, T ⊆ Fin n` inside a matrix
cell set `E ⊆ Fin (n * n)` is at most `#E`. -/
private theorem sum_card_block_adj_le {n k : ℕ} {S T : Finset (Fin n)}
    (eS : Fin k ≃ S) (eT : Fin k ≃ T) (E : Finset (Fin (n * n))) :
    ∑ u : Fin k, #{v : Fin k | decide (pmCell n (eS u).val (eT v).val ∈ E) = true} ≤ #E := by
  let adj (u v : Fin k) : Bool := decide (pmCell n (eS u).val (eT v).val ∈ E)
  have hsum_eq : (∑ u : Fin k, #{v : Fin k | adj u v = true}) =
      #(univ.filter fun uv : Fin k × Fin k => adj uv.fst uv.snd = true) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.card_filter ..
  rw [hsum_eq]
  have hinj : Set.InjOn (fun uv : Fin k × Fin k => pmCell n (eS uv.fst).val (eT uv.snd).val)
      (univ.filter fun uv : Fin k × Fin k => adj uv.fst uv.snd = true) := fun _ _ _ _ h => by
    have ⟨h1, h2⟩ := pmCell_injective n _ _ _ _ h
    exact Prod.ext (eS.injective (Subtype.ext h1)) (eT.injective (Subtype.ext h2))
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card fun c hc => by
    rcases Finset.mem_image.mp hc with ⟨uv, huv, rfl⟩
    exact of_decide_eq_true (Finset.mem_filter.mp huv).2

/-- Any family of permutations closed under gluing on a balanced matrix partition `Ae ∪ Aeᶜ` against
a reference permutation `π₀` satisfies the `9 ^ (n / 12) / 8 ^ (n / 12)` density bound. -/
private theorem nine_pow_le_eight_pow_mul_hybrid_family {n : ℕ} (hn : 16 ≤ n)
    (F : Finset (Equiv.Perm (Fin n))) (Ae : Finset (Fin (n * n))) (π₀ : Equiv.Perm (Fin n))
    (hAe_card : #Ae = n * n / 2)
    (hhybrid : ∀ π ∈ F,
      isPermMatrix n (fun c => if c ∈ Ae then permMat π c else permMat π₀ c) = true) :
    9 ^ (n / 12) * #F ≤ 8 ^ (n / 12) * n.factorial := by
  classical
  let Be : Finset (Fin (n * n)) := Aeᶜ
  have hBe_card : #Be = (n * n + 1) / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hAe_card]
    omega
  -- Fixed row/col partition from `π₀`: rows whose `π₀`-entry falls in `Ae` vs. `Be`.
  let SA : Finset (Fin n) := univ.filter fun i => pmCell n i (π₀ i) ∈ Ae
  let TA : Finset (Fin n) := SA.image π₀
  have hTA_mem : ∀ j : Fin n, j ∈ TA ↔ pmCell n (π₀.symm j) j ∈ Ae := fun j => by
    simp only [TA, Finset.mem_image, SA, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ by simpa using hi, fun h => ⟨π₀.symm j, by simpa using h, by simp⟩⟩
  have hTA_card : #TA = #SA := Finset.card_image_of_injective SA π₀.injective
  set a := #SA
  have ha_le : a ≤ n := (Finset.card_le_univ SA).trans (by simp)
  -- Every `π ∈ F` respects the block partition (`SA → TA` in `Ae`, `SAᶜ → TAᶜ` in `Be`).
  have hblock : ∀ π ∈ F,
      (∀ i, i ∈ SA ↔ π i ∈ TA) ∧
      (∀ i ∈ SA, pmCell n i (π i) ∈ Ae) ∧
      (∀ i ∈ SAᶜ, pmCell n i (π i) ∈ Be) := by
    intro π hπ
    have hpm := (isPermMatrix_iff_finset _).mp (hhybrid π hπ)
    have hrow_iff : ∀ i : Fin n, pmCell n i (π i) ∈ Ae ↔ i ∈ SA := fun i => by
      have hr : #{j : Fin n | (if pmCell n i j ∈ Ae then decide (j = π i)
          else decide (j = π₀ i)) = true} = 1 := by
        convert hpm.1 i using 2
        ext j
        simp only [mem_filter, mem_univ, true_and]
        split_ifs <;> simp [permMat_cell, eq_comm]
      simpa [SA] using hybrid_cell_mem_iff (pmCell n i) (π i) (π₀ i) hr
    have hcol_iff : ∀ j : Fin n, pmCell n (π.symm j) j ∈ Ae ↔ j ∈ TA := fun j => by
      have hc : #{i : Fin n | (if pmCell n i j ∈ Ae then decide (i = π.symm j)
          else decide (i = π₀.symm j)) = true} = 1 := by
        convert hpm.2 j using 2
        ext i
        simp only [mem_filter, mem_univ, true_and]
        split_ifs <;> simp [permMat_cell, Equiv.eq_symm_apply]
      exact (hybrid_cell_mem_iff (fun i => pmCell n i j) (π.symm j) (π₀.symm j) hc).trans
        (hTA_mem j).symm
    refine ⟨fun i => (hrow_iff i).symm.trans (by simpa using hcol_iff (π i)),
      fun i hi => (hrow_iff i).mpr hi,
      fun i hi => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hi ((hrow_iff i).mp h)⟩
  -- Map `F` injectively into valid block permutations on `Fin a × Fin (n - a)` via `mkBlock`.
  let mkBlock {k : ℕ} {S T : Finset (Fin n)} (eS : Fin k ≃ S) (eT : Fin k ≃ T)
      (π : Equiv.Perm (Fin n)) (hST : ∀ i, i ∈ S ↔ π i ∈ T) : Equiv.Perm (Fin k) :=
    { toFun := fun u => eT.symm ⟨π (eS u).val, (hST _).mp (eS u).property⟩
      invFun := fun v => eS.symm ⟨π.symm (eT v).val, (hST _).mpr (by simp)⟩
      left_inv := fun u => eS.injective (Subtype.ext (by simp))
      right_inv := fun v => eT.injective (Subtype.ext (by simp)) }
  let eSA : Fin a ≃ SA := (Fintype.equivFinOfCardEq (by simp [a])).symm
  let eTA : Fin a ≃ TA := (Fintype.equivFinOfCardEq (by simp [hTA_card, a])).symm
  let eSC : Fin (n - a) ≃ (SAᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])).symm
  let eTC : Fin (n - a) ≃ (TAᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hTA_card])).symm
  let adjA (u v : Fin a) : Bool := decide (pmCell n (eSA u).val (eTA v).val ∈ Ae)
  let adjC (u v : Fin (n - a)) : Bool := decide (pmCell n (eSC u).val (eTC v).val ∈ Be)
  let GoodA := univ.filter fun σ : Equiv.Perm (Fin a) => ∀ u, adjA u (σ u) = true
  let GoodC := univ.filter fun τ : Equiv.Perm (Fin (n - a)) => ∀ u, adjC u (τ u) = true
  have hfib_le_prod : #F ≤ #GoodA * #GoodC := by
    have hinj : Function.Injective (fun π : F =>
        ((⟨mkBlock eSA eTA π.val (hblock π.val π.property).1,
            Finset.mem_filter.mpr ⟨mem_univ _, fun u => by
              simp only [adjA, mkBlock, Equiv.coe_fn_mk, Equiv.apply_symm_apply, decide_eq_true_eq]
              exact (hblock π.val π.property).2.1 _ (eSA u).property⟩⟩ : GoodA),
         (⟨mkBlock eSC eTC π.val (fun i => by
              simp only [Finset.mem_compl, (hblock π.val π.property).1 i]),
            Finset.mem_filter.mpr ⟨mem_univ _, fun u => by
              simp only [adjC, mkBlock, Equiv.coe_fn_mk, Equiv.apply_symm_apply, decide_eq_true_eq]
              exact (hblock π.val π.property).2.2 _ (eSC u).property⟩⟩ : GoodC))) := by
      intro π₁ π₂ heq
      apply Subtype.ext
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ SA
      · simpa [mkBlock] using congrArg (fun p : GoodA × GoodC =>
          (eTA (p.1.val (eSA.symm ⟨i, hi⟩))).val) heq
      · simpa [mkBlock] using congrArg (fun p : GoodA × GoodC =>
          (eTC (p.2.val (eSC.symm ⟨i, Finset.mem_compl.mpr hi⟩))).val) heq
    calc #F = Fintype.card F := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (GoodA × GoodC) := Fintype.card_le_of_injective _ hinj
      _ = #GoodA * #GoodC := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  exact (Nat.mul_le_mul_left _ hfib_le_prod).trans
    (nine_pow_le_eight_pow_mul_perm_fiber hn ha_le adjA adjC
      ((sum_card_block_adj_le eSA eTA Ae).trans (hAe_card ▸ Nat.div_le_div_right (Nat.le_succ _)))
      ((sum_card_block_adj_le eSC eTC Be).trans hBe_card.le))

/-- Every `NBP` recognizing `isPermMatrix n` must test all `n * n` entries on some source-to-target
walk. -/
private theorem permMat_full_reachVars {n V : ℕ} (P : NBP (Fin (n * n)) Bool V)
    (hcomp : ∀ x, P.Accepts x ↔ isPermMatrix n x = true) :
    (P.reachVars P.sourceNode P.targetNode).card = n * n := by
  classical
  obtain ⟨πw, hπw⟩ := (NBP.accepts_iff_exists_active_walk P _).mp
    ((hcomp _).mpr (isPermMatrix_permMat (Equiv.refl (Fin n))))
  have huniv : P.reachVars P.sourceNode P.targetNode = univ :=
    Finset.eq_univ_iff_forall.mpr fun c => by
      by_contra hnot
      have hact_y : πw.Active (Function.update (permMat (Equiv.refl (Fin n))) c
          (!(permMat (Equiv.refl (Fin n)) c))) :=
        NBP.Walk.active_of_eq_on πw (fun d hd =>
          (Function.update_of_ne (fun (heq : d = c) =>
            hnot ((NBP.mem_reachVars P).mpr ⟨πw, heq ▸ hd⟩)) _ _).symm) hπw
      have htrue := (hcomp _).mp ((NBP.accepts_iff_exists_active_walk P _).mpr ⟨πw, hact_y⟩)
      rw [isPermMatrix_update_flip_false] at htrue
      cases htrue
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-! ### Main read-once lower bounds for `isPermMatrix n` -/

/-- **Pure-`ℕ` exponential syntactic read-once `NBP` lower bound for `isPermMatrix n`** (after
Krause, Meinel, and Waack 1991; Jukna 1988): for all `n ≥ 16`, every syntactic read-once `NBP`
recognizing `isPermMatrix n` satisfies `9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount` and
`2 ^ (n / 72) ≤ P.wireCount`. -/
theorem isPermMatrix_readOne_nbp_lower_bound {n V : ℕ} (hn : 16 ≤ n)
    (P : NBP (Fin (n * n)) Bool V) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ isPermMatrix n x = true) :
    9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount ∧ 2 ^ (n / 72) ≤ P.wireCount := by
  classical
  have hreadW := (NBP.isReadK_iff_walks P).mp hread
  have hfull_reach := permMat_full_reachVars P hcomp
  -- Partition permutations by the cut edge `e : NBP.Edge P` where `reachVars` crosses `n^2 / 2`.
  let Fiber (e : NBP.Edge P) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π =>
      (P.reachVars P.sourceNode e.tail).card ≤ n * n / 2 ∧
      n * n / 2 < (P.reachVars P.sourceNode e.head).card ∧
      (∃ π₁ : NBP.Walk P P.sourceNode e.tail, π₁.Active (permMat π)) ∧
      e.on (permMat π) = true ∧
      (∃ π₂ : NBP.Walk P e.head P.targetNode, π₂.Active (permMat π))
  -- Bound each edge fiber by building a balanced variable partition `Ae` disjoint from the suffix.
  have hfib_bound : ∀ e : NBP.Edge P, 9 ^ (n / 12) * #(Fiber e) ≤ 8 ^ (n / 12) * n.factorial := by
    intro e
    by_cases hemp : (Fiber e).Nonempty
    · obtain ⟨π₀, hπ₀⟩ := hemp
      rcases Finset.mem_filter.mp hπ₀ with ⟨_, hlo, hhi, ⟨π₁₀, _⟩, _, ⟨π₂₀, _⟩⟩
      let eSet : Finset (Fin (n * n)) := e.label.elim ∅ fun p => {p.fst}
      have heSet_card : #eSet ≤ 1 := by
        dsimp only [eSet]
        cases e.label <;> simp
      have hdisj_head : Disjoint (P.reachVars P.sourceNode e.head)
          (P.reachVars e.head P.targetNode) := Finset.disjoint_left.mpr fun c hc1 hc2 => by
        obtain ⟨w₁, hw₁⟩ := (NBP.mem_reachVars P).mp hc1
        obtain ⟨w₂, hw₂⟩ := (NBP.mem_reachVars P).mp hc2
        have hcnt := hreadW (w₁.append w₂) c
        rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hcnt
        have := List.count_pos_iff.mpr hw₁
        have := List.count_pos_iff.mpr hw₂
        omega
      have heSet_sub : eSet ⊆ P.reachVars P.sourceNode e.head := fun c hc => by
        cases hlab : e.label with
        | none => simp [eSet, hlab] at hc
        | some p =>
          obtain rfl : c = p.fst := by simpa [eSet, hlab] using hc
          exact (NBP.mem_reachVars P).mpr ⟨π₁₀.append (.cons e rfl rfl (.nil e.head)), by
            simp [NBP.Walk.tests_append, NBP.Walk.tests, hlab]⟩
      have hdisj_tail_eSet : Disjoint (P.reachVars P.sourceNode e.tail) eSet :=
        Finset.disjoint_left.mpr fun c hc1 hc2 => by
          obtain ⟨w₁, hw₁⟩ := (NBP.mem_reachVars P).mp hc1
          cases hlab : e.label with
          | none => simp [eSet, hlab] at hc2
          | some p =>
            obtain rfl : c = p.fst := by simpa [eSet, hlab] using hc2
            have hcnt := hreadW (w₁.append (.cons e rfl rfl π₂₀)) p.fst
            rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hcnt
            have := List.count_pos_iff.mpr hw₁
            have := List.count_pos_iff.mpr (show p.fst ∈ (NBP.Walk.cons e rfl rfl π₂₀).tests.map
              Prod.fst by simp [NBP.Walk.tests, hlab])
            omega
      have htail_sub_compl : P.reachVars P.sourceNode e.tail ⊆
          (P.reachVars e.head P.targetNode ∪ eSet)ᶜ :=
        Finset.subset_compl_iff_disjoint_right.mpr <| Finset.disjoint_union_right.mpr
          ⟨hdisj_head.mono_left (NBP.reachVars_subset_of_hasWalk_right P
            ⟨.cons e rfl rfl (.nil e.head)⟩), hdisj_tail_eSet⟩
      have hcompl_ge : n * n / 2 ≤ #(P.reachVars e.head P.targetNode ∪ eSet)ᶜ := by
        have hsum := Finset.card_union_of_disjoint hdisj_head
        have hle : #(P.reachVars P.sourceNode e.head ∪ P.reachVars e.head P.targetNode) ≤ n * n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        rw [Finset.card_compl, Fintype.card_fin,
          Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left heSet_sub hdisj_head).symm]
        omega
      obtain ⟨Ae, htail_sub_Ae, hAe_sub_compl, hAe_card⟩ :=
        Finset.exists_subsuperset_card_eq htail_sub_compl hlo hcompl_ge
      -- Gluing `permMat π` on `Ae` with `permMat π₀` on `Aeᶜ` yields an accepted hybrid input.
      refine nine_pow_le_eight_pow_mul_hybrid_family hn (Fiber e) Ae π₀ hAe_card fun π hπ => ?_
      rcases Finset.mem_filter.mp hπ with ⟨_, _, _, ⟨π₁, hπ₁⟩, _, _⟩
      rcases Finset.mem_filter.mp hπ₀ with ⟨_, _, _, _, he₀, ⟨π₂, hπ₂⟩⟩
      let h : Fin (n * n) → Bool := fun c => if c ∈ Ae then permMat π c else permMat π₀ c
      have h1 : π₁.Active h := NBP.Walk.active_of_eq_on π₁ (fun c hc => by
        simp [h, htail_sub_Ae ((NBP.mem_reachVars P).mpr ⟨π₁, hc⟩)]) hπ₁
      have he_on : e.on h = true := by
        cases hlab : e.wire.label with
        | none => simp [NBP.Edge.on, NBP.Wire.on, hlab]
        | some p =>
          have hp_notAe : p.fst ∉ Ae := Finset.disjoint_right.mp
            (disjoint_compl_left.mono hAe_sub_compl Finset.subset_union_right)
            (by simp [eSet, NBP.Edge.label, hlab])
          simpa [NBP.Edge.on, NBP.Wire.on, hlab, h, hp_notAe] using he₀
      have h2 : π₂.Active h := NBP.Walk.active_of_eq_on π₂ (fun c hc => by
        simp [h, Finset.disjoint_right.mp
          (disjoint_compl_left.mono hAe_sub_compl Finset.subset_union_left)
          ((NBP.mem_reachVars P).mpr ⟨π₂, hc⟩)]) hπ₂
      exact (hcomp h).mp ((NBP.accepts_iff_exists_active_walk P h).mpr
        ⟨π₁.append (.cons e rfl rfl π₂),
          (NBP.Walk.active_append h π₁ (.cons e rfl rfl π₂)).mpr ⟨h1, he_on, h2⟩⟩)
    · rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp), mul_zero]
      exact Nat.zero_le _
  -- Sum over all cut edges and convert `(9 / 8) ^ (n / 12)` into `2 ^ (n / 72)`.
  have htotal : n.factorial ≤ ∑ e : NBP.Edge P, #(Fiber e) :=
    calc n.factorial = #(univ : Finset (Equiv.Perm (Fin n))) := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ ≤ #(univ.biUnion Fiber) := Finset.card_le_card fun π _ => by
          obtain ⟨πw, hπw⟩ := (NBP.accepts_iff_exists_active_walk P _).mp
            ((hcomp _).mpr (isPermMatrix_permMat π))
          obtain ⟨e, π₁, π₂, h1, he, h2, hlo, hhi'⟩ :=
            exists_cut_edge_of_source_walk P (n * n / 2) πw hπw (by
              rw [hfull_reach]
              have : 2 ≤ n * n := by nlinarith
              omega)
          exact Finset.mem_biUnion.mpr ⟨e, mem_univ e,
            Finset.mem_filter.mpr ⟨mem_univ π, hlo, hhi', ⟨π₁, h1⟩, he, ⟨π₂, h2⟩⟩⟩
      _ ≤ ∑ e : NBP.Edge P, #(Fiber e) := Finset.card_biUnion_le
  have h9mul : 9 ^ (n / 12) * n.factorial ≤ (8 ^ (n / 12) * P.wireCount) * n.factorial :=
    calc 9 ^ (n / 12) * n.factorial
        ≤ ∑ e : NBP.Edge P, 9 ^ (n / 12) * #(Fiber e) := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left _ htotal
      _ ≤ ∑ _e : NBP.Edge P, (8 ^ (n / 12) * n.factorial) :=
          Finset.sum_le_sum fun e _ => hfib_bound e
      _ = (8 ^ (n / 12) * P.wireCount) * n.factorial := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, NBP.card_edge]
          ring
  have h9 : 9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount :=
    Nat.le_of_mul_le_mul_right h9mul (Nat.factorial_pos n)
  refine ⟨h9, Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 8) (n := n / 12))⟩
  have h6q : 6 * (n / 72) ≤ n / 12 := by omega
  calc 8 ^ (n / 12) * 2 ^ (n / 72)
      = 8 ^ (n / 12 - 6 * (n / 72)) * (8 ^ 6 * 2) ^ (n / 72) := by
        rw [Nat.mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h6q]
    _ ≤ 9 ^ (n / 12 - 6 * (n / 72)) * (9 ^ 6) ^ (n / 72) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
          (Nat.pow_le_pow_left (by decide : 8 ^ 6 * 2 ≤ 9 ^ 6) _)
    _ = 9 ^ (n / 12) := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h6q]
    _ ≤ 8 ^ (n / 12) * P.wireCount := h9

/-- **Semantic read-once deterministic `BP` lower bound for `isPermMatrix n`**: combining
`isSemanticReadK_one_iff_isReadK_one` with `isPermMatrix_readOne_nbp_lower_bound` transfers the
identical exponential bound to every all-input semantic read-once deterministic program (and its
negation, by `isSemanticReadK_compl_iff`). -/
theorem isPermMatrix_semanticReadOne_bp_lower_bound {n : ℕ} (hn : 16 ≤ n) (b : Bool)
    (P : BranchingProgram (Fin (n * n)) Bool) (hsem : P.IsSemanticReadK 1)
    (hcomp : ∀ x, P.eval x = (isPermMatrix n x == b)) :
    9 ^ (n / 12) ≤ 8 ^ (n / 12) * (3 * P.size + 1) ∧ 2 ^ (n / 72) ≤ 3 * P.size + 1 := by
  let Q : BranchingProgram (Fin (n * n)) Bool := if b then P else P.compl
  have hQ_read : Q.IsReadK 1 := (BranchingProgram.isSemanticReadK_one_iff_isReadK_one Q).mp
    (by cases b <;> simpa [Q] using hsem)
  have hQ_sz : Q.size = P.size := by cases b <;> rfl
  have hQ_eval : ∀ x, Q.eval x = isPermMatrix n x := fun x => by
    cases b <;> simp only [Q, Bool.false_eq_true, ↓reduceIte, BranchingProgram.eval_compl,
      hcomp x] <;> cases isPermMatrix n x <;> rfl
  obtain ⟨h9, h2⟩ := isPermMatrix_readOne_nbp_lower_bound hn Q.toNBP hQ_read.toNBP
    fun x => by rw [BranchingProgram.accepts_toNBP_iff, hQ_eval]
  have hw : Q.toNBP.wireCount ≤ 3 * P.size + 1 := by
    simpa only [Fintype.card_bool, hQ_sz] using BranchingProgram.wireCount_toNBP_le_card_add_one Q
  exact ⟨h9.trans (Nat.mul_le_mul_left _ hw), h2.trans hw⟩

end Cslib.BranchingPrograms
