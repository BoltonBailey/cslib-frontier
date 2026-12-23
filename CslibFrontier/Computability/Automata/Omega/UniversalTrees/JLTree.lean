/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.Basic
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Jurdziński–Lazić succinct balanced universal trees

Constructs the Jurdziński–Lazić balanced `(n, h)`-universal tree `jlTree n h` via 3-way median
splitting ([JurdzinskiLazic2017]) and proves its universality, sharp binomial leaf bound
`≤ n * C(⌊log₂ n⌋ + h, h)`, unconditional quasipolynomial bound `≤ n ^ (⌊log₂ h⌋ + 2)` (`h ≥ 1`),
and cubic logarithmic-priority polynomial bound `≤ n ^ 3` (`h ≤ ⌊log₂ n⌋`) under strict `0 ℝ / 0 ℂ`.

## Main definitions

* `Cslib.Automata.Omega.jlTree`: Jurdziński–Lazić succinct balanced `(n, h)`-universal tree via
  3-way median splitting.

## Main results

* `Cslib.Automata.Omega.jlTree_isUniversalTree`: `jlTree n h` is well-trimmed and ordered
  `(n, h)`-universal.
* `Cslib.Automata.Omega.jlTree_leafCount_le_choose`: sharp binomial leaf bound
  `(jlTree n h).leafCount ≤ n * Nat.choose (Nat.log 2 n + h) h` for `1 ≤ n`.
* `Cslib.Automata.Omega.jlTree_leafCount_quasipoly_and_logPoly`: quasipolynomial bound
  `≤ n ^ (⌊log₂ h⌋ + 2)` (`h ≥ 1`) and cubic logarithmic-priority bound `≤ n ^ 3`
  (`h ≤ ⌊log₂ n⌋`).

## References

* [CaludeJainKhoussainovLiStephan2017]
* [JurdzinskiLazic2017]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

/-- Jurdziński–Lazić succinct balanced `(n, h)`-universal tree via 3-way median splitting
([JurdzinskiLazic2017]). -/
@[expose] def jlTree : (n h : ℕ) → OrdTree h
  | _, 0 => .leaf
  | 0, _ + 1 => .node []
  | n + 1, h + 1 =>
    let csL := match jlTree ((n + 1) / 2) (h + 1) with | .node cs => cs
    let csR := match jlTree (n - (n + 1) / 2) (h + 1) with | .node cs => cs
    .node (csL ++ [jlTree (n + 1) h] ++ csR)
termination_by n h => (h, n)

@[local simp]
private theorem jlTree_leafCount_zero_succ (h : ℕ) : (jlTree 0 (h + 1)).leafCount = 0 := by
  rw [jlTree]
  rfl

private theorem jlTree_leafCount_succ (n h : ℕ) :
    (jlTree (n + 1) (h + 1)).leafCount =
      (jlTree ((n + 1) / 2) (h + 1)).leafCount +
      (jlTree (n + 1) h).leafCount +
      (jlTree (n - (n + 1) / 2) (h + 1)).leafCount := by
  rw [jlTree]
  let csL : List (OrdTree h) := jlTree ((n + 1) / 2) (h + 1)
  let csR : List (OrdTree h) := jlTree (n - (n + 1) / 2) (h + 1)
  change ((csL ++ [jlTree (n + 1) h] ++ csR).map OrdTree.leafCount).sum =
    (csL.map OrdTree.leafCount).sum + (jlTree (n + 1) h).leafCount +
    (csR.map OrdTree.leafCount).sum
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

private theorem jlTree_leafCount_pos {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    0 < (jlTree n h).leafCount := by
  induction h with
  | zero =>
    rw [jlTree]
    exact Nat.zero_lt_one
  | succ h ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [jlTree_leafCount_succ]
      omega

private theorem exists_median_split {h : ℕ} (cs : List (OrdTree h)) (t : ℕ)
    (ht : t < (cs.map OrdTree.leafCount).sum) :
    ∃ m : Fin cs.length,
      ((cs.take m.val).map OrdTree.leafCount).sum ≤ t ∧
      t < ((cs.take (m.val + 1)).map OrdTree.leafCount).sum := by
  induction cs generalizing t with
  | nil => simp at ht
  | cons c rest ih =>
    by_cases hc : t < c.leafCount
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, ?_⟩
      simpa only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using hc
    · simp only [List.map_cons, List.sum_cons] at ht
      obtain ⟨m, hm1, hm2⟩ := ih (t - c.leafCount) (by omega)
      refine ⟨⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩, ?_, ?_⟩ <;>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons] <;> omega

private theorem embeds_nil_left {h : ℕ} (ds : List (OrdTree h)) :
    (OrdTree.node []).Embeds (.node ds) :=
  .node Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private theorem embeds_singleton {h : ℕ} {S T : OrdTree h} (he : S.Embeds T) :
    (OrdTree.node [S]).Embeds (.node [T]) :=
  .node id strictMono_id fun i => by
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    simpa only [Fin.getElem_fin, id_eq, hi, List.getElem_cons_zero] using he

private theorem embeds_append {h : ℕ} {cs₁ cs₂ ds₁ ds₂ : List (OrdTree h)}
    (h₁ : (OrdTree.node cs₁).Embeds (.node ds₁))
    (h₂ : (OrdTree.node cs₂).Embeds (.node ds₂)) :
    (OrdTree.node (cs₁ ++ cs₂)).Embeds (.node (ds₁ ++ ds₂)) := by
  cases h₁ with
  | node f₁ hm₁ hs₁ =>
    cases h₂ with
    | node f₂ hm₂ hs₂ =>
      have hcs : (cs₁ ++ cs₂).length = cs₁.length + cs₂.length := List.length_append
      have hds : (ds₁ ++ ds₂).length = ds₁.length + ds₂.length := List.length_append
      have hsub_lt : ∀ i : Fin (cs₁ ++ cs₂).length, ¬ i.val < cs₁.length →
          i.val - cs₁.length < cs₂.length := fun i hi => by
        have := i.isLt
        omega
      let f : Fin (cs₁ ++ cs₂).length → Fin (ds₁ ++ ds₂).length := fun i =>
        if hi : i.val < cs₁.length then
          ⟨(f₁ ⟨i.val, hi⟩).val, Nat.lt_of_lt_of_le (f₁ _).isLt (by omega)⟩
        else
          ⟨ds₁.length + (f₂ ⟨i.val - cs₁.length, hsub_lt i hi⟩).val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (f₂ _).isLt ds₁.length) (by omega)⟩
      refine .node f (fun i j hij => ?_) (fun i => ?_)
      · dsimp only [f]
        split_ifs with hi hj hj
        · exact hm₁ hij
        · exact Nat.lt_of_lt_of_le (f₁ _).isLt (Nat.le_add_right _ _)
        · omega
        · exact Nat.add_lt_add_left (hm₂ (show (⟨i.val - cs₁.length, hsub_lt i hi⟩ : Fin _) <
            ⟨j.val - cs₁.length, hsub_lt j hj⟩ from by
              change i.val - cs₁.length < j.val - cs₁.length
              omega)) ds₁.length
      · dsimp only [f]
        split_ifs with hi
        · simp only [Fin.getElem_fin, List.getElem_append_left hi,
            List.getElem_append_left (f₁ ⟨i.val, hi⟩).isLt]
          exact hs₁ ⟨i.val, hi⟩
        · have hge : cs₁.length ≤ i.val := by omega
          simp only [Fin.getElem_fin, List.getElem_append_right hge,
            List.getElem_append_right (Nat.le_add_right ds₁.length _), Nat.add_sub_cancel_left]
          exact hs₂ ⟨i.val - cs₁.length, hsub_lt i hi⟩

/-- `jlTree n h` is well-trimmed and ordered `(n, h)`-universal for all `n, h : ℕ`
([JurdzinskiLazic2017]). -/
theorem jlTree_isUniversalTree (n h : ℕ) :
    (jlTree n h).WellTrimmed ∧ IsUniversalTree n h (jlTree n h) := by
  fun_induction jlTree n h with
  | case1 n =>
    refine ⟨trivial, fun S _ _ => ?_⟩
    cases S
    exact .leaf
  | case2 h =>
    refine ⟨fun _ h => absurd h List.not_mem_nil, fun S hwt hcnt => ?_⟩
    rw [OrdTree.eq_nil_of_wellTrimmed_leafCount_zero hwt hcnt]
    exact embeds_nil_left []
  | case3 n h csL csR ihL ihR ihM =>
    let mid : OrdTree h := jlTree (n + 1) h
    refine ⟨fun c hc => ?_, fun S hS_wt hS_cnt => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (hcL | rfl) | hcR
      · exact ihL.1 c hcL
      · exact ⟨jlTree_leafCount_pos (Nat.succ_pos n) h, ihM.1⟩
      · exact ihR.1 c hcR
    · let cs : List (OrdTree h) := S
      change (OrdTree.node cs).Embeds (.node (csL ++ [mid] ++ csR))
      by_cases hsum : (cs.map OrdTree.leafCount).sum ≤ (n + 1) / 2
      · simpa only [List.append_nil, List.append_assoc] using
          embeds_append (ihL.2 (.node cs) hS_wt hsum) (embeds_nil_left ([mid] ++ csR))
      · obtain ⟨m, hm1, hm2⟩ := exists_median_split cs ((n + 1) / 2) (not_le.mp hsum)
        have hsuf_cnt : (OrdTree.node (cs.drop (m.val + 1))).leafCount ≤ n - (n + 1) / 2 := by
          have hsum_eq : (cs.map OrdTree.leafCount).sum =
              ((cs.take (m.val + 1)).map OrdTree.leafCount).sum +
              ((cs.drop (m.val + 1)).map OrdTree.leafCount).sum := by
            rw [← List.sum_append, ← List.map_append, List.take_append_drop]
          change ((cs.drop (m.val + 1)).map OrdTree.leafCount).sum ≤ n - (n + 1) / 2
          change (cs.map OrdTree.leafCount).sum ≤ n + 1 at hS_cnt
          omega
        have hmid_cnt : cs[m].leafCount ≤ n + 1 :=
          le_trans (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem m.isLt))) hS_cnt
        have hsplit : cs.take m.val ++ [cs[m]] ++ cs.drop (m.val + 1) = cs := by
          rw [List.append_assoc, List.singleton_append, Fin.getElem_fin,
            List.getElem_cons_drop m.isLt, List.take_append_drop]
        rw [← hsplit]
        exact embeds_append
          (embeds_append
            (ihL.2 (.node (cs.take m.val)) (fun c hc => hS_wt c (List.mem_of_mem_take hc)) hm1)
            (embeds_singleton (ihM.2 cs[m] (hS_wt _ (List.getElem_mem m.isLt)).2 hmid_cnt)))
          (ihR.2 (.node (cs.drop (m.val + 1)))
            (fun c hc => hS_wt c (List.mem_of_mem_drop hc)) hsuf_cnt)

/-- Sharp binomial upper bound on `jlTree n h` (`n ≥ 1, h ≥ 0`) ([JurdzinskiLazic2017]). -/
theorem jlTree_leafCount_le_choose {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    (jlTree n h).leafCount ≤ n * Nat.choose (Nat.log 2 n + h) h := by
  fun_induction jlTree n h with
  | case1 n =>
    simp only [OrdTree.leafCount, Nat.add_zero, Nat.choose_zero_right, mul_one]
    exact hn
  | case2 => omega
  | case3 n h csL csR ihL ihR ihM =>
    let a := (n + 1) / 2
    let b := n - (n + 1) / 2
    have hhalf_le : ∀ (x : ℕ), 2 * x ≤ n + 1 →
        (1 ≤ x → (jlTree x (h + 1)).leafCount ≤ x * Nat.choose (Nat.log 2 x + (h + 1)) (h + 1)) →
        (jlTree x (h + 1)).leafCount ≤
          x * Nat.choose (Nat.log 2 (n + 1) + h) (h + 1) := fun x h2x ihx => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hlog_half : Nat.log 2 x + 1 ≤ Nat.log 2 (n + 1) := by
          rw [show Nat.log 2 x + 1 = Nat.log 2 (2 * x) by
            rw [Nat.mul_comm 2 x, Nat.log_mul_base (by decide) hx0]]
          exact Nat.log_mono_right h2x
        exact le_trans (ihx (by omega))
          (Nat.mul_le_mul_left x (Nat.choose_le_choose (h + 1) (by omega)))
    have hL_le := hhalf_le a (by omega) ihL
    have hR_le := hhalf_le b (by omega) ihR
    have hM_le := ihM (Nat.succ_pos n)
    change ((csL ++ [jlTree (n + 1) h] ++ csR).map OrdTree.leafCount).sum ≤ _
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    calc (csL.map OrdTree.leafCount).sum + (jlTree (n + 1) h).leafCount +
          (csR.map OrdTree.leafCount).sum
        ≤ a * Nat.choose (Nat.log 2 (n + 1) + h) (h + 1) +
          (n + 1) * Nat.choose (Nat.log 2 (n + 1) + h) h +
          b * Nat.choose (Nat.log 2 (n + 1) + h) (h + 1) :=
          Nat.add_le_add (Nat.add_le_add hL_le hM_le) hR_le
      _ = (a + b) * Nat.choose (Nat.log 2 (n + 1) + h) (h + 1) +
          (n + 1) * Nat.choose (Nat.log 2 (n + 1) + h) h := by ring
      _ ≤ (n + 1) * Nat.choose (Nat.log 2 (n + 1) + h) (h + 1) +
          (n + 1) * Nat.choose (Nat.log 2 (n + 1) + h) h :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = (n + 1) * Nat.choose (Nat.log 2 (n + 1) + (h + 1)) (h + 1) := by
          rw [← Nat.add_assoc, Nat.choose_succ_succ]
          ring

/-- Unconditional quasipolynomial bound `|jlTree n h| ≤ n ^ (⌊log₂ h⌋ + 2)` (`h ≥ 1`) paired with
the cubic logarithmic-priority polynomial bound `≤ n ^ 3` when `h ≤ ⌊log₂ n⌋` on `jlTree`
([JurdzinskiLazic2017]; note: [CaludeJainKhoussainovLiStephan2017] established `d = O(log n) ⇒ P`
via play-summary automata rather than `jlTree`; this is a logarithmic-priority polynomial regime,
not a general `f(h) · n ^ O(1)` FPT bound for all `n`). -/
theorem jlTree_leafCount_quasipoly_and_logPoly (n h : ℕ) :
    (1 ≤ h → (jlTree n h).leafCount ≤ n ^ (Nat.log 2 h + 2)) ∧
    (1 ≤ n → h ≤ Nat.log 2 n → (jlTree n h).leafCount ≤ n ^ 3) := by
  constructor
  · intro hh
    cases n with
    | zero =>
      obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := h) (by omega)
      simp
    | succ n =>
      have hpow : Nat.choose (Nat.log 2 (n + 1) + h) h ≤ (n + 1) ^ (Nat.log 2 h + 1) := by
        calc Nat.choose (Nat.log 2 (n + 1) + h) h
            = Nat.choose (h + Nat.log 2 (n + 1)) (Nat.log 2 (n + 1)) := by
                rw [Nat.add_comm, Nat.choose_symm_add]
          _ ≤ (h + 1) ^ (Nat.log 2 (n + 1)) := Nat.choose_add_le_add_one_pow h _
          _ ≤ (2 ^ (Nat.log 2 h + 1)) ^ (Nat.log 2 (n + 1)) :=
                Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) h) _
          _ = (2 ^ (Nat.log 2 (n + 1))) ^ (Nat.log 2 h + 1) := by
                rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          _ ≤ (n + 1) ^ (Nat.log 2 h + 1) :=
                Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
      calc (jlTree (n + 1) h).leafCount
          ≤ (n + 1) * Nat.choose (Nat.log 2 (n + 1) + h) h :=
              jlTree_leafCount_le_choose (Nat.succ_pos n) h
        _ ≤ (n + 1) * (n + 1) ^ (Nat.log 2 h + 1) := Nat.mul_le_mul_left _ hpow
        _ = (n + 1) ^ (Nat.log 2 h + 2) := (pow_succ' _ _).symm
  · intro hn hle
    have h2 : 2 ^ (Nat.log 2 n + h) ≤ n ^ 2 := by
      calc 2 ^ (Nat.log 2 n + h)
          = 2 ^ Nat.log 2 n * 2 ^ h := pow_add 2 _ _
        _ ≤ 2 ^ Nat.log 2 n * 2 ^ Nat.log 2 n :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
        _ ≤ n * n := Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega))
            (Nat.pow_log_le_self 2 (by omega))
        _ = n ^ 2 := (sq n).symm
    calc (jlTree n h).leafCount
        ≤ n * Nat.choose (Nat.log 2 n + h) h := jlTree_leafCount_le_choose hn h
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n (le_trans (Nat.choose_le_two_pow _ _) h2)
      _ = n ^ 3 := by ring

end Cslib.Automata.Omega
