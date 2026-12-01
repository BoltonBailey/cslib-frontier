/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Scan
import Mathlib.Tactic.Ring

/-!
# Gathering

The gathering passes of a move at level `j` of the Hennie–Stearns machine: the other side of the
moving track up to zone `j`, with the center (`runFrom_gatherD`), and then its own side
(`runFrom_gatherS`), each onto a list on work tape `1`.
-/

public section

namespace Turing.MultiTapeTM.HennieStearns

variable {k : ℕ} {Symbol State : Type} {input : List (HSym k Symbol)}
  (tm : MultiTapeTM k Symbol State) (q : State) (mv : Fin k → SignType) (i : Fin k)
  (p : Fin (input.length + 2)) (out : List (HSym k Symbol))

/-- What the gathering of side `s` (with the center if `withCenter`) collects from cell `n`. -/
private def gathered (Z : Fin k → ZTrack Symbol) (s : Side) (withCenter : Bool) (n : ℕ) :
    List (Option Symbol) :=
  if n = 0 then (if withCenter then [(Z i).center] else []) else
    ((Z i).zone s (lvl n))[off n]?.toList

/-- Both gatherings collect the zones up to `j`. -/
private lemma flatMap_gathered (Z : Fin k → ZTrack Symbol) {J : ℕ} (hV : (Z i).Valid J) (s : Side)
    (w : Bool) (j : ℕ) :
    (List.range (zs (j + 1))).flatMap (gathered i Z s w) =
      (if w then [(Z i).center] else []) ++ (List.range (j + 1)).flatMap ((Z i).zone s) := by
  have := flatMap_cells (l := (Z i).zone s) (c := if w then [(Z i).center] else []) j
    fun j' _ => by rcases hV.length s j' with h | h | h <;> rw [h] <;> simp [pow_succ]
  rw [← this]
  rfl

variable {tm q mv i p out}

/-- A step of a gathering pass on a zone cell before the end of the pass. -/
lemma gather_no_stop (Z : Fin k → ZTrack Symbol) {j : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (hnE : n < zs (j + 1)) :
    (decide (zs j < n) && (zoneCell Z (some j) n).start) = false := by
  simp only [zoneCell, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  by_contra h
  simp only [not_or, not_not, not_le] at h
  obtain ⟨h₁, h₂⟩ := h
  have hl := zs_lvl_le hn
  simp only [off] at h₂
  have : j < lvl n := by
    by_contra h'
    have := zs_mono (show lvl n ≤ j by omega)
    omega
  have := zs_mono (show j + 1 ≤ lvl n by omega)
  omega

lemma trig_zoneCell (Z : Fin k → ZTrack Symbol) {j : ℕ} (n : ℕ) (hn : 1 ≤ n) :
    (zoneCell Z (some j) n).trig = decide (n = zs j) := by
  simp only [zoneCell, Option.some.injEq, decide_eq_decide]
  constructor
  · rintro ⟨rfl, h⟩
    have := zs_lvl_le hn
    simp only [off] at h
    omega
  · rintro rfl
    exact ⟨(lvl_zs j).symm, off_zs j⟩

variable (tm q mv i p out) in
/-- Stopping a pass at the end of zone `j` (cell `zs (j + 1)`). -/
lemma step_end_pass (ph : Phase) (nx : Next) (Z : Fin k → ZTrack Symbol) {J j : ℕ}
    (tg : Option ℕ) (B : ℤ → Option (HSym k Symbol)) (pB : ℤ)
    (hstop : ∀ a : Option (ACell k Symbol),
      (∀ c, a = some c → c.center = false ∧ c.start = true) →
      opTr q mv i ph a (readB (B pB)) = act none (-1) none 0 (some (.op q mv i (.back nx)))) :
    (hennieStearns tm).step (C q mv i p out ph (encA Z J tg) B (zs (j + 1)) pB) =
      C q mv i p out (.back nx) (encA Z J tg) B (zs (j + 1) - 1) pB := by
  rw [step_op, readA_encA_nat]
  have h : opTr q mv i ph (aCell Z J tg (zs (j + 1))) (readB (B pB)) =
      act none (-1) none 0 (some (.op q mv i (.back nx))) := by
    apply hstop
    intro c hc
    rcases Nat.lt_or_ge (j + 1) J with hJ | hJ
    · rw [aCell_of_lt (one_le_zs _) (by rw [lvl_zs]; exact hJ)] at hc
      cases hc
      exact ⟨rfl, by simp [zoneCell, off_zs]⟩
    · rw [aCell_of_le (one_le_zs _) (by rw [lvl_zs]; exact hJ)] at hc
      cases hc
  rw [h, act_apply]
  simp only [Option.elim_none]
  congr 1; simp

variable (tm q mv i p out) in
private lemma step_gather_zone (Z : Fin k → ZTrack Symbol) {J j t : ℕ} (hj : j < J)
    (ht0 : 1 ≤ t) (ht : t < zs (j + 1)) (ph : Bool → Phase) (side : Side) (w : Bool)
    (B : List (Option Symbol) → ℤ → Option (HSym k Symbol))
    (hnone : ∀ c : ACell k Symbol, c.center = false → (decide (zs j < t) && c.start) = false →
      c.part side i = none →
      opTr q mv i (ph (decide (zs j < t))) (some c)
        (readB (B ((List.range t).flatMap (gathered i Z side w))
          (((List.range t).flatMap (gathered i Z side w)).length + 1))) =
      act none 1 none 0 (some (.op q mv i (ph (decide (zs j < t) || c.trig)))))
    (hsome : ∀ (c : ACell k Symbol) (v : Option Symbol), c.center = false →
      (decide (zs j < t) && c.start) = false → c.part side i = some v →
      ∃ b', opTr q mv i (ph (decide (zs j < t))) (some c)
        (readB (B ((List.range t).flatMap (gathered i Z side w))
          (((List.range t).flatMap (gathered i Z side w)).length + 1))) =
        act none 1 (some b') 1 (some (.op q mv i (ph (decide (zs j < t) || c.trig)))) ∧
      Function.update (B ((List.range t).flatMap (gathered i Z side w)))
        (((List.range t).flatMap (gathered i Z side w)).length + 1) b' =
      B (((List.range t).flatMap (gathered i Z side w)) ++ [v])) :
    (hennieStearns tm).step (C q mv i p out (ph (decide (zs j < t))) (encA Z J (some j))
        (B ((List.range t).flatMap (gathered i Z side w))) t
        (((List.range t).flatMap (gathered i Z side w)).length + 1)) =
      C q mv i p out (ph (decide (zs j < t + 1))) (encA Z J (some j))
        (B ((List.range (t + 1)).flatMap (gathered i Z side w))) (t + 1)
        (((List.range (t + 1)).flatMap (gathered i Z side w)).length + 1) := by
  let L : ℕ → List (Option Symbol) := fun u => (List.range u).flatMap (gathered i Z side w)
  have hL : L (t + 1) = L t ++ gathered i Z side w t := by
    simp [L, List.range_succ, List.flatMap_append]
  have hl : lvl t < J := by have := lvl_lt_of_lt_zs ht0 ht; omega
  have hns := gather_no_stop Z t ht0 ht
  have htr := trig_zoneCell (j := j) Z t ht0
  rw [step_op, readA_encA_nat, aCell_of_lt ht0 hl]
  rcases hv : ((Z i).zone side (lvl t))[off t]? with _ | v
  · rw [hnone _ rfl hns (by rw [part_zoneCell, hv]), htr, decide_lt_or_eq, act_apply]
    have hstep : L (t + 1) = L t := by rw [hL]; simp [gathered, show t ≠ 0 by omega, hv]
    simp only [Option.elim_none]
    rw [show (List.range (t + 1)).flatMap (gathered i Z side w) = L t from hstep]
    congr 1
  · obtain ⟨b', hop, hupd⟩ := hsome _ v rfl hns (by rw [part_zoneCell, hv])
    rw [hop, htr, decide_lt_or_eq, act_apply]
    have hstep : L (t + 1) = L t ++ [v] := by rw [hL]; simp [gathered, show t ≠ 0 by omega, hv]
    simp only [Option.elim_none, Option.elim_some]
    rw [hupd, show (List.range (t + 1)).flatMap (gathered i Z side w) = L t ++ [v] from hstep]
    congr 1; simp [L]

variable (tm q mv i p out) in
/-- **Gathering the other side.** From the center, the machine collects the center and the
symbols of the other side of track `i` up to zone `j` onto work tape `1`, and stops at the end of
zone `j`. -/
lemma runFrom_gatherD (Z : Fin k → ZTrack Symbol) {J j : ℕ} (hV : (Z i).Valid J) (hj : j < J) :
    (hennieStearns tm).runFrom
        (C q mv i p out (.gatherD false) (encA Z J (some j)) (encB [] []) 0 1) (zs (j + 1) + 1) =
      C q mv i p out (.back .gatherS) (encA Z J (some j))
        (encB [] ((Z i).center :: (List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i).other)))
        (zs (j + 1) - 1)
        (((Z i).center :: (List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i).other)).length +
          1) := by
  set o := (srcSide mv i).other
  let Dl : ℕ → List (Option Symbol) := fun t => (List.range t).flatMap (gathered i Z o true)
  have hrun := runFrom_of_step tm (G := fun t => C q mv i p out
    (.gatherD (decide (zs j < t))) (encA Z J (some j)) (encB [] (Dl t)) t ((Dl t).length + 1))
    (W := zs (j + 1)) fun t ht => by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [step_op, readA_encA_nat, readB_encB_pos _ _ (by omega),
          show (((Dl 0).length : ℤ) + 1).toNat = (Dl 0).length + 1 by omega]
        simp only [aCell_zero, opTr, centerCell_center, ↓reduceIte, act_apply, Option.elim_none,
          Option.elim_some]
        have hc : (centerCell Z).r i = some (Z i).center := rfl
        rw [hc]
        have := encB_update_d (k := k) [] (Dl 0) (Z i).center
        simp only [Dl, List.range_zero, List.flatMap_nil, List.length_nil, zero_add] at this ⊢
        rw [this, show decide (zs j < 0 + 1) = false by have := one_le_zs j; simp; omega]
        simp [gathered]
      · exact step_gather_zone tm q mv i p out Z hj ht0 ht .gatherD o true (encB [])
          (fun c hc hns hp => by simp [opTr, hc, hns, hp, o])
          (fun c v hc hns hp => ⟨bWrite { bCell [] (Dl t) ((Dl t).length + 1) with d := some v },
            by
              rw [readB_encB_pos _ _ (by omega),
                show (((Dl t).length : ℤ) + 1).toNat = (Dl t).length + 1 by omega]
              simp only [opTr, hc, hns, hp, o, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
              rfl,
            encB_update_d (k := k) [] (Dl t) v⟩)
  have hfin : (List.range (zs (j + 1))).flatMap (gathered i Z o true) =
      (Z i).center :: (List.range (j + 1)).flatMap ((Z i).zone o) :=
    flatMap_gathered i Z hV o true j
  simp only [Dl, List.range_zero, List.flatMap_nil, List.length_nil, Nat.cast_zero, zero_add,
    Nat.not_lt_zero, decide_false] at hrun
  rw [runFrom_add, hrun, runFrom_one, hfin,
    show decide (zs j < zs (j + 1)) = true by simp [zs_strictMono (Nat.lt_succ_self j)]]
  exact step_end_pass tm q mv i p out (.gatherD true) .gatherS Z (some j) _ _ fun a ha => by
    rcases a with _ | c
    · rfl
    · obtain ⟨h1, h2⟩ := ha c rfl; simp [opTr, h1, h2]

variable (tm q mv i p out) in
/-- **Gathering the side of the move.** From the center, the machine collects the symbols of the
side of the move of track `i` up to zone `j` onto work tape `1`, and stops at the end of zone
`j`. -/
lemma runFrom_gatherS (Z : Fin k → ZTrack Symbol) {J j : ℕ} (hV : (Z i).Valid J) (hj : j < J)
    (D : List (Option Symbol)) :
    (hennieStearns tm).runFrom
        (C q mv i p out (.gatherS false) (encA Z J (some j)) (encB [] D) 0 1) (zs (j + 1) + 1) =
      C q mv i p out (.back .writeS) (encA Z J (some j))
        (encB ((List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i))) D)
        (zs (j + 1) - 1)
        (((List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i))).length + 1) := by
  set o := srcSide mv i
  let Sl : ℕ → List (Option Symbol) := fun t => (List.range t).flatMap (gathered i Z o false)
  have hrun := runFrom_of_step tm (G := fun t => C q mv i p out
    (.gatherS (decide (zs j < t))) (encA Z J (some j)) (encB (Sl t) D) t ((Sl t).length + 1))
    (W := zs (j + 1)) fun t ht => by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [step_op, readA_encA_nat]
        simp only [aCell_zero, opTr, centerCell_center, ↓reduceIte, act_apply, Option.elim_none]
        rw [show decide (zs j < 0 + 1) = false by have := one_le_zs j; simp; omega,
          show Sl (0 + 1) = Sl 0 by simp [Sl, gathered]]
        congr 1
      · exact step_gather_zone tm q mv i p out Z hj ht0 ht .gatherS o false (encB · D)
          (fun c hc hns hp => by simp [opTr, hc, hns, hp, o])
          (fun c v hc hns hp => ⟨bWrite { bCell (Sl t) D ((Sl t).length + 1) with s := some v },
            by
              rw [readB_encB_pos _ _ (by omega),
                show (((Sl t).length : ℤ) + 1).toNat = (Sl t).length + 1 by omega]
              simp only [opTr, hc, hns, hp, o, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
              rfl,
            encB_update_s (k := k) (Sl t) D v⟩)
  have hfin : (List.range (zs (j + 1))).flatMap (gathered i Z o false) =
      (List.range (j + 1)).flatMap ((Z i).zone o) :=
    flatMap_gathered i Z hV o false j
  simp only [Sl, List.range_zero, List.flatMap_nil, List.length_nil, Nat.cast_zero, zero_add,
    Nat.not_lt_zero, decide_false] at hrun
  rw [runFrom_add, hrun, runFrom_one, hfin,
    show decide (zs j < zs (j + 1)) = true by simp [zs_strictMono (Nat.lt_succ_self j)]]
  exact step_end_pass tm q mv i p out (.gatherS true) .writeS Z (some j) _ _ fun a ha => by
    rcases a with _ | c
    · rfl
    · obtain ⟨h1, h2⟩ := ha c rfl; simp [opTr, h1, h2]

end Turing.MultiTapeTM.HennieStearns
