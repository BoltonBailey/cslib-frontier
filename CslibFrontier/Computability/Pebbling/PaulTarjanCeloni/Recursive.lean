/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni.Trace
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recursive Paul–Tarjan–Celoni DAG family and interval-placement induction

Constructs the recursive bounded-in-degree DAG family `ptcData d` (`256 · 2^d` inputs and outputs)
together with the zero-escape-clause interval-placement invariant `(14/256, 3/256, 42/256, 1/256)`:

* `PTCData d`: acyclic in-degree-`≤ 2` graph on `Fin nV` carrying `conc_prop` and `interval_prop`.
* `ptcData`: base `65,536`-vertex fan-in graph at `d = 0` (`ptcData_zero_nV`) and recursive step
  joining two copies of `ptcData d` through a Valiant superconcentrator `SC₁₂` and degree-`16` /
  degree-`8` expander fan-in trees.
* `ptcData_nV_ge_two_pow`: lower bound `2 ^ (d + 16) ≤ (ptcData d).nV`.
-/

public section

namespace Cslib.Pebbling.PaulTarjanCeloni

/-- Level-`d` Paul–Tarjan–Celoni DAG on `Fin nV` with `256 · 2^d` source inputs, `256 · 2^d`
outputs, in-degree at most `2`, and the concentration and interval-placement invariants. -/
structure PTCData (d : ℕ) where
  /-- Number of vertices. -/
  nV : ℕ
  /-- Lower size bound `2 ^ (d + 8) ≤ nV`. -/
  nV_ge : 2 ^ (d + 8) ≤ nV
  /-- Upper size bound `nV ≤ (256 + 488 * d) * 2 ^ (d + 8)`. -/
  nV_le : nV ≤ (256 + 488 * d) * 2 ^ (d + 8)
  /-- Directed predecessor relation. -/
  adj : Fin nV → Fin nV → Prop
  /-- Acyclicity. -/
  wf : WellFounded adj
  /-- Maximum in-degree at most `2`. -/
  indeg_le : ∀ v, {u | adj u v}.ncard ≤ 2
  /-- Input vertex embedding (`256 · 2^d` sources). -/
  inV : Fin (256 * 2 ^ d) → Fin nV
  /-- Output vertex embedding (`256 · 2^d` targets). -/
  outV : Fin (256 * 2 ^ d) → Fin nV
  /-- Injectivity of `inV`. -/
  inV_inj : Function.Injective inV
  /-- Injectivity of `outV`. -/
  outV_inj : Function.Injective outV
  /-- Every input vertex is a source. -/
  in_src : ∀ i u, ¬ adj u (inV i)
  /-- Concentration property: `≤ 6 · 2^d` initial pebbles and `≥ 14 · 2^d` placed outputs force
  `≥ 42 · 2^d` placed inputs. -/
  conc_prop : ∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ},
    a ≤ b → b ≤ tr.len →
    (tr.cfg a).card ≤ 6 * 2 ^ d →
    14 * 2 ^ d ≤ (placedSet tr a b outV).card →
    42 * 2 ^ d ≤ (placedSet tr a b inV).card
  /-- Interval-placement invariant: `≤ 3 · 2^d` initial pebbles and `≥ 14 · 2^d` placed outputs
  yield `(t₁, t₂]` holding `≥ 2^d` pebbles while placing `≥ 42 · 2^d` inputs. -/
  interval_prop : ∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ},
    a ≤ b → b ≤ tr.len →
    (tr.cfg a).card ≤ 3 * 2 ^ d →
    14 * 2 ^ d ≤ (placedSet tr a b outV).card →
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 ^ d ≤ (tr.cfg t).card) ∧
      42 * 2 ^ d ≤ (placedSet tr t₁ t₂ inV).card

/-! ### 1. Base level `d = 0` (`65,536` vertices) -/

private theorem exists_first_lt {f : ℕ → ℕ} {a b K : ℕ} (hex : ∃ t, a ≤ t ∧ t ≤ b ∧ f t < K) :
    ∃ t_first, a ≤ t_first ∧ t_first ≤ b ∧ f t_first < K ∧
      ∀ t, a ≤ t → t < t_first → K ≤ f t := by
  obtain ⟨t0, ht0a, ht0b, hft0⟩ := hex
  obtain ⟨tf, hfa, hft0', hft, hmin⟩ := Nat.exists_least_between (P := fun t => f t < K) ht0a hft0
  exact ⟨tf, hfa, le_trans hft0' ht0b, hft, fun t ht1 ht2 => not_lt.1 (hmin t ht1 ht2)⟩

private theorem exists_last_lt {f : ℕ → ℕ} {a b K : ℕ} (hab : a ≤ b) (ha : f a < K) :
    ∃ t_last, a ≤ t_last ∧ t_last ≤ b ∧ f t_last < K ∧
      ∀ t, t_last < t → t ≤ b → K ≤ f t := by
  obtain ⟨tl, hla, hlb, hlt, hmax⟩ := Nat.exists_greatest_between (P := fun t => f t < K) hab ha
  exact ⟨tl, hla, hlb, hlt, fun t ht1 ht2 => not_lt.1 (hmax t ht1 ht2)⟩

private inductive PTCZeroV : Type
  | inV (i : Fin 256)
  | tree (b : Fin 256) (h : Fin 255)
  deriving DecidableEq

private def ptcZeroEquiv : PTCZeroV ≃ Fin 65536 :=
  let e1 : PTCZeroV ≃ Fin 256 ⊕ (Fin 256 × Fin 255) :=
    { toFun | .inV i => .inl i | .tree b h => .inr (b, h)
      invFun | .inl i => .inV i | .inr bh => .tree bh.1 bh.2
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | ⟨_, _⟩ <;> rfl }
  e1.trans ((Equiv.sumCongr (.refl _) finProdFinEquiv).trans finSumFinEquiv)

private def ptcZeroAdj : PTCZeroV → PTCZeroV → Prop
  | _, .inV _ => False
  | u, .tree b h => ∃ bit : Bool, u = fanInTarget 256 (.tree b) .inV h bit

private theorem wf_ptcZeroAdj : WellFounded ptcZeroAdj :=
  ⟨fun
    | .inV _ => ⟨_, fun _ h => False.elim h⟩
    | .tree b h => acc_fanIn ptcZeroAdj 256 (.tree b) .inV (fun _ _ => id)
        (fun _ => ⟨_, fun _ h => False.elim h⟩) h⟩

private def ptcZeroMappedAdj (u v : Fin 65536) : Prop :=
  ptcZeroAdj (ptcZeroEquiv.symm u) (ptcZeroEquiv.symm v)

private def ptcZeroIn (i : Fin 256) : Fin 65536 := ptcZeroEquiv (.inV i)

private def ptcZeroOut (b : Fin 256) : Fin 65536 := ptcZeroEquiv (.tree b ⟨0, by decide⟩)

private theorem ptcZeroIn_inj : Function.Injective ptcZeroIn :=
  ptcZeroEquiv.injective.comp fun _ _ h => PTCZeroV.inV.inj h

private theorem ptcZeroOut_inj : Function.Injective ptcZeroOut :=
  ptcZeroEquiv.injective.comp fun _ _ h => by injection h

private theorem ptcZero_indeg_le (v : Fin 65536) :
    {u | ptcZeroMappedAdj u v}.ncard ≤ 2 := by
  refine ncard_equiv_preimage_le ptcZeroEquiv ptcZeroAdj v ?_
  cases ptcZeroEquiv.symm v with
  | inV _ => exact ncard_pred_eq_empty_le fun _ h => h
  | tree b h => exact ncard_fanInTarget_le_two (.tree b) .inV h _ fun _ => id

private theorem ptcZero_single_placed (tr : PebblingTrace ⟨ptcZeroMappedAdj⟩) {a b0 : ℕ}
    (hb0 : b0 ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 6) (y : Fin 256)
    (hy_notU : ∀ h, ptcZeroEquiv (.tree y h) ∉ tr.cfg a) (hy_pl : IsPlaced tr a b0 (ptcZeroOut y)) :
    42 ≤ (placedSet tr a b0 ptcZeroIn).card := by
  let miss : Finset (Fin 256) := Finset.univ.filter fun i => ptcZeroIn i ∈ tr.cfg a
  have hmiss_le : miss.card ≤ (tr.cfg a).card :=
    Finset.card_le_card_of_injOn ptcZeroIn (fun _ hi => (Finset.mem_filter.1 hi).2)
      fun _ _ _ _ h => ptcZeroIn_inj h
  have hsub : Finset.univ \ miss ⊆ placedSet tr a b0 ptcZeroIn := fun i hi => by
    have hi_not : ptcZeroIn i ∉ tr.cfg a := fun hm =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
    have hpath := fanInAvoiding (G := ⟨ptcZeroMappedAdj⟩) (by decide : 2 ≤ 256)
      (fun h => ptcZeroEquiv (.tree y h)) ptcZeroIn
      (fun h bit => by
        rw [show ptcZeroIn = fun i => ptcZeroEquiv (.inV i) from rfl, ← map_fanInTarget]
        simpa only [ptcZeroMappedAdj, Equiv.symm_apply_apply] using
          (show ptcZeroAdj _ (.tree y h) from ⟨bit, rfl⟩))
      hy_notU i hi_not
    exact (mem_placedSet tr a b0 ptcZeroIn i).2 (avoidingPath_isPlaced tr hb0 hpath hy_pl)
  finset_card

private theorem ptcZero_clean {c : Finset (Fin 65536)} {S : Finset (Fin 256)}
    (hlt : c.card < S.card) :
    ∃ y ∈ S, ∀ h : Fin 255, ptcZeroEquiv (.tree y h) ∉ c :=
  exists_clean_of_card_lt S c (fun y (h : Fin 255) => ptcZeroEquiv (.tree y h))
    (fun _ _ _ _ h => by
      have h' := ptcZeroEquiv.injective h
      injection h')
    hlt

private theorem ptcZero_interval_prop (tr : PebblingTrace ⟨ptcZeroMappedAdj⟩) {a b : ℕ}
    (_hab : a ≤ b) (hblen : b ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 3 * 2 ^ 0)
    (hout : 14 * 2 ^ 0 ≤ (placedSet tr a b ptcZeroOut).card) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 ^ 0 ≤ (tr.cfg t).card) ∧
      42 * 2 ^ 0 ≤ (placedSet tr t₁ t₂ ptcZeroIn).card := by
  obtain ⟨y, hyS, hy_clean⟩ := ptcZero_clean (c := tr.cfg a) (S := placedSet tr a b ptcZeroOut)
    (by omega)
  obtain ⟨ty, hty1, hty2, hmv⟩ := (mem_placedSet tr a b ptcZeroOut y).1 hyS
  have hty_pos : 1 ≤ (tr.cfg (ty + 1)).card := by
    rw [(tr.step_place (by omega) hmv).2]
    exact Finset.card_pos.2 ⟨ptcZeroOut y, Finset.mem_insert_self _ _⟩
  have ht1_ex : ∃ t1, a ≤ t1 ∧ t1 ≤ ty ∧ (tr.cfg t1).card ≤ 3 ∧
      (∀ h, ptcZeroEquiv (.tree y h) ∉ tr.cfg t1) ∧
      (∀ t, t1 < t → t ≤ ty → 1 ≤ (tr.cfg t).card) := by
    by_cases hlow : ∃ t, a ≤ t ∧ t ≤ ty ∧ (tr.cfg t).card < 1
    · obtain ⟨t0, ht0a, ht0y, ht0c⟩ := hlow
      obtain ⟨t1, ht1a, ht1b, ht1c, ht1ge⟩ :=
        exists_last_lt (f := fun t => (tr.cfg t).card) ht0y ht0c
      have hemp : tr.cfg t1 = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨t1, by omega, ht1b, by omega, fun h => by simp [hemp], ht1ge⟩
    · push Not at hlow
      exact ⟨a, le_rfl, hty1, by omega, hy_clean, fun t _ htb => hlow t (by omega) htb⟩
  obtain ⟨t1, ht1a, ht1y, ht1c, hy_t1, ht1_ge⟩ := ht1_ex
  refine ⟨t1, ty + 1, ht1a, by omega, by omega, fun t ht1t htt2 => ?_, ?_⟩
  · by_cases hle : t ≤ ty
    · exact ht1_ge t ht1t hle
    · obtain rfl : t = ty + 1 := by omega
      exact hty_pos
  · simpa using ptcZero_single_placed tr (b0 := ty + 1) (by omega) (by omega) y hy_t1
      ⟨ty, ht1y, lt_add_one ty, hmv⟩

private noncomputable def ptcDataZero : PTCData 0 where
  nV := 65536
  nV_ge := by decide
  nV_le := by decide
  adj := ptcZeroMappedAdj
  wf := InvImage.wf ptcZeroEquiv.symm wf_ptcZeroAdj
  indeg_le := ptcZero_indeg_le
  inV := ptcZeroIn
  outV := ptcZeroOut
  inV_inj := ptcZeroIn_inj
  outV_inj := ptcZeroOut_inj
  in_src := fun i u hadj => by
    dsimp only [ptcZeroMappedAdj, ptcZeroIn] at hadj
    rw [ptcZeroEquiv.symm_apply_apply] at hadj
    exact hadj
  conc_prop := fun tr {a b} _ hblen hcfg hout => by
    obtain ⟨y, hyS, hy_clean⟩ := ptcZero_clean (c := tr.cfg a) (S := placedSet tr a b ptcZeroOut)
      (by omega)
    exact ptcZero_single_placed tr hblen hcfg y hy_clean
      ((mem_placedSet tr a b ptcZeroOut y).1 hyS)
  interval_prop := ptcZero_interval_prop

/-! ### 2. Recursive step `d ↦ d + 1` -/

private def ptcStepSize (m nSub nSC : ℕ) : ℕ :=
  62 * m + 2 * nSub + nSC

private inductive PTCStepV (m nSub nSC : ℕ) : Type
  | inV (i : Fin (2 * m))
  | eIn (side : Bool) (i : Fin m) (h : Fin 15)
  | sub (side : Bool) (v : Fin nSub)
  | sc (v : Fin nSC)
  | eOut (side : Bool) (j : Fin (2 * m)) (h : Fin 7)
  | outV (j : Fin (2 * m))
  deriving DecidableEq

private noncomputable def ptcStepEquiv (m nSub nSC : ℕ) :
    PTCStepV m nSub nSC ≃ Fin (ptcStepSize m nSub nSC) :=
  let S := Fin (2 * m) ⊕ (Bool × Fin m × Fin 15) ⊕ (Bool × Fin nSub) ⊕
    Fin nSC ⊕ (Bool × Fin (2 * m) × Fin 7) ⊕ Fin (2 * m)
  have hcard : Fintype.card S = ptcStepSize m nSub nSC := by
    simp only [S, ptcStepSize, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  let e1 : PTCStepV m nSub nSC ≃ S :=
    { toFun
        | .inV i => .inl i
        | .eIn s i h => .inr (.inl (s, i, h))
        | .sub s v => .inr (.inr (.inl (s, v)))
        | .sc v => .inr (.inr (.inr (.inl v)))
        | .eOut s j h => .inr (.inr (.inr (.inr (.inl (s, j, h)))))
        | .outV j => .inr (.inr (.inr (.inr (.inr j))))
      invFun
        | .inl i => .inV i
        | .inr (.inl (s, i, h)) => .eIn s i h
        | .inr (.inr (.inl (s, v))) => .sub s v
        | .inr (.inr (.inr (.inl v))) => .sc v
        | .inr (.inr (.inr (.inr (.inl (s, j, h))))) => .eOut s j h
        | .inr (.inr (.inr (.inr (.inr j)))) => .outV j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with _ | ⟨_, _, _⟩ | ⟨_, _⟩ | _ | ⟨_, _, _⟩ | _ <;> rfl }
  e1.trans (Fintype.equivFinOfCardEq hcard)

private def ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)) :
    PTCStepV (256 * 2 ^ d) sub.nV sc12.nV →
      PTCStepV (256 * 2 ^ d) sub.nV sc12.nV → Prop
  | _, .inV _ => False
  | u, .eIn side i h =>
      ∃ bit : Bool, u = fanInTarget 16 (.eIn side i) (fun b' => .inV (fIn i b')) h bit
  | u, .sub side v =>
      (∃ u', u = .sub side u' ∧ sub.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d), v = sub.inV i ∧
        match side with
        | true => u = .eIn true i ⟨0, by decide⟩
        | false => u = .eIn false i ⟨0, by decide⟩ ∨ u = .sc (sc12.outIdx i))
  | u, .sc v =>
      (∃ u', u = .sc u' ∧ sc12.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d), v = sc12.inIdx i ∧ u = .sub true (sub.outV i))
  | u, .eOut side j h =>
      ∃ bit : Bool, u = fanInTarget 8 (.eOut side j)
        (fun b' => .sub side (sub.outV (fOut j b'))) h bit
  | u, .outV j => u = .eOut true j ⟨0, by decide⟩ ∨ u = .eOut false j ⟨0, by decide⟩

private theorem wf_ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)) :
    WellFounded (ptcStepAdj sub sc12 fIn fOut) := by
  let adj := ptcStepAdj sub sc12 fIn fOut
  have h_inV : ∀ i, Acc adj (.inV i) := fun _ => ⟨_, fun _ h => False.elim h⟩
  have h_eIn : ∀ side i h, Acc adj (.eIn side i h) := fun side i =>
    acc_fanIn adj 16 (.eIn side i) (fun b => .inV (fIn i b)) (fun _ _ => id) fun _ => h_inV _
  have h_g1 : ∀ v, Acc adj (.sub true v) :=
    acc_of_embed sub.wf (PTCStepV.sub true) fun _ _ hu =>
      hu.imp_right fun ⟨i, _, h⟩ => h ▸ h_eIn true i _
  have h_sc : ∀ v, Acc adj (.sc v) :=
    acc_of_embed sc12.wf PTCStepV.sc fun _ _ hu =>
      hu.imp_right fun ⟨_, _, h⟩ => h ▸ h_g1 _
  have h_g2 : ∀ v, Acc adj (.sub false v) :=
    acc_of_embed sub.wf (PTCStepV.sub false) fun _ _ hu =>
      hu.imp_right fun ⟨i, _, h⟩ => h.elim (fun h => h ▸ h_eIn false i _) fun h => h ▸ h_sc _
  have h_sub : ∀ side v, Acc adj (.sub side v) := fun | true => h_g1 | false => h_g2
  have h_eOut : ∀ side j h, Acc adj (.eOut side j h) := fun side j =>
    acc_fanIn adj 8 (.eOut side j) (fun b => .sub side (sub.outV (fOut j b)))
      (fun _ _ => id) fun _ => h_sub side _
  refine ⟨fun
    | .inV i => h_inV i
    | .eIn side i h => h_eIn side i h
    | .sub side v => h_sub side v
    | .sc v => h_sc v
    | .eOut side j h => h_eOut side j h
    | .outV j => ⟨_, fun _ hu => hu.elim (fun h => h ▸ h_eOut true j _)
        fun h => h ▸ h_eOut false j _⟩⟩

private theorem ncard_step_noninput_le {V W I : Type*} [Finite W]
    (f : W → V) (hf : Function.Injective f) (adjW : W → W → Prop)
    (v : W) (inPred : I → W → Prop) (P : I → V → Prop) (hv : ¬ ∃ i, inPred i v)
    (hind : {u' | adjW u' v}.ncard ≤ 2) :
    {u | (∃ u', u = f u' ∧ adjW u' v) ∨ ∃ i, inPred i v ∧ P i u}.ncard ≤ 2 := by
  refine ncard_image_subset_le f hf _ {u' | adjW u' v} ?_ hind
  rintro _ (⟨u', rfl, hu'⟩ | ⟨i, hi, _⟩)
  · exact ⟨u', hu', rfl⟩
  · exact absurd ⟨i, hi⟩ hv

private theorem indeg_ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (v : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV) :
    {u | ptcStepAdj sub sc12 fIn fOut u v}.ncard ≤ 2 := by
  cases v with
  | inV _ => exact ncard_pred_eq_empty_le fun _ h => h
  | eIn side i h =>
    exact ncard_fanInTarget_le_two (.eIn side i) (fun b' => .inV (fIn i b')) h _ fun _ => id
  | sub side v =>
    by_cases hv : ∃ i, v = sub.inV i
    · obtain ⟨i, rfl⟩ := hv
      cases side with
      | true =>
        refine ncard_eq_le_two (a := .eIn true i ⟨0, by decide⟩) fun u hu => ?_
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, hju⟩
        · exact absurd hu' (sub.in_src i u')
        · exact sub.inV_inj hj ▸ hju
      | false =>
        refine ncard_subset_pair_le (a := .eIn false i ⟨0, by decide⟩)
          (b := .sc (sc12.outIdx i)) fun u hu => ?_
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, hju⟩
        · exact absurd hu' (sub.in_src i u')
        · exact sub.inV_inj hj ▸ hju
    · exact ncard_step_noninput_le (PTCStepV.sub side) (fun _ _ h => by injection h)
        sub.adj v (fun i w => w = sub.inV i) _ hv (sub.indeg_le v)
  | sc v =>
    by_cases hv : ∃ i : Fin (256 * 2 ^ d), v = sc12.inIdx i
    · obtain ⟨i, rfl⟩ := hv
      refine ncard_eq_le_two (a := .sub true (sub.outV i)) fun u hu => ?_
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, rfl⟩
      · exact absurd hu' (sc12.in_src i u')
      · exact congrArg (fun k => PTCStepV.sub true (sub.outV k))
          (Fin.ext (congrArg (Fin.val : Fin sc12.nV → ℕ) hj.symm))
    · exact ncard_step_noninput_le PTCStepV.sc (fun _ _ h => PTCStepV.sc.inj h) sc12.adj v
        (fun i w => w = sc12.inIdx i) _ hv (sc12.indeg_le v)
  | eOut side j h =>
    exact ncard_fanInTarget_le_two (.eOut side j)
      (fun b' => .sub side (sub.outV (fOut j b'))) h _ fun _ => id
  | outV j =>
    exact ncard_subset_pair_le (a := .eOut true j ⟨0, by decide⟩)
      (b := .eOut false j ⟨0, by decide⟩) fun _ hu => hu

private def ptcStepSidePred {m nSub nSC : ℕ} (side : Bool) : PTCStepV m nSub nSC → Bool
  | .eOut s _ _ | .sub s _ | .eIn s _ _ => s == side
  | _ => false

private structure PTCStepCtx (d : ℕ) where
  sub : PTCData d
  sc12 : SCData (256 * 2 ^ d)
  fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d))
  fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)
  hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
    96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card
  hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
    26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card
  nV : ℕ
  e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV

namespace PTCStepCtx

private def adj {d : ℕ} (ctx : PTCStepCtx d) (u v : Fin ctx.nV) : Prop :=
  ptcStepAdj ctx.sub ctx.sc12 ctx.fIn ctx.fOut (ctx.e.symm u) (ctx.e.symm v)

private theorem adj_of_step {d : ℕ} (ctx : PTCStepCtx d)
    {u v : PTCStepV (256 * 2 ^ d) ctx.sub.nV ctx.sc12.nV}
    (h : ptcStepAdj ctx.sub ctx.sc12 ctx.fIn ctx.fOut u v) :
    ctx.adj (ctx.e u) (ctx.e v) := by
  dsimp only [adj]
  rwa [ctx.e.symm_apply_apply, ctx.e.symm_apply_apply]

private abbrev inF {d : ℕ} (ctx : PTCStepCtx d) (i : Fin (2 * (256 * 2 ^ d))) : Fin ctx.nV :=
  ctx.e (.inV i)

private abbrev outF {d : ℕ} (ctx : PTCStepCtx d) (j : Fin (2 * (256 * 2 ^ d))) : Fin ctx.nV :=
  ctx.e (.outV j)

private abbrev subF {d : ℕ} (ctx : PTCStepCtx d) (side : Bool) (v : Fin ctx.sub.nV) : Fin ctx.nV :=
  ctx.e (.sub side v)

private abbrev subOutF {d : ℕ} (ctx : PTCStepCtx d) (side : Bool) (j : Fin (256 * 2 ^ d)) :
    Fin ctx.nV :=
  ctx.subF side (ctx.sub.outV j)

private abbrev subInF {d : ℕ} (ctx : PTCStepCtx d) (side : Bool) (i : Fin (256 * 2 ^ d)) :
    Fin ctx.nV :=
  ctx.subF side (ctx.sub.inV i)

private theorem subF_inj {d : ℕ} (ctx : PTCStepCtx d) (side : Bool) :
    Function.Injective (ctx.subF side) :=
  ctx.e.injective.comp fun _ _ h => by injection h

private theorem subF_adj {d : ℕ} (ctx : PTCStepCtx d) (side : Bool) {u v : Fin ctx.sub.nV}
    (h : ctx.sub.adj u v) : ctx.adj (ctx.subF side u) (ctx.subF side v) :=
  ctx.adj_of_step (Or.inl ⟨u, rfl, h⟩)

private theorem sub_conc {d : ℕ} (ctx : PTCStepCtx d) (side : Bool)
    (tr : PebblingTrace ⟨ctx.adj⟩) {a0 b0 : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image (ctx.subF side)).card ≤ 6 * 2 ^ d)
    (hout : 14 * 2 ^ d ≤ (placedSet tr a0 b0 (ctx.subOutF side)).card) :
    42 * 2 ^ d ≤ (placedSet tr a0 b0 (ctx.subInF side)).card := by
  let subTr := tr.restrict (H := ⟨ctx.sub.adj⟩) (ctx.subF side) (ctx.subF_inj side)
    fun _ _ => ctx.subF_adj side
  have hconc := ctx.sub.conc_prop subTr hab (by simpa [subTr] using hb0)
    (by simpa [subTr] using hcfg) (by simpa [subTr, Function.comp_def] using hout)
  simpa [subTr, Function.comp_def] using hconc

private theorem sub_interval {d : ℕ} (ctx : PTCStepCtx d) (side : Bool)
    (tr : PebblingTrace ⟨ctx.adj⟩) {a0 b0 : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image (ctx.subF side)).card ≤ 3 * 2 ^ d)
    (hout : 14 * 2 ^ d ≤ (placedSet tr a0 b0 (ctx.subOutF side)).card) :
    ∃ w1 w2, a0 ≤ w1 ∧ w1 < w2 ∧ w2 ≤ b0 ∧
      (∀ t, w1 < t → t ≤ w2 → 2 ^ d ≤ (tr.cfg t ∩ Finset.univ.image (ctx.subF side)).card) ∧
      42 * 2 ^ d ≤ (placedSet tr w1 w2 (ctx.subInF side)).card := by
  let subTr := tr.restrict (H := ⟨ctx.sub.adj⟩) (ctx.subF side) (ctx.subF_inj side)
    fun _ _ => ctx.subF_adj side
  obtain ⟨w1, w2, hw1, hw12, hw2, hcard_sub, hin_sub⟩ :=
    ctx.sub.interval_prop subTr hab (by simpa [subTr] using hb0)
      (by simpa [subTr] using hcfg) (by simpa [subTr, Function.comp_def] using hout)
  exact ⟨w1, w2, hw1, hw12, hw2, fun t ht1 ht2 => by simpa [subTr] using hcard_sub t ht1 ht2,
    by simpa [subTr, Function.comp_def] using hin_sub⟩

private theorem eOut_placed {d : ℕ} (ctx : PTCStepCtx d) (side : Bool)
    (tr : PebblingTrace ⟨ctx.adj⟩) (a0 : ℕ) {b0 : ℕ} (hb0 : b0 ≤ tr.len)
    (hout : 8 * 2 ^ d + (tr.cfg a0 ∩ Finset.univ.image
      (fun p : Fin (2 * (256 * 2 ^ d)) × Fin 7 => ctx.e (.eOut side p.1 p.2))).card ≤
        (placedSet tr a0 b0 ctx.outF).card)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image (ctx.subOutF side)).card ≤ 6 * 2 ^ d) :
    20 * 2 ^ d ≤ (placedSet tr a0 b0 (ctx.subOutF side)).card :=
  expander_fanIn_placed tr hb0 (by decide) ctx.fOut ctx.hfOut ctx.outF (ctx.subOutF side)
    (fun j h => ctx.e (.eOut side j h))
    ((ctx.subF_inj side).comp ctx.sub.outV_inj)
    (ctx.e.injective.comp fun ⟨_, _⟩ ⟨_, _⟩ h => by
      injection h with _ hj hh
      exact Prod.ext hj hh)
    (fun j => by cases side <;> [exact ctx.adj_of_step (Or.inr rfl);
      exact ctx.adj_of_step (Or.inl rfl)])
    (fun j h bit => by
      rw [← map_fanInTarget]
      exact ctx.adj_of_step ⟨bit, rfl⟩)
    hout hcfg (by omega)

private theorem eIn_placed {d : ℕ} (ctx : PTCStepCtx d) (side : Bool)
    (tr : PebblingTrace ⟨ctx.adj⟩) (a0 : ℕ) {b0 : ℕ} (hb0 : b0 ≤ tr.len)
    (hin : 20 * 2 ^ d + (tr.cfg a0 ∩ Finset.univ.image
      (fun p : Fin (256 * 2 ^ d) × Fin 15 => ctx.e (.eIn side p.1 p.2))).card ≤
        (placedSet tr a0 b0 (ctx.subInF side)).card)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image ctx.inF).card ≤ 12 * 2 ^ d) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 ctx.inF).card :=
  expander_fanIn_placed tr hb0 (by decide) ctx.fIn ctx.hfIn (ctx.subInF side) ctx.inF
    (fun i h => ctx.e (.eIn side i h))
    (ctx.e.injective.comp fun _ _ h => PTCStepV.inV.inj h)
    (ctx.e.injective.comp fun ⟨_, _⟩ ⟨_, _⟩ h => by
      injection h with _ hi hh
      exact Prod.ext hi hh)
    (fun i => by cases side <;> [exact ctx.adj_of_step (Or.inr ⟨i, rfl, Or.inl rfl⟩);
      exact ctx.adj_of_step (Or.inr ⟨i, rfl, rfl⟩)])
    (fun i h bit => by
      rw [← map_fanInTarget]
      exact ctx.adj_of_step ⟨bit, rfl⟩)
    hin hcfg (by omega)

private theorem eIn_placed_of_low_cfg {d : ℕ} (ctx : PTCStepCtx d) (side : Bool)
    (tr : PebblingTrace ⟨ctx.adj⟩) {a0 b0 : ℕ} (hb0 : b0 ≤ tr.len)
    (hcfg : (tr.cfg a0).card < 2 * 2 ^ d)
    (hpl : 22 * 2 ^ d ≤ (placedSet tr a0 b0 (ctx.subInF side)).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 ctx.inF).card :=
  ctx.eIn_placed side tr a0 hb0 (by finset_card) (by finset_card)

private theorem branch_conc_side {d : ℕ} (ctx : PTCStepCtx d) (side : Bool)
    (tr : PebblingTrace ⟨ctx.adj⟩) {a0 b0 B : ℕ}
    (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len) (hB : B ≤ 6 * 2 ^ d)
    (hS : (tr.cfg a0 ∩ Finset.univ.filter fun u => ptcStepSidePred side (ctx.e.symm u) = true).card
      ≤ B)
    (hc_in : (tr.cfg a0 ∩ Finset.univ.image ctx.inF).card ≤ 12 * 2 ^ d)
    (hout : 8 * 2 ^ d + B ≤ (placedSet tr a0 b0 ctx.outF).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 ctx.inF).card := by
  have hsub : ∀ {T : Type} [Fintype T] (g : T → PTCStepV (256 * 2 ^ d) ctx.sub.nV ctx.sc12.nV),
      (∀ x, ptcStepSidePred side (g x) = true) →
      (tr.cfg a0 ∩ Finset.univ.image fun x => ctx.e (g x)).card ≤ B := fun g hg =>
    (Finset.card_le_card (Finset.inter_subset_inter_left fun u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [ctx.e.symm_apply_apply]
        exact hg x⟩)).trans hS
  have hc_eOut := hsub (fun p : Fin (2 * (256 * 2 ^ d)) × Fin 7 => .eOut side p.1 p.2)
    fun _ => by simp [ptcStepSidePred]
  have hc_sub := hsub (.sub side) fun _ => by simp [ptcStepSidePred]
  have hc_subOut := hsub (fun v => .sub side (ctx.sub.outV v)) fun _ => by simp [ptcStepSidePred]
  have hc_eIn := hsub (fun p : Fin (256 * 2 ^ d) × Fin 15 => .eIn side p.1 p.2)
    fun _ => by simp [ptcStepSidePred]
  have hgo_pl := ctx.eOut_placed side tr a0 hb0 (by omega) (hc_subOut.trans hB)
  have hgi_pl := ctx.sub_conc side tr hab hb0 (hc_sub.trans hB) (by omega)
  exact ctx.eIn_placed side tr a0 hb0 (by omega) hc_in

private theorem branch_conc {d : ℕ} (ctx : PTCStepCtx d) (tr : PebblingTrace ⟨ctx.adj⟩)
    {a0 b0 B : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len) (hB : B ≤ 6 * 2 ^ d)
    (hcard : (tr.cfg a0).card ≤ 2 * B)
    (hout : 8 * 2 ^ d + B ≤ (placedSet tr a0 b0 ctx.outF).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 ctx.inF).card := by
  let S1 := Finset.univ.filter fun u => ptcStepSidePred true (ctx.e.symm u) = true
  let S2 := Finset.univ.filter fun u => ptcStepSidePred false (ctx.e.symm u) = true
  have hS_disj : Disjoint S1 S2 := Finset.disjoint_left.2 fun u h1 h2 => by
    have h1' := (Finset.mem_filter.1 h1).2
    have h2' := (Finset.mem_filter.1 h2).2
    cases h : ctx.e.symm u with
    | eOut s _ _ | sub s _ | eIn s _ _ => cases s <;> simp [ptcStepSidePred, h] at h1' h2'
    | _ => simp [ptcStepSidePred, h] at h1'
  have hc_in : (tr.cfg a0 ∩ Finset.univ.image ctx.inF).card ≤ 12 * 2 ^ d := by finset_card
  by_cases h12 : (tr.cfg a0 ∩ S1).card ≤ (tr.cfg a0 ∩ S2).card
  · exact ctx.branch_conc_side true tr hab hb0 hB (by finset_card) hc_in hout
  · exact ctx.branch_conc_side false tr hab hb0 hB (by finset_card) hc_in hout

private theorem sc_bridge_placed {d : ℕ} (ctx : PTCStepCtx d) (tr : PebblingTrace ⟨ctx.adj⟩)
    {t_f v2 : ℕ} (hv2_len : v2 ≤ tr.len) (htf_c : (tr.cfg t_f).card < 2 * 2 ^ d)
    (htf_right : 20 * 2 ^ d ≤ (placedSet tr t_f v2 (ctx.subInF false)).card) :
    14 * 2 ^ d ≤ (placedSet tr t_f v2 (ctx.subOutF true)).card := by
  have hle : ∀ S : Finset (Fin ctx.nV), (tr.cfg t_f ∩ S).card ≤ 2 * 2 ^ d := fun _ =>
    (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
  let e_sc : Fin ctx.sc12.nV → Fin ctx.nV := fun v => ctx.e (.sc v)
  have he_sc_inj : Function.Injective e_sc := ctx.e.injective.comp fun _ _ h => PTCStepV.sc.inj h
  have h1 := placedSet_pred_of_placed tr (a := t_f) (b := v2) hv2_len
    (fun y => e_sc (ctx.sc12.outIdx y)) (ctx.subInF false)
    (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val (he_sc_inj h)
      dsimp only [SCData.outIdx] at this
      omega))
    fun i => ctx.adj_of_step (Or.inr ⟨i, rfl, Or.inr rfl⟩)
  have h2 := sc_isPlaced_lower tr hv2_len ctx.sc12 e_sc he_sc_inj
    (fun _ _ huv => ctx.adj_of_step (Or.inl ⟨_, rfl, huv⟩)) (a := t_f) (b := v2)
  have h3 := placedSet_pred_of_placed tr (a := t_f) (b := v2) hv2_len
    (ctx.subOutF true) (fun x => e_sc (ctx.sc12.inIdx x))
    ((ctx.subF_inj true).comp ctx.sub.outV_inj)
    fun j => ctx.adj_of_step (Or.inr ⟨j, rfl, rfl⟩)
  have hc1 := hle (Finset.univ.image fun y => e_sc (ctx.sc12.outIdx y))
  have hc2 := hle (Finset.univ.image e_sc)
  have hc3 := hle (Finset.univ.image (ctx.subOutF true))
  omega

private theorem interval_drop_right {d : ℕ} (ctx : PTCStepCtx d) (tr : PebblingTrace ⟨ctx.adj⟩)
    {v1 v2 t_f : ℕ} (hv1_tf : v1 < t_f) (htf_v2 : t_f ≤ v2) (hv2_len : v2 ≤ tr.len)
    (htf_c : (tr.cfg t_f).card < 2 * 2 ^ d)
    (hv_card : ∀ t, v1 < t → t ≤ v2 →
      2 ^ d ≤ (tr.cfg t ∩ Finset.univ.image (ctx.subF false)).card)
    (htf_right : 20 * 2 ^ d ≤ (placedSet tr t_f v2 (ctx.subInF false)).card) :
    ∃ t₁ t₂, t_f ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ v2 ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 * 2 ^ d ≤ (tr.cfg t).card) ∧
      84 * 2 ^ d ≤ (placedSet tr t₁ t₂ ctx.inF).card := by
  have hg1o_pl := ctx.sc_bridge_placed tr hv2_len htf_c htf_right
  obtain ⟨w1, w2, hw1_lo, hw12, hw2_hi, hw_card, hg1i_pl⟩ :=
    ctx.sub_interval true tr htf_v2 hv2_len (by finset_card) hg1o_pl
  obtain ⟨t_low', htl'_lo, htl'_hi, htl'_c, htl'_ge⟩ :=
    exists_last_lt (f := fun t => (tr.cfg t).card) hw1_lo htf_c
  refine ⟨t_low', w2, htl'_lo, by omega, hw2_hi, fun t ht1 ht2 => ?_,
    ctx.eIn_placed_of_low_cfg true tr (by omega) htl'_c
      (le_trans (by omega) (hg1i_pl.trans (placedSet_card_mono tr _ htl'_hi le_rfl)))⟩
  by_cases htw1 : t ≤ w1
  · exact htl'_ge t ht1 htw1
  · have hg1c := hw_card t (by omega) ht2
    have hg2c := hv_card t (by omega) (by omega)
    have hd12 : Disjoint (Finset.univ.image (ctx.subF true))
        (Finset.univ.image (ctx.subF false)) := Finset.disjoint_left.2 fun _ hu1 hu2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hu1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.1 hu2
      cases ctx.e.injective heq
    finset_card

private theorem interval_of_drop {d : ℕ} (ctx : PTCStepCtx d) (tr : PebblingTrace ⟨ctx.adj⟩)
    {a b : ℕ} (hlt_ab : a < b) (hblen : b ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 6 * 2 ^ d)
    (hout : 28 * 2 ^ d ≤ (placedSet tr a b ctx.outF).card)
    (hdrop : ∃ t, a + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 2 * 2 ^ d) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 * 2 ^ d ≤ (tr.cfg t).card) ∧
      84 * 2 ^ d ≤ (placedSet tr t₁ t₂ ctx.inF).card := by
  have hp_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨t0, ht0a, ht0b, ht0c, ht0ge⟩ := exists_first_lt hdrop
  by_cases hleft : 14 * 2 ^ d ≤ (placedSet tr a t0 ctx.outF).card
  · obtain ⟨ht0_gt, hleft'⟩ := placedSet_pred_ge_of_first_drop tr ctx.outF
      (ctx.e.injective.comp fun _ _ h => PTCStepV.outV.inj h) ht0a (by omega) ht0c ht0ge
      (by omega) hleft
    exact ⟨a, t0 - 1, le_rfl, by omega, by omega, fun t ht1 ht2 => ht0ge t (by omega) (by omega),
      ctx.branch_conc tr (by omega) (by omega) (B := 3 * 2 ^ d) (by omega) (by omega) (by omega)⟩
  · have hsplit := placedSet_card_split tr a t0 b ctx.outF
    have hg2o_pl := ctx.eOut_placed false tr t0 hblen (by finset_card) (by finset_card)
    obtain ⟨v1, v2, hv1_lo, hv12, hv2_hi, hv_card, hg2i_pl⟩ :=
      ctx.sub_interval false tr ht0b hblen (by finset_card) (by omega)
    obtain ⟨t_low, htl_lo, htl_hi, htl_c, htl_ge⟩ :=
      exists_last_lt (f := fun t => (tr.cfg t).card) hv1_lo ht0c
    by_cases hv_drop : ∃ t, v1 + 1 ≤ t ∧ t ≤ v2 ∧ (tr.cfg t).card < 2 * 2 ^ d
    · obtain ⟨t_f, htf_lo, htf_hi, htf_c, htf_ge⟩ := exists_first_lt hv_drop
      by_cases htf_right : 20 * 2 ^ d ≤ (placedSet tr t_f v2 (ctx.subInF false)).card
      · obtain ⟨t₁, t₂, ht1, ht12, ht2, hhold, hin⟩ :=
          ctx.interval_drop_right tr (by omega) htf_hi (by omega) htf_c hv_card htf_right
        exact ⟨t₁, t₂, by omega, ht12, by omega, hhold, hin⟩
      · have hsplit2 := placedSet_card_split tr v1 t_f v2 (ctx.subInF false)
        obtain ⟨htf_gt, htf_left⟩ := placedSet_pred_ge_of_first_drop tr (ctx.subInF false)
          ((ctx.subF_inj false).comp ctx.sub.inV_inj) htf_lo (by omega) htf_c htf_ge
          (by omega) (by omega : 22 * 2 ^ d ≤ _)
        refine ⟨t_low, t_f - 1, by omega, by omega, by omega,
          fun t ht1 ht2 => if htv1 : t ≤ v1 then htl_ge t ht1 htv1
            else htf_ge t (by omega) (by omega),
          ctx.eIn_placed_of_low_cfg false tr (by omega) htl_c
            (htf_left.trans (placedSet_card_mono tr _ htl_hi le_rfl))⟩
    · push Not at hv_drop
      refine ⟨t_low, v2, by omega, by omega, hv2_hi,
        fun t ht1 ht2 => if htv1 : t ≤ v1 then htl_ge t ht1 htv1 else hv_drop t (by omega) ht2,
        ctx.eIn_placed_of_low_cfg false tr (by omega) htl_c
          (le_trans (by omega) (hg2i_pl.trans (placedSet_card_mono tr _ htl_hi le_rfl)))⟩

private theorem interval_prop {d : ℕ} (ctx : PTCStepCtx d) (tr : PebblingTrace ⟨ctx.adj⟩)
    {a b : ℕ} (hab : a ≤ b) (hblen : b ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 6 * 2 ^ d)
    (hout : 28 * 2 ^ d ≤ (placedSet tr a b ctx.outF).card) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 * 2 ^ d ≤ (tr.cfg t).card) ∧
      84 * 2 ^ d ≤ (placedSet tr t₁ t₂ ctx.inF).card := by
  have hp_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hlt_ab : a < b := by
    by_contra hle
    obtain rfl : a = b := by omega
    rw [placedSet_self, Finset.card_empty] at hout
    omega
  by_cases hdrop : ∃ t, a + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 2 * 2 ^ d
  · exact ctx.interval_of_drop tr hlt_ab hblen hcfg hout hdrop
  · push Not at hdrop
    exact ⟨a, b, le_rfl, hlt_ab, le_rfl, fun t ht1 ht2 => hdrop t (by omega) ht2,
      ctx.branch_conc tr hab hblen (B := 3 * 2 ^ d) (by omega) (by omega) (by omega)⟩

end PTCStepCtx

private theorem ptcStep_nV_bounds {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d)) :
    2 ^ (d + 1 + 8) ≤ ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV ∧
    ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV ≤ (256 + 488 * (d + 1)) * 2 ^ (d + 1 + 8) := by
  have hsub_ge := sub.nV_ge
  have hsub_le := sub.nV_le
  have hsc : sc12.nV ≤ 108 * (256 * 2 ^ d) := sc12.nV_le
  have hm_pow : 256 * 2 ^ d = 2 ^ (d + 8) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, add_comm]
  have hpow : 2 ^ (d + 1 + 8) = 2 * 2 ^ (d + 8) := by
    rw [show d + 1 + 8 = (d + 8) + 1 by omega, pow_succ]
    ring
  dsimp only [ptcStepSize]
  constructor
  · rw [hpow]
    omega
  · rw [hpow]
    nlinarith [hm_pow, hsc]

private noncomputable def ptcDataStep (d : ℕ) (sub : PTCData d) : PTCData (d + 1) :=
  let m := 256 * 2 ^ d
  let sc12 := valiantSCData m (Nat.mul_pos (by decide) (Nat.two_pow_pos d))
  have hm_eq : 2 * m = 256 * 2 ^ (d + 1) := by
    dsimp only [m]
    rw [pow_succ]
    ring
  let ctx : PTCStepCtx d :=
    { sub := sub
      sc12 := sc12
      fIn := (exists_in_expander d).choose
      fOut := (exists_out_expander d).choose
      hfIn := (exists_in_expander d).choose_spec
      hfOut := (exists_out_expander d).choose_spec
      nV := ptcStepSize m sub.nV sc12.nV
      e := ptcStepEquiv m sub.nV sc12.nV }
  have hbounds := ptcStep_nV_bounds sub sc12
  have h2pow : 2 ^ (d + 1) = 2 * 2 ^ d := by
    rw [pow_succ]
    ring
  { nV := ctx.nV
    nV_ge := hbounds.1
    nV_le := hbounds.2
    adj := ctx.adj
    wf := InvImage.wf ctx.e.symm (wf_ptcStepAdj sub sc12 ctx.fIn ctx.fOut)
    indeg_le := fun v => ncard_equiv_preimage_le ctx.e (ptcStepAdj sub sc12 ctx.fIn ctx.fOut) v
      (indeg_ptcStepAdj sub sc12 ctx.fIn ctx.fOut (ctx.e.symm v))
    inV := fun i => ctx.inF (Fin.cast hm_eq.symm i)
    outV := fun j => ctx.outF (Fin.cast hm_eq.symm j)
    inV_inj := fun _ _ h =>
      Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) (PTCStepV.inV.inj (ctx.e.injective h)))
    outV_inj := fun _ _ h =>
      Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) (PTCStepV.outV.inj (ctx.e.injective h)))
    in_src := fun i u hadj => by
      dsimp only [PTCStepCtx.adj, PTCStepCtx.inF] at hadj
      rw [ctx.e.symm_apply_apply] at hadj
      exact hadj
    conc_prop := fun tr {a b} hab hblen hcfg hout => by
      rw [placedSet_card_cast hm_eq tr a b ctx.outF] at hout
      rw [placedSet_card_cast hm_eq tr a b ctx.inF]
      have := ctx.branch_conc tr hab hblen (B := 6 * 2 ^ d) le_rfl (by omega) (by omega)
      omega
    interval_prop := fun tr {a b} hab hblen hcfg hout => by
      rw [placedSet_card_cast hm_eq tr a b ctx.outF] at hout
      obtain ⟨t₁, t₂, ht1, ht12, ht2, hhold, hin⟩ :=
        ctx.interval_prop tr hab hblen (by omega) (by omega)
      refine ⟨t₁, t₂, ht1, ht12, ht2, fun t h1 h2 => ?_, ?_⟩
      · have := hhold t h1 h2
        omega
      · rw [placedSet_card_cast hm_eq tr t₁ t₂ ctx.inF]
        omega }

/-- The level-`d` Paul–Tarjan–Celoni DAG with `256 · 2^d` inputs and outputs. -/
noncomputable def ptcData : (d : ℕ) → PTCData d
  | 0 => ptcDataZero
  | d + 1 => ptcDataStep d (ptcData d)

/-- Base vertex count `(ptcData 0).nV = 65536`. -/
theorem ptcData_zero_nV : (ptcData 0).nV = 65536 := by rfl

/-- Exponential vertex-count lower bound `2 ^ (d + 16) ≤ (ptcData d).nV`. -/
theorem ptcData_nV_ge_two_pow : ∀ d : ℕ, 2 ^ (d + 16) ≤ (ptcData d).nV
  | 0 => by
    rw [ptcData_zero_nV]
    norm_num
  | d + 1 => by
    have ih := ptcData_nV_ge_two_pow d
    have hstep : 2 * (ptcData d).nV ≤ (ptcData (d + 1)).nV := by
      dsimp only [ptcData, ptcDataStep, ptcStepSize]
      omega
    have hpow : 2 ^ (d + 1 + 16) = 2 * 2 ^ (d + 16) := by
      rw [show d + 1 + 16 = (d + 16) + 1 by omega, pow_succ]
      ring
    omega

end Cslib.Pebbling.PaulTarjanCeloni
