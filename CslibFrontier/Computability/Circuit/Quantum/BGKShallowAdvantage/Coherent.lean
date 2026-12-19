/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Circuit
public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Internal

/-!
# Coherent-circuit simulation engine for `bgkCoherentCircuit`

Internal proof engine (privately imported by `BGKShallowAdvantage.lean`) proving that the single
input-independent depth-6 circuit `bgkCoherentCircuit N` simulates
`bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N ++ bgkLayer4 N τ` on the work register `bgkWorkEmb N`
whenever the input register `bgkInEmb N` holds `bgkEncodeTags N τ`.

## Main results

* `Cslib.Quantum.Internal.simulatesOn_bgkCoherentCircuit`: exact matrix simulation of the 4-layer
  circuit by `bgkCoherentCircuit N` on any encoded tag assignment `bgkEncodeTags N τ`.
-/

public section

namespace Cslib.Quantum.Internal

open Finset Cslib.BitString
open scoped Cslib.Quantum.Internal

/-- Exact input-conditioned simulation relation on `3 * N + bgkQubits N` qubits. -/
@[expose] def SimulatesOn (N : ℕ) (xIn : Fin (3 * N) → Bool)
    (C : Circuit (3 * N + bgkQubits N)) (c : Circuit (bgkQubits N)) : Prop :=
  ∀ y x : Fin (3 * N + bgkQubits N) → Bool, x ∘ bgkInEmb N = xIn →
    (Circuit.matrix C : Matrix _ _ ℂ) y x =
      if y ∘ bgkInEmb N = xIn then
        (Circuit.matrix c : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N) (x ∘ bgkWorkEmb N)
      else 0

private theorem bgkEncodeTags_site_bit (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) (k : Fin 3) :
    bgkEncodeTags N τ ⟨3 * s.val + k.val, by omega⟩ = bgkTagEquiv (τ s) k := by
  simp only [bgkEncodeTags]
  have hd : (⟨(3 * s.val + k.val) / 3, by omega⟩ : Fin N) = s := by
    apply Fin.ext
    dsimp only
    omega
  have hm : (⟨(3 * s.val + k.val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = k := by
    apply Fin.ext
    dsimp only
    omega
  rw [hd, hm]

private theorem agreeOff_workEmb_iff (N : ℕ) (y x : Fin (3 * N + bgkQubits N) → Bool) :
    AgreeOff (bgkWorkEmb N) y x ↔ y ∘ bgkInEmb N = x ∘ bgkInEmb N := by
  refine ⟨fun h => funext fun i => h (bgkInEmb N i) fun q hq =>
      (bgkInEmb_ne_workEmb N i q) hq.symm, fun h j hj => ?_⟩
  have hjlt : j.val < 3 * N := by
    by_contra hge
    exact hj ⟨j.val - 3 * N, by omega⟩ (Fin.ext (by grind))
  have hjeq : j = bgkInEmb N ⟨j.val, hjlt⟩ := Fin.ext (by simp)
  rw [hjeq]
  exact congrFun h ⟨j.val, hjlt⟩

private theorem eq_of_agree_in_and_work {N : ℕ} {xIn : Fin (3 * N) → Bool}
    {y x : Fin (3 * N + bgkQubits N) → Bool}
    (hx : x ∘ bgkInEmb N = xIn) (hyin : y ∘ bgkInEmb N = xIn)
    (j : Fin (3 * N + bgkQubits N))
    (hwork : ∀ q, j = bgkWorkEmb N q → (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) :
    y j = x j := by
  by_cases hjlt : j.val < 3 * N
  · have hjeq : j = bgkInEmb N ⟨j.val, hjlt⟩ := Fin.ext (by simp)
    rw [hjeq]
    exact (congrFun hyin ⟨j.val, hjlt⟩).trans (congrFun hx ⟨j.val, hjlt⟩).symm
  · let q : Fin (bgkQubits N) := ⟨j.val - 3 * N, by omega⟩
    have hjeq : j = bgkWorkEmb N q := Fin.ext (by grind)
    simpa [hjeq] using hwork q hjeq

private theorem simulatesOn_nil (N : ℕ) (xIn : Fin (3 * N) → Bool) :
    SimulatesOn N xIn [] [] := fun y x hx => by
  simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [hx]
  · rw [ite_eq_right hyx]
    split_ifs with hyin hyw
    · exact absurd (funext fun j => eq_of_agree_in_and_work hx hyin j fun q _ => congrFun hyw q) hyx
    all_goals rfl

private theorem simulatesOn_append {N : ℕ} {xIn : Fin (3 * N) → Bool}
    {C₁ C₂ : Circuit (3 * N + bgkQubits N)} {c₁ c₂ : Circuit (bgkQubits N)}
    (h₁ : SimulatesOn N xIn C₁ c₁) (h₂ : SimulatesOn N xIn C₂ c₂) :
    SimulatesOn N xIn (C₁ ++ C₂) (c₁ ++ c₂) := fun y x hx => by
  simp only [Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
  have hterm (z : Fin (3 * N + bgkQubits N) → Bool) :
      (Circuit.matrix C₂ : Matrix _ _ ℂ) y z * (Circuit.matrix C₁ : Matrix _ _ ℂ) z x =
      if y ∘ bgkInEmb N = xIn then
        if AgreeOff (bgkWorkEmb N) z x then
          (Circuit.matrix c₂ : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N) (z ∘ bgkWorkEmb N) *
            (Circuit.matrix c₁ : Matrix _ _ ℂ) (z ∘ bgkWorkEmb N) (x ∘ bgkWorkEmb N)
        else 0
      else 0 := by
    rw [h₁ z x hx]
    by_cases hzin : z ∘ bgkInEmb N = xIn
    · have hag : AgreeOff (bgkWorkEmb N) z x := (agreeOff_workEmb_iff N z x).2 (hzin.trans hx.symm)
      rw [ite_eq_left hzin, h₂ y z hzin, ite_eq_left hag]
      split_ifs <;> simp
    · have hnag : ¬ AgreeOff (bgkWorkEmb N) z x := fun h =>
        hzin (((agreeOff_workEmb_iff N z x).1 h).trans hx)
      rw [ite_eq_right hzin, mul_zero, ite_eq_right hnag]
      split_ifs <;> rfl
  simp_rw [hterm]
  split_ifs with hyin
  · exact sum_agreeOff_comp (bgkWorkEmb N) x fun w =>
      (Circuit.matrix c₂ : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N) w *
        (Circuit.matrix c₁ : Matrix _ _ ℂ) w (x ∘ bgkWorkEmb N)
  · simp

private theorem simulatesOn_of_mapWires (N : ℕ) (xIn : Fin (3 * N) → Bool)
    (c : Circuit (bgkQubits N)) :
    SimulatesOn N xIn (Circuit.mapWires (bgkWorkEmb N) c) c := fun y x hx => by
  rw [Circuit.matrix_mapWires]
  exact if_congr ((agreeOff_workEmb_iff N y x).trans (by rw [hx])) rfl rfl

private theorem simulatesOn_congr_right {N : ℕ} {xIn : Fin (3 * N) → Bool}
    {C : Circuit (3 * N + bgkQubits N)} {c₁ c₂ : Circuit (bgkQubits N)}
    (h : SimulatesOn N xIn C c₁) (heq : Circuit.matrix c₁ = Circuit.matrix c₂) :
    SimulatesOn N xIn C c₂ := fun y x hx => by
  rw [h y x hx, congrArg Subtype.val heq]

private theorem simulatesOn_list_flatMap {α : Type*} (N : ℕ) (xIn : Fin (3 * N) → Bool)
    (L : List α) (F : α → Circuit (3 * N + bgkQubits N)) (f : α → Circuit (bgkQubits N))
    (h : ∀ a ∈ L, SimulatesOn N xIn (F a) (f a)) :
    SimulatesOn N xIn (L.flatMap F) (L.flatMap f) := by
  induction L with
  | nil => exact simulatesOn_nil N xIn
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact simulatesOn_append (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem layer3_agree_iff (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N)
    (w : Fin (3 + 2) ↪ Fin (3 * N + bgkQubits N))
    (hwin : ∀ k : Fin 3, w ⟨k.val, by omega⟩ = bgkInEmb N ⟨3 * s.val + k.val, by omega⟩)
    (hwwk : ∀ t : Fin 2, w ⟨3 + t.val, by omega⟩ =
      bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s)))
    {y x : Fin (3 * N + bgkQubits N) → Bool} (hx : x ∘ bgkInEmb N = bgkEncodeTags N τ) :
    ((∀ j, (¬ ∃ i, w i = j) → y j = x j) ∧
      (fun i : Fin 3 => (y ∘ w) ⟨i.val, by omega⟩) =
      (fun i : Fin 3 => (x ∘ w) ⟨i.val, by omega⟩)) ↔
    (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧
      ∀ q, (¬ ∃ i : Fin 2, bgkEvenPairWires N s i = q) →
        (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) := by
  have hctrl (z : Fin (3 * N + bgkQubits N) → Bool) (hz : z ∘ bgkInEmb N = bgkEncodeTags N τ) :
      (fun i : Fin 3 => (z ∘ w) ⟨i.val, by omega⟩) = bgkTagEquiv (τ s) := funext fun k => by
    simp only [Function.comp_apply, hwin k]
    exact (congrFun hz ⟨3 * s.val + k.val, by omega⟩).trans (bgkEncodeTags_site_bit N τ s k)
  have hpair (t : Fin 2) : bgkEvenPairWires N s t = bgkTrackQubit N t (bgkSitePos N s) := by
    fin_cases t <;> rfl
  refine ⟨fun ⟨hout, hceq⟩ => ⟨funext fun idx => ?_, fun q hq => ?_⟩,
    fun ⟨hyin, hwork⟩ => ⟨fun j hj => ?_, (hctrl y hyin).trans (hctrl x hx).symm⟩⟩
  · rw [← congrFun hx idx]
    by_cases hmem : ∃ i, w i = bgkInEmb N idx
    · obtain ⟨i, hi⟩ := hmem
      have hi3 : i.val < 3 := by
        by_contra hge
        have hwk := hwwk ⟨i.val - 3, by omega⟩
        have heq : (⟨3 + (i.val - 3), by omega⟩ : Fin (3 + 2)) = i := by
          apply Fin.ext
          dsimp only
          omega
        rw [heq, hi] at hwk
        exact bgkInEmb_ne_workEmb N idx _ hwk
      simpa [Function.comp, hi] using congrFun hceq ⟨i.val, hi3⟩
    · exact hout (bgkInEmb N idx) hmem
  · refine hout (bgkWorkEmb N q) fun ⟨i, hi⟩ => hq ?_
    have hge : 3 ≤ i.val := by
      by_contra hlt
      have hin := hwin ⟨i.val, by omega⟩
      rw [hi] at hin
      exact bgkInEmb_ne_workEmb N _ q hin.symm
    have hwk := hwwk ⟨i.val - 3, by omega⟩
    have heq : (⟨3 + (i.val - 3), by omega⟩ : Fin (3 + 2)) = i := by
      apply Fin.ext
      dsimp only
      omega
    rw [heq, hi] at hwk
    exact ⟨⟨i.val - 3, by omega⟩, (hpair _).trans ((bgkWorkEmb N).injective hwk).symm⟩
  · refine eq_of_agree_in_and_work hx hyin j fun q hjeq => hwork q fun ⟨i, hi⟩ => hj ?_
    refine ⟨⟨3 + i.val, by omega⟩, ?_⟩
    rw [hwwk i, ← hpair i, hi, ← hjeq]

private theorem simulatesOn_layer3_gate (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N)
    (g : Gate (3 + 2)) (w : Fin (3 + 2) ↪ Fin (3 * N + bgkQubits N))
    (hwin : ∀ k : Fin 3, w ⟨k.val, by omega⟩ = bgkInEmb N ⟨3 * s.val + k.val, by omega⟩)
    (hwwk : ∀ t : Fin 2, w ⟨3 + t.val, by omega⟩ =
      bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s)))
    (hg : ∀ y x, (g : Matrix (Fin (3 + 2) → Bool) (Fin (3 + 2) → Bool) ℂ) y x =
      if (fun i : Fin 3 => y ⟨i.val, by omega⟩) = (fun i : Fin 3 => x ⟨i.val, by omega⟩) then
        (bgkEvenSiteGate (bgkTagEquiv.symm fun i => x ⟨i.val, by omega⟩) :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (fun j => y ⟨3 + j.val, by omega⟩) (fun j => x ⟨3 + j.val, by omega⟩)
      else 0) :
    SimulatesOn N (bgkEncodeTags N τ) [⟨3 + 2, g, w⟩]
      [⟨2, bgkEvenSiteGate (τ s), bgkEvenPairWires N s⟩] := fun y x hx => by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, hg]
  have hxctrl : (fun i : Fin 3 => (x ∘ w) ⟨i.val, by omega⟩) = bgkTagEquiv (τ s) :=
    funext fun k => by
      simp only [Function.comp_apply, hwin k]
      exact (congrFun hx ⟨3 * s.val + k.val, by omega⟩).trans (bgkEncodeTags_site_bit N τ s k)
  have hval_eq :
      (bgkEvenSiteGate (bgkTagEquiv.symm fun i : Fin 3 => (x ∘ w) ⟨i.val, by omega⟩) :
          Matrix _ _ ℂ)
        (fun j : Fin 2 => (y ∘ w) ⟨3 + j.val, by omega⟩)
        (fun j : Fin 2 => (x ∘ w) ⟨3 + j.val, by omega⟩) =
      (bgkEvenSiteGate (τ s) : Matrix _ _ ℂ) (y ∘ bgkWorkEmb N ∘ bgkEvenPairWires N s)
        (x ∘ bgkWorkEmb N ∘ bgkEvenPairWires N s) := by
    rw [hxctrl, bgkTagEquiv.symm_apply_apply]
    exact congrArg₂ (bgkEvenSiteGate (τ s) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (funext fun j => by
        simp only [Function.comp_apply, hwwk j]
        fin_cases j <;> rfl)
      (funext fun j => by
        simp only [Function.comp_apply, hwwk j]
        fin_cases j <;> rfl)
  rw [← ite_and, ← ite_and]
  exact if_congr (layer3_agree_iff N τ s w hwin hwwk hx) hval_eq rfl

private theorem coherentOdd_agree_iff {N : ℕ} {τ : Fin N → BGKSiteTag} {t : Fin 2}
    {s : Fin (N - 1)} {y x : Fin (3 * N + bgkQubits N) → Bool}
    (hx : x ∘ bgkInEmb N = bgkEncodeTags N τ) :
    let ctrlQ : Fin (3 * N + bgkQubits N) := bgkInEmb N ⟨3 * s.val, by omega⟩
    let tgtQ : Fin (bgkQubits N) := bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩
    ((∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ) (bgkInEmb_ne_workEmb N _ _) i = j) →
        y j = x j) ∧ y ctrlQ = bgkTagEquiv (τ ⟨s.val, by omega⟩) 0) ↔
    (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧
      ∀ q, q ≠ tgtQ → (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) := by
  intro ctrlQ tgtQ
  have hctrl (z : Fin (3 * N + bgkQubits N) → Bool) (hz : z ∘ bgkInEmb N = bgkEncodeTags N τ) :
      z ctrlQ = bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 := by
    simpa [ctrlQ, Function.comp, Nat.add_zero] using
      (congrFun hz ⟨3 * s.val, by omega⟩).trans (bgkEncodeTags_site_bit N τ ⟨s.val, by omega⟩ 0)
  refine ⟨fun ⟨hout, hyc⟩ => ⟨funext fun idx => ?_, fun q hne => ?_⟩,
    fun ⟨hyin, hyw⟩ => ⟨fun j hj => eq_of_agree_in_and_work hx hyin j fun q hjeq =>
      hyw q fun hq => hj ⟨1, hq ▸ hjeq.symm⟩, hctrl y hyin⟩⟩
  · by_cases heq : bgkInEmb N idx = ctrlQ
    · rw [Function.comp_apply, heq, hyc, (bgkInEmb N).injective heq]
      simpa [Nat.add_zero] using (bgkEncodeTags_site_bit N τ ⟨s.val, by omega⟩ 0).symm
    · rw [← congrFun hx idx]
      refine hout (bgkInEmb N idx) fun ⟨i, hi⟩ => ?_
      fin_cases i
      · exact heq hi.symm
      · exact (bgkInEmb_ne_workEmb N idx tgtQ) hi.symm
  · exact hout (bgkWorkEmb N q) fun ⟨i, hi⟩ => by
      fin_cases i
      · exact (bgkInEmb_ne_workEmb N _ q) hi
      · exact hne ((bgkWorkEmb N).injective hi).symm

private theorem simulatesOn_coherentOdd_gate (N : ℕ) (τ : Fin N → BGKSiteTag) (t : Fin 2)
    (s : Fin (N - 1)) :
    SimulatesOn N (bgkEncodeTags N τ)
      [⟨2, Gate.controlled Gate.hadamard, wire2
        (bgkInEmb N ⟨3 * s.val, by omega⟩)
        (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩))
        (bgkInEmb_ne_workEmb N _ _)⟩]
      (if bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 then
        [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩]
      else []) := fun y x hx => by
  let ctrlQ : Fin (3 * N + bgkQubits N) := bgkInEmb N ⟨3 * s.val, by omega⟩
  let tgtQ : Fin (bgkQubits N) := bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩
  have hxctrl : x ctrlQ = bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 := by
    simpa [ctrlQ, Function.comp, Nat.add_zero] using
      (congrFun hx ⟨3 * s.val, by omega⟩).trans (bgkEncodeTags_site_bit N τ ⟨s.val, by omega⟩ 0)
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
    Gate.controlled_apply, Function.comp_apply, wire2_zero, wire2_one]
  change (if ∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ) _ i = j) → y j = x j then
      if y ctrlQ = x ctrlQ then
        if x ctrlQ = true then
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (bgkWorkEmb N tgtQ))
            (fun _ => x (bgkWorkEmb N tgtQ))
        else if y (bgkWorkEmb N tgtQ) = x (bgkWorkEmb N tgtQ) then 1 else 0
      else 0
    else 0) = _
  rw [hxctrl]
  have hag := coherentOdd_agree_iff (t := t) (s := s) (y := y) hx
  cases hbit : bgkTagEquiv (τ ⟨s.val, by omega⟩) 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply]
    rw [hbit] at hag
    have hiff : (((∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ)
            (bgkInEmb_ne_workEmb N _ _) i = j) → y j = x j) ∧ y ctrlQ = false) ∧
        y (bgkWorkEmb N tgtQ) = x (bgkWorkEmb N tgtQ)) ↔
        (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧ y ∘ bgkWorkEmb N = x ∘ bgkWorkEmb N) :=
      ⟨fun ⟨h1, hyt⟩ => ⟨(hag.1 h1).1, funext fun q =>
          if hq : q = tgtQ then hq ▸ hyt else (hag.1 h1).2 q hq⟩,
        fun ⟨hyin, hyw⟩ => ⟨hag.2 ⟨hyin, fun q _ => congrFun hyw q⟩, congrFun hyw tgtQ⟩⟩
    rw [← ite_and, ← ite_and, ← ite_and, if_congr hiff rfl rfl]
  · simp only [↓reduceIte, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix_apply]
    rw [hbit] at hag
    have hiff : ((∀ j, (¬ ∃ i : Fin 2, wire2 ctrlQ (bgkWorkEmb N tgtQ)
          (bgkInEmb_ne_workEmb N _ _) i = j) → y j = x j) ∧ y ctrlQ = true) ↔
        (y ∘ bgkInEmb N = bgkEncodeTags N τ ∧
          ∀ q, (¬ ∃ i : Fin 1, wire1 tgtQ i = q) →
            (y ∘ bgkWorkEmb N) q = (x ∘ bgkWorkEmb N) q) :=
      hag.trans (and_congr_right fun _ =>
        ⟨fun h q hq => h q fun heq => hq ⟨0, heq.symm⟩,
         fun h q hne => h q fun ⟨_, hi⟩ => hne hi.symm⟩)
    rw [← ite_and, ← ite_and, if_congr hiff rfl rfl]
    rfl

private theorem perm_flatMap_append {α β : Type*} (L : List α) (a b : α → List β) :
    (L.flatMap fun s => a s ++ b s).Perm (L.flatMap a ++ L.flatMap b) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine (List.Perm.append_left (a s) (List.Perm.append_left (b s) ih)).trans ?_
    refine List.Perm.append_left (a s) ?_
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := b s) (l₂ := L.flatMap a)).append_right (L.flatMap b)

private theorem wire2_evenSiteGate_matrix_eq {m : ℕ} (q₀ q₁ : Fin m) (hne : q₀ ≠ q₁)
    (tag : BGKSiteTag) :
    Circuit.matrix [⟨2, bgkEvenSiteGate tag, wire2 q₀ q₁ hne⟩] =
      match tag with
      | .off => Circuit.matrix []
      | .path => Circuit.matrix [⟨1, Gate.hadamard, wire1 q₀⟩, ⟨1, Gate.hadamard, wire1 q₁⟩]
      | .alice r => Circuit.matrix [⟨2, rowGate r, wire2 q₀ q₁ hne⟩]
      | .bob c => Circuit.matrix [⟨2, colGate c, wire2 q₀ q₁ hne⟩] := by
  cases tag with
  | off =>
    apply Subtype.ext
    ext y x
    simp only [bgkEvenSiteGate, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      placed_wire2_matrix_apply, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      simp
    · rw [ite_eq_right hyx]
      split_ifs with hout h2
      · exact absurd (funext fun j =>
          if h0 : j = q₀ then h0 ▸ congrFun h2 0
          else if h1 : j = q₁ then h1 ▸ congrFun h2 1
          else hout j h0 h1) hyx
      all_goals rfl
  | path =>
    apply Subtype.ext
    ext y x
    have hL := singleLayer_hadamard_list_matrix [q₀, q₁] (by simp [hne]) y x
    simp only [List.map_cons, List.map_nil] at hL
    rw [hL]
    simp only [bgkEvenSiteGate, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      placed_wire2_matrix_apply, Submonoid.coe_mul, hadamardLeft_mul_hadamardRight,
      List.length_cons, List.length_nil, Nat.zero_add, List.toFinset_cons, List.toFinset_nil]
    refine if_congr ⟨fun h q hq => h q (by simp_all) (by simp_all),
      fun h q h0 h1 => h q (by simp [h0, h1])⟩ ?_ rfl
    rw [show (1 + 1 : ℕ) = 2 from rfl, pow_two, inv_sqrt_two_mul_self,
      Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp), Finset.prod_empty,
      mul_one, ← ofReal_signVal_xor]
  | alice _ | bob _ => rfl

private noncomputable def bgkEvenSiteUnpacked (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    Circuit (bgkQubits N) :=
  match τ s with
  | .off => []
  | .path =>
      [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 (bgkSitePos N s))⟩,
       ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 (bgkSitePos N s))⟩]
  | .alice r => [⟨2, rowGate r, bgkEvenPairWires N s⟩]
  | .bob c => [⟨2, colGate c, bgkEvenPairWires N s⟩]

private noncomputable def bgkOddSite (N : ℕ) (τ : Fin N → BGKSiteTag) (t : Fin 2) (s : Fin N) :
    Circuit (bgkQubits N) :=
  if hs : s.val + 1 < N then
    if bgkTagEquiv (τ s) 0 then
      [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩]
    else []
  else []

private theorem bgkLayer4_perm_split (N : ℕ) (τ : Fin N → BGKSiteTag) :
    (bgkLayer4 N τ).Perm
      ((List.finRange N).flatMap (bgkEvenSiteUnpacked N τ) ++
        (List.finRange N).flatMap (bgkOddSite N τ 0) ++
        (List.finRange N).flatMap (bgkOddSite N τ 1)) := by
  have hsite (s : Fin N) :
      bgkSiteLayer4 N τ s =
        bgkEvenSiteUnpacked N τ s ++ (bgkOddSite N τ 0 s ++ bgkOddSite N τ 1 s) := by
    dsimp only [bgkSiteLayer4, bgkOddHadamards, bgkEvenSiteUnpacked, bgkOddSite]
    cases τ s with
    | off => simp [bgkTagEquiv]
    | path => by_cases hs : s.val + 1 < N <;> simp [hs, bgkTagEquiv]
    | alice r =>
      have hb : bgkTagEquiv (.alice r) 0 = true := by fin_cases r <;> rfl
      by_cases hs : s.val + 1 < N <;> simp [hs, hb]
    | bob c =>
      have hb : bgkTagEquiv (.bob c) 0 = false := by fin_cases c <;> rfl
      simp [hb]
  rw [bgkLayer4, show (List.finRange N).flatMap (bgkSiteLayer4 N τ) =
      (List.finRange N).flatMap fun s =>
        bgkEvenSiteUnpacked N τ s ++ (bgkOddSite N τ 0 s ++ bgkOddSite N τ 1 s) from
    List.flatMap_congr fun s _ => hsite s, List.append_assoc]
  exact (perm_flatMap_append _ (bgkEvenSiteUnpacked N τ) _).trans
    (List.Perm.append_left _ (perm_flatMap_append _ (bgkOddSite N τ 0) (bgkOddSite N τ 1)))

private theorem bgkLayer4_matrix_eq_split (N : ℕ) (τ : Fin N → BGKSiteTag) :
    let evenC : Circuit (bgkQubits N) :=
      (List.finRange N).flatMap fun s => [⟨2, bgkEvenSiteGate (τ s), bgkEvenPairWires N s⟩]
    let oddC (t : Fin 2) : Circuit (bgkQubits N) :=
      (List.finRange (N - 1)).flatMap fun s =>
        if bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 then
          [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩]
        else []
    Circuit.matrix (evenC ++ oddC 0 ++ oddC 1) = Circuit.matrix (bgkLayer4 N τ) := by
  intro evenC oddC
  have hodd_eq (t : Fin 2) : (List.finRange N).flatMap (bgkOddSite N τ t) = oddC t := by
    cases N with
    | zero => simp [oddC]
    | succ k =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
        show bgkOddSite (k + 1) τ t (Fin.last k) = [] by simp [bgkOddSite, Fin.last],
        List.append_nil]
      refine List.flatMap_congr fun s _ => ?_
      have hcast : Fin.castSucc s = (⟨s.val, by omega⟩ : Fin (k + 1)) := rfl
      simp [bgkOddSite, s.isLt, hcast]
  have hev_eq : ∀ L : List (Fin N),
      Circuit.matrix (L.flatMap fun s => [⟨2, bgkEvenSiteGate (τ s), bgkEvenPairWires N s⟩]) =
        Circuit.matrix (L.flatMap (bgkEvenSiteUnpacked N τ)) := fun L => by
    induction L with
    | nil => rfl
    | cons s L ih =>
      rw [List.flatMap_cons, List.flatMap_cons, Circuit.matrix_append, Circuit.matrix_append, ih]
      congr 1
      rw [bgkEvenPairWires, wire2_evenSiteGate_matrix_eq]
      dsimp only [bgkEvenSiteUnpacked]
      cases τ s <;> rfl
  rw [matrix_eq_of_perm_disjoint (bgkLayer4_perm_split N τ) (isDisjointLayer_layer4 N τ),
    hodd_eq 0, hodd_eq 1, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append,
    Circuit.matrix_append, hev_eq (List.finRange N)]

/-- Exact simulation of `bgkLayer1 ++ bgkLayer2 ++ bgkLayer3 ++ bgkLayer4` by
`bgkCoherentCircuit N` on any encoded tag assignment `bgkEncodeTags N τ`, derived solely from
the public structural specifications of `bgkCoherentLayeredCircuit N`. -/
theorem simulatesOn_bgkCoherentCircuit (N : ℕ) (τ : Fin N → BGKSiteTag) :
    SimulatesOn N (bgkEncodeTags N τ) (bgkCoherentCircuit N)
      (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N ++ bgkLayer4 N τ) := by
  have hlen := bgkCoherentLayeredCircuit_depth N
  obtain ⟨L0, L1, L2, L3, L4, L5, hlist⟩ : ∃ L0 L1 L2 L3 L4 L5,
      bgkCoherentLayeredCircuit N = [L0, L1, L2, L3, L4, L5] := by
    match h : bgkCoherentLayeredCircuit N, hlen with
    | [L0, L1, L2, L3, L4, L5], _ => exact ⟨L0, L1, L2, L3, L4, L5, rfl⟩
  have htake := bgkCoherentLayeredCircuit_take_three N
  rw [hlist, bgkLayeredCircuit_eq] at htake
  simp only [List.take, List.map_cons, List.map_nil, List.cons.injEq, and_true] at htake
  obtain ⟨hL0, hL1, hL2⟩ := htake
  obtain ⟨gs, ws, hL3, hwin, hwwk, hgs⟩ := bgkCoherentLayeredCircuit_layer3 N
  have hL4 := bgkCoherentLayeredCircuit_oddLayer N 0
  have hL5 := bgkCoherentLayeredCircuit_oddLayer N 1
  rw [hlist] at hL3 hL4 hL5
  have hmap_flat {k : ℕ} (L : List (Fin k)) (f : Fin k → PlacedGate (3 * N + bgkQubits N)) :
      L.map f = L.flatMap fun a => [f a] := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hsim4 : SimulatesOn N (bgkEncodeTags N τ) L3
      ((List.finRange N).flatMap fun s => [⟨2, bgkEvenSiteGate (τ s), bgkEvenPairWires N s⟩]) := by
    rw [Option.some.inj hL3, hmap_flat]
    refine simulatesOn_list_flatMap N _ (List.finRange N) _ _ fun s _ =>
      simulatesOn_layer3_gate N τ s (gs s) (ws s) (hwin s) (hwwk s) fun y x => ?_
    rw [hgs s y x]
    split_ifs
    · cases bgkTagEquiv.symm fun i => x ⟨i.val, by omega⟩ with
      | off | path => rfl
      | alice r => fin_cases r <;> rfl
      | bob c => fin_cases c <;> rfl
    · rfl
  have hsimOdd (t : Fin 2) : SimulatesOn N (bgkEncodeTags N τ)
      ((List.finRange (N - 1)).map fun s =>
        ⟨2, Gate.controlled Gate.hadamard, wire2
          (bgkInEmb N ⟨3 * s.val, by omega⟩)
          (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩))
          (bgkInEmb_ne_workEmb N _ _)⟩)
      ((List.finRange (N - 1)).flatMap fun s =>
        if bgkTagEquiv (τ ⟨s.val, by omega⟩) 0 then
          [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩]
        else []) := by
    rw [hmap_flat]
    exact simulatesOn_list_flatMap N _ (List.finRange (N - 1)) _ _
      fun s _ => simulatesOn_coherentOdd_gate N τ t s
  rw [show bgkCoherentCircuit N = (L0 ++ L1 ++ L2) ++ (L3 ++ L4 ++ L5) by
    rw [bgkCoherentCircuit, hlist]
    simp [List.append_assoc]]
  refine simulatesOn_append (by
    rw [hL0, hL1, hL2]
    exact simulatesOn_append
      (simulatesOn_append (simulatesOn_of_mapWires N _ _) (simulatesOn_of_mapWires N _ _))
      (simulatesOn_of_mapWires N _ _)) ?_
  exact simulatesOn_congr_right
    (simulatesOn_append
      (simulatesOn_append hsim4 ((Option.some.inj hL4) ▸ hsimOdd 0))
      ((Option.some.inj hL5) ▸ hsimOdd 1))
    (bgkLayer4_matrix_eq_split N τ)

end Cslib.Quantum.Internal
