/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.ZPP
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.RP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic logspace upper bounds (`CL ⊆ ZPP` and corollaries)

Proves `Cslib.Complexity.CL ⊆ Cslib.Complexity.ZPP` and its downstream complexity inclusions
directly on the canonical deterministic catalytic Turing machine model defined in
`CslibFrontier.Computability.Complexity.Classes.CatalyticSpace`
[BuhrmanCleveKouckyLoffSpeelman2014].

Keeping the `c` catalytic cells strictly binary (`2^c` states rather than `3^c`) is essential for
Buhrman–Cleve–Koucký–Loff–Speelman's trajectory-disjointness bound: because the machine is
deterministic and restores `τ` upon halting, the runs from distinct initial catalytic strings `τ`
never merge on `(state, inputPos, workTapes, workTapePos)` (ignoring write-only `output`). Hence
the sum of first-halting times over all `τ ∈ {0, 1}^c` is at most `C_clean · 2^c`, so by Markov's
inequality at least half of all `τ ∈ {0, 1}^c` halt within `< 2 · C_clean` steps. Simulating the
catalytic machine on `encProd enc encBits (a, τ) = delimit (enc a) ++ τ` via an explicit
`(k + 1)`-tape `preloadSimTM` and `Turing.MultiTapeTM.Universal.runBool` proves **`CL ⊆ ZPP`**.

## Main results

* `Cslib.Complexity.CL_subset_ZPP`: **`CL ⊆ ZPP`**
  [BuhrmanCleveKouckyLoffSpeelman2014].
* `Cslib.Complexity.CL_subset_RP`,
  `Cslib.Complexity.CL_subset_coRP`,
  `Cslib.Complexity.CL_subset_NP_inter_coNP`,
  `Cslib.Complexity.CL_subset_BPP`,
  `Cslib.Complexity.CL_subset_PPolyOn`,
  `Cslib.Complexity.CL_subset_PSPACE`: immediate inclusions
  through `ZPP`.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Finset

/-! ### Trajectory-disjointness and Markov runtime bound -/

private theorem cleanTape_eq_none_of_gt {k : ℕ} {State : Type*}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) (s : ℕ)
    (hwin : ∀ t, CleanInWindow s (tm.step^[t] (catalyticInit tm w τ))) :
    ∀ (t : ℕ) (i : Fin k) (z : ℤ), s < z.natAbs →
      (tm.step^[t] (catalyticInit tm w τ)).workTapes i.castSucc z = none
  | 0, i, _, _ => by simp [catalyticInit, Fin.castSucc_ne_last]
  | t + 1, i, z, hz => by
    simp only [Function.iterate_succ_apply']
    cases hq : (tm.step^[t] (catalyticInit tm w τ)).state with
    | none =>
      rw [step_of_halt hq]
      exact cleanTape_eq_none_of_gt tm w τ s hwin t i z hz
    | some q =>
      rw [step_workTapes_of_state hq]
      cases ((tm.tr q _ _).workTapes i.castSucc).1 with
      | none => exact cleanTape_eq_none_of_gt tm w τ s hwin t i z hz
      | some sym =>
        have hpos : ((tm.step^[t] (catalyticInit tm w τ)).workTapePos i.castSucc).natAbs ≤ s :=
          hwin t i
        have hne : z ≠ (tm.step^[t] (catalyticInit tm w τ)).workTapePos i.castSucc := by
          intro heq; subst heq; omega
        dsimp only
        rw [Function.update_of_ne hne]
        exact cleanTape_eq_none_of_gt tm w τ s hwin t i z hz

/-- Steps depend only on `(state, inputPos, workTapes, workTapePos)`, never on write-only
`output`. -/
private theorem step_iterate_core_eq {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM k Bool State) (d : ℕ) {c₁ c₂ : Cfg k Bool State w}
    (hs : c₁.state = c₂.state) (hi : c₁.inputPos = c₂.inputPos)
    (ht : c₁.workTapes = c₂.workTapes) (hp : c₁.workTapePos = c₂.workTapePos) :
    (tm.step^[d] c₁).state = (tm.step^[d] c₂).state ∧
    (tm.step^[d] c₁).inputPos = (tm.step^[d] c₂).inputPos ∧
    (tm.step^[d] c₁).workTapes = (tm.step^[d] c₂).workTapes ∧
    (tm.step^[d] c₁).workTapePos = (tm.step^[d] c₂).workTapePos := by
  let c₀ : Cfg k Bool State w := { c₁ with output := [] }
  have h1 : c₁ = c₀.prependOutput c₁.output := Cfg.ext rfl rfl rfl rfl (by simp [c₀])
  have h2 : c₂ = c₀.prependOutput c₂.output :=
    Cfg.ext hs.symm hi.symm ht.symm hp.symm (by simp [c₀])
  have hr1 : tm.step^[d] c₁ = (tm.step^[d] c₀).prependOutput c₁.output := by
    have h := runFrom_map (tm.toMultiTapeNTM.prependOutputHom c₁.output) c₀ d
    change tm.step^[d] (c₀.prependOutput c₁.output) = (tm.step^[d] c₀).prependOutput c₁.output at h
    rwa [← h1] at h
  have hr2 : tm.step^[d] c₂ = (tm.step^[d] c₀).prependOutput c₂.output := by
    have h := runFrom_map (tm.toMultiTapeNTM.prependOutputHom c₂.output) c₀ d
    change tm.step^[d] (c₀.prependOutput c₂.output) = (tm.step^[d] c₀).prependOutput c₂.output at h
    rwa [← h2] at h
  rw [hr1, hr2]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem step_iterate_eq_of_halted {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM k Bool State) {cfg : Cfg k Bool State w} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hh : (tm.step^[t₁] cfg).state = none) :
    tm.step^[t₂] cfg = tm.step^[t₁] cfg := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), step_of_halt hh]

private abbrev CleanCode (k : ℕ) (State : Type) (n s c : ℕ) : Type :=
  Option State × Fin (n + 2) × (Fin k → Fin (2 * s + 1)) ×
    (Fin k → Fin (2 * s + 1) → Option Bool) × Fin (c + 2)

private def cleanCard (k cardState n s c : ℕ) : ℕ :=
  (cardState + 1) * (n + 2) * (2 * s + 1) ^ k * 3 ^ (k * (2 * s + 1)) * (c + 2)

private theorem card_cleanCode (k : ℕ) (State : Type) [Fintype State] (n s c : ℕ) :
    Fintype.card (CleanCode k State n s c) = cleanCard k (Fintype.card State) n s c := by
  simp only [CleanCode, cleanCard, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Nat.pow_mul]
  ring

/-- **BCKLS trajectory-disjointness + Markov bound**: for any catalytic machine on input `w` with
clean window `s` and binary catalytic length `c`, at least half of all `τ : Fin c → Bool` halt
strictly before `2 * cleanCard k (Fintype.card State) w.length s c` steps. -/
private theorem catalytic_markov_fast_count {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (hwin : ∀ τ : Fin c → Bool, ∀ t,
      CleanInWindow s (tm.step^[t] (catalyticInit tm w (List.ofFn τ))))
    (hcat : ∀ τ : Fin c → Bool, ∀ t, IsBinaryCatalytic c
      ((tm.step^[t] (catalyticInit tm w (List.ofFn τ))).workTapes (Fin.last k))
      ((tm.step^[t] (catalyticInit tm w (List.ofFn τ))).workTapePos (Fin.last k)))
    (hhalt : ∀ τ : Fin c → Bool, ∃ T,
      (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted ∧
      (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).workTapes (Fin.last k) =
        catalyticTape (List.ofFn τ)) :
    let B := 2 * cleanCard k (Fintype.card State) w.length s c
    2 ^ c ≤ 2 * (Finset.univ.filter fun τ : Fin c → Bool =>
      ∃ T < B, (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted).card := by
  classical
  have hex (τ : Fin c → Bool) :
      ∃ T, (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted :=
    let ⟨T, hT, _⟩ := hhalt τ; ⟨T, hT⟩
  let firstHalt : (Fin c → Bool) → ℕ := fun τ => Nat.find (hex τ)
  have hfirst_spec (τ : Fin c → Bool) :
      (tm.step^[firstHalt τ] (catalyticInit tm w (List.ofFn τ))).Halted :=
    Nat.find_spec (hex τ)
  have hfirst_rest (τ : Fin c → Bool) :
      (tm.step^[firstHalt τ] (catalyticInit tm w (List.ofFn τ))).workTapes (Fin.last k) =
        catalyticTape (List.ofFn τ) := by
    obtain ⟨T, hT, hrest⟩ := hhalt τ
    have hle : firstHalt τ ≤ T := Nat.find_min' (hex τ) hT
    rw [← step_iterate_eq_of_halted tm hle (hfirst_spec τ)]
    exact hrest
  let encode : (Σ τ : Fin c → Bool, Fin (firstHalt τ + 1)) →
      CleanCode k State w.length s c × (Fin c → Bool) := fun ⟨τ, t⟩ =>
    let cfg := tm.step^[t.val] (catalyticInit tm w (List.ofFn τ))
    ((cfg.state,
      cfg.inputPos,
      fun i : Fin k => ⟨(cfg.workTapePos i.castSucc + s).toNat, by
        have h : (cfg.workTapePos i.castSucc).natAbs ≤ s := hwin τ t.val i
        omega⟩,
      fun i : Fin k => fun j : Fin (2 * s + 1) => cfg.workTapes i.castSucc ((j.val : ℤ) - s),
      ⟨(cfg.workTapePos (Fin.last k) + 1).toNat, by
        have h1 : -1 ≤ cfg.workTapePos (Fin.last k) := (hcat τ t.val).1
        have h2 : cfg.workTapePos (Fin.last k) ≤ c := (hcat τ t.val).2.1
        omega⟩),
     fun j : Fin c => (cfg.workTapes (Fin.last k) (j.val : ℤ)).getD false)
  have hinj : Function.Injective encode := by
    rintro ⟨τ₁, t₁⟩ ⟨τ₂, t₂⟩ heq
    simp only [encode, Prod.mk.injEq] at heq
    obtain ⟨⟨hstate, hinPos, hcleanPos, hcleanTape, hcatPos⟩, hcatBits⟩ := heq
    set c₁ := tm.step^[t₁.val] (catalyticInit tm w (List.ofFn τ₁))
    set c₂ := tm.step^[t₂.val] (catalyticInit tm w (List.ofFn τ₂))
    have hwp : c₁.workTapePos = c₂.workTapePos := by
      funext idx
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · have h1 : -1 ≤ c₁.workTapePos (Fin.last k) := (hcat τ₁ t₁.val).1
        have h2 : -1 ≤ c₂.workTapePos (Fin.last k) := (hcat τ₂ t₂.val).1
        have hv : (c₁.workTapePos (Fin.last k) + 1).toNat =
            (c₂.workTapePos (Fin.last k) + 1).toNat := congrArg Fin.val hcatPos
        omega
      · have h1 : (c₁.workTapePos i.castSucc).natAbs ≤ s := hwin τ₁ t₁.val i
        have h2 : (c₂.workTapePos i.castSucc).natAbs ≤ s := hwin τ₂ t₂.val i
        have hv : (c₁.workTapePos i.castSucc + s).toNat =
            (c₂.workTapePos i.castSucc + s).toNat := congrArg (fun f => (f i).val) hcleanPos
        omega
    have hwt : c₁.workTapes = c₂.workTapes := by
      funext idx z
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · have h1 := (hcat τ₁ t₁.val).2.2 z
        have h2 := (hcat τ₂ t₂.val).2.2 z
        by_cases hz : 0 ≤ z ∧ z < c
        · simp only [hz, and_self, ↓reduceIte] at h1 h2
          have hb := congrFun hcatBits ⟨z.toNat, by omega⟩
          dsimp only [c₁, c₂] at hb ⊢
          have hzcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.1
          rw [hzcast] at hb
          obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp h1
          obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp h2
          simp only [hb1, hb2, Option.getD_some] at hb
          rw [hb1, hb2, hb]
        · simp only [hz, ↓reduceIte] at h1 h2
          rw [h1, h2]
      · by_cases hz : z.natAbs ≤ s
        · have hj := congrFun (congrFun hcleanTape i) ⟨(z + s).toNat, by omega⟩
          have hzcast : (((z + s).toNat : ℕ) : ℤ) - s = z := by omega
          simpa only [hzcast] using hj
        · rw [cleanTape_eq_none_of_gt tm w (List.ofFn τ₁) s (hwin τ₁) t₁.val i z (by omega),
            cleanTape_eq_none_of_gt tm w (List.ofFn τ₂) s (hwin τ₂) t₂.val i z (by omega)]
    have hle_rem : ∀ {σ₁ σ₂ : Fin c → Bool} {u₁ : Fin (firstHalt σ₁ + 1)}
        {u₂ : Fin (firstHalt σ₂ + 1)},
        let a₁ := tm.step^[u₁.val] (catalyticInit tm w (List.ofFn σ₁))
        let a₂ := tm.step^[u₂.val] (catalyticInit tm w (List.ofFn σ₂))
        a₁.state = a₂.state → a₁.inputPos = a₂.inputPos →
        a₁.workTapes = a₂.workTapes → a₁.workTapePos = a₂.workTapePos →
        firstHalt σ₂ ≤ u₂.val + (firstHalt σ₁ - u₁.val) := by
      intro σ₁ σ₂ u₁ u₂ a₁ a₂ hs hi ht hp
      have hcore := step_iterate_core_eq tm (firstHalt σ₁ - u₁.val) hs hi ht hp
      have hh1 : (tm.step^[firstHalt σ₁ - u₁.val] a₁).state = none := by
        dsimp only [a₁]
        rw [← Function.iterate_add_apply, show firstHalt σ₁ - u₁.val + u₁.val = firstHalt σ₁ by
          have := u₁.isLt; omega]
        exact hfirst_spec σ₁
      have hh2 : (tm.step^[u₂.val + (firstHalt σ₁ - u₁.val)]
          (catalyticInit tm w (List.ofFn σ₂))).state = none := by
        rw [Nat.add_comm u₂.val _, Function.iterate_add_apply]
        exact hcore.1.symm.trans hh1
      exact Nat.find_min' _ hh2
    have hd1 := hle_rem hstate hinPos hwt hwp
    have hd2 := hle_rem hstate.symm hinPos.symm hwt.symm hwp.symm
    have hrem : firstHalt τ₁ - t₁.val = firstHalt τ₂ - t₂.val := by
      have := t₁.isLt; have := t₂.isLt; omega
    have hcore_end := step_iterate_core_eq tm (firstHalt τ₁ - t₁.val) hstate hinPos hwt hwp
    have hcat_eq : catalyticTape (List.ofFn τ₁) = catalyticTape (List.ofFn τ₂) := by
      rw [← hfirst_rest τ₁, ← hfirst_rest τ₂]
      have he1 : firstHalt τ₁ - t₁.val + t₁.val = firstHalt τ₁ := by have := t₁.isLt; omega
      have he2 : firstHalt τ₁ - t₁.val + t₂.val = firstHalt τ₂ := by have := t₂.isLt; omega
      have hwt_end := congrFun hcore_end.2.2.1 (Fin.last k)
      dsimp only [c₁, c₂] at hwt_end
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, he1, he2] at hwt_end
      exact hwt_end
    have hτ_eq : τ₁ = τ₂ :=
      List.ofFn_injective (catalyticTape_injective hcat_eq)
    subst hτ_eq
    have ht_eq : t₁.val = t₂.val := by have := t₁.isLt; have := t₂.isLt; omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))
  have hsum_le : ∑ τ : Fin c → Bool, (firstHalt τ + 1) ≤
      cleanCard k (Fintype.card State) w.length s c * 2 ^ c := by
    have hcard := Fintype.card_le_of_injective encode hinj
    rw [Fintype.card_prod, card_cleanCode] at hcard
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
    exact hcard
  set C := cleanCard k (Fintype.card State) w.length s c
  set B := 2 * C
  let slow := Finset.univ.filter fun τ : Fin c → Bool => B ≤ firstHalt τ
  let fast := Finset.univ.filter fun τ : Fin c → Bool => firstHalt τ < B
  have hslow_sum : slow.card * (B + 1) ≤ ∑ τ : Fin c → Bool, (firstHalt τ + 1) := by
    calc slow.card * (B + 1)
        = ∑ _τ ∈ slow, (B + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ τ ∈ slow, (firstHalt τ + 1) := sum_le_sum fun τ hτ => by
          have := (mem_filter.mp hτ).2; omega
      _ ≤ ∑ τ : Fin c → Bool, (firstHalt τ + 1) :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hslow_le : 2 * slow.card ≤ 2 ^ c := by
    have h1 : slow.card * (2 * C + 1) ≤ C * 2 ^ c := hslow_sum.trans hsum_le
    rcases eq_or_ne C 0 with hC | hC
    · rw [hC] at h1
      have hs0 : slow.card = 0 := by simpa using h1
      rw [hs0]; simp
    · have h2 : C * (2 * slow.card) ≤ C * 2 ^ c := by nlinarith
      exact Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hC)
  have hpart : fast.card + slow.card = 2 ^ c := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c → Bool))) (fun τ => firstHalt τ < B)
    simp only [not_lt, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact h
  have hsub : fast ⊆ Finset.univ.filter fun τ : Fin c → Bool =>
      ∃ T < B, (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted := fun τ hτ => by
    rw [mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ τ, firstHalt τ, hτ.2, hfirst_spec τ⟩
  have hle_card : fast.card ≤ _ := card_le_card hsub
  omega

/-- Polynomial upper bound on `cleanCard` for log clean space and polynomial catalytic space. -/
private theorem exists_poly_bound_cleanCard (k cardState d : ℕ) (p : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n : ℕ,
      4 * n + 3 * p.eval n + 6 +
        3 * (2 * cleanCard k cardState n (d * (Nat.log2 n + 1)) (p.eval n)) ≤ Q.eval n := by
  have h3pow (n : ℕ) :
      3 ^ (k * (2 * (d * (Nat.log2 n + 1)) + 1)) ≤
        2 ^ (2 * k * (2 * d + 1)) * (n + 1) ^ (4 * k * d) := by
    have : 2 * (k * (2 * (d * (Nat.log 2 n + 1)) + 1)) =
        2 * k * (2 * d + 1) + Nat.log 2 n * (4 * k * d) := by ring
    have : Nat.log 2 n * (4 * k * d) ≤ Nat.log 2 (n + 1) * (4 * k * d) :=
      Nat.mul_le_mul_right _ (by nat_log)
    nat_log
  have h2s (n : ℕ) : 2 * (d * (Nat.log2 n + 1)) + 1 ≤ (2 * d + 1) * (n + 1) := by
    have : Nat.log2 n ≤ n := Nat.log2_le_self n
    nlinarith
  let polyClean : Polynomial ℕ :=
    Polynomial.C ((cardState + 1) * (2 * d + 1) ^ k * 2 ^ (2 * k * (2 * d + 1))) *
      (Polynomial.X + 2) * (Polynomial.X + 1) ^ (k + 4 * k * d) * (p + 2)
  refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 6 +
    Polynomial.C 6 * polyClean, fun n => ?_⟩
  have hclean_le : cleanCard k cardState n (d * (Nat.log2 n + 1)) (p.eval n) ≤
      polyClean.eval n := by
    simp only [cleanCard, polyClean, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have hpow1 : (2 * (d * (Nat.log2 n + 1)) + 1) ^ k ≤ (2 * d + 1) ^ k * (n + 1) ^ k := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (h2s n) k
    have hpow2 := h3pow n
    calc (cardState + 1) * (n + 2) * (2 * (d * (Nat.log2 n + 1)) + 1) ^ k *
            3 ^ (k * (2 * (d * (Nat.log2 n + 1)) + 1)) * (p.eval n + 2)
        ≤ (cardState + 1) * (n + 2) * ((2 * d + 1) ^ k * (n + 1) ^ k) *
            (2 ^ (2 * k * (2 * d + 1)) * (n + 1) ^ (4 * k * d)) * (p.eval n + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow1) hpow2)
      _ = (cardState + 1) * (2 * d + 1) ^ k * 2 ^ (2 * k * (2 * d + 1)) * (n + 2) *
            (n + 1) ^ (k + 4 * k * d) * (p.eval n + 2) := by
          rw [pow_add]; ring
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-! ### Explicit `(k + 1)`-tape preloading simulator on `frame w ++ τ` -/

/-- Control states for simulating a catalytic `(k + 1)`-tape machine on `frame w ++ τ`. -/
private inductive PreloadState (State : Type)
  | skipFrameEven
  | skipFrameOdd
  | copyCat
  | rewindCat
  | rewindInput
  | atLeft (q : State)
  | atMid (q : State)
  | atRight (q : State)
  | stepRightCheck (q : State)
  | stepLeft2 (q : State)
  | checkLeft (q : State)

private def preloadStateEquiv (State : Type) : PreloadState State ≃ Fin 5 ⊕ (Fin 6 × State) where
  toFun
    | .skipFrameEven => .inl 0
    | .skipFrameOdd => .inl 1
    | .copyCat => .inl 2
    | .rewindCat => .inl 3
    | .rewindInput => .inl 4
    | .atLeft q => .inr (0, q)
    | .atMid q => .inr (1, q)
    | .atRight q => .inr (2, q)
    | .stepRightCheck q => .inr (3, q)
    | .stepLeft2 q => .inr (4, q)
    | .checkLeft q => .inr (5, q)
  invFun
    | .inl ⟨0, _⟩ => .skipFrameEven
    | .inl ⟨1, _⟩ => .skipFrameOdd
    | .inl ⟨2, _⟩ => .copyCat
    | .inl ⟨3, _⟩ => .rewindCat
    | .inl ⟨4, _⟩ => .rewindInput
    | .inr (⟨0, _⟩, q) => .atLeft q
    | .inr (⟨1, _⟩, q) => .atMid q
    | .inr (⟨2, _⟩, q) => .atRight q
    | .inr (⟨3, _⟩, q) => .stepRightCheck q
    | .inr (⟨4, _⟩, q) => .stepLeft2 q
    | .inr (⟨5, _⟩, q) => .checkLeft q
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨⟨i, hi⟩, q⟩
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl

private instance instFintypePreloadState {State : Type} [Fintype State] :
    Fintype (PreloadState State) :=
  Fintype.ofEquiv _ (preloadStateEquiv State).symm

/-- Action that leaves all `k + 1` work tapes untouched, moves input head by `dir`, emits nothing,
and moves to `next`. -/
private def stayAction {k : ℕ} {State : Type} (dir : SignType)
    (next : Option (PreloadState State)) : Action (k + 1) Bool (PreloadState State) where
  inputTape := dir
  workTapes _ := (none, 0)
  output := none
  state := next

/-- Action touching only the catalytic tape `Fin.last k`. -/
private def catAction {k : ℕ} {State : Type} (inDir : SignType)
    (write : Option (Option Bool)) (catDir : SignType)
    (next : Option (PreloadState State)) : Action (k + 1) Bool (PreloadState State) where
  inputTape := inDir
  workTapes := Fin.lastCases (write, catDir) (fun _ => (none, 0))
  output := none
  state := next

/-- Given `tm : MultiTapeTM (k + 1) Bool State`, `preloadSimTM tm` reads `frame w ++ τ`, copies `τ`
onto tape `Fin.last k`, rewinds both heads, and simulates `tm` on `w` (in `≤ 3` steps per step of
`tm`). -/
private noncomputable def preloadSimTM {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) : MultiTapeTM (k + 1) Bool (PreloadState State) :=
  MultiTapeTM.ofTr .skipFrameEven fun s inp work =>
    match s with
    | .skipFrameEven =>
      match inp with
      | some true => stayAction 1 (some .skipFrameOdd)
      | _ => stayAction 1 (some .copyCat)
    | .skipFrameOdd => stayAction 1 (some .skipFrameEven)
    | .copyCat =>
      match inp with
      | some b => catAction 1 (some (some b)) 1 (some .copyCat)
      | none => catAction 0 none (-1) (some .rewindCat)
    | .rewindCat =>
      match work (Fin.last k) with
      | some _ => catAction 0 none (-1) (some .rewindCat)
      | none => catAction (-1) none 1 (some .rewindInput)
    | .rewindInput =>
      match inp with
      | some _ => stayAction (-1) (some .rewindInput)
      | none => stayAction 1 (some (.stepRightCheck tm.q₀))
    | .atLeft q =>
      let act := tm.tr q none work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .pos => { act with inputTape := 1, state := some (.stepRightCheck q') }
        | _ => { act with inputTape := 0, state := some (.atLeft q') }
    | .atMid q =>
      let act := tm.tr q inp work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .zero => { act with inputTape := 0, state := some (.atMid q') }
        | .pos => { act with inputTape := 1, state := some (.stepRightCheck q') }
        | .neg => { act with inputTape := (-1), state := some (.stepLeft2 q') }
    | .atRight q =>
      let act := tm.tr q none work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .neg => { act with inputTape := (-1), state := some (.checkLeft q') }
        | _ => { act with inputTape := 0, state := some (.atRight q') }
    | .stepRightCheck q =>
      match inp with
      | some true => stayAction 1 (some (.atMid q))
      | _ => stayAction 0 (some (.atRight q))
    | .stepLeft2 q => stayAction (-1) (some (.checkLeft q))
    | .checkLeft q =>
      match inp with
      | some _ => stayAction 0 (some (.atMid q))
      | none => stayAction 0 (some (.atLeft q))

/-- Control state of `preloadSimTM` corresponding to `cfg.inputPos` in state `q`. -/
private def simStateAt {State : Type} (n : ℕ) (p : Fin (n + 2)) (q : State) : PreloadState State :=
  if p.val = 0 then .atLeft q
  else if p.val ≤ n then .atMid q
  else .atRight q

/-- Input-head position of `preloadSimTM` corresponding to `cfg.inputPos`. -/
private def simPosAt (n : ℕ) (p : Fin (n + 2)) : ℕ :=
  if p.val = 0 then 0
  else if p.val ≤ n then 2 * p.val
  else 2 * n + 1

/-- Simulation relation between `tm` on `w` and `preloadSimTM tm` on `frame w ++ τ`. -/
private structure SimRel {k : ℕ} {State : Type} {w τ : List Bool}
    (cfg : Cfg (k + 1) Bool State w)
    (scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)) : Prop where
  workTapes : scfg.workTapes = cfg.workTapes
  workTapePos : scfg.workTapePos = cfg.workTapePos
  output : scfg.output = cfg.output
  state : scfg.state = cfg.state.map (simStateAt w.length cfg.inputPos)
  inputPos : ∀ q, cfg.state = some q → scfg.inputPos.val = simPosAt w.length cfg.inputPos

private theorem moveInputPos_pos_val {n : ℕ} {p : Fin (n + 2)} (hp : p.val < n + 1) :
    (moveInputPos p .pos).val = p.val + 1 := by
  have := moveInputPos_pos_of_ne_right p (by omega)
  exact congrArg Fin.val this

private theorem moveInputPos_one_val {n : ℕ} {p : Fin (n + 2)} (hp : p.val < n + 1) :
    (moveInputPos p 1).val = p.val + 1 :=
  moveInputPos_pos_val hp

private theorem moveInputPos_neg_val {n : ℕ} {p : Fin (n + 2)} (hp : 0 < p.val) :
    (moveInputPos p .neg).val = p.val - 1 := by
  have hne : p ≠ 0 := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
  exact congrArg Fin.val (moveInputPos_neg_of_ne_left p hne)

private theorem moveInputPos_neg_one_val {n : ℕ} {p : Fin (n + 2)} (hp : 0 < p.val) :
    (moveInputPos p (-1)).val = p.val - 1 :=
  moveInputPos_neg_val hp

private theorem moveInputPos_signZero {n : ℕ} (p : Fin (n + 2)) :
    moveInputPos p .zero = p :=
  moveInputPos_zero p

private theorem update_catalyticTape_take (τ : List Bool) {j : ℕ} (hj : j < τ.length) :
    Function.update (catalyticTape (τ.take j)) (j : ℤ) (some τ[j]) =
      catalyticTape (τ.take (j + 1)) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    simp only [Function.update_self, catalyticTape, Int.natCast_nonneg, ↓reduceIte,
      Int.toNat_natCast, List.getElem?_take_of_lt (Nat.lt_succ_self j),
      List.getElem?_eq_getElem hj]
  · rw [Function.update_of_ne hz]
    simp only [catalyticTape]
    split_ifs with h0
    · by_cases hlt : z.toNat < j
      · rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

/-- Standard preload configuration of `preloadSimTM`: blank clean tapes at head `0`,
catalytic tape `(catT, catP)` on `Fin.last k`, and empty output. -/
private def preloadCfg {k : ℕ} {State : Type} (w τ : List Bool)
    (s : PreloadState State) (inPos : ℕ) (hin : inPos < (delimit w ++ τ).length + 2)
    (catT : ℤ → Option Bool) (catP : ℤ) :
    Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ) where
  state := some s
  inputPos := ⟨inPos, hin⟩
  workTapes idx := if idx = Fin.last k then catT else fun _ => none
  workTapePos idx := if idx = Fin.last k then catP else 0
  output := []

private theorem apply_stayAction_preloadCfg {k : ℕ} {State : Type} {w τ : List Bool}
    {s s' : PreloadState State} {p p' : ℕ}
    {hp : p < (delimit w ++ τ).length + 2} {hp' : p' < (delimit w ++ τ).length + 2}
    {catT : ℤ → Option Bool} {catP : ℤ} {dir : SignType}
    (hmv : (moveInputPos ⟨p, hp⟩ dir).val = p') :
    (stayAction dir (some s')).apply (preloadCfg (k := k) w τ s p hp catT catP) =
      preloadCfg w τ s' p' hp' catT catP :=
  Cfg.ext rfl (Fin.ext hmv) rfl
    (funext fun _ => by simp [Action.apply, stayAction, preloadCfg])
    (by simp [Action.apply, stayAction, preloadCfg])

private theorem apply_catAction_preloadCfg {k : ℕ} {State : Type} {w τ : List Bool}
    {s s' : PreloadState State} {p p' : ℕ}
    {hp : p < (delimit w ++ τ).length + 2} {hp' : p' < (delimit w ++ τ).length + 2}
    {catT catT' : ℤ → Option Bool} {catP catP' : ℤ}
    {inDir catDir : SignType} {wr : Option (Option Bool)}
    (hmv : (moveInputPos ⟨p, hp⟩ inDir).val = p')
    (hcatT : (match wr with | none => catT | some v => Function.update catT catP v) = catT')
    (hcatP : catP + (catDir : ℤ) = catP') :
    (catAction inDir wr catDir (some s')).apply (preloadCfg (k := k) w τ s p hp catT catP) =
      preloadCfg w τ s' p' hp' catT' catP' := by
  refine Cfg.ext rfl (Fin.ext hmv) (funext fun idx => ?_) (funext fun idx => ?_)
    (by simp [Action.apply, catAction, preloadCfg])
  · refine Fin.lastCases ?_ (fun i => ?_) idx
    · simp only [Action.apply, catAction, preloadCfg, Fin.lastCases_last, ↓reduceIte]
      cases wr <;> exact hcatT
    · simp [Action.apply, catAction, preloadCfg, Fin.lastCases_castSucc, Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun i => ?_) idx
    · simp only [Action.apply, catAction, preloadCfg, Fin.lastCases_last, ↓reduceIte]
      exact hcatP
    · simp [Action.apply, catAction, preloadCfg, Fin.lastCases_castSucc, Fin.castSucc_ne_last]

private theorem simRel_stepRightCheck {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) (q : State)
    (cfg : Cfg (k + 1) Bool State w)
    (scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ))
    (hwt : scfg.workTapes = cfg.workTapes) (hwp : scfg.workTapePos = cfg.workTapePos)
    (hout : scfg.output = cfg.output) (hst : cfg.state = some q)
    (hsst : scfg.state = some (.stepRightCheck q))
    (i : ℕ) (hi : i ≤ w.length) (hcp : cfg.inputPos.val = i + 1)
    (hsp : scfg.inputPos.val = 2 * i + 1) :
    SimRel cfg ((preloadSimTM tm).step scfg) := by
  have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
    rw [List.length_append, length_delimit]
  have hin_base : scfg.inputSymbol = (delimit w)[2 * i]? := by
    rw [inputSymbolInner (2 * i) (by omega) (by omega), ← List.getElem?_eq_getElem (by omega),
      List.getElem?_append_left (by enc_len)]
  rw [step_of_state hsst]
  dsimp only [preloadSimTM]; rw [tr_ofTr, hin_base]
  by_cases hlt : i < w.length
  · rw [getElem?_delimit_two_mul hlt]
    refine ⟨by simp [stayAction, Action.apply, hwt], by simp [stayAction, Action.apply, hwp],
      by simp [stayAction, Action.apply, hout],
      by simp [stayAction, Action.apply, hst, simStateAt, hcp, show i + 1 ≤ w.length by omega],
      fun _ _ => ?_⟩
    simp only [stayAction, Action.apply, simPosAt, hcp, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, show i + 1 ≤ w.length by omega]
    rw [moveInputPos_one_val (by omega)]; omega
  · obtain rfl : i = w.length := by omega
    rw [getElem?_delimit_two_mul_length]
    exact ⟨by simp [stayAction, Action.apply, hwt], by simp [stayAction, Action.apply, hwp],
      by simp [stayAction, Action.apply, hout],
      by simp [stayAction, Action.apply, hst, simStateAt, hcp],
      fun _ _ => by simp [stayAction, Action.apply, moveInputPos_zero, simPosAt, hcp, hsp]⟩

private theorem simRel_checkLeft {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) (q : State)
    (cfg : Cfg (k + 1) Bool State w)
    (scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ))
    (hwt : scfg.workTapes = cfg.workTapes) (hwp : scfg.workTapePos = cfg.workTapePos)
    (hout : scfg.output = cfg.output) (hst : cfg.state = some q)
    (hsst : scfg.state = some (.checkLeft q))
    (hcp : cfg.inputPos.val ≤ w.length) (hsp : scfg.inputPos.val = 2 * cfg.inputPos.val) :
    SimRel cfg ((preloadSimTM tm).step scfg) := by
  have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
    rw [List.length_append, length_delimit]
  rw [step_of_state hsst]
  rcases eq_or_ne cfg.inputPos.val 0 with h0 | hpos
  · have hin : scfg.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inl (by omega))
    dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
    exact ⟨by simp [stayAction, Action.apply, hwt], by simp [stayAction, Action.apply, hwp],
      by simp [stayAction, Action.apply, hout],
      by simp [stayAction, Action.apply, hst, simStateAt, h0],
      fun _ _ => by simp [stayAction, Action.apply, moveInputPos_zero, simPosAt, h0, hsp]⟩
  · have hlt : 2 * cfg.inputPos.val - 1 < (delimit w ++ τ).length := by omega
    have hin : scfg.inputSymbol = some (delimit w ++ τ)[2 * cfg.inputPos.val - 1] :=
      inputSymbolInner (2 * cfg.inputPos.val - 1) (by omega) hlt
    dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
    exact ⟨by simp [stayAction, Action.apply, hwt], by simp [stayAction, Action.apply, hwp],
      by simp [stayAction, Action.apply, hout],
      by simp [stayAction, Action.apply, hst, simStateAt, hpos, hcp],
      fun _ _ => by simp [stayAction, Action.apply, moveInputPos_zero, simPosAt, hpos, hcp, hsp]⟩

private theorem preload_skipFrame {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (i : ℕ) (hi : i ≤ w.length),
      (preloadSimTM tm).step^[2 * i] ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
        preloadCfg w τ .skipFrameEven (2 * i + 1) (by enc_len) (fun _ => none) 0
  | 0, _ =>
    Cfg.ext rfl rfl (funext fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init, preloadCfg])
      (funext fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init, preloadCfg]) rfl
  | i + 1, hi => by
    have ih := preload_skipFrame tm w τ i (by omega)
    have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
      rw [List.length_append, length_delimit]
    have hstep1 : (preloadSimTM tm).step (preloadCfg w τ .skipFrameEven (2 * i + 1)
        (by omega) (fun _ => none) 0) =
        preloadCfg w τ .skipFrameOdd (2 * i + 2) (by omega) (fun _ => none) 0 := by
      rw [step_of_state rfl]
      have hin : (preloadCfg (k := k) (State := State) w τ .skipFrameEven (2 * i + 1)
          (by omega) (fun _ => none) 0).inputSymbol = some true := by
        rw [inputSymbolInner (2 * i) (by simp [preloadCfg]; omega) (by omega),
          ← List.getElem?_eq_getElem (by omega),
          List.getElem?_append_left (by enc_len),
          getElem?_delimit_two_mul (by omega)]
      dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
      exact apply_stayAction_preloadCfg (moveInputPos_one_val (by dsimp only; omega))
    conv_lhs => rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep1, step_of_state rfl]
    dsimp only [preloadSimTM]; rw [tr_ofTr]
    exact apply_stayAction_preloadCfg (moveInputPos_one_val (by dsimp only; omega))

private theorem preload_copyCat {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (j : ℕ) (hj : j ≤ τ.length),
      (preloadSimTM tm).step^[j]
        (preloadCfg w τ .copyCat (2 * w.length + 2) (by enc_len) (fun _ => none) 0) =
        preloadCfg w τ .copyCat (2 * w.length + 2 + j) (by enc_len) (catalyticTape (τ.take j)) j
  | 0, _ => by
    simp only [Function.iterate_zero_apply, add_zero, List.take_zero, catalyticTape_nil,
      Nat.cast_zero]
  | j + 1, hj => by
    have ih := preload_copyCat tm w τ j (by omega)
    have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
      rw [List.length_append, length_delimit]
    rw [Function.iterate_succ_apply', ih, step_of_state rfl]
    have hin : (preloadCfg (k := k) (State := State) w τ .copyCat (2 * w.length + 2 + j)
        (by omega) (catalyticTape (τ.take j)) j).inputSymbol = some τ[j] := by
      rw [inputSymbolInner (2 * w.length + 1 + j) (by simp [preloadCfg]; omega) (by omega),
        ← List.getElem?_eq_getElem (by omega),
        List.getElem?_append_right (by enc_len), length_delimit,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]
    dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
    exact apply_catAction_preloadCfg (moveInputPos_one_val (by dsimp only; omega))
      (update_catalyticTape_take τ (by omega)) (by simp [Nat.cast_add])

private theorem preload_rewindCat {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (d : ℕ), d ≤ τ.length →
      (preloadSimTM tm).step^[d]
        (preloadCfg w τ .rewindCat ((delimit w ++ τ).length + 1) (Nat.lt_succ_self _)
          (catalyticTape τ) ((τ.length : ℤ) - 1)) =
        preloadCfg w τ .rewindCat ((delimit w ++ τ).length + 1) (Nat.lt_succ_self _)
          (catalyticTape τ) ((τ.length : ℤ) - 1 - d)
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := preload_rewindCat tm w τ d (by omega)
    have hidx : τ.length - 1 - d < τ.length := by omega
    rw [Function.iterate_succ_apply', ih, step_of_state rfl]
    have hws : (preloadCfg (k := k) (State := State) w τ .rewindCat ((delimit w ++ τ).length + 1)
        (Nat.lt_succ_self _) (catalyticTape τ) ((τ.length : ℤ) - 1 - d)).workTapeSymbols
        (Fin.last k) = some τ[τ.length - 1 - d] := by
      simp only [Cfg.workTapeSymbols, preloadCfg, ↓reduceIte, catalyticTape,
        show 0 ≤ (τ.length : ℤ) - 1 - d by omega,
        show ((τ.length : ℤ) - 1 - d).toNat = τ.length - 1 - d by omega,
        List.getElem?_eq_getElem hidx]
    dsimp only [preloadSimTM]; rw [tr_ofTr, hws]
    exact apply_catAction_preloadCfg (by simp) rfl (by simp; omega)

private theorem preload_rewindInput {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (d : ℕ) (hd : d ≤ (delimit w ++ τ).length),
      (preloadSimTM tm).step^[d]
        (preloadCfg w τ .rewindInput (delimit w ++ τ).length (by omega) (catalyticTape τ) 0) =
        preloadCfg w τ .rewindInput ((delimit w ++ τ).length - d) (by omega) (catalyticTape τ) 0
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := preload_rewindInput tm w τ d (by omega)
    have hlt : (delimit w ++ τ).length - d - 1 < (delimit w ++ τ).length := by omega
    rw [Function.iterate_succ_apply', ih, step_of_state rfl]
    have hin : (preloadCfg (k := k) (State := State) w τ .rewindInput
        ((delimit w ++ τ).length - d) (by omega) (catalyticTape τ) 0).inputSymbol =
        some (delimit w ++ τ)[(delimit w ++ τ).length - d - 1] :=
      inputSymbolInner ((delimit w ++ τ).length - d - 1) (by simp only [preloadCfg]; omega) hlt
    dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
    exact apply_stayAction_preloadCfg
      (by rw [moveInputPos_neg_one_val (by dsimp only; omega)]; dsimp only; omega)

private theorem preload_reaches_init {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    SimRel (catalyticInit tm w τ)
      ((preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 6]
        ((preloadSimTM tm).initCfg (delimit w ++ τ))) := by
  have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
    rw [List.length_append, length_delimit]
  have h1b : (preloadSimTM tm).step^[2 * w.length + 1]
      ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
      preloadCfg w τ .copyCat (2 * w.length + 2) (by omega) (fun _ => none) 0 := by
    rw [Function.iterate_succ_apply', preload_skipFrame tm w τ w.length le_rfl, step_of_state rfl]
    have hin : (preloadCfg (k := k) (State := State) w τ .skipFrameEven (2 * w.length + 1)
        (by omega) (fun _ => none) 0).inputSymbol = some false := by
      rw [inputSymbolInner (2 * w.length) (by simp [preloadCfg]; omega) (by omega),
        ← List.getElem?_eq_getElem (by omega),
        List.getElem?_append_left (by enc_len), getElem?_delimit_two_mul_length]
    dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
    exact apply_stayAction_preloadCfg (moveInputPos_one_val (by dsimp only; omega))
  have h2b : (preloadSimTM tm).step^[2 * w.length + τ.length + 2]
      ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
      preloadCfg w τ .rewindCat ((delimit w ++ τ).length + 1) (by omega)
        (catalyticTape τ) ((τ.length : ℤ) - 1) := by
    rw [show 2 * w.length + τ.length + 2 = (τ.length + (2 * w.length + 1)) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_add_apply, h1b,
      preload_copyCat tm w τ τ.length le_rfl, step_of_state rfl]
    have hin : (preloadCfg (k := k) (State := State) w τ .copyCat (2 * w.length + 2 + τ.length)
        (by omega) (catalyticTape (τ.take τ.length)) τ.length).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp [preloadCfg]; omega))
    dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
    exact apply_catAction_preloadCfg (by simp; omega) (by simp) (by simp; omega)
  have h3b : (preloadSimTM tm).step^[2 * w.length + 2 * τ.length + 3]
      ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
      preloadCfg w τ .rewindInput (delimit w ++ τ).length (by omega) (catalyticTape τ) 0 := by
    rw [show 2 * w.length + 2 * τ.length + 3 =
        (τ.length + (2 * w.length + τ.length + 2)) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_add_apply, h2b,
      preload_rewindCat tm w τ τ.length le_rfl, step_of_state rfl]
    have hws : (preloadCfg (k := k) (State := State) w τ .rewindCat ((delimit w ++ τ).length + 1)
        (by omega) (catalyticTape τ) ((τ.length : ℤ) - 1 - τ.length)).workTapeSymbols
        (Fin.last k) = none := by
      simp [Cfg.workTapeSymbols, preloadCfg, catalyticTape]
    dsimp only [preloadSimTM]; rw [tr_ofTr, hws]
    exact apply_catAction_preloadCfg
      (by rw [moveInputPos_neg_one_val (by dsimp only; omega)]; dsimp only; omega) rfl (by simp)
  have h4b : (preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 5]
      ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
      preloadCfg w τ (.stepRightCheck tm.q₀) 1 (by omega) (catalyticTape τ) 0 := by
    rw [show 4 * w.length + 3 * τ.length + 5 =
        ((delimit w ++ τ).length + (2 * w.length + 2 * τ.length + 3)) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_add_apply, h3b,
      preload_rewindInput tm w τ (delimit w ++ τ).length le_rfl, step_of_state rfl]
    have hin : (preloadCfg (k := k) (State := State) w τ .rewindInput
        ((delimit w ++ τ).length - (delimit w ++ τ).length) (by omega)
        (catalyticTape τ) 0).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inl (Nat.sub_self _))
    dsimp only [preloadSimTM]; rw [tr_ofTr, hin]
    exact apply_stayAction_preloadCfg
      (by rw [moveInputPos_one_val (by dsimp only; omega)]; simp)
  rw [show 4 * w.length + 3 * τ.length + 6 = (4 * w.length + 3 * τ.length + 5) + 1 by omega,
    Function.iterate_succ_apply', h4b]
  exact simRel_stepRightCheck tm tm.q₀ (catalyticInit tm w τ) _ rfl
    (funext fun _ => by simp [preloadCfg, catalyticInit]) rfl rfl rfl 0 (Nat.zero_le _) rfl rfl

private def liftAct {k : ℕ} {State : Type} (act : Action (k + 1) Bool State)
    (d : SignType) (s' : Option (PreloadState State)) :
    Action (k + 1) Bool (PreloadState State) where
  inputTape := d
  workTapes := act.workTapes
  output := act.output
  state := s'

private theorem simRel_step {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State)
    {cfg : Cfg (k + 1) Bool State w}
    {scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)}
    (hrel : SimRel cfg scfg) :
    ∃ d ≤ 3, SimRel (tm.step cfg) ((preloadSimTM tm).step^[d] scfg) := by
  have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
    rw [List.length_append, length_delimit]
  obtain ⟨hwt, hwp, hout, hst_rel, hin_rel⟩ := hrel
  cases hq : cfg.state with
  | none =>
    rw [hq] at hst_rel
    refine ⟨0, by decide, ?_⟩
    rw [step_of_halt hq]
    exact ⟨hwt, hwp, hout, by rw [hq]; exact hst_rel, fun _ h => by rw [hq] at h; cases h⟩
  | some q =>
    have hsp : scfg.inputPos.val = simPosAt w.length cfg.inputPos := hin_rel q hq
    have hsst : scfg.state = some (simStateAt w.length cfg.inputPos q) := by
      simpa only [hq, Option.map_some] using hst_rel
    have hws : scfg.workTapeSymbols = cfg.workTapeSymbols :=
      funext fun i => by simp [Cfg.workTapeSymbols, hwt, hwp]
    set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with hact_def
    have hcfg_step : tm.step cfg = act.apply cfg := step_of_state hq
    have hwt' (d : SignType) (s' : Option (PreloadState State)) :
        ((liftAct act d s').apply scfg).workTapes = (tm.step cfg).workTapes := by
      rw [hcfg_step]; simp only [liftAct, Action.apply_workTapes, hwt, hwp]
    have hwp' (d : SignType) (s' : Option (PreloadState State)) :
        ((liftAct act d s').apply scfg).workTapePos = (tm.step cfg).workTapePos := by
      rw [hcfg_step]; simp only [liftAct, Action.apply_workTapePos, hwp]
    have hout' (d : SignType) (s' : Option (PreloadState State)) :
        ((liftAct act d s').apply scfg).output = (tm.step cfg).output := by
      rw [hcfg_step]; simp only [liftAct, Action.apply_output, hout]
    have hstep_sim :
        (preloadSimTM tm).step scfg =
          (match act.state with
          | none => liftAct act 0 none
          | some q' =>
            if cfg.inputPos.val = 0 then
              match act.inputTape with
              | .pos => liftAct act 1 (some (.stepRightCheck q'))
              | _ => liftAct act 0 (some (.atLeft q'))
            else if cfg.inputPos.val ≤ w.length then
              match act.inputTape with
              | .zero => liftAct act 0 (some (.atMid q'))
              | .pos => liftAct act 1 (some (.stepRightCheck q'))
              | .neg => liftAct act (-1) (some (.stepLeft2 q'))
            else
              match act.inputTape with
              | .neg => liftAct act (-1) (some (.checkLeft q'))
              | _ => liftAct act 0 (some (.atRight q'))).apply scfg := by
      by_cases hp0 : cfg.inputPos.val = 0
      · have hin := inputSymbol_eq_none_of_boundary (Or.inl hp0)
        rw [step_of_state (by simpa [simStateAt, hp0] using hsst), hws]
        dsimp only [preloadSimTM]; rw [tr_ofTr]; dsimp only
        rw [← hin, ← hact_def]; simp only [hp0, ↓reduceIte]
        cases act.state with | none => rfl | some _ => cases act.inputTape <;> rfl
      · by_cases hpmid : cfg.inputPos.val ≤ w.length
        · have hspM : scfg.inputPos.val = 2 * cfg.inputPos.val := by
            simpa [simPosAt, hp0, hpmid] using hsp
          have hlt_w : cfg.inputPos.val - 1 < w.length := by omega
          have hin : scfg.inputSymbol = cfg.inputSymbol := by
            rw [inputSymbolInner (cfg := cfg) (cfg.inputPos.val - 1) (by omega) hlt_w,
              inputSymbolInner (cfg := scfg) (2 * (cfg.inputPos.val - 1) + 1)
                (by omega) (by omega),
              ← List.getElem?_eq_getElem (by omega),
              List.getElem?_append_left (by enc_len),
              getElem?_delimit_two_mul_add_one hlt_w, List.getElem?_eq_getElem hlt_w]
          rw [step_of_state (by simpa [simStateAt, hp0, hpmid] using hsst), hin, hws]
          dsimp only [preloadSimTM]; rw [tr_ofTr]; dsimp only
          rw [← hact_def]; simp only [hp0, hpmid, ↓reduceIte]
          cases act.state with | none => rfl | some _ => cases act.inputTape <;> rfl
        · have hpr : cfg.inputPos.val = w.length + 1 := by have := cfg.inputPos.isLt; omega
          have hin := inputSymbol_eq_none_of_boundary (Or.inr hpr)
          rw [step_of_state (by simpa [simStateAt, hp0, hpmid] using hsst), hws]
          dsimp only [preloadSimTM]; rw [tr_ofTr]; dsimp only
          rw [← hin, ← hact_def]; simp only [hp0, hpmid, ↓reduceIte]
          cases act.state with | none => rfl | some _ => cases act.inputTape <;> rfl
    cases hnext : act.state with
    | none =>
      refine ⟨1, by decide, ?_⟩
      rw [Function.iterate_one, hstep_sim, hnext]
      exact ⟨hwt' .., hwp' .., hout' ..,
        by simp only [hcfg_step, liftAct, Action.apply, hnext]; rfl,
        fun _ h => by simp only [hcfg_step, Action.apply, hnext] at h; cases h⟩
    | some q' =>
      have hstay
          (hstep_s : (preloadSimTM tm).step scfg =
            (liftAct act 0 (some (simStateAt w.length cfg.inputPos q'))).apply scfg)
          (hmv : moveInputPos cfg.inputPos act.inputTape = cfg.inputPos) :
          ∃ d ≤ 3, SimRel (tm.step cfg) ((preloadSimTM tm).step^[d] scfg) :=
        ⟨1, by decide, by
          rw [Function.iterate_one, hstep_s]
          refine ⟨hwt' .., hwp' .., hout' .., ?_, fun _ _ => ?_⟩
          · simp only [hcfg_step, liftAct, Action.apply, hnext, hmv, Option.map_some]
          · simp only [hcfg_step, liftAct, Action.apply, hmv, moveInputPos_zero, hsp]⟩
      cases hdir : act.inputTape with
      | zero =>
        exact hstay
          (by rw [hstep_sim, hnext, hdir]; dsimp only [simStateAt]; split_ifs <;> rfl)
          (by rw [hdir, moveInputPos_signZero])
      | pos =>
        by_cases hle : cfg.inputPos.val ≤ w.length
        · refine ⟨2, by decide, ?_⟩
          have hst : (preloadSimTM tm).step scfg =
              (liftAct act 1 (some (.stepRightCheck q'))).apply scfg := by
            rw [hstep_sim, hnext, hdir]; simp only [hle, ↓reduceIte]; split_ifs <;> rfl
          have hsp2 : scfg.inputPos.val = 2 * cfg.inputPos.val := by
            rw [hsp]; simp only [simPosAt, hle, ↓reduceIte]; split_ifs <;> omega
          rw [Function.iterate_succ_apply', Function.iterate_one, hst]
          exact simRel_stepRightCheck tm q' (tm.step cfg) _ (hwt' ..) (hwp' ..) (hout' ..)
            (by rw [hcfg_step]; exact hnext) rfl cfg.inputPos.val hle
            (by rw [hcfg_step, Action.apply_inputPos, hdir, moveInputPos_pos_val (by omega)])
            (by rw [Action.apply_inputPos]; dsimp only [liftAct]
                rw [moveInputPos_one_val (by omega), hsp2])
        · have hpr : cfg.inputPos.val = w.length + 1 := by have := cfg.inputPos.isLt; omega
          have hne0 : cfg.inputPos.val ≠ 0 := by omega
          exact hstay
            (by rw [hstep_sim, hnext, hdir]; simp only [simStateAt, hne0, hle, ↓reduceIte])
            (by have : cfg.inputPos = ⟨w.length + 1, by omega⟩ := Fin.ext hpr
                rw [hdir, this]; exact moveInputPos_rightBoundary)
      | neg =>
        by_cases hp0 : cfg.inputPos.val = 0
        · exact hstay
            (by rw [hstep_sim, hnext, hdir]; simp only [simStateAt, hp0, ↓reduceIte])
            (by have : cfg.inputPos = 0 := Fin.ext hp0
                rw [hdir, this]; exact moveInputPos_leftBoundary)
        · have hpos : 0 < cfg.inputPos.val := Nat.pos_of_ne_zero hp0
          by_cases hpmid : cfg.inputPos.val ≤ w.length
          · refine ⟨3, by decide, ?_⟩
            have hspM : scfg.inputPos.val = 2 * cfg.inputPos.val := by
              simpa [simPosAt, hp0, hpmid] using hsp
            have hst1 : (preloadSimTM tm).step scfg =
                (liftAct act (-1) (some (.stepLeft2 q'))).apply scfg := by
              rw [hstep_sim, hnext, hdir]; simp only [hp0, hpmid, ↓reduceIte]
            have hst2 : (preloadSimTM tm).step
                ((liftAct act (-1) (some (.stepLeft2 q'))).apply scfg) =
                (stayAction (-1) (some (.checkLeft q'))).apply
                  ((liftAct act (-1) (some (.stepLeft2 q'))).apply scfg) := by
              rw [step_of_state rfl]; dsimp only [preloadSimTM]; rw [tr_ofTr]
            rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply',
              Function.iterate_succ_apply', Function.iterate_one, hst1, hst2]
            refine simRel_checkLeft tm q' (tm.step cfg) _ (hwt' ..)
              (by
                rw [← hwp' (-1) (some (.stepLeft2 q'))]
                funext i; simp [stayAction, Action.apply])
              (by simp only [stayAction, Action.apply, Option.toList_none, List.append_nil]
                  exact hout' ..)
              (by rw [hcfg_step]; exact hnext) rfl
              (by rw [hcfg_step, Action.apply_inputPos, hdir, moveInputPos_neg_val hpos]; omega)
              (by
                simp only [hcfg_step, stayAction, liftAct, Action.apply_inputPos, hdir,
                  moveInputPos_neg_val hpos]
                have hmv1 := moveInputPos_neg_one_val (p := scfg.inputPos) (by omega)
                rw [moveInputPos_neg_one_val (p := moveInputPos scfg.inputPos (-1)) (by omega),
                  hmv1, hspM]; omega)
          · refine ⟨2, by decide, ?_⟩
            have hspR : scfg.inputPos.val = 2 * w.length + 1 := by
              simpa [simPosAt, hp0, hpmid] using hsp
            have hst1 : (preloadSimTM tm).step scfg =
                (liftAct act (-1) (some (.checkLeft q'))).apply scfg := by
              rw [hstep_sim, hnext, hdir]; simp only [hp0, hpmid, ↓reduceIte]
            rw [Function.iterate_succ_apply', Function.iterate_one, hst1]
            exact simRel_checkLeft tm q' (tm.step cfg) _ (hwt' ..) (hwp' ..) (hout' ..)
              (by rw [hcfg_step]; exact hnext) rfl
              (by rw [hcfg_step, Action.apply_inputPos, hdir, moveInputPos_neg_val hpos]
                  have := cfg.inputPos.isLt; omega)
              (by simp only [hcfg_step, liftAct, Action.apply_inputPos, hdir,
                    moveInputPos_neg_val hpos,
                    moveInputPos_neg_one_val (p := scfg.inputPos) (by omega)]
                  have := cfg.inputPos.isLt; omega)

private theorem simRel_iterate {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) :
    ∀ T : ℕ, ∃ D ≤ 3 * T,
      SimRel (tm.step^[T] (catalyticInit tm w τ))
        ((preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 6 + D]
          ((preloadSimTM tm).initCfg (delimit w ++ τ)))
  | 0 => ⟨0, le_rfl, preload_reaches_init tm w τ⟩
  | T + 1 => by
    obtain ⟨D, hD, hrel⟩ := simRel_iterate tm T
    obtain ⟨d, hd, hstep⟩ := simRel_step tm hrel
    refine ⟨D + d, by omega, ?_⟩
    rw [show 4 * w.length + 3 * τ.length + 6 + (D + d) =
        d + (4 * w.length + 3 * τ.length + 6 + D) by omega,
      Function.iterate_add_apply (preloadSimTM tm).step d _,
      Function.iterate_succ_apply' tm.step T]
    exact hstep

private theorem natPoly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Finset

/-! ### Main theorem: `CL ⊆ ZPP` and corollaries -/

/-- **`CL ⊆ ZPP`** (Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014): every language
decidable in catalytic logarithmic space is decidable in zero-error probabilistic polynomial time
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem CL_subset_ZPP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ ZPP enc := by
  classical
  rintro A ⟨d, p, _haddr, k, State, hFin, tm, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨Q, hQ⟩ := exists_poly_bound_cleanCard k (Fintype.card State) d p
  let sim := preloadSimTM tm
  let eS : PreloadState State ↪ ℕ :=
    (Fintype.equivFin (PreloadState State)).toEmbedding.trans Fin.valEmbedding
  let descSim : Desc := desc eS eBit sim
  let V : α × List Bool → Option Bool := fun x =>
    runBool descSim (encProd enc encBits x) (Q.eval (encProd enc encBits x).length)
  have henc_poly : ComputableInPolyTime (fun x : α × List Bool => encProd enc encBits x)
      (encProd enc encBits) encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hlen_poly : ComputableInPolyTime (fun x : α × List Bool => (encProd enc encBits x).length)
      (encProd enc encBits) encUnary :=
    ComputableInLogSpace.bitsLength.computableInPolyTime.comp henc_poly
  have hV_poly : ComputableInPolyTime V (encProd enc encBits) (encSilentOption encBool) := by
    dsimp only [V]
    exact computableInPolyTime_runBool
      (ComputableInPolyTime.const descSim)
      henc_poly
      ((ComputableInPolyTime.unary_eval Q).comp hlen_poly)
  refine ⟨p, V, hV_poly, fun a => ⟨?_, ?_⟩⟩
  · intro r b hb
    set τ := List.ofFn r
    have hτ : τ.length = p.eval (enc a).length := List.length_ofFn
    obtain ⟨_, _, T, hhalt, _, hout⟩ := hdec a τ hτ
    obtain ⟨D, _, hrel⟩ := simRel_iterate tm T (w := enc a) (τ := τ)
    have hsim_halt : (sim.step^[4 * (enc a).length + 3 * τ.length + 6 + D]
        (sim.initCfg (delimit (enc a) ++ τ))).state = none := by
      rw [hrel.state, hhalt]; rfl
    have hsim_out : (sim.step^[4 * (enc a).length + 3 * τ.length + 6 + D]
        (sim.initCfg (delimit (enc a) ++ τ))).output = [decide (a ∈ A)] := by
      rw [hrel.output, hout]
    rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none] at hb
    obtain ⟨hb_out, hb_halt⟩ := hb
    set tRun := Q.eval (encProd enc encBits (a, τ)).length
    set tEnd := 4 * (enc a).length + 3 * τ.length + 6 + D
    have hcfg_eq : sim.step^[tRun] (sim.initCfg (delimit (enc a) ++ τ)) =
        sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ)) :=
      (le_total tRun tEnd).elim
        (fun h => (step_iterate_eq_of_halted sim h hb_halt).symm)
        (fun h => step_iterate_eq_of_halted sim h hsim_halt)
    have hb_out' :
        (sim.step^[tRun] (sim.initCfg (delimit (enc a) ++ τ))).output.map eBit = [eBit b] := hb_out
    rw [hcfg_eq, hsim_out, List.map_singleton, List.singleton_inj] at hb_out'
    have hbeq : b = decide (a ∈ A) := (eBit.injective hb_out').symm
    rw [hbeq, decide_eq_true_iff]
  · set n := (enc a).length
    set c := p.eval n
    set s := d * (Nat.log2 n + 1)
    have hmarkov := catalytic_markov_fast_count tm (enc a) s c
      (fun r => (hdec a (List.ofFn r) List.length_ofFn).1)
      (fun r => (hdec a (List.ofFn r) List.length_ofFn).2.1)
      (fun r => let ⟨T, hT, hrest, _⟩ := (hdec a (List.ofFn r) List.length_ofFn).2.2
        ⟨T, hT, hrest⟩)
    refine hmarkov.trans (Nat.mul_le_mul_left 2 (card_le_card fun r hr => ?_))
    rw [mem_filter] at hr ⊢
    obtain ⟨_, T, hTlt, hThalt⟩ := hr
    set τ := List.ofFn r
    have hτ : τ.length = c := List.length_ofFn
    obtain ⟨_, _, T₀, hT₀halt, _, hT₀out⟩ := hdec a τ hτ
    have hTout : (tm.step^[T] (catalyticInit tm (enc a) τ)).output = [decide (a ∈ A)] := by
      have heq : tm.step^[T] (catalyticInit tm (enc a) τ) =
          tm.step^[T₀] (catalyticInit tm (enc a) τ) :=
        (le_total T T₀).elim
          (fun h => (step_iterate_eq_of_halted tm h hThalt).symm)
          (fun h => step_iterate_eq_of_halted tm h hT₀halt)
      rw [heq, hT₀out]
    obtain ⟨D, hDle, hrel⟩ := simRel_iterate tm T (w := enc a) (τ := τ)
    set tEnd := 4 * n + 3 * c + 6 + D
    have hsim_halt : (sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ))).state = none := by
      have := hrel.state; rw [hThalt] at this; simpa only [hτ, Option.map_none] using this
    have hsim_out : (sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ))).output =
        [decide (a ∈ A)] := by
      have := hrel.output; rw [hTout] at this; simpa only [hτ] using this
    have hn_le : n ≤ (encProd enc encBits (a, τ)).length := by enc_len
    have hbudget : tEnd ≤ Q.eval (encProd enc encBits (a, τ)).length := by
      have hTlt' : T < 2 * cleanCard k (Fintype.card State) n s c := hTlt
      have h1 : tEnd ≤ 4 * n + 3 * c + 6 + 3 * (2 * cleanCard k (Fintype.card State) n s c) := by
        omega
      exact (h1.trans (hQ n)).trans (natPoly_eval_mono Q hn_le)
    refine ⟨Finset.mem_univ r, ?_⟩
    rw [Option.isSome_iff_exists]
    refine ⟨decide (a ∈ A), ?_⟩
    dsimp only [V]
    rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none]
    change (sim.step^[Q.eval (encProd enc encBits (a, τ)).length]
      (sim.initCfg (delimit (enc a) ++ τ))).output.map eBit = [eBit (decide (a ∈ A))] ∧
      (sim.step^[Q.eval (encProd enc encBits (a, τ)).length]
        (sim.initCfg (delimit (enc a) ++ τ))).state = none
    rw [step_iterate_eq_of_halted sim hbudget hsim_halt, hsim_out, hsim_halt]
    exact ⟨rfl, rfl⟩

/-- **`CL ⊆ RP`**. -/
theorem CL_subset_RP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ RP enc :=
  CL_subset_ZPP.trans ZPP_subset_RP

/-- **`CL ⊆ coRP`**. -/
theorem CL_subset_coRP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ coRP enc :=
  CL_subset_ZPP.trans ZPP_subset_coRP

/-- **`CL ⊆ NP ∩ coNP`**. -/
theorem CL_subset_NP_inter_coNP {α : Type} {enc : α ↪ List Bool} :
    CL enc ⊆ NP enc ∩ coNP enc :=
  CL_subset_ZPP.trans ZPP_subset_NP_inter_coNP

/-- **`CL ⊆ BPP`**. -/
theorem CL_subset_BPP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ BPP enc :=
  CL_subset_RP.trans RP_subset_BPP

/-- **`CL ⊆ P/poly`**. -/
theorem CL_subset_PPolyOn {α : Type} {enc : α ↪ List Bool} :
    CL enc ⊆ Cslib.Circuits.Boolean.PPolyOn enc :=
  fun _ hA => Cslib.Circuits.Boolean.BPP_subset_PPolyOn (CL_subset_BPP hA)

/-- **`CL ⊆ PSPACE`**. -/
theorem CL_subset_PSPACE {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ PSPACE enc :=
  fun _ hA => NP_subset_PSPACE (CL_subset_NP_inter_coNP hA).1

end Cslib.Complexity
