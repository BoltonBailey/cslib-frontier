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
  | 0, _, _, _ => by simp [catalyticInit, Fin.castSucc_ne_last]
  | t + 1, i, z, hz => by
    have ih := cleanTape_eq_none_of_gt tm w τ s hwin t i z hz
    rw [Function.iterate_succ_apply']
    cases hq : (tm.step^[t] (catalyticInit tm w τ)).state with
    | none => rwa [step_of_halt hq]
    | some q =>
      rw [step_workTapes_of_state hq]
      cases ((tm.tr q _ _).workTapes i.castSucc).1 with
      | none => exact ih
      | some _ => exact (Function.update_of_ne (by have := hwin t i; omega) ..).trans ih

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
  have hr (c : Cfg k Bool State w) (hc : c = c₀.prependOutput c.output) :
      tm.step^[d] c = (tm.step^[d] c₀).prependOutput c.output := by
    have h : tm.step^[d] (c₀.prependOutput c.output) = (tm.step^[d] c₀).prependOutput c.output :=
      runFrom_map (tm.toMultiTapeNTM.prependOutputHom c.output) c₀ d
    rwa [← hc] at h
  rw [hr c₁ (Cfg.ext rfl rfl rfl rfl (by simp [c₀])),
    hr c₂ (Cfg.ext hs.symm hi.symm ht.symm hp.symm (by simp [c₀]))]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem step_iterate_eq_of_halted {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM k Bool State) {cfg : Cfg k Bool State w} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hh : (tm.step^[t₁] cfg).state = none) :
    tm.step^[t₂] cfg = tm.step^[t₁] cfg := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right _ _), step_of_halt hh]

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
  let run (τ : Fin c → Bool) (t : ℕ) := tm.step^[t] (catalyticInit tm w (List.ofFn τ))
  have hex (τ : Fin c → Bool) : ∃ T, (run τ T).Halted := (hhalt τ).imp fun _ h => h.1
  let firstHalt (τ : Fin c → Bool) : ℕ := Nat.find (hex τ)
  have hfirst_spec (τ) := Nat.find_spec (hex τ)
  have hfirst_rest (τ : Fin c → Bool) :
      (run τ (firstHalt τ)).workTapes (Fin.last k) = catalyticTape (List.ofFn τ) := by
    obtain ⟨T, hT, hrest⟩ := hhalt τ
    exact (congrArg (fun c => c.workTapes (Fin.last k))
      (step_iterate_eq_of_halted tm (Nat.find_min' (hex τ) hT) (hfirst_spec τ))).symm.trans hrest
  have hwinB {a : ℤ} {b : ℕ} (h : a.natAbs ≤ b) : -(b : ℤ) ≤ a ∧ (a + b).toNat < 2 * b + 1 := by
    omega
  have hcatB {a : ℤ} {b : ℕ} (h : a ≤ b) : (a + 1).toNat < b + 2 := by omega
  let encode : (Σ τ : Fin c → Bool, Fin (firstHalt τ + 1)) →
      CleanCode k State w.length s c × (Fin c → Bool) := fun ⟨τ, t⟩ =>
    (((run τ t).state, (run τ t).inputPos,
      fun i : Fin k => ⟨((run τ t).workTapePos i.castSucc + s).toNat, (hwinB (hwin τ t i)).2⟩,
      fun i j => (run τ t).workTapes i.castSucc ((j.val : ℤ) - s),
      ⟨((run τ t).workTapePos (Fin.last k) + 1).toNat, hcatB (hcat τ t).2.1⟩),
     fun j : Fin c => ((run τ t).workTapes (Fin.last k) (j.val : ℤ)).getD false)
  have hinj : Function.Injective encode := by
    rintro ⟨τ₁, t₁⟩ ⟨τ₂, t₂⟩ heq
    simp only [encode, Prod.mk.injEq] at heq
    obtain ⟨⟨hstate, hinPos, hcleanPos, hcleanTape, hcatPos⟩, hcatBits⟩ := heq
    have htoNat {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a.toNat = b.toNat) : a = b := by omega
    have hwp : (run τ₁ t₁).workTapePos = (run τ₂ t₂).workTapePos := funext fun idx =>
      idx.lastCases
        (add_right_cancel (htoNat (by linarith [(hcat τ₁ t₁).1])
          (by linarith [(hcat τ₂ t₂).1]) (congrArg Fin.val hcatPos)))
        fun i => add_right_cancel (htoNat (by linarith [(hwinB (hwin τ₁ t₁ i)).1])
          (by linarith [(hwinB (hwin τ₂ t₂ i)).1]) (congrArg (fun f => (f i).val) hcleanPos))
    have hwt : (run τ₁ t₁).workTapes = (run τ₂ t₂).workTapes := funext fun idx => funext fun z =>
      idx.lastCases (by
        have h1 := (hcat τ₁ t₁).2.2 z
        have h2 := (hcat τ₂ t₂).2.2 z
        by_cases hz : 0 ≤ z ∧ z < c
        · simp only [hz, and_self, ↓reduceIte, Option.isSome_iff_exists] at h1 h2
          obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := And.intro h1 h2
          have hb := congrFun hcatBits ⟨z.toNat, by omega⟩
          simp only [run, Int.toNat_of_nonneg hz.1, hb1, hb2, Option.getD_some] at hb
          rw [hb1, hb2, hb]
        · simp only [hz, ↓reduceIte] at h1 h2
          exact h1.trans h2.symm) fun i => by
        by_cases hz : z.natAbs ≤ s
        · simpa only [show (((z + s).toNat : ℕ) : ℤ) - s = z by omega] using
            congrFun (congrFun hcleanTape i) ⟨(z + s).toNat, by omega⟩
        · rw [cleanTape_eq_none_of_gt tm w _ s (hwin τ₁) t₁ i z (by omega),
            cleanTape_eq_none_of_gt tm w _ s (hwin τ₂) t₂ i z (by omega)]
    have hle_rem {σ₁ σ₂ : Fin c → Bool} {u₁ : Fin (firstHalt σ₁ + 1)} {u₂ : Fin (firstHalt σ₂ + 1)}
        (hs : (tm.step^[firstHalt σ₁ - u₁] (run σ₁ u₁)).state =
          (tm.step^[firstHalt σ₁ - u₁] (run σ₂ u₂)).state) :
        firstHalt σ₂ ≤ u₂ + (firstHalt σ₁ - u₁) :=
      Nat.find_min' _ <| by
        change (tm.step^[u₂ + (firstHalt σ₁ - u₁)] _).state = none
        rw [Nat.add_comm u₂.val, Function.iterate_add_apply, ← hs, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp u₁.isLt)]
        exact hfirst_spec σ₁
    have hrem : firstHalt τ₁ - t₁ = firstHalt τ₂ - t₂ := by
      have := hle_rem (step_iterate_core_eq tm _ hstate hinPos hwt hwp).1
      have := hle_rem (step_iterate_core_eq tm _ hstate.symm hinPos.symm hwt.symm hwp.symm).1
      omega
    have hwt_end := congrFun
      (step_iterate_core_eq tm (firstHalt τ₁ - t₁) hstate hinPos hwt hwp).2.2.1 (Fin.last k)
    dsimp only [run] at hwt_end
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.lt_succ_iff.mp t₁.isLt), hrem,
      Nat.sub_add_cancel (Nat.lt_succ_iff.mp t₂.isLt), hfirst_rest τ₁, hfirst_rest τ₂] at hwt_end
    obtain rfl := List.ofFn_injective (catalyticTape_injective hwt_end)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      linarith [Nat.sub_add_cancel (Nat.lt_succ_iff.mp t₁.isLt),
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp t₂.isLt)])))
  dsimp only
  set C := cleanCard k (Fintype.card State) w.length s c
  have hsum_le : ∑ τ : Fin c → Bool, (firstHalt τ + 1) ≤ C * 2 ^ c := by
    simpa only [Fintype.card_sigma, Fintype.card_fin, card_cleanCode, Fintype.card_fun,
      Fintype.card_bool] using (Fintype.card_le_of_injective encode hinj).trans_eq
        (Fintype.card_prod _ _)
  let slow := Finset.univ.filter fun τ : Fin c → Bool => 2 * C ≤ firstHalt τ
  have hslow_sum : slow.card * (2 * C + 1) ≤ C * 2 ^ c :=
    ((Finset.card_nsmul_le_sum slow _ _ fun _ hτ =>
      Nat.succ_le_succ (mem_filter.mp hτ).2).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)).trans hsum_le
  have hslow_le : 2 * slow.card ≤ 2 ^ c :=
    Nat.le_of_mul_le_mul_left (show C * (2 * slow.card) ≤ C * 2 ^ c by nlinarith)
      (by dsimp only [C, cleanCard]; positivity)
  have hpart : (univ.filter (firstHalt · < 2 * C)).card + slow.card = 2 ^ c := by
    simpa [slow, not_lt] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin c → Bool))) (firstHalt · < 2 * C)
  have hle_card : (univ.filter (firstHalt · < 2 * C)).card ≤
      (univ.filter fun τ : Fin c → Bool => ∃ T < 2 * C, (run τ T).Halted).card :=
    card_le_card fun τ hτ =>
      mem_filter.mpr ⟨mem_univ τ, firstHalt τ, (mem_filter.mp hτ).2, hfirst_spec τ⟩
  dsimp only [run] at hle_card
  omega

/-- Polynomial upper bound on `cleanCard` for log clean space and polynomial catalytic space. -/
private theorem exists_poly_bound_cleanCard (k cardState d : ℕ) (p : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n : ℕ,
      4 * n + 3 * p.eval n + 6 +
        2 * (2 * cleanCard k cardState n (d * (Nat.log2 n + 1)) (p.eval n)) ≤ Q.eval n := by
  let polyClean : Polynomial ℕ :=
    Polynomial.C ((cardState + 1) * (2 * d + 1) ^ k * 2 ^ (2 * k * (2 * d + 1))) *
      (Polynomial.X + 2) * (Polynomial.X + 1) ^ (k + 4 * k * d) * (p + 2)
  refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 6 +
    Polynomial.C 4 * polyClean, fun n => ?_⟩
  have hpow1 : (2 * (d * (Nat.log2 n + 1)) + 1) ^ k ≤ (2 * d + 1) ^ k * (n + 1) ^ k :=
    (Nat.mul_pow ..).symm ▸ Nat.pow_le_pow_left (by nlinarith [Nat.log2_le_self n]) k
  have hpow2 : 3 ^ (k * (2 * (d * (Nat.log2 n + 1)) + 1)) ≤
      2 ^ (2 * k * (2 * d + 1)) * (n + 1) ^ (4 * k * d) := by
    have : 2 * (k * (2 * (d * (Nat.log 2 n + 1)) + 1)) =
        2 * k * (2 * d + 1) + Nat.log 2 n * (4 * k * d) := by ring
    have : Nat.log 2 n * (4 * k * d) ≤ Nat.log 2 (n + 1) * (4 * k * d) :=
      Nat.mul_le_mul_right _ (by nat_log)
    nat_log
  have hclean_le :
      cleanCard k cardState n (d * (Nat.log2 n + 1)) (p.eval n) ≤ polyClean.eval n := by
    simp only [cleanCard, polyClean, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, pow_add]
    linarith [Nat.mul_le_mul_right (p.eval n + 2)
      (Nat.mul_le_mul (Nat.mul_le_mul_left ((cardState + 1) * (n + 2)) hpow1) hpow2)]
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
  | sim (q : State)
  | atRight (q : State)
  | stepRightCheck (q : State)
  | stepLeft2 (q : State)

private def preloadStateEquiv (State : Type) : PreloadState State ≃ Fin 5 ⊕ (Fin 4 × State) where
  toFun
    | .skipFrameEven => .inl 0
    | .skipFrameOdd => .inl 1
    | .copyCat => .inl 2
    | .rewindCat => .inl 3
    | .rewindInput => .inl 4
    | .sim q => .inr (0, q)
    | .atRight q => .inr (1, q)
    | .stepRightCheck q => .inr (2, q)
    | .stepLeft2 q => .inr (3, q)
  invFun
    | .inl ⟨0, _⟩ => .skipFrameEven
    | .inl ⟨1, _⟩ => .skipFrameOdd
    | .inl ⟨2, _⟩ => .copyCat
    | .inl ⟨3, _⟩ => .rewindCat
    | .inl ⟨4, _⟩ => .rewindInput
    | .inr (⟨0, _⟩, q) => .sim q
    | .inr (⟨1, _⟩, q) => .atRight q
    | .inr (⟨2, _⟩, q) => .stepRightCheck q
    | .inr (⟨3, _⟩, q) => .stepLeft2 q
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨⟨i, hi⟩, q⟩
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl

private instance instFintypePreloadState {State : Type} [Fintype State] :
    Fintype (PreloadState State) :=
  Fintype.ofEquiv _ (preloadStateEquiv State).symm

/-- Action touching only the catalytic tape `Fin.last k`. -/
private def catAction {k : ℕ} {State : Type} (inDir : SignType)
    (write : Option (Option Bool)) (catDir : SignType)
    (next : Option (PreloadState State)) : Action (k + 1) Bool (PreloadState State) where
  inputTape := inDir
  workTapes := Fin.lastCases (write, catDir) (fun _ => (none, 0))
  output := none
  state := next

/-- Action that leaves all `k + 1` work tapes untouched, moves input head by `dir`, emits nothing,
and moves to `next`. -/
private abbrev stayAction {k : ℕ} {State : Type} (dir : SignType)
    (next : Option (PreloadState State)) : Action (k + 1) Bool (PreloadState State) :=
  catAction dir none 0 next

/-- Given `tm : MultiTapeTM (k + 1) Bool State`, `preloadSimTM tm` reads `frame w ++ τ`, copies `τ`
onto tape `Fin.last k`, rewinds both heads, and simulates `tm` on `w` (in `≤ 2` steps per step of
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
    | .sim q =>
      let act := tm.tr q inp work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .zero => { act with inputTape := 0, state := some (.sim q') }
        | .pos => { act with inputTape := 1, state := some (.stepRightCheck q') }
        | .neg => { act with inputTape := (-1), state := some (.stepLeft2 q') }
    | .atRight q =>
      let act := tm.tr q none work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .neg => { act with inputTape := (-1), state := some (.sim q') }
        | _ => { act with inputTape := 0, state := some (.atRight q') }
    | .stepRightCheck q =>
      match inp with
      | some true => stayAction 1 (some (.sim q))
      | _ => stayAction 0 (some (.atRight q))
    | .stepLeft2 q => stayAction (-1) (some (.sim q))

/-- Control state of `preloadSimTM` corresponding to `cfg.inputPos` in state `q`. -/
private def simStateAt {State : Type} (n : ℕ) (p : Fin (n + 2)) (q : State) : PreloadState State :=
  if p.val ≤ n then .sim q else .atRight q

/-- Input-head position of `preloadSimTM` corresponding to `cfg.inputPos`. -/
private def simPosAt (n : ℕ) (p : Fin (n + 2)) : ℕ :=
  if p.val ≤ n then 2 * p.val else 2 * n + 1

/-- Simulation relation between `tm` on `w` and `preloadSimTM tm` on `frame w ++ τ`. -/
private structure SimRel {k : ℕ} {State : Type} {w τ : List Bool}
    (cfg : Cfg (k + 1) Bool State w)
    (scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)) : Prop where
  workTapes : scfg.workTapes = cfg.workTapes
  workTapePos : scfg.workTapePos = cfg.workTapePos
  output : scfg.output = cfg.output
  state : scfg.state = cfg.state.map (simStateAt w.length cfg.inputPos)
  inputPos : ∀ q, cfg.state = some q → scfg.inputPos.val = simPosAt w.length cfg.inputPos

private theorem update_catalyticTape_take (τ : List Bool) {j : ℕ} (hj : j < τ.length) :
    Function.update (catalyticTape (τ.take j)) (j : ℤ) (some τ[j]) =
      catalyticTape (τ.take (j + 1)) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    simp [catalyticTape, List.getElem?_take_of_lt (Nat.lt_succ_self j), List.getElem?_eq_getElem hj]
  · rw [Function.update_of_ne hz]
    simp only [catalyticTape]
    split_ifs with h0
    · by_cases hlt : z.toNat < j
      · rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_eq_none ((List.length_take_le j τ).trans (by omega)),
          List.getElem?_eq_none ((List.length_take_le (j + 1) τ).trans (by omega))]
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

private abbrev dirInt : SignType → ℤ
  | .zero => 0
  | .pos => 1
  | .neg => -1

private theorem moveInputPos_pos_val {n : ℕ} {p : Fin (n + 2)} (hp : p.val < n + 1) :
    (moveInputPos p 1).val = p.val + 1 :=
  congrArg Fin.val (moveInputPos_pos_of_ne_right p (Nat.ne_of_lt hp))

private theorem preload_catStep {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) {w τ : List Bool}
    {s s' : PreloadState State} {p p' : ℕ}
    {hp : p < (delimit w ++ τ).length + 2} {hp' : p' < (delimit w ++ τ).length + 2}
    {catT catT' : ℤ → Option Bool} {catP catP' : ℤ}
    {inDir catDir : SignType} {wr : Option (Option Bool)}
    (htr : (preloadSimTM tm).tr s
      (preloadCfg (k := k) w τ s p hp catT catP).inputSymbol
      (preloadCfg (k := k) w τ s p hp catT catP).workTapeSymbols =
      catAction inDir wr catDir (some s'))
    (hp_eq : (p' : ℤ) = (p : ℤ) + dirInt inDir)
    (hcatT : (match wr with | none => catT | some v => Function.update catT catP v) = catT')
    (hcatP : catP + dirInt catDir = catP') :
    (preloadSimTM tm).step (preloadCfg (k := k) w τ s p hp catT catP) =
      preloadCfg w τ s' p' hp' catT' catP' := by
  rw [step_of_state rfl, htr]
  refine Cfg.ext rfl (Fin.ext ?_)
    (funext fun idx => idx.lastCases
      (by cases wr <;> simpa [Action.apply, catAction, preloadCfg] using hcatT)
      fun _ => by simp [Action.apply, catAction, preloadCfg, Fin.castSucc_ne_last])
    (funext fun idx => idx.lastCases
      (by cases catDir <;> simpa [Action.apply, catAction, preloadCfg, dirInt] using hcatP)
      fun _ => by simp [Action.apply, catAction, preloadCfg, Fin.castSucc_ne_last])
    (by simp [Action.apply, catAction, preloadCfg])
  simp only [Action.apply, catAction, preloadCfg]
  cases inDir with
  | zero =>
    change (p' : ℤ) = p + 0 at hp_eq
    simpa [moveInputPos_zero] using show p = p' by omega
  | one =>
    change (p' : ℤ) = p + 1 at hp_eq
    simpa [moveInputPos_pos_val (p := ⟨p, hp⟩) (by dsimp only; omega)] using
      show p + 1 = p' by omega
  | neg_one =>
    change (p' : ℤ) = p + -1 at hp_eq
    simpa only [val_moveInputPos_neg] using show p - 1 = p' by omega

private theorem simRel_stayAction {k : ℕ} {State : Type} {w τ : List Bool}
    {cfg : Cfg (k + 1) Bool State w}
    {scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)}
    {dir : SignType} {q : State} {s' : PreloadState State}
    (hwt : scfg.workTapes = cfg.workTapes) (hwp : scfg.workTapePos = cfg.workTapePos)
    (hout : scfg.output = cfg.output) (hst : cfg.state = some q)
    (hs' : s' = simStateAt w.length cfg.inputPos q)
    (hp' : (moveInputPos scfg.inputPos dir).val = simPosAt w.length cfg.inputPos) :
    SimRel cfg ((stayAction dir (some s')).apply scfg) :=
  ⟨funext fun idx => idx.lastCases (by simp [catAction, Action.apply, hwt])
      fun _ => by simp [catAction, Action.apply, hwt],
    funext fun idx => idx.lastCases (by simp [catAction, Action.apply, hwp])
      fun _ => by simp [catAction, Action.apply, hwp],
    by simp [catAction, Action.apply, hout], by simp [catAction, Action.apply, hst, hs'],
    fun _ _ => by simpa [catAction, Action.apply] using hp'⟩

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
  have hin : scfg.inputSymbol = (delimit w)[2 * i]? := by
    rw [inputSymbolInner (2 * i) (by omega) (by enc_len), ← List.getElem?_eq_getElem (by enc_len),
      List.getElem?_append_left (by enc_len)]
  rw [step_of_state hsst, preloadSimTM, tr_ofTr, hin]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · rw [getElem?_delimit_two_mul hlt]
    exact simRel_stayAction hwt hwp hout hst
      (by simp [simStateAt, hcp, Nat.succ_le_of_lt hlt])
      (by
        rw [moveInputPos_pos_val (by enc_len)]
        simp only [simPosAt, hcp, Nat.succ_le_of_lt hlt, ↓reduceIte]
        omega)
  · rw [getElem?_delimit_two_mul_length]
    exact simRel_stayAction hwt hwp hout hst (by simp [simStateAt, hcp])
      (by simp [moveInputPos_zero, simPosAt, hcp, hsp])

private theorem preload_skipFrame {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (i : ℕ) (hi : i ≤ w.length),
      (preloadSimTM tm).step^[2 * i] ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
        preloadCfg w τ .skipFrameEven (2 * i + 1) (by enc_len) (fun _ => none) 0
  | 0, _ =>
    Cfg.ext rfl rfl (funext fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init, preloadCfg])
      (funext fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init, preloadCfg]) rfl
  | i + 1, hi => by
    conv_lhs => rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      preload_skipFrame tm w τ i (by omega),
      preload_catStep tm (s' := .skipFrameOdd) (p' := 2 * i + 2) (hp' := by enc_len) (by
        rw [preloadSimTM, tr_ofTr, inputSymbolInner (2 * i) (Nat.add_comm _ 1) (by enc_len),
          ← List.getElem?_eq_getElem (by enc_len), List.getElem?_append_left (by enc_len),
          getElem?_delimit_two_mul (by omega)])
        (by dsimp only [dirInt]; omega) rfl (add_zero _)]
    exact preload_catStep tm (inDir := 1) (wr := none) (catDir := 0)
      (by simp only [preloadSimTM, tr_ofTr, stayAction]) (by dsimp only [dirInt]; omega) rfl
      (add_zero _)

private theorem preload_copyCat {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (j : ℕ) (hj : j ≤ τ.length),
      (preloadSimTM tm).step^[j]
        (preloadCfg w τ .copyCat (2 * w.length + 2) (by enc_len) (fun _ => none) 0) =
        preloadCfg w τ .copyCat (2 * w.length + 2 + j) (by enc_len) (catalyticTape (τ.take j)) j
  | 0, _ => by simp [catalyticTape_nil]
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', preload_copyCat tm w τ j (by omega)]
    exact preload_catStep tm (inDir := 1) (wr := some (some τ[j])) (catDir := 1) (by
      have hin : (preloadCfg (k := k) (State := State) w τ .copyCat (2 * w.length + 2 + j)
          (by enc_len) (catalyticTape (τ.take j)) j).inputSymbol = some τ[j] := by
        rw [inputSymbolInner (2 * w.length + 1 + j) (by dsimp only [preloadCfg]; omega)
          (by enc_len), ← List.getElem?_eq_getElem (by enc_len),
          List.getElem?_append_right (by enc_len), length_delimit, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by omega)]
      rw [preloadSimTM, tr_ofTr, hin])
      (by dsimp only [dirInt]; omega) (update_catalyticTape_take τ (by omega))
      (by dsimp only [dirInt]; omega)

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
    rw [Function.iterate_succ_apply', preload_rewindCat tm w τ d (by omega)]
    exact preload_catStep tm (inDir := 0) (wr := none) (catDir := -1) (by
      have hws : (preloadCfg (k := k) (State := State) w τ .rewindCat ((delimit w ++ τ).length + 1)
          (Nat.lt_succ_self _) (catalyticTape τ) ((τ.length : ℤ) - 1 - d)).workTapeSymbols
          (Fin.last k) = some τ[τ.length - 1 - d] := by
        simp only [Cfg.workTapeSymbols, preloadCfg, ↓reduceIte, catalyticTape,
          show 0 ≤ (τ.length : ℤ) - 1 - d by omega,
          show ((τ.length : ℤ) - 1 - d).toNat = τ.length - 1 - d by omega,
          List.getElem?_eq_getElem (show τ.length - 1 - d < τ.length by omega)]
      rw [preloadSimTM, tr_ofTr, hws]) (by dsimp only [dirInt]; omega) rfl
      (by dsimp only [dirInt]; omega)

private theorem preload_rewindInput {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (d : ℕ) (hd : d ≤ (delimit w ++ τ).length),
      (preloadSimTM tm).step^[d]
        (preloadCfg w τ .rewindInput (delimit w ++ τ).length (by omega) (catalyticTape τ) 0) =
        preloadCfg w τ .rewindInput ((delimit w ++ τ).length - d) (by omega) (catalyticTape τ) 0
  | 0, _ => by simp
  | d + 1, hd => by
    rw [Function.iterate_succ_apply', preload_rewindInput tm w τ d (by omega)]
    exact preload_catStep tm (inDir := -1) (wr := none) (catDir := 0) (by
      rw [preloadSimTM, tr_ofTr, inputSymbolInner ((delimit w ++ τ).length - d - 1)
        (by dsimp only [preloadCfg]; omega) (by omega)])
      (by dsimp only [dirInt]; omega) rfl (add_zero _)

private theorem preload_reaches_init {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    SimRel (catalyticInit tm w τ)
      ((preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 6]
        ((preloadSimTM tm).initCfg (delimit w ++ τ))) := by
  rw [show 4 * w.length + 3 * τ.length + 6 =
      1 + (1 + ((delimit w ++ τ).length + (1 + (τ.length + (1 + (τ.length + (1 + 2 * w.length)))))))
      by enc_len]
  simp only [Function.iterate_add_apply, Function.iterate_one]
  rw [preload_skipFrame tm w τ w.length le_rfl,
    preload_catStep tm (s' := .copyCat) (p' := 2 * w.length + 2) (hp' := by enc_len)
      (catT' := fun _ => none) (catP' := 0) (by
        rw [preloadSimTM, tr_ofTr, inputSymbolInner (2 * w.length) (Nat.add_comm _ 1) (by enc_len),
          ← List.getElem?_eq_getElem (by enc_len), List.getElem?_append_left (by enc_len),
          getElem?_delimit_two_mul_length]) (by dsimp only [dirInt]; omega) rfl (add_zero _),
    preload_copyCat tm w τ τ.length le_rfl,
    preload_catStep tm (s' := .rewindCat) (p' := (delimit w ++ τ).length + 1)
      (hp' := Nat.lt_succ_self _) (catT' := catalyticTape τ) (catP' := (τ.length : ℤ) - 1) (by
        rw [preloadSimTM, tr_ofTr, inputSymbol_eq_none_of_boundary
          (Or.inr (by dsimp only [preloadCfg]; enc_len))]) (by enc_len [dirInt])
      (by simp only [List.take_length]) (by dsimp only [dirInt]; omega),
    preload_rewindCat tm w τ τ.length le_rfl,
    preload_catStep tm (s' := .rewindInput) (p' := (delimit w ++ τ).length) (hp' := by omega)
      (catT' := catalyticTape τ) (catP' := 0) (inDir := -1) (wr := none) (catDir := 1) (by
        have hws : (preloadCfg (k := k) (State := State) w τ .rewindCat
            ((delimit w ++ τ).length + 1) (Nat.lt_succ_self _) (catalyticTape τ)
            ((τ.length : ℤ) - 1 - τ.length)).workTapeSymbols (Fin.last k) = none := by
          simp only [Cfg.workTapeSymbols, preloadCfg, ↓reduceIte, catalyticTape,
            show ¬ (0 ≤ (τ.length : ℤ) - 1 - τ.length) by omega]
        rw [preloadSimTM, tr_ofTr, hws])
      (by dsimp only [dirInt]; omega) rfl (by dsimp only [dirInt]; omega),
    preload_rewindInput tm w τ (delimit w ++ τ).length le_rfl,
    preload_catStep tm (s' := .stepRightCheck tm.q₀) (p' := 1) (hp' := by enc_len)
      (catT' := catalyticTape τ) (catP' := 0) (by
        rw [preloadSimTM, tr_ofTr, inputSymbol_eq_none_of_boundary (Or.inl (Nat.sub_self _))])
      (by dsimp only [dirInt]; omega) rfl (add_zero _)]
  exact simRel_stepRightCheck tm tm.q₀ (catalyticInit tm w τ) _ rfl
    (funext fun _ => by simp [preloadCfg, catalyticInit]) rfl rfl rfl 0 (Nat.zero_le _) rfl rfl

private theorem simRel_step {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State)
    {cfg : Cfg (k + 1) Bool State w}
    {scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)}
    (hrel : SimRel cfg scfg) :
    ∃ d ≤ 2, SimRel (tm.step cfg) ((preloadSimTM tm).step^[d] scfg) := by
  cases hq : cfg.state with
  | none => exact ⟨0, Nat.zero_le _, (step_of_halt hq).symm ▸ hrel⟩
  | some q =>
    obtain ⟨hwt, hwp, hout, hst_rel, hin_rel⟩ := hrel
    have hws : scfg.workTapeSymbols = cfg.workTapeSymbols :=
      funext fun _ => by simp [Cfg.workTapeSymbols, hwt, hwp]
    set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with hact_def
    have hcfg_step : tm.step cfg = act.apply cfg := step_of_state hq
    have hcfg_st : (tm.step cfg).state = act.state := congrArg Cfg.state hcfg_step
    have hcfg_ip : (tm.step cfg).inputPos = moveInputPos cfg.inputPos act.inputTape :=
      congrArg Cfg.inputPos hcfg_step
    let lift (d : SignType) (s' : Option (PreloadState State)) :=
      ({ act with inputTape := d, state := s' } : Action _ _ _).apply scfg
    have hlift (d s') : (lift d s').workTapes = (tm.step cfg).workTapes ∧
        (lift d s').workTapePos = (tm.step cfg).workTapePos ∧
        (lift d s').output = (tm.step cfg).output := by
      simp only [lift, hcfg_step, Action.apply_workTapes, Action.apply_workTapePos,
        Action.apply_output, hwt, hwp, hout, and_self]
    have h1 {d s'} (hst : (preloadSimTM tm).step scfg = lift d s')
        (hs' : s' = (tm.step cfg).state.map (simStateAt w.length (tm.step cfg).inputPos))
        (hp' : ∀ q', (tm.step cfg).state = some q' →
          (moveInputPos scfg.inputPos d).val = simPosAt w.length (tm.step cfg).inputPos) :
        ∃ n ≤ 2, SimRel (tm.step cfg) ((preloadSimTM tm).step^[n] scfg) :=
      ⟨1, by decide, (congrFun (Function.iterate_one _) scfg).trans hst ▸
        ⟨(hlift _ _).1, (hlift _ _).2.1, (hlift _ _).2.2, hs', hp'⟩⟩
    have hstay {q'} (hn : act.state = some q')
        (hst : (preloadSimTM tm).step scfg = lift 0 (some (simStateAt w.length cfg.inputPos q')))
        (hmv : moveInputPos cfg.inputPos act.inputTape = cfg.inputPos) :=
      h1 hst (by simp only [hcfg_st, hn, Option.map_some, hcfg_ip, hmv])
        fun _ _ => by rw [hcfg_ip, hmv, moveInputPos_zero, hin_rel q hq]
    have hnone (hn : act.state = none) (hst : (preloadSimTM tm).step scfg = lift 0 none) :=
      h1 hst (by simp only [hcfg_st, hn, Option.map_none])
        fun _ h => by simp only [hcfg_st, hn, reduceCtorEq] at h
    by_cases hle : cfg.inputPos.val ≤ w.length
    · have hsp_eq : scfg.inputPos.val = 2 * cfg.inputPos.val := by
        simpa only [simPosAt, hle, ↓reduceIte] using hin_rel q hq
      have hin : scfg.inputSymbol = cfg.inputSymbol := by
        rcases eq_or_ne cfg.inputPos.val 0 with h0 | hne
        · rw [inputSymbol_eq_none_of_boundary (Or.inl (by omega)),
            inputSymbol_eq_none_of_boundary (Or.inl h0)]
        · rw [inputSymbolInner (cfg := cfg) (cfg.inputPos.val - 1) (by omega) (by omega),
            inputSymbolInner (cfg := scfg) (2 * (cfg.inputPos.val - 1) + 1) (by omega) (by enc_len),
            ← List.getElem?_eq_getElem (by enc_len), List.getElem?_append_left (by enc_len),
            getElem?_delimit_two_mul_add_one (by omega), List.getElem?_eq_getElem (by omega)]
      have htr := step_of_state (tm := preloadSimTM tm)
        (by simpa only [hq, Option.map_some, simStateAt, hle, ↓reduceIte] using hst_rel)
      conv_rhs at htr => simp only [preloadSimTM, tr_ofTr, hin, hws, ← hact_def]
      cases hn : act.state with
      | none => exact hnone hn (by simpa only [lift, hn] using htr)
      | some q' =>
        cases hdir : act.inputTape with
        | zero =>
          exact hstay hn (by simpa only [lift, hn, hdir, simStateAt, hle, ↓reduceIte] using htr)
            (hdir ▸ moveInputPos_zero _)
        | one =>
          refine ⟨2, le_rfl, ?_⟩
          rw [Function.iterate_succ_apply', Function.iterate_one,
            show (preloadSimTM tm).step scfg = lift 1 _ by simpa only [lift, hn, hdir] using htr]
          exact simRel_stepRightCheck tm q' (tm.step cfg) (lift 1 (some (.stepRightCheck q')))
            (hlift _ _).1 (hlift _ _).2.1 (hlift _ _).2.2 (hcfg_st.trans hn) rfl cfg.inputPos.val
            hle (by rw [hcfg_ip, hdir, moveInputPos_pos_val (by omega)])
            (by rw [Action.apply_inputPos, moveInputPos_pos_val (by enc_len), hsp_eq])
        | neg_one =>
          refine ⟨2, le_rfl, ?_⟩
          rw [Function.iterate_succ_apply', Function.iterate_one,
            show (preloadSimTM tm).step scfg = lift (-1) _ by simpa only [lift, hn, hdir] using htr,
            step_of_state (tm := preloadSimTM tm) rfl, preloadSimTM, tr_ofTr]
          exact simRel_stayAction (hlift (-1) (some (.stepLeft2 q'))).1 (hlift _ _).2.1
            (hlift _ _).2.2 (hcfg_st.trans hn)
            (by simp only [simStateAt, hcfg_ip, hdir, val_moveInputPos_neg,
              show cfg.inputPos.val - 1 ≤ w.length by omega, ↓reduceIte])
            (by simp only [lift, Action.apply_inputPos, val_moveInputPos_neg, simPosAt, hcfg_ip,
              hdir, show cfg.inputPos.val - 1 ≤ w.length by omega, ↓reduceIte]; omega)
    · have hpr : cfg.inputPos.val = w.length + 1 := by omega
      have htr := step_of_state (tm := preloadSimTM tm)
        (by simpa only [hq, Option.map_some, simStateAt, hle, ↓reduceIte] using hst_rel)
      conv_rhs at htr => simp only [preloadSimTM, tr_ofTr,
        ← inputSymbol_eq_none_of_boundary (Or.inr hpr), hws, ← hact_def]
      cases hn : act.state with
      | none => exact hnone hn (by simpa only [lift, hn] using htr)
      | some q' =>
        cases hdir : act.inputTape with
        | neg_one =>
          exact h1 (by simpa only [lift, hn, hdir] using htr)
            (by simp only [hcfg_st, hn, Option.map_some, simStateAt, hcfg_ip, hdir,
              val_moveInputPos_neg, hpr, Nat.add_sub_cancel, le_rfl, ↓reduceIte])
            fun _ _ => by simp only [val_moveInputPos_neg, hin_rel q hq, simPosAt, hcfg_ip, hdir,
              hpr, Nat.not_succ_le_self, Nat.add_sub_cancel, le_rfl, ↓reduceIte]
        | zero =>
          exact hstay hn (by simpa only [lift, hn, hdir, simStateAt, hle, ↓reduceIte] using htr)
            (hdir ▸ moveInputPos_zero _)
        | one =>
          exact hstay hn (by simpa only [lift, hn, hdir, simStateAt, hle, ↓reduceIte] using htr)
            (hdir ▸ (Fin.ext hpr : cfg.inputPos = Fin.last _).symm ▸ moveInputPos_rightBoundary)

private theorem simRel_iterate {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) :
    ∀ T : ℕ, ∃ D ≤ 2 * T,
      SimRel (tm.step^[T] (catalyticInit tm w τ))
        ((preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 6 + D]
          ((preloadSimTM tm).initCfg (delimit w ++ τ)))
  | 0 => ⟨0, le_rfl, preload_reaches_init tm w τ⟩
  | T + 1 => by
    obtain ⟨D, hD, hrel⟩ := simRel_iterate tm T
    obtain ⟨d, hd, hstep⟩ := simRel_step tm hrel
    exact ⟨D + d, by omega, by
      rw [show 4 * w.length + 3 * τ.length + 6 + (D + d) =
          d + (4 * w.length + 3 * τ.length + 6 + D) by omega,
        Function.iterate_add_apply (preloadSimTM tm).step d _,
        Function.iterate_succ_apply' tm.step T]
      exact hstep⟩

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
  let descSim : Desc :=
    desc ((Fintype.equivFin (PreloadState State)).toEmbedding.trans Fin.valEmbedding) eBit sim
  let V : α × List Bool → Option Bool := fun x =>
    runBool descSim (encProd enc encBits x) (Q.eval (encProd enc encBits x).length)
  have henc_poly : ComputableInPolyTime (fun x : α × List Bool => encProd enc encBits x)
      (encProd enc encBits) encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hV_poly : ComputableInPolyTime V (encProd enc encBits) (encSilentOption encBool) :=
    computableInPolyTime_runBool (ComputableInPolyTime.const descSim) henc_poly
      ((ComputableInPolyTime.unary_eval Q).comp
        (ComputableInLogSpace.bitsLength.computableInPolyTime.comp henc_poly))
  have hhalt_eq {State' : Type} {w : List Bool} (M : MultiTapeTM (k + 1) Bool State')
      {cfg : Cfg (k + 1) Bool State' w} {t₁ t₂ : ℕ}
      (h₁ : (M.step^[t₁] cfg).state = none) (h₂ : (M.step^[t₂] cfg).state = none) :
      M.step^[t₁] cfg = M.step^[t₂] cfg :=
    (le_total t₁ t₂).elim (fun h => (step_iterate_eq_of_halted M h h₁).symm)
      fun h => step_iterate_eq_of_halted M h h₂
  have hsim_halted (a : α) (τ : List Bool) (hτ : τ.length = p.eval (enc a).length)
      {T : ℕ} (hThalt : (tm.step^[T] (catalyticInit tm (enc a) τ)).state = none) :
      ∃ D ≤ 2 * T,
        let tEnd := 4 * (enc a).length + 3 * τ.length + 6 + D
        (sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ))).state = none ∧
        (sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ))).output = [decide (a ∈ A)] := by
    obtain ⟨_, _, T₀, hT₀halt, _, hT₀out⟩ := hdec a τ hτ
    obtain ⟨D, hDle, hrel⟩ := simRel_iterate tm T (w := enc a) (τ := τ)
    exact ⟨D, hDle, hrel.state.trans (congrArg _ hThalt),
      hrel.output.trans ((hhalt_eq tm hThalt hT₀halt) ▸ hT₀out)⟩
  refine ⟨p, V, hV_poly, fun a => ⟨?_, ?_⟩⟩
  · intro r b hb
    set τ := List.ofFn r
    obtain ⟨_, _, T, hThalt, _, _⟩ := hdec a τ List.length_ofFn
    obtain ⟨D, -, hsim_halt, hsim_out⟩ := hsim_halted a τ List.length_ofFn hThalt
    rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none] at hb
    have hb_out : [eBit (decide (a ∈ A))] = [eBit b] :=
      (congrArg (List.map eBit) hsim_out).symm.trans
        ((congrArg (fun c => c.output.map eBit) (hhalt_eq sim hb.2 hsim_halt)).symm.trans hb.1)
    rw [← eBit.injective (List.singleton_inj.mp hb_out), decide_eq_true_iff]
  · set n := (enc a).length with hn
    set c := p.eval n
    set s := d * (Nat.log2 n + 1)
    refine (catalytic_markov_fast_count tm (enc a) s c
      (fun r => (hdec a (List.ofFn r) List.length_ofFn).1)
      (fun r => (hdec a (List.ofFn r) List.length_ofFn).2.1)
      (fun r => (hdec a (List.ofFn r) List.length_ofFn).2.2.imp fun _ h => ⟨h.1, h.2.1⟩)
      ).trans (Nat.mul_le_mul_left 2 (card_le_card fun r hr => ?_))
    obtain ⟨_, T, hTlt, hThalt⟩ := mem_filter.mp hr
    rw [← hn] at hTlt
    set τ := List.ofFn r
    obtain ⟨D, hDle, hsim_halt, hsim_out⟩ := hsim_halted a τ List.length_ofFn hThalt
    have hQmono : Q.eval n ≤ Q.eval (encProd enc encBits (a, τ)).length := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _)
    have hbudget : 4 * (enc a).length + 3 * τ.length + 6 + D ≤
        Q.eval (encProd enc encBits (a, τ)).length :=
      le_trans (le_trans (by simp only [τ, c, s, List.length_ofFn] at hTlt ⊢; omega) (hQ n)) hQmono
    refine mem_filter.mpr ⟨Finset.mem_univ r, Option.isSome_iff_exists.mpr ⟨decide (a ∈ A), ?_⟩⟩
    rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none]
    have heq := step_iterate_eq_of_halted sim hbudget hsim_halt
    exact ⟨(congrArg (fun c => c.output.map eBit) heq).trans (congrArg (List.map eBit) hsim_out),
      (congrArg Cfg.state heq).trans hsim_halt⟩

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
