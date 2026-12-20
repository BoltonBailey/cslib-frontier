/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.ImmermanSzelepcsenyiCore
import CslibFrontier.Foundations.Data.Fin.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Immerman–Szelepcsényi Theorem (`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))`, KMPS Theorem 4)

Formalizes Theorem 4 of Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§1.3 & §3.1): for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (without any
space-constructibility assumption on `s` or `c`),

`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))` and `CNSPACE(s, c) ⊆ coCNSPACE(O(s), O(c))`.

## Proof architecture

Building on the nondeterministic extended KMPS harness and path/row-sum/escape subroutines in
`ImmermanSzelepcsenyiCore.lean`, this file proves:

1. **Inductive counting loops (`is_inner_loop`, `is_vLoop`)**:
   Given `rCur = |reachFinset C iStart t|`, universally soundly and existentially completely
   computes `rNext = |reachFinset C iStart (t + 1)|` in `O(1)` scalar registers (`O(s)` clean
   space, `O(c)` catalytic space).
2. **Final verification (`is_final_loop`) & full solver (`is_solve_mode36`)**:
   Given `rCur = |reachFinset C iStart K|`, verifies for every reachable vertex `u` that
   `∑ v, C u v = 2` (no escape from the `s'`-window) and `ptmTreeAcceptVec u = 0` (`a ∉ Aᶜ`).
3. **Outer `s'`-enumeration driver (`is_genSLoop`) & compilation (`coCNSPACE_subset_CNSPACE`)**:
   Iterates `s' = 0 .. s` via `reaches_genInit_params`, `reaches_compress_to_solve`,
   `reaches_genLocateInit`, and `reaches_genUnwind_finish` (restoring `τ` bit-for-bit on every
   nondeterministic branch), and compiles via `CatalyticNondetStepMachine.mem_CNSPACE`.

## Main results

* `Cslib.Complexity.coCNSPACE_subset_CNSPACE`:
  **`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.
* `Cslib.Complexity.CNSPACE_subset_coCNSPACE`:
  **`CNSPACE(s, c) ⊆ coCNSPACE(O(s), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorem 4, 2025][KouckyMertzPyneSami2025]
* [N. Immerman, *Nondeterministic space is closed under complementation*,
  SIAM J. Comput. 17(5):935–938, 1988][Immerman1988]
* [R. Szelepcsényi, *The method of forcing for nondeterministic automata*,
  Bulletin of the EATCS 33:96–100, 1987][Szelepcsenyi1987]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Bundled loop invariants and shared `u`-loop combinators -/

/-- Bundled solver state invariant threading `SameBase`, `iStart`, and `ISAligned`. -/
private structure ISStateInv {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L cTot p actOff) (st36 : KMPSState) (iStart : Fin p.kThr)
    (m : ℕ) (st : KMPSState) (ex : ISExtra) : Prop where
  hsb : SameBase st36 st
  his : st.stream.iStart = iStart.val
  hal : ISAligned ctx m st ex

private theorem ISStateInv.atMode {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot m : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : ISCtx M eS w cat s' c B L cTot p actOff} {st36 : KMPSState} {iStart : Fin p.kThr}
    {st : KMPSState} {ex : ISExtra} (inv : ISStateInv ctx st36 iStart m st ex)
    (m' in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) {ex' : ISExtra}
    (hcp' : cat' ≤ cTot) (hB' : (st.atMode m' in' cat' q' tr').Bounded B) (hEx' : ex'.Bounded B) :
    ISStateInv ctx st36 iStart m' (st.atMode m' in' cat' q' tr') ex' :=
  ⟨inv.hsb, inv.his, inv.hal.atMode m' in' cat' q' tr' hcp' hB' hEx'⟩

private theorem ISStateInv.withMode {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot m : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : ISCtx M eS w cat s' c B L cTot p actOff} {st36 : KMPSState} {iStart : Fin p.kThr}
    {st : KMPSState} {ex : ISExtra} (inv : ISStateInv ctx st36 iStart m st ex)
    {m' : ℕ} (hm' : m' ≤ B) {ex' : ISExtra} (hEx' : ex'.Bounded B) :
    ISStateInv ctx st36 iStart m' { st with head := { st.head with mode := m' } } ex' :=
  ⟨inv.hsb, inv.his, inv.hal.withMode hm' hEx'⟩

private theorem ISStateInv.withEx {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot m : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : ISCtx M eS w cat s' c B L cTot p actOff} {st36 : KMPSState} {iStart : Fin p.kThr}
    {st : KMPSState} {ex : ISExtra} (inv : ISStateInv ctx st36 iStart m st ex)
    {ex' : ISExtra} (hEx' : ex'.Bounded B) :
    ISStateInv ctx st36 iStart m st ex' :=
  ⟨inv.hsb, inv.his, inv.hal.withEx hEx'⟩

/-- Shared `mode 25` target postcondition for the Phase-1 inner and outer inductive-counting
loops. -/
private def ISPost25 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L cTot p actOff) (st36 : KMPSState) (iStart : Fin p.kThr)
    (t rNextTgt vTgt : ℕ) (cfg : CatalyticStepCfg (KMPSState × ISExtra) w) : Prop :=
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  ∃ (st2 : KMPSState) (ex2 : ISExtra) (hin2 : st2.head.inPos < w.length + 2),
    cfg = extCfg w st2 ex2 hin2 cat ∧ ISStateInv ctx st36 iStart 25 st2 ex2 ∧
    ex2.phase = 1 ∧ ex2.t = t ∧ ex2.rCur = (reachFinset C iStart t).card ∧
    ex2.rNext = rNextTgt ∧ ex2.v = vTgt

private theorem seen_succ_le_filter {K : ℕ} (R : Finset (Fin K)) {u seen : ℕ}
    (hu : u < K) (huR : (⟨u, hu⟩ : Fin K) ∈ R)
    (hle : seen ≤ (R.filter fun x : Fin K => x.val < u).card) :
    seen + 1 ≤ (R.filter fun x : Fin K => x.val < u + 1).card := by
  rw [Fin.card_filter_val_lt_succ hu R]
  simp only [huR, ↓reduceIte]
  omega

private theorem seen_eq_filter_of_succ {K : ℕ} (R : Finset (Fin K)) {u seen : ℕ}
    (hu : u < K) (huR : (⟨u, hu⟩ : Fin K) ∈ R)
    (heq : seen + 1 = (R.filter fun x : Fin K => x.val < u + 1).card) :
    seen = (R.filter fun x : Fin K => x.val < u).card := by
  rw [Fin.card_filter_val_lt_succ hu R] at heq
  simp only [huR, ↓reduceIte] at heq
  omega

/-- Shared nondeterministic `u`-loop soundness branch for `mode 26` and `mode 32`: skips `u` on
`false`, runs `is_path_sound` on `true`, aborts on path-abort or `cur ≠ u`, and passes
`cur = u ∈ R_t` to `hMatch`. -/
private theorem is_uLoop_branch_sound {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L m : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (t : ℕ) (ht : t ≤ p.kThr) {u : ℕ} (huLt : u < p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (inv : ISStateInv ctx st36 iStart m st ex) (htEx : ex.t = t) (huEx : ex.u = u)
    (hph : ex.phase = 1 ∨ ex.phase = 2)
    (hseLe : ex.seen ≤ ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).filter fun x : Fin p.kThr => x.val < u).card)
    {Q : CatalyticStepCfg (KMPSState × ISExtra) w → Prop}
    (hAbQ : ∀ cfg, Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg → Q cfg)
    (hsol : isKMPSExtSolverMode st = true)
    (hstepF : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ false =
      .cont (st, { ex with u := u + 1 }) .stay false .stay)
    (hstepT : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ true =
      .cont ({ st with head := { st.head with mode := 28 } },
        { ex with wCur := iStart.val, wStep := 0 }) .stay false .stay)
    (hSkip : NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L
      (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) Q
      (extCfg w st { ex with u := u + 1 } hin cat))
    (hMatch : ∀ (in1 cat1 gv1 gb1 qt1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour)
      (hin1 : in1 < w.length + 2),
      let st1 := st.atMode 28 in1 cat1 q1 tr1
      let ex1 : ISExtra :=
        { ex with wCur := u, wStep := t, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
      let R := reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t
      ISStateInv ctx st36 iStart 28 st1 ex1 → (⟨u, huLt⟩ : Fin p.kThr) ∈ R →
      ex.seen + 1 ≤ (R.filter fun x : Fin p.kThr => x.val < u + 1).card → ex.seen + 1 ≤ B →
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L
        (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) Q (extCfg w st1 ex1 hin1 cat)) :
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L
      (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) Q (extCfg w st ex hin cat) := by
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 := ctx.hp.sixtyfour_le_B
  let st28 := { st with head := { st.head with mode := 28 } }
  let exT : ISExtra := { ex with wCur := iStart.val, wStep := 0 }
  refine is_step_branch ctx (stF := st) (stT := st28) (exF := { ex with u := u + 1 }) (exT := exT)
    hsol hstepF hstepT inv.hal.hB inv.hal.hEx inv.hal.hcp rfl rfl rfl rfl hSkip
    ((is_path_sound ctx st36 iStart t ht st28 exT hin inv.hsb
      (inv.hal.withMode (by omega)
        { inv.hal.hEx with wCur := iStart.isLt.le.trans hKB, wStep := Nat.zero_le _ })
      htEx rfl rfl).bind fun cfg hres => ?_)
  rcases hres with hAb | ⟨cur, in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hcurR,
    rfl, hB1, hEx1⟩
  · exact .done (hAbQ _ hAb)
  · let st1 := st28.atMode 28 in1 cat1 q1 tr1
    let ex1 : ISExtra :=
      { exT with wCur := cur.val, wStep := t, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
    by_cases hcu : cur.val = u
    · have huR : (⟨u, huLt⟩ : Fin p.kThr) ∈
          reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t :=
        (Fin.ext hcu : cur = ⟨u, huLt⟩) ▸ hcurR
      have hseNext := seen_succ_le_filter _ huLt huR hseLe
      have hseB : ex.seen + 1 ≤ B :=
        hseNext.trans ((Finset.card_le_univ _).trans (by simpa using hKB))
      dsimp only [st28, exT, KMPSState.atMode]
      rw [hcu]
      exact hMatch in1 cat1 gv1 gb1 qt1 q1 tr1 hin1
        (inv.atMode 28 in1 cat1 q1 tr1 hcat1 hB1 (by simpa [exT, hcu] using hEx1)) huR hseNext hseB
    · exact (exit51_of_step ctx (st := st1) (ex := ex1) false true inv.hsb rfl rfl hcat1 hB1 hEx1
        (by simp [isKMPSExtSolverMode, st1]) (P := fun tb a => tb = true ∧ a = false) ⟨rfl, rfl⟩
        (fun b => by
          rw [isSolveStep_mode28_done rfl (by simp [ex1, exT, htEx])
            (by rcases hph with h1 | h1 <;> simp [ex1, exT, h1])]
          simp [st1, ex1, exT, huEx, hcu])).1.weaken hAbQ

/-- Shared nondeterministic `u`-loop completeness branch for `mode 26` and `mode 32`: when
`u ∈ R_t`, steps `true` and feeds `is_path_complete` into `hMatch`; when `u ∉ R_t`, steps `false`
into `hSkip`. -/
private theorem is_uLoop_branch_complete {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L m : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (t : ℕ) (ht : t ≤ p.kThr) {u : ℕ} (huLt : u < p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (inv : ISStateInv ctx st36 iStart m st ex) (htEx : ex.t = t)
    (hseEq : ex.seen = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).filter fun x : Fin p.kThr => x.val < u).card)
    {Q : CatalyticStepCfg (KMPSState × ISExtra) w → Prop}
    (hsol : isKMPSExtSolverMode st = true)
    (hstepF : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ false =
      .cont (st, { ex with u := u + 1 }) .stay false .stay)
    (hstepT : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ true =
      .cont ({ st with head := { st.head with mode := 28 } },
        { ex with wCur := iStart.val, wStep := 0 }) .stay false .stay)
    (hSkip :
      let R := reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t
      (⟨u, huLt⟩ : Fin p.kThr) ∉ R →
      ISStateInv ctx st36 iStart m st { ex with u := u + 1 } →
      ex.seen = (R.filter fun x : Fin p.kThr => x.val < u + 1).card →
      ∃ cEnd, Q cEnd ∧ NondetExists (isMach M eS) w (extCfg w st { ex with u := u + 1 } hin cat)
        cEnd)
    (hMatch :
      let R := reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t
      (⟨u, huLt⟩ : Fin p.kThr) ∈ R →
      ∀ (in1 cat1 gv1 gb1 qt1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (hin1 : in1 < w.length + 2),
        let st1 := st.atMode 28 in1 cat1 q1 tr1
        let ex1 : ISExtra :=
          { ex with wCur := u, wStep := t, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
        ISStateInv ctx st36 iStart 28 st1 ex1 →
        ex.seen + 1 = (R.filter fun x : Fin p.kThr => x.val < u + 1).card → ex.seen + 1 ≤ B →
        ∃ cEnd, Q cEnd ∧ NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat) cEnd) :
    ∃ cEnd, Q cEnd ∧ NondetExists (isMach M eS) w (extCfg w st ex hin cat) cEnd := by
  let R := reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 := ctx.hp.sixtyfour_le_B
  let uFin : Fin p.kThr := ⟨u, huLt⟩
  have hcard := Fin.card_filter_val_lt_succ huLt R
  by_cases huR : uFin ∈ R
  · let st28 := { st with head := { st.head with mode := 28 } }
    let exT : ISExtra := { ex with wCur := iStart.val, wStep := 0 }
    obtain ⟨in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hrP, hB1, hEx1⟩ :=
      is_path_complete ctx iStart uFin t ht huR st28 exT hin
        (inv.hal.withMode (by omega)
          { inv.hal.hEx with wCur := iStart.isLt.le.trans hKB, wStep := Nat.zero_le _ })
        htEx rfl rfl
    have hseNext : ex.seen + 1 = (R.filter fun x : Fin p.kThr => x.val < u + 1).card := by
      rw [hcard]
      dsimp only [R] at hseEq ⊢
      rw [hseEq]
      change _ = _ + if uFin ∈ R then 1 else 0
      simp only [huR, ↓reduceIte]
    have hseB : ex.seen + 1 ≤ B :=
      hseNext ▸ (Finset.card_le_univ _).trans (by simpa using hKB)
    obtain ⟨cEnd, hQ, hrRest⟩ := hMatch huR in1 cat1 gv1 gb1 qt1 q1 tr1 hin1
      (inv.atMode 28 in1 cat1 q1 tr1 hcat1 hB1 hEx1) hseNext hseB
    exact ⟨cEnd, hQ,
      ((NondetExists.single true (is_step_eq true hsol hstepT)).trans hrP).trans hrRest⟩
  · have hseNext : ex.seen = (R.filter fun x : Fin p.kThr => x.val < u + 1).card := by
      rw [hcard]
      dsimp only [R] at hseEq ⊢
      rw [hseEq]
      change _ = _ + if uFin ∈ R then 1 else 0
      simp only [huR, ↓reduceIte, add_zero]
    obtain ⟨cEnd, hQ, hrRest⟩ := hSkip huR
      (inv.withEx { inv.hal.hEx with u := (Nat.succ_le_of_lt huLt).trans hKB }) hseNext
    exact ⟨cEnd, hQ, (NondetExists.single false (is_step_eq false hsol hstepF)).trans hrRest⟩

/-! ### Phase 1: Inductive counting (`mode 26` inner `u`-loop and `mode 25` outer `v`-loop) -/

/-- Shared deterministic vertex-check subroutine (`mode 28 → 26`) for Phase 1, used by both
`is_inner_sound` and `is_inner_complete`: tests `u = v ∨ 0 < C u v` and updates `found`, `seen`,
and `u`. -/
private theorem is_inner_check_vertex {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart v : Fin p.kThr) (t : ℕ) {u : ℕ} (huLt : u < p.kThr)
    (st1 : KMPSState) (ex1 : ISExtra) (hin1 : st1.head.inPos < w.length + 2)
    (inv1 : ISStateInv ctx st36 iStart 28 st1 ex1)
    (hph : ex1.phase = 1) (htEx : ex1.t = t) (hv : ex1.v = v.val) (huEx : ex1.u = u)
    (hwCur : ex1.wCur = u) (hwStep : ex1.wStep = t) (hseB : ex1.seen + 1 ≤ B) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (ex2 : ISExtra) (hin2 : in2 < w.length + 2),
      let st2 := st1.atMode 26 in2 cat2 q2 tr2
      ISStateInv ctx st36 iStart 26 st2 ex2 ∧
      ex2.phase = 1 ∧ ex2.t = t ∧ ex2.rCur = ex1.rCur ∧ ex2.rNext = ex1.rNext ∧
      ex2.v = v.val ∧ ex2.u = u + 1 ∧ ex2.seen = ex1.seen + 1 ∧
      ex2.found = (ex1.found || decide (u = v.val ∨ 0 < C ⟨u, huLt⟩ v)) ∧
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
        (· = extCfg w st2 ex2 hin2 cat) (extCfg w st1 ex1 hin1 cat) ∧
      NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat) (extCfg w st2 ex2 hin2 cat) := by
  intro cTot C
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 := ctx.hp.sixtyfour_le_B
  have hsol1 : isKMPSExtSolverMode st1 = true := by
    simp [isKMPSExtSolverMode, inv1.hal.hi, inv1.hal.hc, inv1.hal.hm]
  by_cases huv : u = v.val
  · let ex2 : ISExtra := { ex1 with seen := ex1.seen + 1, found := true, u := u + 1 }
    have hst26 := st1.with_head_same 26 inv1.hal.hi inv1.hal.hc
    have hstep : ∀ b, isSolveStep ⟨(st1, ex1), inputSymAt w ⟨st1.head.inPos, hin1⟩,
        catalyticTape cat (st1.head.catPos : ℤ)⟩ b =
      .cont (st1.atMode 26 st1.head.inPos st1.head.catPos st1.query st1.tour, ex2)
        .stay false .stay := fun b => by
      rw [isSolveStep_mode28_done inv1.hal.hm (hwStep.trans htEx.symm) (by simp [hph])]
      simp [hst26, hph, huEx, hwCur, hv, huv, ex2]
    exact ⟨st1.head.inPos, st1.head.catPos, st1.query, st1.tour, ex2, hin1,
      inv1.atMode 26 _ _ _ _ inv1.hal.hcp (hst26.symm ▸ inv1.hal.hB.with_head_mode (by omega))
        { inv1.hal.hEx with seen := hseB, u := (Nat.succ_le_of_lt huLt).trans hKB },
      hph, htEx, rfl, rfl, hv, rfl, rfl, by simp [ex2, huv],
      is_step_det ctx hsol1 hstep inv1.hal.hB inv1.hal.hEx inv1.hal.hcp rfl rfl (.done rfl),
      .single false (is_step_eq false hsol1 (hstep false))⟩
  · let uFin : Fin p.kThr := ⟨u, huLt⟩
    let ex18 : ISExtra := { ex1 with seen := ex1.seen + 1, qryTag := 2 }
    have hEx18 : ex18.Bounded B :=
      { inv1.hal.hEx with seen := hseB, qryTag := (by decide : 2 ≤ 64).trans h64 }
    obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQTo, hrQEx, hB27⟩ :=
      is_querySub ctx uFin v st1 ex1 ex18 hin1 inv1.hal hEx18 hsol1 (fun b => by
        rw [isSolveStep_mode28_done inv1.hal.hm (hwStep.trans htEx.symm) (by simp [hph])]
        simp [hph, huEx, hwCur, hv, huv, uFin, ex18])
    let st27 := st1.atMode 27 in27 cat27 q27 tr27
    let ex2 : ISExtra := { ex18 with found := ex1.found || decide (0 < q27.val), u := u + 1 }
    have hsol27 : isKMPSExtSolverMode st27 = true := by simp [isKMPSExtSolverMode, st27]
    have hstep27 : ∀ b, isSolveStep ⟨(st27, ex18), inputSymAt w ⟨in27, hin27⟩,
        catalyticTape cat (cat27 : ℤ)⟩ b =
      .cont (st1.atMode 26 in27 cat27 q27 tr27, ex2) .stay false .stay := fun b => by
      simp [isSolveStep_mode27_tag2, st27, ex18, ex2, huEx, KMPSState.atMode]
    exact ⟨in27, cat27, q27, tr27, ex2, hin27,
      inv1.atMode 26 in27 cat27 q27 tr27 hcat27 (hB27.with_head_mode (by omega))
        { hEx18 with u := (Nat.succ_le_of_lt huLt).trans hKB },
      hph, htEx, rfl, rfl, hv, rfl, rfl, by simp [ex2, huv, hval27, C, uFin],
      hrQTo.bind fun _ hEq => hEq ▸
        is_step_det ctx hsol27 hstep27 hB27 hEx18 hcat27 rfl rfl (.done rfl),
      hrQEx.trans (.single false (is_step_eq false hsol27 (hstep27 false)))⟩

/-- Shared `mode 26 → 25` exit step at `u = K` and `seen = rCur`, used by both `is_inner_sound`
and `is_inner_complete`. -/
private theorem is_inner_exit25 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart v : Fin p.kThr) (t rN : ℕ) (hrN : rN ≤ v.val)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (inv : ISStateInv ctx st36 iStart 26 st ex) (hph : ex.phase = 1) (htEx : ex.t = t)
    (hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).card) (hrNext : ex.rNext = rN) (hv : ex.v = v.val)
    (huK : ex.u = p.kThr) (hseEq : ex.seen = ex.rCur)
    (hfIff : ex.found = true ↔
      v ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart (t + 1)) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let Post := ISPost25 ctx st36 iStart t
      (rN + if v ∈ reachFinset C iStart (t + 1) then 1 else 0) (v.val + 1)
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot Post
      (extCfg w st ex hin cat) ∧
    ∃ c2, Post c2 ∧ NondetExists (isMach M eS) w (extCfg w st ex hin cat) c2 := by
  intro cTot C Post
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 := ctx.hp.sixtyfour_le_B
  let ex25 : ISExtra :=
    { ex with rNext := ex.rNext + (if ex.found then 1 else 0), v := ex.v + 1 }
  have hst25 := st.with_head_same 25 inv.hal.hi inv.hal.hc
  have hsol : isKMPSExtSolverMode st = true := by
    simp [isKMPSExtSolverMode, inv.hal.hi, inv.hal.hc, inv.hal.hm]
  have hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
      catalyticTape cat (st.head.catPos : ℤ)⟩ b =
    .cont (st.atMode 25 st.head.inPos st.head.catPos st.query st.tour, ex25)
      .stay false .stay := fun b => by
    simp [hst25, isSolveStep_mode26, inv.hal.hm, inv.hal.hp, huK, hseEq, ex25]
  have hPost : Post (extCfg w (st.atMode 25 st.head.inPos st.head.catPos st.query st.tour)
      ex25 hin cat) :=
    ⟨st.atMode 25 st.head.inPos st.head.catPos st.query st.tour, ex25, hin, rfl,
      inv.atMode 25 _ _ _ _ inv.hal.hcp (hst25.symm ▸ inv.hal.hB.with_head_mode (by omega))
        { inv.hal.hEx with
          rNext := (Nat.add_le_add (hrNext ▸ hrN)
            (by split_ifs <;> decide : (if ex.found = true then 1 else 0) ≤ 1)).trans
            ((Nat.succ_le_of_lt v.isLt).trans hKB),
          v := show ex.v + 1 ≤ B from hv.symm ▸ (Nat.succ_le_of_lt v.isLt).trans hKB },
      hph, htEx, hrCur, by
        dsimp only [C]
        simp [ex25, hrNext, hfIff], by simp [ex25, hv]⟩
  exact ⟨is_step_det ctx hsol hstep inv.hal.hB inv.hal.hEx inv.hal.hcp rfl rfl (.done hPost),
    _, hPost, .single false (is_step_eq false hsol (hstep false))⟩

/-- Bundled `mode 26` loop-state equalities for the Phase-1 inner `u`-loop. -/
private structure ISInnerInv {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L cTot p actOff) (st36 : KMPSState) (iStart v : Fin p.kThr)
    (t rN u : ℕ) (st : KMPSState) (ex : ISExtra) : Prop where
  inv : ISStateInv ctx st36 iStart 26 st ex
  hph : ex.phase = 1
  ht : ex.t = t
  hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
    iStart t).card
  hrNext : ex.rNext = rN
  hv : ex.v = v.val
  hu : ex.u = u

/-- Combined universal soundness and existential completeness of the `mode 26` inner `u`-loop from
position `u` with `u + rem = K`. -/
private theorem is_inner_loop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart v : Fin p.kThr) (t : ℕ) (ht : t < p.kThr)
    (rN : ℕ) (hrN : rN ≤ v.val) (rem u : ℕ) (hu : u + rem = p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hI : ISInnerInv ctx st36 iStart v t rN u st ex)
    (hseLe : ex.seen ≤ ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).filter fun x : Fin p.kThr => x.val < u).card)
    (hfSound : ex.found = true →
      ∃ x : Fin p.kThr, x.val < u ∧
        x ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t ∧
        (x = v ∨ 0 < ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr x v))
    (hfComp : ex.seen = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        iStart t).filter fun x : Fin p.kThr => x.val < u).card →
      (∃ x : Fin p.kThr, x.val < u ∧
        x ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t ∧
        (x = v ∨ 0 < ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr x v)) →
      ex.found = true) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let Post := ISPost25 ctx st36 iStart t
      (rN + if v ∈ reachFinset C iStart (t + 1) then 1 else 0) (v.val + 1)
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨ Post cfg)
      (extCfg w st ex hin cat) ∧
    (ex.seen = ((reachFinset C iStart t).filter fun x : Fin p.kThr => x.val < u).card →
      ∃ c2, Post c2 ∧ NondetExists (isMach M eS) w (extCfg w st ex hin cat) c2) := by
  intro cTot C Post
  let R := reachFinset C iStart t
  let P (x : Fin p.kThr) : Prop := x ∈ R ∧ (x = v ∨ 0 < C x v)
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  induction rem generalizing u st ex with
  | zero =>
    have huK : u = p.kThr := by omega
    have hfilt : R.filter (fun x : Fin p.kThr => x.val < u) = R :=
      Finset.filter_true_of_mem fun x _ => huK ▸ x.isLt
    have hExit (hseEq : ex.seen = ex.rCur) :=
      is_inner_exit25 ctx st36 iStart v t rN hrN st ex hin hI.inv hI.hph hI.ht hI.hrCur hI.hrNext
        hI.hv (hI.hu.trans huK) hseEq (by
          rw [mem_reachFinset_succ_iff]
          exact ⟨fun h => (hfSound h).imp fun _ hx => hx.2,
            fun ⟨x, hxR, hxv⟩ =>
              hfComp (by rw [hfilt, hseEq, hI.hrCur]) ⟨x, huK ▸ x.isLt, hxR, hxv⟩⟩)
    refine ⟨?_, fun hseEq => (hExit (by rw [hseEq, hfilt, hI.hrCur])).2⟩
    by_cases hseEq : ex.seen = ex.rCur
    · exact (hExit hseEq).1.weaken fun _ => .inr
    · exact (exit51_of_step ctx false true hI.inv.hsb hI.inv.hal.hi hI.inv.hal.hc hI.inv.hal.hcp
        hI.inv.hal.hB hI.inv.hal.hEx (by simp [isKMPSExtSolverMode, hI.inv.hal.hi, hI.inv.hal.hc,
          hI.inv.hal.hm]) ⟨rfl, rfl⟩
        (fun b => by simp [isSolveStep_mode26, hI.inv.hal.hm, hI.inv.hal.hp, hI.hu, huK,
          hseEq])).1.weaken fun _ => .inl
  | succ rem ih =>
    have huLt : u < p.kThr := by omega
    have hsol : isKMPSExtSolverMode st = true := by
      simp [isKMPSExtSolverMode, hI.inv.hal.hi, hI.inv.hal.hc, hI.inv.hal.hm]
    have hstF : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ false =
        .cont (st, { ex with u := u + 1 }) .stay false .stay := by
      simp [isSolveStep_mode26, hI.inv.hal.hm, hI.inv.hal.hp, hI.hu, huLt]
    have hstT : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ true =
        .cont ({ st with head := { st.head with mode := 28 } },
          { ex with wCur := iStart.val, wStep := 0 }) .stay false .stay := by
      simp [isSolveStep_mode26, hI.inv.hal.hm, hI.inv.hal.hp, hI.hu, huLt, hI.inv.his]
    have hSkipS : ex.found = true → ∃ x : Fin p.kThr, x.val < u + 1 ∧ P x :=
      fun hf => (hfSound hf).imp fun _ hx => ⟨Nat.lt_succ_of_lt hx.1, hx.2⟩
    have hSkipC : ex.seen = (R.filter fun x : Fin p.kThr => x.val < u + 1).card →
        (∃ x : Fin p.kThr, x.val < u + 1 ∧ P x) → ex.found = true := fun hseEq ⟨x, hxu, hxR, hxv⟩ =>
      let hsp := skip_seen_eq_prefix R huLt hseLe hseEq
      hfComp hsp.2.1 ⟨x, hsp.2.2 x hxR hxu, hxR, hxv⟩
    have hStepS (ex2 : ISExtra)
        (hf2 : ex2.found = (ex.found || decide (u = v.val ∨ 0 < C ⟨u, huLt⟩ v)))
        (huR : (⟨u, huLt⟩ : Fin p.kThr) ∈ R) :
        ex2.found = true → ∃ x : Fin p.kThr, x.val < u + 1 ∧ P x := by
      rw [hf2, Bool.or_eq_true, decide_eq_true_eq, Fin.exists_val_lt_succ huLt]
      exact fun h => h.elim (fun hf => .inl (hfSound hf)) (fun h' => .inr ⟨huR, h'.imp Fin.ext id⟩)
    have hStepC (ex2 : ISExtra) (hse2 : ex2.seen = ex.seen + 1)
        (hf2 : ex2.found = (ex.found || decide (u = v.val ∨ 0 < C ⟨u, huLt⟩ v)))
        (huR : (⟨u, huLt⟩ : Fin p.kThr) ∈ R) :
        ex2.seen = (R.filter fun x : Fin p.kThr => x.val < u + 1).card →
        (∃ x : Fin p.kThr, x.val < u + 1 ∧ P x) → ex2.found = true := fun hseEq hex => by
      rw [hf2, Bool.or_eq_true, decide_eq_true_eq]
      exact ((Fin.exists_val_lt_succ huLt).mp hex).elim
        (fun h => .inl (hfComp (seen_eq_filter_of_succ R huLt huR (hse2 ▸ hseEq)) h))
        (fun ⟨_, hxv⟩ => .inr (hxv.imp (congrArg Fin.val) id))
    constructor
    · refine is_uLoop_branch_sound ctx st36 iStart t ht.le huLt st ex hin hI.inv hI.ht hI.hu
        (.inl hI.hph) hseLe (fun _ => .inl) hsol hstF hstT
        (ih (u + 1) (by omega) st { ex with u := u + 1 } hin
          ⟨hI.inv.withEx { hI.inv.hal.hEx with u := (Nat.succ_le_of_lt huLt).trans hKB },
            hI.hph, hI.ht, hI.hrCur, hI.hrNext, hI.hv, rfl⟩
          (hseLe.trans
            ((Fin.card_filter_val_lt_succ huLt R) ▸ Nat.le_add_right _ _)) hSkipS hSkipC).1
        fun in1 cat1 gv1 gb1 qt1 q1 tr1 hin1 inv1 huR hseNext hseB => ?_
      obtain ⟨in2, cat2, q2, tr2, ex2, hin2, inv2, hph2, ht2, hrC2, hrN2, hv2, hu2, hse2, hf2,
        hrTo, _⟩ := is_inner_check_vertex ctx st36 iStart v t huLt _ _ hin1 inv1 hI.hph hI.ht
          hI.hv hI.hu rfl rfl hseB
      exact hrTo.bind fun _ hEq => hEq ▸ (ih (u + 1) (by omega) _ ex2 hin2
        ⟨inv2, hph2, ht2, hrC2.trans hI.hrCur, hrN2.trans hI.hrNext, hv2, hu2⟩
        (hse2.symm ▸ hseNext) (hStepS ex2 hf2 huR) (hStepC ex2 hse2 hf2 huR)).1
    · intro hseEq
      refine is_uLoop_branch_complete ctx st36 iStart t ht.le huLt st ex hin hI.inv hI.ht hseEq
        hsol hstF hstT
        (fun _ invF hseNext => (ih (u + 1) (by omega) st _ hin
          ⟨invF, hI.hph, hI.ht, hI.hrCur, hI.hrNext, hI.hv, rfl⟩
          hseNext.le hSkipS hSkipC).2 hseNext)
        fun huR in1 cat1 gv1 gb1 qt1 q1 tr1 hin1 inv1 hseNext hseB => ?_
      obtain ⟨in2, cat2, q2, tr2, ex2, hin2, inv2, hph2, ht2, hrC2, hrN2, hv2, hu2, hse2, hf2,
        _, hrEx⟩ := is_inner_check_vertex ctx st36 iStart v t huLt _ _ hin1 inv1 hI.hph hI.ht
          hI.hv hI.hu rfl rfl hseB
      obtain ⟨c2, hPost, hrRest⟩ := (ih (u + 1) (by omega) _ ex2 hin2
        ⟨inv2, hph2, ht2, hrC2.trans hI.hrCur, hrN2.trans hI.hrNext, hv2, hu2⟩
        (hse2.symm ▸ hseNext).le (hStepS ex2 hf2 huR) (hStepC ex2 hse2 hf2 huR)).2
        (hse2.symm ▸ hseNext)
      exact ⟨c2, hPost, hrEx.trans hrRest⟩

/-- Universal soundness and existential completeness of one outer `t`-stage (`v` to `K` at
`mode 25` with `v + rem = K`), computing `|R_{t+1}|` from `|R_t|`. -/
private theorem is_vLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (t : ℕ) (ht : t < p.kThr)
    (rem v : ℕ) (hv : v + rem = p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (inv : ISStateInv ctx st36 iStart 25 st ex) (hph : ex.phase = 1) (htEx : ex.t = t)
    (hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).card)
    (hrN : ex.rNext = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart (t + 1)).filter fun x : Fin p.kThr => x.val < v).card) (hvEx : ex.v = v) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let Post := ISPost25 ctx st36 iStart (t + 1) 0 0
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨ Post cfg)
      (extCfg w st ex hin cat) ∧
    ∃ c2, Post c2 ∧ NondetExists (isMach M eS) w (extCfg w st ex hin cat) c2 := by
  intro cTot Post
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  let R1 := reachFinset C iStart (t + 1)
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 := ctx.hp.sixtyfour_le_B
  induction rem generalizing v st ex with
  | zero =>
    have hvK : v = p.kThr := by omega
    have hfilt : R1.filter (fun x : Fin p.kThr => x.val < v) = R1 :=
      Finset.filter_true_of_mem fun x _ => hvK ▸ x.isLt
    let exN : ISExtra := { ex with t := t + 1, rCur := ex.rNext, rNext := 0, v := 0 }
    have hPost : Post (extCfg w st exN hin cat) :=
      ⟨st, exN, hin, rfl, inv.withEx { inv.hal.hEx with
        t := (Nat.succ_le_of_lt ht).trans hKB,
        rCur := inv.hal.hEx.rNext, rNext := Nat.zero_le _, v := Nat.zero_le _ },
        hph, rfl, hrN.trans (congrArg Finset.card hfilt), rfl, rfl⟩
    have hsol : isKMPSExtSolverMode st = true := by
      simp [isKMPSExtSolverMode, inv.hal.hi, inv.hal.hc, inv.hal.hm]
    have hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b = .cont (st, exN) .stay false .stay :=
      fun b => by simp [isSolveStep_mode25, inv.hal.hm, inv.hal.hp, htEx, ht, hvEx, hvK, exN]
    exact ⟨is_step_det ctx hsol hstep inv.hal.hB inv.hal.hEx inv.hal.hcp rfl rfl
        (.done (.inr hPost)),
      _, hPost, .single false (is_step_eq false hsol (hstep false))⟩
  | succ rem ih =>
    have hvLt : v < p.kThr := by omega
    have hcard := Fin.card_filter_val_lt_succ hvLt R1
    have hrNle : ex.rNext ≤ v := hrN ▸ (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (by rw [Fin.card_filter_val_lt]; exact Nat.min_le_right _ _)
    let st26 := { st with head := { st.head with mode := 26 } }
    let ex26 : ISExtra := { ex with u := 0, seen := 0, found := false }
    have hsol : isKMPSExtSolverMode st = true := by
      simp [isKMPSExtSolverMode, inv.hal.hi, inv.hal.hc, inv.hal.hm]
    have hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b = .cont (st26, ex26) .stay false .stay :=
      fun b => by
        simp [isSolveStep_mode25, inv.hal.hm, inv.hal.hp, htEx, ht, hvEx, hvLt, st26, ex26]
    obtain ⟨hInTo, hInEx⟩ := is_inner_loop ctx st36 iStart ⟨v, hvLt⟩ t ht ex.rNext hrNle p.kThr 0
      (Nat.zero_add _) st26 ex26 hin
      ⟨inv.withMode (by omega) { inv.hal.hEx with u := Nat.zero_le _, seen := Nat.zero_le _ },
        hph, htEx, hrCur, rfl, hvEx, rfl⟩ (by simp [ex26]) (by simp [ex26])
      (fun _ ⟨x, hx, _⟩ => by omega)
    constructor
    · refine is_step_det ctx hsol hstep inv.hal.hB inv.hal.hEx inv.hal.hcp rfl rfl
        (hInTo.bind fun cfg hres => ?_)
      rcases hres with hAb | ⟨st2, ex2, hin2, rfl, inv2, hph2, ht2, hrC2, hrN2, hv2⟩
      · exact .done (.inl hAb)
      · exact (ih (v + 1) (by omega) st2 ex2 hin2 inv2 hph2 ht2 hrC2
          (by rw [hrN2, hrN, ← hcard]) hv2).1
    · obtain ⟨_, ⟨st2, ex2, hin2, rfl, inv2, hph2, ht2, hrC2, hrN2, hv2⟩, hrIn⟩ :=
        hInEx (by simp [ex26])
      obtain ⟨c2, hPost2, hrRest⟩ := (ih (v + 1) (by omega) st2 ex2 hin2 inv2 hph2 ht2 hrC2
        (by rw [hrN2, hrN, ← hcard]) hv2).2
      exact ⟨c2, hPost2,
        ((NondetExists.single false (is_step_eq false hsol (hstep false))).trans hrIn).trans hrRest⟩

/-! ### Phase 2: Final verification loop (`mode 32`) -/

/-- Shared vertex-verification subroutine (`mode 28 → 31 → rowSum → queryAccept → 32`) for Phase 2,
used by both `is_final_sound` and `is_final_complete`. -/
private theorem is_final_check_vertex {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) {u : ℕ} (huLt : u < p.kThr)
    (st1 : KMPSState) (ex1 : ISExtra) (hin1 : st1.head.inPos < w.length + 2)
    (inv1 : ISStateInv ctx st36 iStart 28 st1 ex1)
    (hph : ex1.phase = 2) (htEx : ex1.t = p.kThr) (huEx : ex1.u = u)
    (hwCur : ex1.wCur = u) (hwStep : ex1.wStep = p.kThr) (hseB : ex1.seen + 1 ≤ B) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let Post (cfg : CatalyticStepCfg (KMPSState × ISExtra) w) : Prop :=
      ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (ex2 : ISExtra)
        (hin2 : in2 < w.length + 2),
        let st2 := st1.atMode 32 in2 cat2 q2 tr2
        cfg = extCfg w st2 ex2 hin2 cat ∧ ISStateInv ctx st36 iStart 32 st2 ex2 ∧
        (∑ v : Fin p.kThr, C ⟨u, huLt⟩ v = 2) ∧ e ⟨u, huLt⟩ = 0 ∧
        ex2.phase = 2 ∧ ex2.t = p.kThr ∧ ex2.rCur = ex1.rCur ∧
        ex2.u = u + 1 ∧ ex2.seen = ex1.seen + 1
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨ Post cfg)
      (extCfg w st1 ex1 hin1 cat) ∧
    ((∑ v : Fin p.kThr, C ⟨u, huLt⟩ v = 2) ∧ e ⟨u, huLt⟩ = 0 →
      ∃ c2, Post c2 ∧ NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat) c2) := by
  intro cTot C e Post
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 := ctx.hp.sixtyfour_le_B
  let uFin : Fin p.kThr := ⟨u, huLt⟩
  let st31 := { st1 with head := { st1.head with mode := 31 } }
  let ex31 : ISExtra := { ex1 with seen := ex1.seen + 1, v := 0, rowSum := 0 }
  have hsol1 : isKMPSExtSolverMode st1 = true := by
    simp [isKMPSExtSolverMode, inv1.hal.hi, inv1.hal.hc, inv1.hal.hm]
  have hstep1 : ∀ b, isSolveStep ⟨(st1, ex1), inputSymAt w ⟨st1.head.inPos, hin1⟩,
      catalyticTape cat (st1.head.catPos : ℤ)⟩ b = .cont (st31, ex31) .stay false .stay :=
    fun b => by
      rw [isSolveStep_mode28_done inv1.hal.hm (hwStep.trans htEx.symm) (by simp [hph])]
      simp [st31, ex31, hph, huEx, hwCur]
  obtain ⟨in2, cat2, q2, tr2, hin2, hcat2, hrSumTo, hrSumEx, hB2, hEx2⟩ :=
    is_rowSum ctx uFin st31 ex31 hin1
      (inv1.hal.withMode (by omega)
        { inv1.hal.hEx with seen := hseB, v := Nat.zero_le _, rowSum := Nat.zero_le _ })
      huEx rfl rfl
  let st2 := st31.atMode 31 in2 cat2 q2 tr2
  let ex2 : ISExtra :=
    { ex31 with v := p.kThr, rowSum := ∑ v : Fin p.kThr, C uFin v, qryTag := 1 }
  have hsol2 : isKMPSExtSolverMode st2 = true := by simp [isKMPSExtSolverMode, st2]
  by_cases hrs2 : ∑ v : Fin p.kThr, C uFin v = 2
  · let ex18 : ISExtra := { ex2 with qryTag := 3 }
    have hEx18 : ex18.Bounded B := { hEx2 with qryTag := (by decide : 3 ≤ 64).trans h64 }
    obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrAccTo, hrAccEx, hB27⟩ :=
      is_queryAccept ctx uFin st2 ex2 ex18 hin2 (inv1.hal.atMode 31 in2 cat2 q2 tr2 hcat2 hB2 hEx2)
        hEx18 hsol2 (fun b => by
          rw [isSolveStep_mode31_done rfl (by simp [st2, st31, ex2, inv1.hal.hp])
            (by simp [ex2, ex31, hph])]
          simp [st2, st31, ex2, ex31, ex18, inv1.hal.hp, huEx, hrs2, uFin])
    let st27 := st2.atMode 27 in27 cat27 q27 tr27
    have hsol27 : isKMPSExtSolverMode st27 = true := by simp [isKMPSExtSolverMode, st27]
    by_cases hacc0 : q27.val = 0
    · let ex32 : ISExtra := { ex18 with u := u + 1 }
      have hstep27 : ∀ b, isSolveStep ⟨(st27, ex18), inputSymAt w ⟨in27, hin27⟩,
          catalyticTape cat (cat27 : ℤ)⟩ b =
        .cont (st1.atMode 32 in27 cat27 q27 tr27, ex32) .stay false .stay := fun b => by
        simp [isSolveStep_mode27_tag3, st27, st2, st31, ex18, ex2, ex31, ex32, huEx, hacc0,
          KMPSState.atMode]
      have hPost : Post (extCfg w (st1.atMode 32 in27 cat27 q27 tr27) ex32 hin27 cat) :=
        ⟨in27, cat27, q27, tr27, ex32, hin27, rfl,
          inv1.atMode 32 in27 cat27 q27 tr27 hcat27 (hB27.with_head_mode (by omega))
            { hEx18 with u := (Nat.succ_le_of_lt huLt).trans hKB },
          hrs2, by
            dsimp only [e]
            exact hval27.symm.trans hacc0, hph, htEx, rfl, rfl, rfl⟩
      exact ⟨is_step_det ctx hsol1 hstep1 inv1.hal.hB inv1.hal.hEx inv1.hal.hcp rfl rfl
          (hrSumTo.bind fun _ h1 => h1 ▸ hrAccTo.bind fun _ h2 => h2 ▸
            is_step_det ctx hsol27 hstep27 hB27 hEx18 hcat27 rfl rfl (.done (.inr hPost))),
        fun _ => ⟨_, hPost,
          (((NondetExists.single false (is_step_eq false hsol1 (hstep1 false))).trans
            hrSumEx).trans hrAccEx).trans
            (.single false (is_step_eq false hsol27 (hstep27 false)))⟩⟩
    · exact ⟨is_step_det ctx hsol1 hstep1 inv1.hal.hB inv1.hal.hEx inv1.hal.hcp rfl rfl
          (hrSumTo.bind fun _ h1 => h1 ▸ hrAccTo.bind fun _ h2 => h2 ▸
            (exit51_of_step ctx (st36 := st36) (st := st27) (ex := ex18) false true inv1.hsb rfl
              rfl hcat27 hB27 hEx18 hsol27 (P := fun tb a => tb = true ∧ a = false) ⟨rfl, rfl⟩
              (fun b => by
                rw [isSolveStep_mode27_tag3 rfl rfl]
                simp [st27, hacc0])).1.weaken
              fun _ => .inl),
        fun ⟨_, he0⟩ => absurd (hval27.trans he0) hacc0⟩
  · exact ⟨is_step_det ctx hsol1 hstep1 inv1.hal.hB inv1.hal.hEx inv1.hal.hcp rfl rfl
        (hrSumTo.bind fun _ h1 => h1 ▸
          (exit51_of_step ctx (st36 := st36) (st := st2) (ex := ex2) false true inv1.hsb rfl rfl
            hcat2 hB2 hEx2 hsol2 (P := fun tb a => tb = true ∧ a = false) ⟨rfl, rfl⟩ (fun b => by
              rw [isSolveStep_mode31_done rfl (by simp [st2, st31, ex2, inv1.hal.hp])
                (by simp [ex2, ex31, hph])]
              simp [ex2, hrs2])).1.weaken fun _ => .inl),
      fun ⟨h2, _⟩ => absurd h2 hrs2⟩

/-- Bundled `mode 32` loop-state equalities for the Phase-2 final verification loop. -/
private structure ISFinalInv {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L cTot p actOff) (st36 : KMPSState) (iStart : Fin p.kThr)
    (u : ℕ) (st : KMPSState) (ex : ISExtra) : Prop where
  inv : ISStateInv ctx st36 iStart 32 st ex
  hph : ex.phase = 2
  ht : ex.t = p.kThr
  hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
    iStart p.kThr).card
  hu : ex.u = u

/-- Combined universal soundness and existential completeness of the final verification loop
(`mode 32`) from cutoff `u` with `u + rem = K`. -/
private theorem is_final_loop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (rem u : ℕ) (hu : u + rem = p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hF : ISFinalInv ctx st36 iStart u st ex)
    (hseLe : ex.seen ≤ ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart p.kThr).filter fun x : Fin p.kThr => x.val < u).card)
    (hok : ex.seen = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        iStart p.kThr).filter fun x : Fin p.kThr => x.val < u).card →
      ∀ x : Fin p.kThr, x.val < u →
        x ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart p.kThr →
          (∑ v : Fin p.kThr, ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr x v = 2) ∧
          ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr x = 0) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let Good : Prop := ∀ x ∈ reachFinset C iStart p.kThr, (∑ v : Fin p.kThr, C x v = 2) ∧ e x = 0
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (Exit51 ctx st36 fun tb a => tb = true ∧ (a = true → Good)) (extCfg w st ex hin cat) ∧
    (Good → ex.seen = ((reachFinset C iStart p.kThr).filter fun x : Fin p.kThr => x.val < u).card →
      ∃ c51, Exit51 ctx st36 (fun tb a => tb = true ∧ a = true) c51 ∧
        NondetExists (isMach M eS) w (extCfg w st ex hin cat) c51) := by
  intro cTot C e Good
  let R := reachFinset C iStart p.kThr
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hAbMono : ∀ cfg, Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg →
      Exit51 ctx st36 (fun tb a => tb = true ∧ (a = true → Good)) cfg :=
    fun _ h => h.mono fun _ _ ⟨htb, ha⟩ => ⟨htb, fun hT => by cases ha ▸ hT⟩
  induction rem generalizing u st ex with
  | zero =>
    have huK : u = p.kThr := by omega
    have hfilt : R.filter (fun x : Fin p.kThr => x.val < u) = R :=
      Finset.filter_true_of_mem fun x _ => huK ▸ x.isLt
    have hsol : isKMPSExtSolverMode st = true := by
      simp [isKMPSExtSolverMode, hF.inv.hal.hi, hF.inv.hal.hc, hF.inv.hal.hm]
    have hAcc (hseEq : ex.seen = ex.rCur) :=
      exit51_of_step ctx (hin := hin) true true hF.inv.hsb hF.inv.hal.hi hF.inv.hal.hc
        hF.inv.hal.hcp
        hF.inv.hal.hB hF.inv.hal.hEx hsol (P := fun tb a => tb = true ∧ a = true) ⟨rfl, rfl⟩
        (fun b => by simp [isSolveStep_mode32, hF.inv.hal.hm, hF.inv.hal.hp, hF.hu, huK, hseEq])
    refine ⟨?_, fun _ hseEq => (hAcc (by rw [hseEq, hfilt, hF.hrCur])).2⟩
    by_cases hseEq : ex.seen = ex.rCur
    · exact (hAcc hseEq).1.weaken fun _ h => h.mono fun _ _ ⟨htb, _⟩ =>
        ⟨htb, fun _ x hx => hok (by rw [hfilt, hseEq, hF.hrCur]) x (huK ▸ x.isLt) hx⟩
    · exact (exit51_of_step ctx false true hF.inv.hsb hF.inv.hal.hi hF.inv.hal.hc hF.inv.hal.hcp
        hF.inv.hal.hB hF.inv.hal.hEx hsol (P := fun tb a => tb = true ∧ a = false) ⟨rfl, rfl⟩
        (fun b => by simp [isSolveStep_mode32, hF.inv.hal.hm, hF.inv.hal.hp, hF.hu, huK,
          hseEq])).1.weaken hAbMono
  | succ rem ih =>
    have huLt : u < p.kThr := by omega
    have hsol : isKMPSExtSolverMode st = true := by
      simp [isKMPSExtSolverMode, hF.inv.hal.hi, hF.inv.hal.hc, hF.inv.hal.hm]
    have hstF : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ false =
        .cont (st, { ex with u := u + 1 }) .stay false .stay := by
      simp [isSolveStep_mode32, hF.inv.hal.hm, hF.inv.hal.hp, hF.hu, huLt]
    have hstT : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ true =
        .cont ({ st with head := { st.head with mode := 28 } },
          { ex with wCur := iStart.val, wStep := 0 }) .stay false .stay := by
      simp [isSolveStep_mode32, hF.inv.hal.hm, hF.inv.hal.hp, hF.hu, huLt, hF.inv.his]
    have hSkipOk : ex.seen = (R.filter fun x : Fin p.kThr => x.val < u + 1).card →
        ∀ x : Fin p.kThr, x.val < u + 1 → x ∈ R → (∑ v : Fin p.kThr, C x v = 2) ∧ e x = 0 :=
      fun hseEq x hxu hxR =>
        let hsp := skip_seen_eq_prefix R huLt hseLe hseEq
        hok hsp.2.1 x (hsp.2.2 x hxR hxu) hxR
    have hStepOk (ex2 : ISExtra) (hse2 : ex2.seen = ex.seen + 1)
        (huR : (⟨u, huLt⟩ : Fin p.kThr) ∈ R)
        (hrs2 : ∑ v : Fin p.kThr, C ⟨u, huLt⟩ v = 2) (he0 : e ⟨u, huLt⟩ = 0) :
        ex2.seen = (R.filter fun x : Fin p.kThr => x.val < u + 1).card →
        ∀ x : Fin p.kThr, x.val < u + 1 → x ∈ R → (∑ v : Fin p.kThr, C x v = 2) ∧ e x = 0 :=
      fun hseEq => (Fin.forall_val_lt_succ huLt).mpr
        ⟨hok (seen_eq_filter_of_succ R huLt huR (hse2 ▸ hseEq)), fun _ => ⟨hrs2, he0⟩⟩
    constructor
    · refine is_uLoop_branch_sound ctx st36 iStart p.kThr le_rfl huLt st ex hin hF.inv hF.ht hF.hu
        (.inr hF.hph) hseLe hAbMono hsol hstF hstT
        (ih (u + 1) (by omega) st { ex with u := u + 1 } hin
          ⟨hF.inv.withEx { hF.inv.hal.hEx with u := (Nat.succ_le_of_lt huLt).trans hKB },
            hF.hph, hF.ht, hF.hrCur, rfl⟩
          (hseLe.trans ((Fin.card_filter_val_lt_succ huLt R) ▸ Nat.le_add_right _ _)) hSkipOk).1
        fun in1 cat1 gv1 gb1 qt1 q1 tr1 hin1 inv1 huR hseNext hseB => ?_
      refine (is_final_check_vertex ctx st36 iStart huLt _ _ hin1 inv1 hF.hph hF.ht hF.hu rfl rfl
        hseB).1.bind fun cfg hres => ?_
      rcases hres with hAb | ⟨in2, cat2, q2, tr2, ex2, hin2, rfl, inv2, hrs2, he0, hph2, ht2, hrC2,
        hu2, hse2⟩
      · exact .done (hAbMono _ hAb)
      · exact (ih (u + 1) (by omega) _ ex2 hin2 ⟨inv2, hph2, ht2, hrC2.trans hF.hrCur, hu2⟩
          (hse2.symm ▸ hseNext) (hStepOk ex2 hse2 huR hrs2 he0)).1
    · intro hG hseEq
      refine is_uLoop_branch_complete ctx st36 iStart p.kThr le_rfl huLt st ex hin hF.inv hF.ht
        hseEq
        hsol hstF hstT
        (fun _ invF hseNext => (ih (u + 1) (by omega) st _ hin
          ⟨invF, hF.hph, hF.ht, hF.hrCur, rfl⟩ hseNext.le hSkipOk).2 hG hseNext)
        fun huR in1 cat1 gv1 gb1 qt1 q1 tr1 hin1 inv1 hseNext hseB => ?_
      obtain ⟨_, ⟨in2, cat2, q2, tr2, ex2, hin2, rfl, inv2, hrs2, he0, hph2, ht2, hrC2, hu2, hse2⟩,
        hrChk⟩ := (is_final_check_vertex ctx st36 iStart huLt _ _ hin1 inv1 hF.hph hF.ht hF.hu rfl
          rfl hseB).2 (hG ⟨u, huLt⟩ huR)
      obtain ⟨c51, h51, hrRest⟩ := (ih (u + 1) (by omega) _ ex2 hin2
        ⟨inv2, hph2, ht2, hrC2.trans hF.hrCur, hu2⟩ (hse2.symm ▸ hseNext).le
        (hStepOk ex2 hse2 huR hrs2 he0)).2 hG (hse2.symm ▸ hseNext)
      exact ⟨c51, h51, hrChk.trans hrRest⟩

/-! ### Complete small-tree solver (`mode 36 → 51`) -/

/-- Complete two-branch Immerman–Szelepcsényi small-tree solver from aligned `mode 36`:
universally terminates in `Exit51`, sets `tBit = false` only on a verified escape vertex, sets
`ans = true` only when every reachable vertex has row sum `2` and `e u = 0`, and has witnessing
nondeterministic paths for both the escape and good-certificate cases. -/
private theorem is_solve_mode36 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (iStart : Fin p.kThr) (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (his : st36.stream.iStart = iStart.val) (hal36 : ISAligned ctx 36 st36 isInitExtra) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let Good : Prop := ∀ u ∈ reachFinset C iStart p.kThr, (∑ v : Fin p.kThr, C u v = 2) ∧ e u = 0
    let Esc : Prop := ∃ u ∈ reachFinset C iStart p.kThr, ∑ v : Fin p.kThr, C u v < 2
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (Exit51 ctx st36 fun tb a => (tb = false → Esc ∧ a = false) ∧ (a = true → tb = true ∧ Good))
      (extCfg w st36 isInitExtra hin36 cat) ∧
    (Esc → ∃ c51, Exit51 ctx st36 (fun tb a => tb = false ∧ a = false) c51 ∧
      NondetExists (isMach M eS) w (extCfg w st36 isInitExtra hin36 cat) c51) ∧
    (Good → ∃ c51, Exit51 ctx st36 (fun tb a => tb = true ∧ a = true) c51 ∧
      NondetExists (isMach M eS) w (extCfg w st36 isInitExtra hin36 cat) c51) := by
  intro cTot C e Good Esc
  have h64 := ctx.hp.sixtyfour_le_B
  have hsol : isKMPSExtSolverMode st36 = true := by
    simp [isKMPSExtSolverMode, hal36.hi, hal36.hc, hal36.hm]
  let st28 := { st36 with head := { st36.head with mode := 28 } }
  let exF : ISExtra := { isInitExtra with phase := 0, t := p.kThr, wCur := iStart.val, wStep := 0 }
  let st25 := { st36 with head := { st36.head with mode := 25 } }
  let exT : ISExtra :=
    { isInitExtra with
      phase := 1, t := 0, rCur := 1, rNext := 0, v := 0, u := 0, seen := 0, found := false }
  have hstepF : isSolveStep ⟨(st36, isInitExtra), inputSymAt w ⟨st36.head.inPos, hin36⟩,
      catalyticTape cat (st36.head.catPos : ℤ)⟩ false = .cont (st28, exF) .stay false .stay := by
    rw [isSolveStep_mode36 hal36.hm]
    simp [hal36.hp, his, st28, exF]
  have hstepT : isSolveStep ⟨(st36, isInitExtra), inputSymAt w ⟨st36.head.inPos, hin36⟩,
      catalyticTape cat (st36.head.catPos : ℤ)⟩ true = .cont (st25, exT) .stay false .stay := by
    rw [isSolveStep_mode36 hal36.hm]
    simp [st25, exT]
  obtain ⟨hEscTo, hEscEx⟩ := is_escape_branch ctx iStart st36 hin36 hal36
  have htLoop : ∀ (rem t : ℕ), t + rem = p.kThr →
      ∀ (stM : KMPSState) (exM : ISExtra) (hinM : stM.head.inPos < w.length + 2),
        ISStateInv ctx st36 iStart 25 stM exM →
        exM.phase = 1 → exM.t = t → exM.rCur = (reachFinset C iStart t).card →
        exM.rNext = 0 → exM.v = 0 →
        NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
          (Exit51 ctx st36 fun tb a => tb = true ∧ (a = true → Good))
          (extCfg w stM exM hinM cat) ∧
        (Good → ∃ c51, Exit51 ctx st36 (fun tb a => tb = true ∧ a = true) c51 ∧
          NondetExists (isMach M eS) w (extCfg w stM exM hinM cat) c51) := by
    intro rem
    induction rem with
    | zero =>
      intro t ht stM exM hinM invM _ htM hrCM _ _
      obtain rfl : t = p.kThr := by omega
      let st32 := { stM with head := { stM.head with mode := 32 } }
      let ex32 : ISExtra := { exM with phase := 2, u := 0, seen := 0 }
      have inv32 : ISStateInv ctx st36 iStart 32 st32 ex32 :=
        invM.withMode (by omega)
          { invM.hal.hEx with
            phase := (by decide : 2 ≤ 64).trans h64, u := Nat.zero_le _, seen := Nat.zero_le _ }
      have hsolM : isKMPSExtSolverMode stM = true := by
        simp [isKMPSExtSolverMode, invM.hal.hi, invM.hal.hc, invM.hal.hm]
      have hst : ∀ b, isSolveStep ⟨(stM, exM), inputSymAt w ⟨stM.head.inPos, hinM⟩,
          catalyticTape cat (stM.head.catPos : ℤ)⟩ b = .cont (st32, ex32) .stay false .stay :=
        fun b => by
          rw [isSolveStep_mode25 invM.hal.hm]
          simp [invM.hal.hp, htM, st32, ex32]
      obtain ⟨hFinTo, hFinEx⟩ := is_final_loop ctx st36 iStart p.kThr 0 (Nat.zero_add _) st32 ex32
        hinM ⟨inv32, rfl, htM, hrCM, rfl⟩ (by simp [ex32]) (fun _ x hx _ => by omega)
      exact ⟨is_step_det ctx hsolM hst invM.hal.hB invM.hal.hEx invM.hal.hcp rfl rfl hFinTo,
        fun hG =>
          let ⟨c51, h51, hr51⟩ := hFinEx hG (by simp [ex32])
          ⟨c51, h51, (NondetExists.single false (is_step_eq false hsolM (hst false))).trans hr51⟩⟩
    | succ rem ih =>
      intro t ht stM exM hinM invM hphM htM hrCM hrNM hvM
      obtain ⟨hVTo, _, ⟨st2, ex2, hin2, rfl, inv2, hph2, ht2, hrC2, hrN2, hv2⟩, hrVEx⟩ :=
        is_vLoop ctx st36 iStart t (by omega) p.kThr 0 (Nat.zero_add _) stM exM hinM invM hphM
          htM hrCM (by simp [hrNM]) hvM
      refine ⟨hVTo.bind fun cfg hres => ?_, fun hG => ?_⟩
      · rcases hres with hAb | ⟨st2', ex2', hin2', rfl, inv2', hph2', ht2', hrC2', hrN2', hv2'⟩
        · exact .done (hAb.mono fun _ _ ⟨htb, ha⟩ => ⟨htb, fun h => by cases ha ▸ h⟩)
        · exact (ih (t + 1) (by omega) st2' ex2' hin2' inv2' hph2' ht2' hrC2' hrN2' hv2').1
      · obtain ⟨c51, h51, hrRest⟩ :=
          (ih (t + 1) (by omega) st2 ex2 hin2 inv2 hph2 ht2 hrC2 hrN2 hv2).2 hG
        exact ⟨c51, h51, hrVEx.trans hrRest⟩
  obtain ⟨hISTo, hISEx⟩ := htLoop p.kThr 0 (Nat.zero_add _) st25 exT hin36
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, his, hal36.withMode (by omega)
      { isInitExtra_bounded B with
        phase := by dsimp only [exT]; omega, rCur := by dsimp only [exT]; omega }⟩
    rfl rfl (by simp [exT, reachFinset_zero]) rfl rfl
  exact ⟨is_step_branch ctx hsol hstepF hstepT hal36.hB hal36.hEx hal36.hcp rfl rfl rfl rfl
      (hEscTo.weaken fun _ h => h.mono fun _ _ ⟨ha, htb⟩ =>
        ⟨fun hf => ⟨htb hf, ha⟩, fun hT => by cases ha ▸ hT⟩)
      (hISTo.weaken fun _ h => h.mono fun _ _ ⟨htb, ha⟩ =>
        ⟨fun hf => (by cases htb ▸ hf), fun hT => ⟨htb, ha hT⟩⟩),
    fun hEsc => let ⟨c51, h51, hr51⟩ := hEscEx hEsc
      ⟨c51, h51, (NondetExists.single false (is_step_eq false hsol hstepF)).trans hr51⟩,
    fun hGood => let ⟨c51, h51, hr51⟩ := hISEx hGood
      ⟨c51, h51, (NondetExists.single true (is_step_eq true hsol hstepT)).trans hr51⟩⟩

/-! ### Nondeterministic outer `s'`-enumeration driver and KMPS Theorem 4 -/

private theorem two_pow_dPow_le_two_kThr {k cardS n s' c ic : ℕ} :
    let p := kmpsGenParams k cardS n s' c ic
    2 ^ p.dPow ≤ 2 * p.kThr := by
  intro p
  have hge1 : 1 < p.kThr + 1 := by
    have : 0 < p.kThr := by dsimp only [p, kmpsGenParams]; exact Nat.two_pow_pos _
    omega
  have hpos : 0 < Nat.clog 2 (p.kThr + 1) := Nat.clog_pos (by decide) hge1
  have hlt : 2 ^ (Nat.clog 2 (p.kThr + 1) - 1) < p.kThr + 1 :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  change 2 ^ Nat.clog 2 (p.kThr + 1) ≤ 2 * p.kThr
  rw [show Nat.clog 2 (p.kThr + 1) = (Nat.clog 2 (p.kThr + 1) - 1) + 1 by omega, pow_succ']
  omega

/-- Bundled entry invariant at `mode 2` for stage `s'` of the outer `s'`-enumeration loop. -/
private structure ISStage2Inv (B cTot n s' cn : ℕ) (st2 : KMPSState) : Prop where
  hm : st2.head.mode = 2
  hi : st2.head.inPos = st2.head.tgtIn
  hc : st2.head.catPos = st2.head.tgtCat
  hcp : st2.head.catPos ≤ cTot
  hn : st2.params.n = n
  hs : st2.params.s = s'
  hcc : st2.params.c = cn
  hp3 : st2.params.pow3 = 1
  hst0 : st2.tour.steps = 0
  hB : st2.Bounded B

/-- Shared `KMPSGenReaches` lifter specialized to `isMach` at `ex = isInitExtra`. -/
private theorem is_lift_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {B L cTot : ℕ} {c₁ c₂ : CatalyticStepCfg KMPSState w}
    (hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L)
    (h : KMPSGenReaches (kmpsGenBaseMachine M eS (kmpsGenCatFactor k (Fintype.card State)))
      w B cTot c₁ c₂) :
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (· = liftExtCfg isInitExtra c₂) (liftExtCfg isInitExtra c₁) ∧
    NondetExists (isMach M eS) w (liftExtCfg isInitExtra c₁) (liftExtCfg isInitExtra c₂) :=
  kmpsNondetExt_ofGen isInitExtra
    (fun _ hBst => (length_isState_le hBst (isInitExtra_bounded B)).trans hL) h

/-- Semantic bridge between no-escape reachability on `ptmTreeSub` and membership in `A` for a
`coCNSPACE` machine deciding `Aᶜ`. -/
private theorem coCNSPACE_good_iff {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc Aᶜ (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) {s' K : ℕ} {cat : List Bool} {actOff : ℕ}
    (hsm : ((ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).treeFinset
      (catSlice cat actOff (c (enc a).length))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).treeFinset
      (catSlice cat actOff (c (enc a).length))).card)
    (heqStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).tourNext^[tStart]
        ((none, catSlice cat actOff (c (enc a).length)), true) =
      (encodeVertex eS (catalyticInitNTM ntm.choiceTable.toNTM (enc a)
        (List.ofFn (catSlice cat actOff (c (enc a).length))))
        (cleanInWindow_init _ _ _ _)
        ((DecidesCatalyticallyNTM.choiceTable_spec hdec a
          (List.ofFn (catSlice cat actOff (c (enc a).length))) (by simp)).choose_spec.1.1 []).2,
        true))
    (hcntStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).enterCount
        ((none, catSlice cat actOff (c (enc a).length)), true) tStart = iStart.val)
    (hnoEsc : ∀ u ∈ reachFinset (ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K) iStart K,
      ∑ v : Fin K, ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K u v = 2) :
    a ∈ A ↔ ∀ u ∈ reachFinset (ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K) iStart K,
      ptmTreeAcceptVec ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K u = 0 := by
  let C := ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
    (catSlice cat actOff (c (enc a).length)) K
  let τAct := List.ofFn (catSlice cat actOff (c (enc a).length))
  have hτEnc := encodeCatTape_catalyticTape_ofFn (catSlice cat actOff (c (enc a).length))
  have hfull : ((C ^ K) *ᵥ fun _ => 1) iStart = 2 ^ K :=
    (stayCount_eq_full_iff_no_escape C
      (ptmTreeSub_rowSum_le_two ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K) iStart le_rfl).mpr
      fun u hu => hnoEsc u ((mem_reachFinset_of_ge_iff C iStart (by omega) u).mpr hu)
  have h1 := ptmTreeMatrix_cnspace_iff ntm eS hdec a τAct (by simp [τAct])
    (by rwa [hτEnc]) le_rfl (by rwa [hτEnc]) (by rwa [hτEnc]) (by rwa [hτEnc]) (by rwa [hτEnc])
  have h2 := ptmTreeSub_accept_pos_iff_exists_reach ntm.choiceTable eS (enc a) s' (c (enc a).length)
    (catSlice cat actOff (c (enc a).length)) hsm le_rfl iStart
  dsimp only at h1 h2
  rw [hτEnc] at h1
  have hnot : a ∈ A ↔ ¬ a ∈ Aᶜ := by simp
  rw [hnot, h1, h2]
  exact ⟨fun h u hu => Nat.eq_zero_of_not_pos fun hp =>
      h ⟨u, (mem_reachFinset_of_ge_iff C iStart (by omega) u).mp hu, hp⟩,
    fun h ⟨u, hu, hp⟩ => by
      have := h u ((mem_reachFinset_of_ge_iff C iStart (by omega) u).mpr hu)
      omega⟩

/-- Post-solver unwinding and stage exit (`mode 51 → 54 → halt / mode 2`) for `isMach`:
lifts `reaches_genUnwind_finish` into both universal `NondetReaches` and existential
`NondetExists`, invoking continuation `hNext` whenever the stage advances `s' → s' + 1`. -/
private theorem is_genSStage_finish {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ} (a : α) (τ catMid : List Bool) {s' B L in51 cat51 : ℕ}
    {ans' : Bool} {tr51 : KMPSTour} {q51 : KMPSQuery} {sr51 : KMPSStream}
    {pw51 : KMPSPow} {rp51 : KMPSRip} (st2 st33 : KMPSState) (hin51 : in51 < (enc a).length + 2)
    (hs' : s' ≤ s (enc a).length)
    (hB : kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1) +
      kmpsGenRegBound k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))
        (enc a).length (s (enc a).length) (c (enc a).length) ≤ B)
    (hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L)
    (hcont : KMPSUnwindCont (kmpsGenBaseMachine ntm.choiceTable eS
        (kmpsGenCatFactor k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))))
      (enc a) B (kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
      { st2 with
        head := { st2.head with mode := 40 },
        params := kmpsGenParams k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) (enc a).length s'
          (c (enc a).length) (initCleanCode (k := k) eS (enc a).length s' (c (enc a).length)
            ntm.choiceTable.initial),
        comp := { st2.comp with compT := 0, actOff := 0, inBrute := false },
        tour := { st2.tour with steps := 2 * s' + 1 } }
      st33 τ catMid)
    (hcat51 : cat51 ≤ kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
    (hsTrue : s' = s (enc a).length → sr51.tBit = true)
    (hB51 : ({ st33 with
      head := { st33.head with
        mode := 51, inPos := in51, tgtIn := in51, catPos := cat51, tgtCat := cat51 },
      comp := { st33.comp with ans := ans' },
      tour := tr51, query := q51, stream := sr51, pow := pw51, rip := rp51 } : KMPSState).Bounded B)
    (hansA : ans' = true → a ∈ A)
    (hNext : s' < s (enc a).length →
      ∀ (st2' : KMPSState) (hin2' : st2'.head.inPos < (enc a).length + 2),
        ISStage2Inv B (kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) *
          (c (enc a).length + 1)) (enc a).length (s' + 1) (c (enc a).length) st2' →
        let cTot := kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
        let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
          cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
          cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
        NondetReaches (encProd eKMPSState eISExtra) (isMach ntm.choiceTable eS) (enc a) L cTot
          Done (extCfg (enc a) st2' isInitExtra hin2' τ) ∧
        (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
          NondetExists (isMach ntm.choiceTable eS) (enc a)
            (extCfg (enc a) st2' isInitExtra hin2' τ) cEnd)) :
    let M := ntm.choiceTable
    let cTot := kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
    let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
      cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
      cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
    let st51 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 51, inPos := in51, tgtIn := in51, catPos := cat51, tgtCat := cat51 },
        comp := { st33.comp with ans := ans' },
        tour := tr51, query := q51, stream := sr51, pow := pw51, rip := rp51 }
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) (enc a) L cTot Done
      (extCfg (enc a) st51 isInitExtra hin51 catMid) ∧
    ((sr51.tBit = true → ans' = true) → a ∈ A →
      ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
        NondetExists (isMach M eS) (enc a)
          (extCfg (enc a) st51 isInitExtra hin51 catMid) cEnd) := by
  intro M cTot Done st51
  let hgen := isKMPSGenLoopMachine_kmpsGenBaseMachine M eS
    (kmpsGenCatFactor k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
  constructor
  · rcases reaches_genUnwind_finish hgen hs' hB st2 st33 hin51 hcont hcat51
        (outBit := ans') (fun _ => rfl) hsTrue hB51 with
      ⟨_, _, hcatP, hr⟩ |
      ⟨hsLt, st2', hin2', hm2', hi2', hc2', hcp2', hn2', hs2', hcc2', hp3', hst0', hB2', hr⟩
    · exact (is_lift_gen hL hr).1.weaken fun _ hEq =>
        hEq ▸ ⟨rfl, ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr hcatP⟩, rfl,
          fun hT => hansA (Option.some.inj hT)⟩
    · exact (is_lift_gen hL hr).1.bind fun _ hEq =>
        hEq ▸ (hNext hsLt st2' hin2' ⟨hm2', hi2', hc2', hcp2', hn2', hs2', hcc2', hp3', hst0',
          hB2'⟩).1
  · intro hok haA
    rcases reaches_genUnwind_finish hgen hs' hB st2 st33 hin51 hcont hcat51
        (outBit := true) hok hsTrue hB51 with
      ⟨_, _, _, hr⟩ |
      ⟨hsLt, st2', hin2', hm2', hi2', hc2', hcp2', hn2', hs2', hcc2', hp3', hst0', hB2', hr⟩
    · exact ⟨_, rfl, rfl, (is_lift_gen hL hr).2⟩
    · obtain ⟨cE, h1, h2, hrE⟩ :=
        (hNext hsLt st2' hin2' ⟨hm2', hi2', hc2', hcp2', hn2', hs2', hcc2', hp3', hst0',
          hB2'⟩).2 haA
      exact ⟨cE, h1, h2, (is_lift_gen hL hr).2.trans hrE⟩

/-- One nondeterministic `s'`-enumeration stage (`mode 2` with `params.s = s' ≤ s`) for
`isMach`: compresses, locates `iStart`, runs `is_solve_mode36`, and finishes via
`is_genSStage_finish`. -/
private theorem is_genSStage {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc Aᶜ (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (τ : List Bool) {s' B L : ℕ}
    (hlenτ : τ.length = kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
    (hlog : Nat.log2 (enc a).length ≤ s (enc a).length) (hs' : s' ≤ s (enc a).length)
    (hsc : s (enc a).length ≤ c (enc a).length)
    (hB : kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1) +
      kmpsGenRegBound k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))
        (enc a).length (s (enc a).length) (c (enc a).length) ≤ B)
    (hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L)
    (hNext : s' < s (enc a).length →
      ∀ (st2' : KMPSState) (hin2' : st2'.head.inPos < (enc a).length + 2),
        ISStage2Inv B (kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) *
          (c (enc a).length + 1)) (enc a).length (s' + 1) (c (enc a).length) st2' →
        let cTot := kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
        let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
          cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
          cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
        NondetReaches (encProd eKMPSState eISExtra) (isMach ntm.choiceTable eS) (enc a) L cTot
          Done (extCfg (enc a) st2' isInitExtra hin2' τ) ∧
        (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
          NondetExists (isMach ntm.choiceTable eS) (enc a)
            (extCfg (enc a) st2' isInitExtra hin2' τ) cEnd))
    (st2 : KMPSState) (hin2 : st2.head.inPos < (enc a).length + 2)
    (hinv2 : ISStage2Inv B (kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
      (enc a).length s' (c (enc a).length) st2) :
    let M := ntm.choiceTable
    let cTot := kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
    let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
      cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
      cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) (enc a) L cTot Done
      (extCfg (enc a) st2 isInitExtra hin2 τ) ∧
    (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
      NondetExists (isMach M eS) (enc a) (extCfg (enc a) st2 isInitExtra hin2 τ) cEnd) := by
  intro M cTot Done
  let w := enc a
  let cn := c w.length
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let hgen := isKMPSGenLoopMachine_kmpsGenBaseMachine M eS (kmpsGenCatFactor k cardS)
  have hBreg := (kmpsGenRegBound_le_uniform (k := k) (cardS := cardS) hs').trans hB
  obtain ⟨hrPar, hB40⟩ := reaches_genInit_params hgen st2 hinv2.hm hinv2.hi hinv2.hc hinv2.hn
    hinv2.hs hinv2.hcc hinv2.hp3 hinv2.hst0 hBreg hinv2.hB hin2 hinv2.hcp
  have hpOk := kmpsGenParams_compOk M eS (hlog.trans hsc) (hs'.trans hsc) hBreg le_rfl
  obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
    hrComp, hcont⟩ :=
    reaches_compress_to_solve hgen.toIsKMPSCompMachine _ τ hlenτ hpOk rfl rfl rfl
      hpOk.derived.1 (fun _ hj => by simp at hj) hB40 hin2 (hinv2.hi ▸ hin2) hinv2.hcp
      (hinv2.hc ▸ hinv2.hcp)
  have hsm33 : ((ptmForest M eS w s' cn).treeFinset
      (catSlice catMid st33.comp.actOff cn)).card < st33.params.kThr := hp33.symm ▸ hsmM
  let τAct := List.ofFn (catSlice catMid st33.comp.actOff cn)
  have hvalMid :=
    (DecidesCatalyticallyNTM.choiceTable_spec hdec a τAct (by simp [τAct, cn, w])).choose_spec.1
  have hτEnc := encodeCatTape_catalyticTape_ofFn (catSlice catMid st33.comp.actOff cn)
  have hoffB33 := hex33.trans (by simpa only [← hp33] using hpOk.extraBase_le_B)
  have hoffC33 := hex33.trans (by simpa only [← hp33] using hpOk.extraBase_le_cTot)
  have hFinish := fun {in51 cat51 ans' tr51 q51 sr51 pw51 rp51} hin51 =>
    is_genSStage_finish (A := A) (in51 := in51) (cat51 := cat51) (ans' := ans') (tr51 := tr51)
      (q51 := q51) (sr51 := sr51) (pw51 := pw51) (rp51 := rp51) ntm eS a τ catMid st2 st33 hin51
      hs' hB hL hcont
  rcases reaches_genLocateInit hgen st33 hlenM (hp33.symm ▸ hpOk.toKMPSCoreParamsOk) hm33
      hoffB33 hoffC33 hsm33 hvalMid hB33 hin33 hi33 hcp33 hc33 with
    ⟨iStart, tStart, in36, cat36, tr36, hin36, hcat36, htStart, heqStart, hcntStart, hrLoc,
      hB36⟩ | ⟨hne, in51, cat51, tr51, hin51, hcat51, hrEsc, hB51⟩
  · let st36 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 36, inPos := in36, tgtIn := in36, catPos := cat36, tgtCat := cat36 },
        tour := tr36, stream := { st33.stream with iStart := iStart.val, tBit := true } }
    have hctx : ISCtx M eS w catMid s' cn B L cTot st36.params st36.comp.actOff :=
      { hlenCat := hlenM, hp := hp33.symm ▸ hpOk.toKMPSCoreParamsOk, hsmall := hsm33,
        hoffB := hoffB33, hoffC := hoffC33,
        hdPow := hp33.symm ▸ two_pow_dPow_le_two_kThr,
        hK_le := hp33.symm ▸ kmpsGenParams_kThr_le_two_pow_dPow k cardS w.length s' cn _, hL := hL }
    let C := ptmTreeSub M eS w s' cn (catSlice catMid st36.comp.actOff cn) st36.params.kThr
    have hnoEscAtSn (hsEq : s' = s w.length) {u : Fin st36.params.kThr}
        (hu : u ∈ reachFinset C iStart st36.params.kThr) :
        ∑ v : Fin st36.params.kThr, C u v = 2 :=
      rowSum_eq_two_of_valid_reach M eS hsEq hτEnc hvalMid hsm33 htStart heqStart hcntStart hu
    obtain ⟨hrPreTo, hrPreEx⟩ := is_lift_gen hL ((hrPar.trans hrComp).trans hrLoc)
    obtain ⟨hSolTo, hSolEsc, hSolGood⟩ :=
      is_solve_mode36 hctx iStart st36 hin36 rfl
        ⟨rfl, rfl, rfl, rfl, rfl, hcat36, hB36, isInitExtra_bounded B⟩
    refine ⟨hrPreTo.bind fun _ hEq => hEq ▸ hSolTo.bind fun cfg h51 => ?_, fun haA => ?_⟩
    · obtain ⟨in51, cat51, ans', tb', tr51, q51, hin51, hcat51, ⟨hEsc, hAns⟩, rfl, hB51⟩ := h51
      exact (hFinish hin51 hcat51 (fun hsEq => by
          cases tb' with
          | true => rfl
          | false =>
            obtain ⟨⟨u, huR, hlt2⟩, _⟩ := hEsc rfl
            have h2 := hnoEscAtSn hsEq huR
            dsimp only [C] at h2
            omega)
        hB51 (fun haT => (coCNSPACE_good_iff ntm eS hdec a hsm33 htStart heqStart hcntStart
          (fun u hu => ((hAns haT).2 u hu).1)).mpr (fun u hu => ((hAns haT).2 u hu).2)) hNext).1
    · have hExDone : ∀ {tb' a' : Bool} {c51} {P : Bool → Bool → Prop},
          Exit51 hctx st36 P c51 → (∀ tb a, P tb a → tb = tb' ∧ a = a') →
          NondetExists (isMach M eS) w (extCfg w st36 isInitExtra hin36 catMid) c51 →
          (s' = s w.length → tb' = true) → (tb' = true → a' = true) →
          ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
            NondetExists (isMach M eS) w (extCfg w st2 isInitExtra hin2 τ) cEnd := by
        rintro tb' a' c51 P ⟨in51, cat51, a1, tb1, tr51, q51, hin51, hcat51, hP, rfl, hB51⟩ hEq
          hrSol htbSn haOk
        obtain ⟨rfl, rfl⟩ := hEq tb1 a1 hP
        obtain ⟨cE, h1, h2, hrF⟩ :=
          (hFinish hin51 hcat51 htbSn hB51 (fun _ => haA) hNext).2 haOk haA
        exact ⟨cE, h1, h2, (hrPreEx.trans hrSol).trans hrF⟩
      by_cases hnoEsc : ∀ u ∈ reachFinset C iStart st36.params.kThr,
          ∑ v : Fin st36.params.kThr, C u v = 2
      · obtain ⟨c51, h51, hrSol⟩ := hSolGood fun u hu => ⟨hnoEsc u hu,
          (coCNSPACE_good_iff ntm eS hdec a hsm33 htStart heqStart hcntStart hnoEsc).mp haA u hu⟩
        exact hExDone h51 (fun _ _ h => h) hrSol (fun _ => rfl) (fun _ => rfl)
      · push Not at hnoEsc
        obtain ⟨u, huR, hne2⟩ := hnoEsc
        have hle := ptmTreeSub_rowSum_le_two M eS w s' cn (catSlice catMid st36.comp.actOff cn)
          st36.params.kThr u
        obtain ⟨c51, h51, hrSol⟩ := hSolEsc ⟨u, huR, lt_of_le_of_ne hle hne2⟩
        exact hExDone h51 (fun _ _ h => h) hrSol
          (fun hsEq => absurd (hnoEscAtSn hsEq huR) hne2) (fun h => by cases h)
  · obtain ⟨hrPreTo, hrPreEx⟩ := is_lift_gen hL ((hrPar.trans hrComp).trans hrEsc)
    obtain ⟨hFTo, hFEx⟩ :=
      hFinish hin51 hcat51 (fun hsEq => absurd hsEq hne) hB51 (fun h => by cases h) hNext
    exact ⟨hrPreTo.bind fun _ hEq => hEq ▸ hFTo,
      fun haA => let ⟨cE, h1, h2, hrF⟩ := hFEx (fun h => by cases h) haA
        ⟨cE, h1, h2, hrPreEx.trans hrF⟩⟩

/-- End-to-end nondeterministic `s'`-enumeration driver for `isMach M eS`: universally halts
within bounded macro-steps restoring `τ` bit-for-bit on every branch, accepts only when `a ∈ A`,
and has an accepting branch whenever `a ∈ A`. -/
private theorem is_genSLoop {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc Aᶜ (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (τ : List Bool) {B L : ℕ}
    (hlenτ : τ.length = kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
    (hlog : Nat.log2 (enc a).length ≤ s (enc a).length)
    (hsc : s (enc a).length ≤ c (enc a).length)
    (hB : kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1) +
      kmpsGenRegBound k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))
        (enc a).length (s (enc a).length) (c (enc a).length) ≤ B)
    (hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L) :
    let M := ntm.choiceTable
    let cTot := kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
    let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
      cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
      cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) (enc a) L cTot Done
      ((isMach M eS).initCfg (enc a) τ) ∧
    (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
      NondetExists (isMach M eS) (enc a) ((isMach M eS).initCfg (enc a) τ) cEnd) := by
  intro M cTot Done
  let w := enc a
  let sn := s w.length
  let cn := c w.length
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let hgen := isKMPSGenLoopMachine_kmpsGenBaseMachine M eS (kmpsGenCatFactor k cardS)
  have hiter : ∀ (rem s' : ℕ), s' ≤ sn → sn - s' = rem →
      ∀ (st2 : KMPSState) (hin2 : st2.head.inPos < w.length + 2),
        ISStage2Inv B cTot w.length s' cn st2 →
        NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot Done
          (extCfg w st2 isInitExtra hin2 τ) ∧
        (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
          NondetExists (isMach M eS) w (extCfg w st2 isInitExtra hin2 τ) cEnd) := by
    intro rem
    induction rem with
    | zero =>
      intro s' hs' hrem
      exact is_genSStage ntm eS hdec a τ hlenτ hlog hs' hsc hB hL
        (fun hlt => by dsimp only [sn, w] at hs' hrem; omega)
    | succ rem ih =>
      intro s' hs' hrem
      exact is_genSStage ntm eS hdec a τ hlenτ hlog hs' hsc hB hL
        (fun hlt => ih (s' + 1) hlt (by omega))
  have hcore0 := kmpsGenParams_coreOk M eS w 0 cn B
    ((kmpsGenRegBound_le_uniform (Nat.zero_le _)).trans hB)
  obtain ⟨hrMeas, hB2_0⟩ := reaches_genInit_measure hgen hlenτ (kmpsGenCatFactor_recover k cardS cn)
    hcore0.n_add_two_le_B (Nat.le_trans (Nat.le_add_right _ _) hB) (Nat.zero_le _)
    hcore0.sixtyfour_le_B
  obtain ⟨hrMTo, hrMEx⟩ := is_lift_gen hL hrMeas
  obtain ⟨hItTo, hItEx⟩ := hiter sn 0 (Nat.zero_le _) (Nat.sub_zero _) _ (by simp)
    ⟨rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, hB2_0⟩
  exact ⟨hrMTo.bind fun _ hEq => hEq ▸ hItTo,
    fun haA => let ⟨cEnd, h1, h2, hrE⟩ := hItEx haA; ⟨cEnd, h1, h2, hrMEx.trans hrE⟩⟩

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- **Catalytic Immerman–Szelepcsényi Theorem (KMPS Theorem 4)**:
for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n)` (with `c(n) ≤ 2 ^ s(n)` supplied by `coCNSPACE`
and no space-constructibility assumption on `s` or `c`),
`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))`. -/
theorem coCNSPACE_subset_CNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ coCNSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ CNSPACE enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1)) := by
  classical
  rcases hA with ⟨haddr, k, State, hFin, ntm, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let M := ntm.choiceTable
  let eS := Fintype.equivFin (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let D_c := kmpsGenCatFactor k cardS
  let mach := isMach M eS
  obtain ⟨C_B, hB_enc⟩ := kmpsGen_encNat_regBound_le k cardS hlog haddr
  let BFn (n : ℕ) : ℕ := D_c * (c n + 1) + kmpsGenRegBound k cardS n (s n) (c n)
  let LFn (n : ℕ) : ℕ := 2048 * ((C_B + 1) * (s n + 1) + 2) + 1024
  have hL_bound (n : ℕ) : 2048 * ((encNat (BFn n)).length + 1) + 1024 ≤ LFn n := by
    have := hB_enc n
    dsimp only [BFn, LFn, D_c]
    nlinarith
  have hStep (b : Bool) : ComputableInSpaceWithOutput (fun x => mach.step x b)
      (encStepInput (encProd eKMPSState eISExtra))
      (encStepAction (encProd eKMPSState eISExtra))
      fun x => (encStepInput (encProd eKMPSState eISExtra) x).length :=
    kmpsExtMachine_inSpace M eS D_c isInitExtra eISExtra (isSolveStep_inSpace b)
  obtain ⟨D0, hD0⟩ := mach.mem_CNSPACE (enc := enc) (encS := encProd eKMPSState eISExtra) (A := A)
    (hStep false) (hStep true) LFn (fun n => D_c * (c n + 1)) (D_c + 2)
    (fun n => (kmpsGenCatFactor_addr D_c haddr n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by dsimp only [LFn]; nlinarith))))
    (fun a τ hlen => by
      let n := (enc a).length
      obtain ⟨⟨T, hTo⟩, hEx⟩ := is_genSLoop ntm eS hdec a τ hlen (hlog n) (hsc n)
        le_rfl (hL_bound n)
      obtain ⟨hpre, hterm⟩ := hTo.to_runBits fun _ h => ⟨h.1, h.2.1⟩
      refine ⟨T, fun bs hbs =>
          ⟨(hpre bs hbs).1, (hpre bs hbs).2.1, fun hnone => ((hpre bs hbs).2.2 hnone).2.2.1⟩,
        hterm, ⟨fun haA => ?_, fun ⟨bs, hbs, hnone, hout⟩ =>
          ((hpre bs hbs).2.2 hnone).2.2.2 hout⟩⟩
      obtain ⟨cEnd, hnone, hout, hExEnd⟩ := hEx haA
      obtain ⟨bs, hbs, hrun⟩ := hExEnd.exists_runBits_le hterm
      exact ⟨bs, hbs, hrun.symm ▸ hnone, hrun.symm ▸ hout⟩)
  let A_L := 2048 * (C_B + 3) + 1025
  let D := D0 * A_L + D_c + 2
  refine ⟨D, D_c, CNSPACE_mono_space (fun n => ?_) hD0⟩
  have hLle : LFn n + 1 ≤ A_L * (s n + 1) := by
    dsimp only [LFn, A_L]
    nlinarith
  calc D0 * (LFn n + 1)
    _ ≤ D0 * (A_L * (s n + 1)) := Nat.mul_le_mul_left D0 hLle
    _ = (D0 * A_L) * (s n + 1) := by ring
    _ ≤ D * (s n + 1) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)

/-- **Complement symmetry of `CNSPACE` (KMPS Theorem 4 corollary)**:
`CNSPACE(s, c) ⊆ coCNSPACE(O(s), O(c))` for all `log n ≤ s ≤ c` (with `c ≤ 2 ^ s` supplied by
`CNSPACE`). -/
theorem CNSPACE_subset_coCNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CNSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ coCNSPACE enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1)) :=
  coCNSPACE_subset_CNSPACE hlog hsc (A := Aᶜ) (by simpa [coCNSPACE] using hA)

-- Concrete non-vacuity checks: KMPS Theorem 4 applies to `s(n) = n + 1`, `c(n) = 2 ^ n`.
private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ coCNSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ CNSPACE enc (fun n => D * (n + 2)) (fun n => D_c * (2 ^ n + 1)) :=
  coCNSPACE_subset_CNSPACE (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ CNSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ coCNSPACE enc (fun n => D * (n + 2)) (fun n => D_c * (2 ^ n + 1)) :=
  CNSPACE_subset_coCNSPACE (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

end Cslib.Complexity
