/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CPrL
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.Oracle
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
public import CslibFrontier.Computability.Complexity.Classes.Promise.Space
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatWalkOracles
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.OracleStepMachine
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.Theorem7Stream
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# KMPS Theorem 7: Generic Catalytic Oracle Simulation

Formalizes Theorem 7 and the §3 single-query universally restoring remark of
Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3):
for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (with NO space-constructibility
assumption on `s` or `c`):

- `CNSPACE enc s c` reduces into `CSPACEWithOracle` with an `NL` oracle (`MatWalkReachLang`) and
  queries of length `2 ^ (O(s(n)))` (`CNSPACE_subset_CSPACEWithNLOracle`).
- `coCNSPACE enc s c` reduces into `CSPACEWithOracle` with a `coNL` oracle (`MatWalkCoReachLang`)
  and queries of length `2 ^ (O(s(n)))` (`coCNSPACE_subset_CSPACEWithCoNLOracle`).
- `CBPSPACE enc s c` reduces into `CSPACEWithPromiseOracle` with a `PromiseBPL` oracle
  (`MatWalkBPPromise`) and queries of length `2 ^ (O(s(n)))`
  (`CBPSPACE_subset_CSPACEWithPromiseBPLOracle`).
- `CPrSPACE enc s c` reduces into `CSPACEWithOracle` with a `PL` oracle (`MatWalkPrLang`, and
  equivalently `PromisePL`) and queries of length `2 ^ (O(s(n)))`
  (`CPrSPACE_subset_CSPACEWithPLOracle`, `CPrSPACE_subset_CSPACEWithPromisePLOracle`).

When `s` is computable in `O(log n)` binary space, the machine skips candidate-window enumeration
and emits a **single** oracle query whose catalytic unwinding restores `τ` bit-for-bit for
**every** oracle (`CNSPACE_subset_singleQuery_NL`, `coCNSPACE_subset_singleQuery_coNL`,
`CBPSPACE_subset_singleQuery_PromiseBPL`, `CPrSPACE_subset_singleQuery_PL`).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3–§4, Theorem 7 and §3 remark, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- Generic end-to-end compilation of the 2-query KMPS Theorem 7 machine into
`CSPACEWithPromiseOracle` for ANY catalytic PTM `M` and promise oracle `Q`. -/
private theorem mem_CSPACEWithPromiseOracle_kmpsThm7 {α : Type} {k : ℕ} {State : Type}
    [Fintype State] {enc : α ↪ List Bool} {A : Set α} {s c : ℕ → ℕ}
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (safeReply : Bool) (Q : PromiseProblem (List Bool))
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n) (hc : ∀ n, c n ≤ 2 ^ s n)
    (hval : ∀ (a : α) (τ : List Bool), τ.length = c (enc a).length →
      ∃ T, CatalyticPTMValid M (enc a) τ (s (enc a).length) (c (enc a).length) T)
    (hcert : ∀ (a : α) (s' : ℕ), s' ≤ s (enc a).length →
      ∀ (σ : Fin (c (enc a).length) → Bool) (K : ℕ), 4 ≤ K →
        ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card < K →
        ∀ (iStart : Fin K) (tStart T : ℕ)
          (hvalM : CatalyticPTMValid M (enc a) (List.ofFn σ)
            (s (enc a).length) (c (enc a).length) T),
          tStart < 2 * ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card →
          (ptmForest M eS (enc a) s' (c (enc a).length)).tourNext^[tStart] ((none, σ), true) =
            (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) (List.ofFn σ))
              (cleanInWindow_init M.toNTM (enc a) (List.ofFn σ) s') (hvalM.1 []).2, true) →
          (ptmForest M eS (enc a) s' (c (enc a).length)).enterCount ((none, σ), true) tStart =
            iStart.val →
          ∀ (oracle : List Bool → Bool), Q.SolvedBy oracle →
            let Amat := ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K
            (oracle (encMatWalkQuery false K iStart.val Amat) = safeReply →
              oracle (encMatWalkQuery true K iStart.val Amat) =
                open scoped Classical in decide (a ∈ A)) ∧
            (s' = s (enc a).length →
              oracle (encMatWalkQuery false K iStart.val Amat) = safeReply)) :
    ∃ (D D_c D_q : ℕ),
      A ∈ CSPACEWithPromiseOracle enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1))
        (fun n => 2 ^ (D_q * (s n + 1))) Q := by
  let D_c := kmpsGenCatFactor k (Fintype.card State)
  obtain ⟨C_L, D_q, hCL1, hEncLen, hQlen⟩ := exists_thm7_bounds k (Fintype.card State)
  let omach := kmpsThm7Machine M eS safeReply none
  have haddr : ∃ D₀ : ℕ, ∀ n, D_c * (c n + 1) ≤ 2 ^ (D₀ * (C_L * (s n + 1) + 1)) :=
    ⟨D_c + 2, fun n => (kmpsGenCatFactor_addr D_c hc n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (D_c + 2) (by nlinarith)))⟩
  obtain ⟨D, hD⟩ := omach.mem_CSPACEWithPromiseOracle (A := A) (Q := Q)
    (kmpsThm7Machine_inSpace M eS safeReply none fun _ h => by cases h)
    (fun n => C_L * (s n + 1)) (fun n => D_c * (c n + 1)) (fun n => 2 ^ (D_q * (s n + 1)))
    haddr fun a τ hτ oracle hadm => by
      let w := enc a
      let B := D_c * (c w.length + 1) + kmpsGenRegBound k (Fintype.card State) w.length (s w.length)
        (c w.length)
      let cTot := D_c * (c w.length + 1)
      let qLen := 2 ^ (D_q * (s w.length + 1))
      let R (dq : ℕ) (c₁ c₂ : CatalyticStepCfg KMPSState w) : Prop :=
        ∀ (ans₁ : List Bool) (q₁ : ℕ), ∃ ans₂ : List Bool,
          OracleKMPSReaches omach w oracle B cTot qLen
            (toOracleCfg c₁ [] ans₁ q₁) (toOracleCfg c₂ [] ans₂ (q₁ + dq))
      obtain ⟨qTot, inP, catP, _, _, hR⟩ := reaches_genSLoop
        (isKMPSGenLoopMachine_kmpsThm7Base M eS none) (w := w) (τ := τ) (s := s w.length)
        (c := c w.length) (B := B) (qStep := 2) (outBit := open scoped Classical in decide (a ∈ A))
        hτ ((hlog w.length).trans (hsc w.length)) (hsc w.length) le_rfl (hval a) R
        (fun hgen ans₁ q₁ => ⟨ans₁, by simpa using OracleKMPSReaches.ofGen (Nat.zero_le qLen) hgen⟩)
        (fun h₁ h₂ ans₁ q₁ => by
          obtain ⟨ans₂, hr₁⟩ := h₁ ans₁ q₁
          obtain ⟨ans₃, hr₂⟩ := h₂ ans₂ (q₁ + _)
          exact ⟨ans₃, by simpa only [Nat.add_assoc] using hr₁.trans hr₂⟩)
        (fun s' hs' st36 hin36 catMid Tm hvalM iStart tStart hlenM hm36 hi36 hc36 hcp36 hp36 hex36
            hiSt htBit hB36 hsmM htStart heqStart hcntStart => by
          have hcore := kmpsGenParams_coreOk M eS w s' (c w.length) B
            (kmpsGenRegBound_le_uniform hs')
          have hcomp := kmpsGenParams_compOk M eS ((hlog w.length).trans (hsc w.length))
            (hs'.trans (hsc w.length)) (kmpsGenRegBound_le_uniform hs') le_rfl
          have hcert' := hcert a s' hs' (catSlice catMid st36.comp.actOff (c w.length))
            st36.params.kThr (hp36.symm ▸ hcore.kThr_ge) hsmM iStart tStart Tm hvalM htStart
            heqStart hcntStart oracle hadm
          have hqLe : matWalkQueryLen st36.params.kThr ≤ qLen := by
            rw [hp36]
            exact hQlen (hlog w.length) hs' (hc w.length)
          exact reaches_thm7_twoQuery (M := M) (eS := eS) (safeReply := safeReply) (w := w)
            (catMid := catMid) (oracle := oracle) (s' := s') (s := s w.length)
            (c := c w.length) (B := B) (cTot := cTot) (qLen := qLen)
            (outBit := open scoped Classical in decide (a ∈ A)) st36 hin36 hlenM
            (hp36.symm ▸ hcore) hm36 hi36 hc36 hcp36 hsmM
            (hex36.trans (hp36.symm ▸ hcomp.extraBase_le_B))
            (hex36.trans (hp36.symm ▸ hcomp.extraBase_le_cTot)) hqLe hB36
            (by simpa only [hiSt] using hcert'.1) (by simpa only [hiSt] using hcert'.2))
      obtain ⟨ans2, T, hEnd, hRunB, hPos, hQbuf⟩ := hR [] 0
      have hinit : toOracleCfg ((kmpsThm7Base M eS none).initCfg w τ) [] [] 0 = omach.initCfg w τ :=
        kmpsThm7Machine_initCfg_eq M eS safeReply w τ
      rw [hinit] at hEnd hRunB hPos hQbuf
      refine ⟨T, fun t ht => ?_, fun t ht => ?_, hQbuf, by rw [hEnd]; rfl, by rw [hEnd]; rfl,
        by rw [hEnd]; rfl⟩
      · obtain ⟨st, hst, hout, hBt⟩ := hRunB t ht
        exact ⟨st, hst, hout, hEncLen (hlog w.length) (hc w.length) hBt⟩
      · obtain ⟨h0, h1⟩ := hPos t ht
        exact ⟨(by omega : (-1 : ℤ) ≤ 0).trans h0, h1⟩
  refine ⟨D * (C_L + 1), D_c, D_q,
    CSPACEWithPromiseOracle_mono (fun n => by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)) (fun _ => le_rfl) hD⟩


/-- Generic single-query universally restoring compilation (§3 remark) for ANY catalytic PTM `M`
and promise oracle `Q` when `s` is computable in `O(log n)` binary space. -/
private theorem mem_CSPACEWithSinglePromiseOracleQuery_kmpsThm7 {α : Type} {k : ℕ} {State : Type}
    [Fintype State] {enc : α ↪ List Bool} {A : Set α} {s c : ℕ → ℕ}
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (Q : PromiseProblem (List Bool))
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n) (hc : ∀ n, c n ≤ 2 ^ s n)
    (hs_comp : ComputableInSpaceWithOutput s encNat encNat fun n => (encNat n).length)
    (hval : ∀ (a : α) (τ : List Bool), τ.length = c (enc a).length →
      ∃ T, CatalyticPTMValid M (enc a) τ (s (enc a).length) (c (enc a).length) T)
    (hcert : ∀ (a : α) (σ : Fin (c (enc a).length) → Bool) (K : ℕ), 4 ≤ K →
      ((ptmForest M eS (enc a) (s (enc a).length) (c (enc a).length)).treeFinset σ).card < K →
      ∀ (iStart : Fin K) (tStart T : ℕ)
        (hvalM : CatalyticPTMValid M (enc a) (List.ofFn σ)
          (s (enc a).length) (c (enc a).length) T),
        tStart < 2 * ((ptmForest M eS (enc a) (s (enc a).length)
          (c (enc a).length)).treeFinset σ).card →
        (ptmForest M eS (enc a) (s (enc a).length) (c (enc a).length)).tourNext^[tStart]
            ((none, σ), true) =
          (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) (List.ofFn σ))
            (cleanInWindow_init M.toNTM (enc a) (List.ofFn σ) (s (enc a).length))
            (hvalM.1 []).2, true) →
        (ptmForest M eS (enc a) (s (enc a).length) (c (enc a).length)).enterCount
            ((none, σ), true) tStart = iStart.val →
        ∀ (oracle : List Bool → Bool), Q.SolvedBy oracle →
          let Amat := ptmTreeMatFin3 M eS (enc a) (s (enc a).length) (c (enc a).length) σ K
          oracle (encMatWalkQuery true K iStart.val Amat) =
            open scoped Classical in decide (a ∈ A)) :
    ∃ (D D_c D_q : ℕ),
      A ∈ CSPACEWithSinglePromiseOracleQuery enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1))
        (fun n => 2 ^ (D_q * (s n + 1))) Q := by
  let D_c := kmpsGenCatFactor k (Fintype.card State)
  obtain ⟨C_L, D_q, hCL1, hEncLen, hQlen⟩ := exists_thm7_bounds k (Fintype.card State)
  let omach := kmpsThm7Machine M eS true (some s)
  have haddr : ∃ D₀ : ℕ, ∀ n, D_c * (c n + 1) ≤ 2 ^ (D₀ * (C_L * (s n + 1) + 1)) :=
    ⟨D_c + 2, fun n => (kmpsGenCatFactor_addr D_c hc n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (D_c + 2) (by nlinarith)))⟩
  obtain ⟨D, hD⟩ := omach.mem_CSPACEWithSinglePromiseOracleQuery (A := A) (Q := Q)
    (kmpsThm7Machine_inSpace M eS true (some s) fun _ h => by cases h; exact hs_comp)
    (fun n => C_L * (s n + 1)) (fun n => D_c * (c n + 1)) (fun n => 2 ^ (D_q * (s n + 1)))
    haddr fun a τ hτ oracle => by
      obtain ⟨inP, catP, σ, K, iStart, tStart, Tm, hvalM, ans2, hK, hsm, htStart, heqStart,
        hcntStart, hcatP, T, hEnd, hRunB, hPos, hQbuf⟩ :=
        reaches_thm7_singleQuery_run M eS s oracle hτ
          ((hlog (enc a).length).trans (hsc (enc a).length)) (hsc (enc a).length) (hval a)
          (hQlen (hlog (enc a).length) le_rfl (hc (enc a).length))
      refine ⟨T, fun t ht => ?_, fun t ht => ?_, hQbuf, by rw [hEnd]; exact le_rfl,
        by rw [hEnd]; rfl, by rw [hEnd]; rfl, fun hadm => ?_⟩
      · obtain ⟨st, hst, hout, hBt⟩ := hRunB t ht
        exact ⟨st, hst, hout, hEncLen (hlog (enc a).length) (hc (enc a).length) hBt⟩
      · obtain ⟨h0, h1⟩ := hPos t ht
        exact ⟨(by omega : (-1 : ℤ) ≤ 0).trans h0, h1⟩
      · rw [hEnd]
        dsimp only [toOracleCfg]
        congr 1
        exact hcert a σ K hK hsm iStart tStart Tm hvalM htStart heqStart hcntStart oracle hadm
  refine ⟨D * (C_L + 1), D_c, D_q, ?_⟩
  rcases hD with ⟨ha, k', St', hF', tm', hdec'⟩
  have hS : ∀ n, D * (C_L * (s n + 1) + 1) ≤ D * (C_L + 1) * (s n + 1) := fun n => by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left D (by nlinarith)
  refine ⟨fun n => (ha n).trans (Nat.pow_le_pow_right (by decide) (hS n)),
    k', St', hF', tm', fun a τ hτ oracle => ?_⟩
  obtain ⟨hcl, hct, hqb, hans, T, hq1, hh, hrest, hout⟩ := hdec' a τ hτ oracle
  exact ⟨fun t i => (hcl t i).trans (hS _), hct, hqb, hans, T, hq1, hh, hrest, hout⟩

end Cslib.Complexity.CatalyticStep

/-! ### Flagship KMPS Theorem 7 inclusions and §3 single-query corollaries -/

namespace Cslib.Complexity

open CatalyticStep Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- Transport small-tree start-vertex hypotheses across `encodeCatTape (catalyticTape (ofFn σ)) = σ`
and record the row-sum and stay-count upper bounds. -/
private theorem thm7Cert_transport {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s s' c K tStart T : ℕ} {σ : Fin c → Bool} {iStart : Fin K}
    (hsmall : ((ptmForest M eS w s' c).treeFinset σ).card < K)
    (hvalM : CatalyticPTMValid M w (List.ofFn σ) s c T)
    (htStart : tStart < 2 * ((ptmForest M eS w s' c).treeFinset σ).card)
    (heqStart : (ptmForest M eS w s' c).tourNext^[tStart] ((none, σ), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w (List.ofFn σ))
        (cleanInWindow_init M.toNTM w (List.ofFn σ) s') (hvalM.1 []).2, true))
    (hcntStart : (ptmForest M eS w s' c).enterCount ((none, σ), true) tStart = iStart.val) :
    let τFn := encodeCatTape c (catalyticTape (List.ofFn σ))
    ((ptmForest M eS w s' c).treeFinset τFn).card < K ∧
    tStart < 2 * ((ptmForest M eS w s' c).treeFinset τFn).card ∧
    (ptmForest M eS w s' c).tourNext^[tStart] ((none, τFn), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w (List.ofFn σ))
        (cleanInWindow_init M.toNTM w (List.ofFn σ) s') (hvalM.1 []).2, true) ∧
    (ptmForest M eS w s' c).enterCount ((none, τFn), true) tStart = iStart.val ∧
    (∀ i : Fin K, ∑ j : Fin K, (ptmTreeMatFin3 M eS w s' c σ K i.castSucc j.castSucc).val ≤ 2) ∧
    ((ptmTreeSub M eS w s' c σ K ^ K) *ᵥ fun _ => 1) iStart ≤ 2 ^ K := by
  have hτEnc := encodeCatTape_catalyticTape_ofFn σ
  have hsm' : ((ptmForest M eS w s' c).treeFinset
      (encodeCatTape c (catalyticTape (List.ofFn σ)))).card < K := by rwa [hτEnc]
  have ht' : tStart < 2 * ((ptmForest M eS w s' c).treeFinset
      (encodeCatTape c (catalyticTape (List.ofFn σ)))).card := by rwa [hτEnc]
  have heq' : (ptmForest M eS w s' c).tourNext^[tStart]
        ((none, encodeCatTape c (catalyticTape (List.ofFn σ))), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w (List.ofFn σ))
        (cleanInWindow_init M.toNTM w (List.ofFn σ) s') (hvalM.1 []).2, true) := by rwa [hτEnc]
  have hcnt' : (ptmForest M eS w s' c).enterCount
      ((none, encodeCatTape c (catalyticTape (List.ofFn σ))), true) tStart = iStart.val := by
    rwa [hτEnc]
  have hstay := (acceptProb_stay_bounds M eS hvalM hsm' (le_refl K) ht' heq' hcnt').2.1
  rw [hτEnc] at hstay
  exact ⟨hsm', ht', heq', hcnt', ptmTreeSub_rowSum_le_two M eS w s' c σ K, hstay⟩

/-- Shared Theorem 7 oracle-certificate bridge for escape-detecting languages (`MatWalkReachLang`
for `CNSPACE` and `MatWalkPrLang` for `CPrSPACE`). -/
private theorem thm7Cert_of_escapeLang {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : ℕ → ℕ} (M : MultiTapePTM (k + 1) Bool State)
    (eS : State ≃ Fin (Fintype.card State)) (L : Set (List Bool))
    (a : α) (s' : ℕ) (σ : Fin (c (enc a).length) → Bool) (K : ℕ) (_hK : 4 ≤ K)
    (hsmall : ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card < K)
    (iStart : Fin K) (tStart T : ℕ)
    (hvalM : CatalyticPTMValid M (enc a) (List.ofFn σ) (s (enc a).length) (c (enc a).length) T)
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card)
    (heqStart : (ptmForest M eS (enc a) s' (c (enc a).length)).tourNext^[tStart]
        ((none, σ), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) (List.ofFn σ))
        (cleanInWindow_init M.toNTM (enc a) (List.ofFn σ) s') (hvalM.1 []).2, true))
    (hcntStart : (ptmForest M eS (enc a) s' (c (enc a).length)).enterCount
        ((none, σ), true) tStart = iStart.val)
    (oracle : List Bool → Bool) (hadm : (PromiseProblem.ofSet L).SolvedBy oracle)
    (hLFalse : (∀ i : Fin K,
        ∑ j : Fin K,
          (ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K i.castSucc j.castSucc).val ≤ 2) →
      (encMatWalkQuery false K iStart.val (ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K) ∈
        L ↔ ((ptmTreeSub M eS (enc a) s' (c (enc a).length) σ K ^ K) *ᵥ fun _ => 1) iStart < 2 ^ K))
    (hLTrue : ((ptmTreeSub M eS (enc a) s' (c (enc a).length)
        (encodeCatTape (c (enc a).length) (catalyticTape (List.ofFn σ))) K ^ K) *ᵥ fun _ => 1)
          iStart = 2 ^ K →
      (∀ i : Fin K,
        ∑ j : Fin K,
          (ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K i.castSucc j.castSucc).val ≤ 2) →
      (encMatWalkQuery true K iStart.val (ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K) ∈
        L ↔ a ∈ A)) :
    let Amat := ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K
    (oracle (encMatWalkQuery false K iStart.val Amat) = false →
      oracle (encMatWalkQuery true K iStart.val Amat) = open scoped Classical in decide (a ∈ A)) ∧
    (s' = s (enc a).length → oracle (encMatWalkQuery false K iStart.val Amat) = false) := by
  intro Amat
  have hτEnc := encodeCatTape_catalyticTape_ofFn σ
  obtain ⟨hsm', ht', heq', hcnt', hrow, hstayLe⟩ :=
    thm7Cert_transport M eS hsmall hvalM htStart heqStart hcntStart
  have hor_iff (x : List Bool) : oracle x = true ↔ x ∈ L :=
    (PromiseProblem.solvedBy_ofSet.mp hadm x).symm
  constructor
  · intro hfalse
    have hnotMem : encMatWalkQuery false K iStart.val Amat ∉ L := fun hm => by
      have := (hor_iff _).mpr hm
      rw [hfalse] at this
      cases this
    rw [hLFalse hrow] at hnotMem
    have hfull : ((ptmTreeSub M eS (enc a) s' (c (enc a).length) σ K ^ K) *ᵥ fun _ => 1)
        iStart = 2 ^ K := le_antisymm hstayLe (not_lt.mp hnotMem)
    have hfull' : ((ptmTreeSub M eS (enc a) s' (c (enc a).length)
        (encodeCatTape (c (enc a).length) (catalyticTape (List.ofFn σ))) K ^ K) *ᵥ fun _ => 1)
        iStart = 2 ^ K := by rwa [hτEnc]
    classical
    rw [Bool.eq_iff_iff, hor_iff, decide_eq_true_iff]
    exact hLTrue hfull' hrow
  · intro hsEq
    subst hsEq
    have hfull := stayCount_full_of_valid (m := K) M eS hvalM hsm' ht' heq' hcnt'
    rw [hτEnc] at hfull
    cases ho : oracle (encMatWalkQuery false K iStart.val Amat) with
    | false => rfl
    | true =>
      have hm := (hor_iff _).mp ho
      rw [hLFalse hrow] at hm
      exact absurd hfull (ne_of_lt hm)

private theorem thm7Cert_cnspace {α : Type} {k : ℕ} {State : Type} [Finite State]
    [Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)] {enc : α ↪ List Bool}
    {A : Set α} {s c : ℕ → ℕ} (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    (hdec : DecidesCatalyticallyNTM ntm enc A (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (s' : ℕ) (_hs' : s' ≤ s (enc a).length) (σ : Fin (c (enc a).length) → Bool) (K : ℕ)
    (hK : 4 ≤ K)
    (hsmall : ((ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).treeFinset σ).card < K)
    (iStart : Fin K) (tStart T : ℕ)
    (hvalM : CatalyticPTMValid ntm.choiceTable (enc a) (List.ofFn σ) (s (enc a).length)
      (c (enc a).length) T)
    (htStart : tStart < 2 * ((ptmForest ntm.choiceTable eS (enc a) s'
      (c (enc a).length)).treeFinset σ).card)
    (heqStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).tourNext^[tStart]
        ((none, σ), true) =
      (encodeVertex eS (catalyticInitNTM ntm.choiceTable.toNTM (enc a) (List.ofFn σ))
        (cleanInWindow_init ntm.choiceTable.toNTM (enc a) (List.ofFn σ) s')
        (hvalM.1 []).2, true))
    (hcntStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).enterCount
        ((none, σ), true) tStart = iStart.val)
    (oracle : List Bool → Bool) (hadm : (PromiseProblem.ofSet MatWalkReachLang).SolvedBy oracle) :
    let Amat := ptmTreeMatFin3 ntm.choiceTable eS (enc a) s' (c (enc a).length) σ K
    (oracle (encMatWalkQuery false K iStart.val Amat) = false →
      oracle (encMatWalkQuery true K iStart.val Amat) = open scoped Classical in decide (a ∈ A)) ∧
    (s' = s (enc a).length → oracle (encMatWalkQuery false K iStart.val Amat) = false) := by
  have hτEnc := encodeCatTape_catalyticTape_ofFn σ
  obtain ⟨hsm', ht', heq', hcnt', _, _⟩ :=
    thm7Cert_transport ntm.choiceTable eS hsmall hvalM htStart heqStart hcntStart
  exact thm7Cert_of_escapeLang (enc := enc) (A := A) (s := s) (c := c) ntm.choiceTable eS
    MatWalkReachLang a s' σ K hK hsmall iStart tStart T hvalM htStart heqStart hcntStart oracle hadm
    (fun hrow => mem_MatWalkReachLang_enc_false iStart _ hrow)
    (fun hfull' hrow => by
      have hiff := ptmTreeMatrix_cnspace_iff ntm eS hdec a (List.ofFn σ) (by simp)
        hsm' (le_refl K) ht' heq' hcnt' hfull'
      dsimp only at hiff
      rw [hτEnc] at hiff
      rw [mem_MatWalkReachLang_enc_true iStart _ hrow, ptmTreeAcceptVec_eq_mod_two]
      exact hiff.symm)

private theorem thm7Cert_cocnspace {α : Type} {k : ℕ} {State : Type} [Finite State]
    [Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)] {enc : α ↪ List Bool}
    {A : Set α} {s c : ℕ → ℕ} (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    (hdec : DecidesCatalyticallyNTM ntm enc Aᶜ (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (s' : ℕ) (_hs' : s' ≤ s (enc a).length) (σ : Fin (c (enc a).length) → Bool) (K : ℕ)
    (_hK : 4 ≤ K)
    (hsmall : ((ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).treeFinset σ).card < K)
    (iStart : Fin K) (tStart T : ℕ)
    (hvalM : CatalyticPTMValid ntm.choiceTable (enc a) (List.ofFn σ) (s (enc a).length)
      (c (enc a).length) T)
    (htStart : tStart < 2 * ((ptmForest ntm.choiceTable eS (enc a) s'
      (c (enc a).length)).treeFinset σ).card)
    (heqStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).tourNext^[tStart]
        ((none, σ), true) =
      (encodeVertex eS (catalyticInitNTM ntm.choiceTable.toNTM (enc a) (List.ofFn σ))
        (cleanInWindow_init ntm.choiceTable.toNTM (enc a) (List.ofFn σ) s')
        (hvalM.1 []).2, true))
    (hcntStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).enterCount
        ((none, σ), true) tStart = iStart.val)
    (oracle : List Bool → Bool) (hadm : (PromiseProblem.ofSet MatWalkCoReachLang).SolvedBy oracle) :
    let Amat := ptmTreeMatFin3 ntm.choiceTable eS (enc a) s' (c (enc a).length) σ K
    (oracle (encMatWalkQuery false K iStart.val Amat) = true →
      oracle (encMatWalkQuery true K iStart.val Amat) = open scoped Classical in decide (a ∈ A)) ∧
    (s' = s (enc a).length → oracle (encMatWalkQuery false K iStart.val Amat) = true) := by
  intro Amat
  have hτEnc := encodeCatTape_catalyticTape_ofFn σ
  obtain ⟨hsm', ht', heq', hcnt', hrow, _⟩ :=
    thm7Cert_transport ntm.choiceTable eS hsmall hvalM htStart heqStart hcntStart
  have hor_iff (x : List Bool) : oracle x = true ↔ x ∈ MatWalkCoReachLang :=
    (PromiseProblem.solvedBy_ofSet.mp hadm x).symm
  constructor
  · intro htrue
    have hfull := (mem_MatWalkCoReachLang_enc_false iStart Amat hrow).mp ((hor_iff _).mp htrue)
    have hfull' : ((ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (encodeCatTape (c (enc a).length) (catalyticTape (List.ofFn σ))) K ^ K) *ᵥ
        fun _ => 1) iStart = 2 ^ K := by rwa [hτEnc]
    have hiff := ptmTreeMatrix_cnspace_iff ntm eS hdec a (List.ofFn σ) (by simp)
      hsm' (le_refl K) ht' heq' hcnt' hfull'
    dsimp only at hiff
    rw [hτEnc] at hiff
    classical
    rw [Bool.eq_iff_iff, hor_iff, mem_MatWalkCoReachLang_enc_true iStart Amat hrow,
      ptmTreeAcceptVec_eq_mod_two, decide_eq_true_iff]
    have hcompl : a ∈ A ↔ a ∉ Aᶜ := by simp
    rw [hcompl, hiff]
    dsimp only [Amat, ptmTreeMatFin3, ptmTreeSub]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · intro hsEq
    subst hsEq
    have hfull := stayCount_full_of_valid (m := K) ntm.choiceTable eS hvalM hsm' ht' heq' hcnt'
    rw [hτEnc] at hfull
    exact (hor_iff _).mpr ((mem_MatWalkCoReachLang_enc_false iStart Amat hrow).mpr hfull)

private theorem thm7Cert_cbpspace {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : ℕ → ℕ} (M : MultiTapePTM (k + 1) Bool State)
    (eS : State ≃ Fin (Fintype.card State))
    (hdec : DecidesCatalyticallyBP M enc A (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (s' : ℕ) (_hs' : s' ≤ s (enc a).length) (σ : Fin (c (enc a).length) → Bool) (K : ℕ)
    (_hK : 4 ≤ K)
    (hsmall : ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card < K)
    (iStart : Fin K) (tStart T : ℕ)
    (hvalM : CatalyticPTMValid M (enc a) (List.ofFn σ) (s (enc a).length) (c (enc a).length) T)
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card)
    (heqStart : (ptmForest M eS (enc a) s' (c (enc a).length)).tourNext^[tStart]
        ((none, σ), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) (List.ofFn σ))
        (cleanInWindow_init M.toNTM (enc a) (List.ofFn σ) s') (hvalM.1 []).2, true))
    (hcntStart : (ptmForest M eS (enc a) s' (c (enc a).length)).enterCount
        ((none, σ), true) tStart = iStart.val)
    (oracle : List Bool → Bool) (hadm : MatWalkBPPromise.SolvedBy oracle) :
    let Amat := ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K
    (oracle (encMatWalkQuery false K iStart.val Amat) = true →
      oracle (encMatWalkQuery true K iStart.val Amat) = open scoped Classical in decide (a ∈ A)) ∧
    (s' = s (enc a).length → oracle (encMatWalkQuery false K iStart.val Amat) = true) := by
  intro Amat
  have hτEnc := encodeCatTape_catalyticTape_ofFn σ
  obtain ⟨hsm', ht', heq', hcnt', hrow, _⟩ :=
    thm7Cert_transport M eS hsmall hvalM htStart heqStart hcntStart
  constructor
  · intro htrue
    have hstay : 10 * 2 ^ K <
        12 * ((ptmTreeSub M eS (enc a) s' (c (enc a).length) σ K ^ K) *ᵥ fun _ => 1) iStart := by
      by_contra hle
      have hno := (enc_MatWalkBPPromise_false iStart Amat hrow).2 (not_lt.mp hle)
      have hf := hadm.2 _ hno
      rw [htrue] at hf
      cases hf
    have hstay' : 10 * 2 ^ K < 12 * ((ptmTreeSub M eS (enc a) s' (c (enc a).length)
        (encodeCatTape (c (enc a).length) (catalyticTape (List.ofFn σ))) K ^ K) *ᵥ
        fun _ => 1) iStart := by rwa [hτEnc]
    obtain ⟨hyes, hno⟩ := ptmTreeMatrix_cbpspace_bounds M eS hdec a (List.ofFn σ) (by simp)
      hsm' (le_refl K) ht' heq' hcnt' hstay'
    rw [hτEnc] at hyes hno
    have hpr := enc_MatWalkBPPromise_true iStart Amat hrow
    rw [ptmTreeAcceptVec_eq_mod_two] at hpr
    classical
    by_cases ha : a ∈ A
    · simp [ha, hadm.1 _ (hpr.1 (hyes ha))]
    · simp [ha, hadm.2 _ (hpr.2 (hno ha))]
  · intro hsEq
    subst hsEq
    have hfull := stayCount_full_of_valid (m := K) M eS hvalM hsm' ht' heq' hcnt'
    rw [hτEnc] at hfull
    exact hadm.1 _ ((enc_MatWalkBPPromise_false iStart Amat hrow).1 hfull)

private theorem thm7Cert_cprspace {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : ℕ → ℕ} (M : MultiTapePTM (k + 1) Bool State)
    (eS : State ≃ Fin (Fintype.card State))
    (hdec : DecidesCatalyticallyPr M enc A (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (s' : ℕ) (_hs' : s' ≤ s (enc a).length) (σ : Fin (c (enc a).length) → Bool) (K : ℕ)
    (hK : 4 ≤ K)
    (hsmall : ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card < K)
    (iStart : Fin K) (tStart T : ℕ)
    (hvalM : CatalyticPTMValid M (enc a) (List.ofFn σ) (s (enc a).length) (c (enc a).length) T)
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) s' (c (enc a).length)).treeFinset σ).card)
    (heqStart : (ptmForest M eS (enc a) s' (c (enc a).length)).tourNext^[tStart]
        ((none, σ), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) (List.ofFn σ))
        (cleanInWindow_init M.toNTM (enc a) (List.ofFn σ) s') (hvalM.1 []).2, true))
    (hcntStart : (ptmForest M eS (enc a) s' (c (enc a).length)).enterCount
        ((none, σ), true) tStart = iStart.val)
    (oracle : List Bool → Bool) (hadm : (PromiseProblem.ofSet MatWalkPrLang).SolvedBy oracle) :
    let Amat := ptmTreeMatFin3 M eS (enc a) s' (c (enc a).length) σ K
    (oracle (encMatWalkQuery false K iStart.val Amat) = false →
      oracle (encMatWalkQuery true K iStart.val Amat) = open scoped Classical in decide (a ∈ A)) ∧
    (s' = s (enc a).length → oracle (encMatWalkQuery false K iStart.val Amat) = false) := by
  have hτEnc := encodeCatTape_catalyticTape_ofFn σ
  obtain ⟨hsm', ht', heq', hcnt', _, _⟩ :=
    thm7Cert_transport M eS hsmall hvalM htStart heqStart hcntStart
  exact thm7Cert_of_escapeLang (enc := enc) (A := A) (s := s) (c := c) M eS MatWalkPrLang a s' σ K
    hK hsmall iStart tStart T hvalM htStart heqStart hcntStart oracle hadm
    (fun hrow => mem_MatWalkPrLang_enc_false iStart _ hrow)
    (fun hfull' hrow => by
      have hiff := ptmTreeMatrix_cprspace_iff M eS hdec a (List.ofFn σ) (by simp)
        hsm' (le_refl K) ht' heq' hcnt' hfull'
      dsimp only at hiff
      rw [hτEnc] at hiff
      rw [mem_MatWalkPrLang_enc_true iStart _ hrow, ptmTreeAcceptVec_eq_mod_two]
      exact hiff.symm)

/-- **KMPS Theorem 7 (`CNSPACE`)**: for all `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (with no
space-constructibility assumption), `CNSPACE(s, c)` reduces into `CSPACE(O(s), O(c))` with
queries of length `2 ^ (O(s))` to the `NL` oracle `MatWalkReachLang`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3, Theorem 7). -/
theorem CNSPACE_subset_CSPACEWithNLOracle {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CNSPACE enc s c) :
    ∃ (O : Set (List Bool)) (_ : O ∈ NL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithOracle enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1))
        (fun n => 2 ^ (D_q * (s n + 1))) O := by
  rcases hA with ⟨hc, k, State, hFin, ntm, hdec⟩
  let _ : Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State) := Fintype.ofFinite _
  let eS := Fintype.equivFin (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithPromiseOracle_kmpsThm7 (A := A) (s := s) (c := c)
    ntm.choiceTable eS false (PromiseProblem.ofSet MatWalkReachLang) hlog hsc hc
    (fun a τ hτ =>
      let ⟨T, hval, _⟩ := DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hτ; ⟨T, hval⟩)
    (thm7Cert_cnspace ntm eS hdec)
  rw [CSPACEWithPromiseOracle_ofSet] at hmem
  exact ⟨MatWalkReachLang, MatWalkReachLang_mem_NL, D, D_c, D_q, hmem⟩

/-- **KMPS Theorem 7 (`coCNSPACE`)**: for all `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (with no
space-constructibility assumption), `coCNSPACE(s, c)` reduces into `CSPACE(O(s), O(c))` with
queries of length `2 ^ (O(s))` to the `coNL` oracle `MatWalkCoReachLang`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3, Theorem 7). -/
theorem coCNSPACE_subset_CSPACEWithCoNLOracle {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ coCNSPACE enc s c) :
    ∃ (O : Set (List Bool)) (_ : O ∈ coNL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithOracle enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1))
        (fun n => 2 ^ (D_q * (s n + 1))) O := by
  rcases hA with ⟨hc, k, State, hFin, ntm, hdec⟩
  let _ : Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State) := Fintype.ofFinite _
  let eS := Fintype.equivFin (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithPromiseOracle_kmpsThm7 (A := A) (s := s) (c := c)
    ntm.choiceTable eS true (PromiseProblem.ofSet MatWalkCoReachLang) hlog hsc hc
    (fun a τ hτ =>
      let ⟨T, hval, _⟩ := DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hτ; ⟨T, hval⟩)
    (thm7Cert_cocnspace ntm eS hdec)
  rw [CSPACEWithPromiseOracle_ofSet] at hmem
  exact ⟨MatWalkCoReachLang, MatWalkCoReachLang_mem_coNL, D, D_c, D_q, hmem⟩

/-- **KMPS Theorem 7 (`CBPSPACE`)**: for all `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (with no
space-constructibility assumption), `CBPSPACE(s, c)` reduces into `CSPACE(O(s), O(c))` with
queries of length `2 ^ (O(s))` to the `PromiseBPL` oracle `MatWalkBPPromise`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3, Theorem 7). -/
theorem CBPSPACE_subset_CSPACEWithPromiseBPLOracle {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CBPSPACE enc s c) :
    ∃ (Q : PromiseProblem (List Bool)) (_ : Q ∈ PromiseBPL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithPromiseOracle enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1))
        (fun n => 2 ^ (D_q * (s n + 1))) Q := by
  rcases hA with ⟨hc, k, State, hFin, M, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS := Fintype.equivFin State
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithPromiseOracle_kmpsThm7 (A := A) (s := s) (c := c)
    M eS true MatWalkBPPromise hlog hsc hc
    (fun a τ hτ => let ⟨T, hval, _, _⟩ := hdec a τ hτ; ⟨T, hval⟩) (thm7Cert_cbpspace M eS hdec)
  exact ⟨MatWalkBPPromise, MatWalkBPPromise_mem_PromiseBPL, D, D_c, D_q, hmem⟩

/-- **KMPS Theorem 7 (`CPrSPACE`)**: for all `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (with no
space-constructibility assumption), `CPrSPACE(s, c)` reduces into `CSPACE(O(s), O(c))` with
queries of length `2 ^ (O(s))` to the `PL` oracle `MatWalkPrLang`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3, Theorem 7). -/
theorem CPrSPACE_subset_CSPACEWithPLOracle {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CPrSPACE enc s c) :
    ∃ (O : Set (List Bool)) (_ : O ∈ PL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithOracle enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1))
        (fun n => 2 ^ (D_q * (s n + 1))) O := by
  rcases hA with ⟨hc, k, State, hFin, M, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS := Fintype.equivFin State
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithPromiseOracle_kmpsThm7 (A := A) (s := s) (c := c)
    M eS false (PromiseProblem.ofSet MatWalkPrLang) hlog hsc hc
    (fun a τ hτ => let ⟨T, hval, _, _⟩ := hdec a τ hτ; ⟨T, hval⟩) (thm7Cert_cprspace M eS hdec)
  rw [CSPACEWithPromiseOracle_ofSet] at hmem
  exact ⟨MatWalkPrLang, MatWalkPrLang_mem_PL, D, D_c, D_q, hmem⟩

/-- Promise-oracle phrasing of KMPS Theorem 7 for `CPrSPACE` (`PromisePL` oracle). -/
theorem CPrSPACE_subset_CSPACEWithPromisePLOracle {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CPrSPACE enc s c) :
    ∃ (Q : PromiseProblem (List Bool)) (_ : Q ∈ PromisePL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithPromiseOracle enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1))
        (fun n => 2 ^ (D_q * (s n + 1))) Q := by
  obtain ⟨O, hO, D, D_c, D_q, hmem⟩ := CPrSPACE_subset_CSPACEWithPLOracle hlog hsc hA
  exact ⟨PromiseProblem.ofSet O, ofSet_mem_PromisePrSPACE.mpr hO, D, D_c, D_q,
    by rwa [CSPACEWithPromiseOracle_ofSet]⟩

/-! ### Single-query universally restoring corollaries (§3 remark in [KouckyMertzPyneSami2025]) -/

/-- **§3 Single-query universally restoring corollary (`CNSPACE`)**: when `s` is computable in
`O(log n)` binary space, `CNSPACE(s, c)` reduces via a **single** query to `MatWalkReachLang ∈ NL`
whose catalytic unwinding restores `τ` identically for every oracle. -/
theorem CNSPACE_subset_singleQuery_NL {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    (hs_comp : ComputableInSpaceWithOutput s encNat encNat fun n => (encNat n).length)
    {A : Set α} (hA : A ∈ CNSPACE enc s c) :
    ∃ (O : Set (List Bool)) (_ : O ∈ NL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithSinglePromiseOracleQuery enc (fun n => D * (s n + 1))
        (fun n => D_c * (c n + 1)) (fun n => 2 ^ (D_q * (s n + 1))) (PromiseProblem.ofSet O) := by
  rcases hA with ⟨hc, k, State, hFin, ntm, hdec⟩
  let _ : Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State) := Fintype.ofFinite _
  let eS := Fintype.equivFin (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithSinglePromiseOracleQuery_kmpsThm7 (A := A) (s := s)
    (c := c) ntm.choiceTable eS (PromiseProblem.ofSet MatWalkReachLang) hlog hsc hc hs_comp
    (fun a τ hτ =>
      let ⟨T, hval, _⟩ := DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hτ; ⟨T, hval⟩)
    (fun a σ K hK hsmall iStart tStart T hvalM htStart heqStart hcntStart oracle hadm =>
      let h := thm7Cert_cnspace ntm eS hdec a _ le_rfl σ K hK hsmall iStart tStart T hvalM
        htStart heqStart hcntStart oracle hadm
      h.1 (h.2 rfl))
  exact ⟨MatWalkReachLang, MatWalkReachLang_mem_NL, D, D_c, D_q, hmem⟩

/-- **§3 Single-query universally restoring corollary (`coCNSPACE`)**. -/
theorem coCNSPACE_subset_singleQuery_coNL {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    (hs_comp : ComputableInSpaceWithOutput s encNat encNat fun n => (encNat n).length)
    {A : Set α} (hA : A ∈ coCNSPACE enc s c) :
    ∃ (O : Set (List Bool)) (_ : O ∈ coNL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithSinglePromiseOracleQuery enc (fun n => D * (s n + 1))
        (fun n => D_c * (c n + 1)) (fun n => 2 ^ (D_q * (s n + 1))) (PromiseProblem.ofSet O) := by
  rcases hA with ⟨hc, k, State, hFin, ntm, hdec⟩
  let _ : Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State) := Fintype.ofFinite _
  let eS := Fintype.equivFin (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithSinglePromiseOracleQuery_kmpsThm7 (A := A) (s := s)
    (c := c) ntm.choiceTable eS (PromiseProblem.ofSet MatWalkCoReachLang) hlog hsc hc hs_comp
    (fun a τ hτ =>
      let ⟨T, hval, _⟩ := DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hτ; ⟨T, hval⟩)
    (fun a σ K hK hsmall iStart tStart T hvalM htStart heqStart hcntStart oracle hadm =>
      let h := thm7Cert_cocnspace ntm eS hdec a _ le_rfl σ K hK hsmall iStart tStart T hvalM
        htStart heqStart hcntStart oracle hadm
      h.1 (h.2 rfl))
  exact ⟨MatWalkCoReachLang, MatWalkCoReachLang_mem_coNL, D, D_c, D_q, hmem⟩

/-- **§3 Single-query universally restoring corollary (`CBPSPACE`)**. -/
theorem CBPSPACE_subset_singleQuery_PromiseBPL {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    (hs_comp : ComputableInSpaceWithOutput s encNat encNat fun n => (encNat n).length)
    {A : Set α} (hA : A ∈ CBPSPACE enc s c) :
    ∃ (Q : PromiseProblem (List Bool)) (_ : Q ∈ PromiseBPL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithSinglePromiseOracleQuery enc (fun n => D * (s n + 1))
        (fun n => D_c * (c n + 1)) (fun n => 2 ^ (D_q * (s n + 1))) Q := by
  rcases hA with ⟨hc, k, State, hFin, M, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS := Fintype.equivFin State
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithSinglePromiseOracleQuery_kmpsThm7 (A := A) (s := s)
    (c := c) M eS MatWalkBPPromise hlog hsc hc hs_comp
    (fun a τ hτ => let ⟨T, hval, _, _⟩ := hdec a τ hτ; ⟨T, hval⟩)
    (fun a σ K hK hsmall iStart tStart T hvalM htStart heqStart hcntStart oracle hadm =>
      let h := thm7Cert_cbpspace M eS hdec a _ le_rfl σ K hK hsmall iStart tStart T hvalM
        htStart heqStart hcntStart oracle hadm
      h.1 (h.2 rfl))
  exact ⟨MatWalkBPPromise, MatWalkBPPromise_mem_PromiseBPL, D, D_c, D_q, hmem⟩

/-- **§3 Single-query universally restoring corollary (`CPrSPACE`)**. -/
theorem CPrSPACE_subset_singleQuery_PL {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    (hs_comp : ComputableInSpaceWithOutput s encNat encNat fun n => (encNat n).length)
    {A : Set α} (hA : A ∈ CPrSPACE enc s c) :
    ∃ (O : Set (List Bool)) (_ : O ∈ PL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithSinglePromiseOracleQuery enc (fun n => D * (s n + 1))
        (fun n => D_c * (c n + 1)) (fun n => 2 ^ (D_q * (s n + 1))) (PromiseProblem.ofSet O) := by
  rcases hA with ⟨hc, k, State, hFin, M, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS := Fintype.equivFin State
  obtain ⟨D, D_c, D_q, hmem⟩ := mem_CSPACEWithSinglePromiseOracleQuery_kmpsThm7 (A := A) (s := s)
    (c := c) M eS (PromiseProblem.ofSet MatWalkPrLang) hlog hsc hc hs_comp
    (fun a τ hτ => let ⟨T, hval, _, _⟩ := hdec a τ hτ; ⟨T, hval⟩)
    (fun a σ K hK hsmall iStart tStart T hvalM htStart heqStart hcntStart oracle hadm =>
      let h := thm7Cert_cprspace M eS hdec a _ le_rfl σ K hK hsmall iStart tStart T hvalM
        htStart heqStart hcntStart oracle hadm
      h.1 (h.2 rfl))
  exact ⟨MatWalkPrLang, MatWalkPrLang_mem_PL, D, D_c, D_q, hmem⟩

/-! ### Inline non-vacuity checks -/

private example :
    let s : ℕ → ℕ := fun n => n + 1
    let c : ℕ → ℕ := fun n => 2 ^ (n + 1)
    (∀ n, Nat.log2 n ≤ s n) ∧ (∀ n, s n ≤ c n) ∧ (∀ n, c n ≤ 2 ^ s n) ∧
      ComputableInSpaceWithOutput s encNat encNat fun n => (encNat n).length := by
  refine ⟨fun n => (Nat.log2_le_self n).trans (Nat.le_succ n),
    fun n => Nat.lt_two_pow_self.le, fun _ => le_rfl, ?_⟩
  space

private example {A : Set (List Bool)}
    (hA : A ∈ CBPSPACE encBits (fun n => n + 1) (fun n => 2 ^ (n + 1))) :
    ∃ (Q : PromiseProblem (List Bool)) (_ : Q ∈ PromiseBPL encBits) (D D_c D_q : ℕ),
      A ∈ CSPACEWithSinglePromiseOracleQuery encBits (fun n => D * (n + 1 + 1))
        (fun n => D_c * (2 ^ (n + 1) + 1)) (fun n => 2 ^ (D_q * (n + 1 + 1))) Q :=
  CBPSPACE_subset_singleQuery_PromiseBPL (s := fun n => n + 1) (c := fun n => 2 ^ (n + 1))
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun n => Nat.lt_two_pow_self.le) (by space) hA

end Cslib.Complexity
