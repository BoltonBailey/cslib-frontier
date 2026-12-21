/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.PolyRounds
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Interactive.GKR.DSPACE
import CslibFrontier.Computability.Interactive.GKR.MatrixPowerPublicCoin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Native public-coin (`AMPolyRounds`) certificate for GKR on `DSPACE(s)`

Instantiates the native public-coin repeated-squaring GKR protocol from
`Cslib.Interactive.GKR.MatrixPower` (`publicCoinShape`, `publicCoinVerify`, `publicCoinProver`,
`evalNatWithProver_publicCoin`, `publicCoinVerify_sound`, packaged in `exists_publicCoin_of_family`)
on the bit-local configuration
transition matrix of a deterministic multi-tape Turing machine
(`Cslib.Interactive.GKR.configFamily`, `Cslib.Interactive.GKR.configInstance`), yielding an explicit
two-player public-coin extensive-form game (`Cslib.Complexity.GameShape`,
`Cslib.Complexity.IsAMPolyGameVerifier`, `Cslib.Complexity.AMPolyRounds`) without invoking
Goldwasser–Sipser compilation.

For any `A ∈ DSPACE enc s` whose space bound `s` is unary-computable in `(n + s n + 1) ^ d`
time and space:
* the dynamic game shape `g n` has `2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` strictly
  alternating moves starting with the verifier (`GamePlayer.alternating .verifier`);
* `g` is computable in `poly(n, s n)` native time and space and the deterministic verifier `V` in
  `poly(|enc (a, tr)|, s |enc a|)` native time and space, both upgrading to `ComputableInPolyTime`
  (and `AMPolyRounds` membership) when `s` is unary polynomial-time;
* the deterministic honest prover `P` runs in `2 ^ O(s |enc a|) * poly(|enc (a, j, pref)|)` native
  time and space per move (binary move index `j`) with replies bounded by
  `moveLength (g |enc a|) j`;
* completeness is exact (`1`, attained by `P a` via `evalNatWithProver`) on `a ∈ A`, and soundness
  is at most `1 / 4` (hence `≤ 1 / 3` for `IsAMPolyGameVerifier`) on `a ∉ A` against all unbounded
  provers.

This is an intermediate step towards the full bounded-space GKR endpoint (tracked under #892):
verifier time and work space are `poly(|enc (a, tr)|, s |enc a|)` rather than `n · poly(s)` time
and `O(s)` work space (no tighter `O(s)` verifier work-space bound is provided here), and `s` is
assumed unary-computable rather than space-constructible.

## Main results

* `Cslib.Interactive.GKR.exists_publicCoin_of_mem_DSPACE`: public-coin GKR certificate for
  `A ∈ DSPACE enc s` with `s` unary-computable in `poly(n, s n)` time and space.
* `Cslib.Interactive.GKR.exists_publicCoin_of_mem_DSPACE_polyTime`: `ComputableInPolyTime` shape
  and verifier specialization when `s` is unary polynomial-time (intermediate step).
* `Cslib.Interactive.GKR.mem_AMPolyRounds_of_mem_DSPACE_polyTime`: `AMPolyRounds` membership
  corollary with `2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` alternating moves.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Section 4.1–4.2
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
-/

public section

open Cslib.Complexity Cslib.Complexity.GameShape Turing Turing.MultiTapeTM

namespace Cslib.Interactive.GKR

open ConfigEncoding ConfigMachine MatrixPower

/-! ### Runtime composition and `DSPACE(s)` public-coin theorems -/

section DSPACEPublicCoin

private theorem roundBudget_ge (k : ℕ) (State : Type) [Fintype State] (c n sn : ℕ) :
    let K0 := (48 * k + 16) * c + stateBits State + (30 * k + 15) + 2
    let m := configBits k State n (c * (sn + 1))
    m * (m + 1) ≤ K0 ^ 2 * (sn + Nat.log2 (n + 2) + 1) ^ 2 := by
  intro K0 m
  have hcb := configBits_le k State n (c * (sn + 1))
  rw [← Nat.mul_assoc] at hcb
  have hm_le : m + 1 ≤ K0 * (sn + Nat.log2 (n + 2) + 1) := by
    dsimp only [K0, m]
    generalize (48 * k + 16) * c = A at hcb ⊢
    nlinarith
  nlinarith

private theorem cfgShape_bigO (k : ℕ) (State : Type) [Fintype State] (c C : ℕ)
    {s : ℕ → ℕ} {d : ℕ}
    (hsO : ComputableInOWithOutput s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ∃ Dg : ℕ, ComputableInOWithOutput
      (fun n => let m := configBits k State n (c * (s n + 1))
        publicCoinShape m m (C * (s n + Nat.log2 (n + 2) + 1) ^ 2))
      encUnary encGameShape (fun n => (n + s n + 1) ^ Dg) (fun n => (n + s n + 1) ^ Dg) := by
  obtain ⟨dg, hgrO⟩ := (show ComputableInPolyTime
      (fun q : ℕ × ℕ => let m := configBits k State q.1 (c * (q.2 + 1))
        publicCoinShape m m (C * (q.2 + Nat.log2 (q.1 + 2) + 1) ^ 2))
      (encProd encUnary encUnary) encGameShape by
    simp only [Nat.log2_eq_log_two, sq]
    have := configBits_pt k State
    have := publicCoinShape_pt
    polytime).exists_computableInO_pow
  set Dg := max (max d 1) dg
  have hdom := (((BigOLe.of_le fun n => by enc_len :
        BigOLe (fun n => (encUnary n).length) (fun n => n + s n)).le_pow_of (by omega : Dg ≠ 0)).add
      (BigOLe.of_le fun _ => Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : d ≤ Dg))).add
    (BigOLe.pow_le (u := fun n => (encProd encUnary encUnary (n, s n)).length + 1)
      (v := fun n => n + s n) ⟨2, fun n => by enc_len⟩ (by omega : dg ≤ Dg))
  exact ⟨Dg, (hgrO.comp ((ComputableInOWithOutput.of_eq fun _ => rfl).prod hsO)).weaken hdom hdom⟩

private theorem cfgProver_bigO {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (tm : MultiTapeTM k Bool State) {s : ℕ → ℕ} {c dS Df : ℕ}
    (hSO : ComputableInOWithOutput (fun a : α => c * (s (enc a).length + 1)) enc encUnary
      (fun a => ((enc a).length + s (enc a).length + 1) ^ dS)
      (fun a => ((enc a).length + s (enc a).length + 1) ^ dS))
    (hP_O : ComputableInOWithOutput
      (fun x : (Instance ConfigIndex × ℕ) × List Bool =>
        publicCoinProver (configFamily tm) x.1.1 x.1.2 x.2)
      (encProd (encProd (encInstance ConfigIndex encConfigIndex) encNat) encBits) encBits
      (fun x => 2 ^ (Df * (configFamily tm).dim x.1.1.index) *
        ((encProd (encProd (encInstance ConfigIndex encConfigIndex) encNat) encBits x).length +
          1) ^ Df)
      (fun x => 2 ^ (Df * (configFamily tm).dim x.1.1.index) *
        ((encProd (encProd (encInstance ConfigIndex encConfigIndex) encNat) encBits x).length +
          1) ^ Df)) :
    ∃ Dp : ℕ, ComputableInOWithOutput
      (fun x : (α × ℕ) × List Bool =>
        publicCoinProver (configFamily tm)
          (configInstance tm (enc x.1.1, c * (s (enc x.1.1).length + 1))) x.1.2 x.2)
      (encProd (encProd enc encNat) encBits) encBits
      (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
        ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp)
      (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
        ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp) := by
  let E := encProd (encProd enc encNat) encBits
  let EB := encProd enc (encProd encNat encBits)
  obtain ⟨D0, hassoc⟩ := computableInO_configExp_comp k State (s := fun a => s (enc a).length)
    (Cf := 1) (Df := Df) hSO
    (show ComputableInPolyTime
        (fun q : ConfigIndex × (ℕ × List Bool) => ((configInstance tm q.1, q.2.1), q.2.2))
        (encProd encConfigIndex (encProd encNat encBits))
        (encProd (encProd (encInstance ConfigIndex encConfigIndex) encNat) encBits) by
      have := configInstance_pt tm
      polytime)
    (fun w S _ => congrArg (fun idx : ConfigIndex => configBits k State idx.1.length idx.2)
      (configInstance_index tm (w, S)))
    (by simpa only [one_mul, configFamily_dim] using hP_O)
  obtain ⟨dr, hrO⟩ := (by polytime : ComputableInPolyTime
    (fun y : (α × ℕ) × List Bool => (y.1.1, (y.1.2, y.2))) E EB).exists_computableInO_pow
  set Dp := max D0 dr
  have hdom := (BigOLe.of_le fun y : (α × ℕ) × List Bool =>
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right D0 dr)).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (Dp * s (enc y.1.1).length)))).add
    (BigOLe.of_le fun y : (α × ℕ) × List Bool => Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left D0 dr)))
      ((Nat.pow_le_pow_left
          (by enc_len [E, EB] : (EB (y.1.1, (y.1.2, y.2))).length + 1 ≤ (E y).length + 1) D0).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left D0 dr))))
  exact ⟨Dp, (hassoc.comp hrO).weaken hdom hdom⟩

/-- **Native public-coin GKR certificate for `DSPACE(s)`** (intermediate step; see module docstring
for scope). Every `A ∈ DSPACE enc s` whose space bound `s` is unary-computable in
`(n + s n + 1) ^ d` time and space has a dynamic public-coin alternating game `(g, V)` of
`2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` moves (Arthur first) and an explicit deterministic
honest prover `P` such that `g` is `poly(n, s n)`-time,
`V` is `poly(|enc (a, tr)|, s |enc a|)`-time,
`P` is `2 ^ O(s |enc a|) * poly(|enc (a, j, pref)|)`-time per move (binary `j`) with replies
bounded by `moveLength (g |enc a|) j`, completeness is `1` (attained by `P a`), and soundness is at
most `1 / 4` (hence `IsAMPolyGameVerifier enc g V A`). -/
theorem exists_publicCoin_of_mem_DSPACE {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ∃ d, ComputableInO s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ∃ (g : ℕ → GameShape) (V : α × List Bool → Bool) (P : α → ℕ → List Bool → List Bool)
        (C Dg Dv Dp : ℕ),
      (∀ n, (g n).map Prod.fst =
        GamePlayer.alternating .verifier (2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1)) ∧
      ComputableInOWithOutput g encUnary encGameShape
        (fun n => (n + s n + 1) ^ Dg) (fun n => (n + s n + 1) ^ Dg) ∧
      ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv)
        (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv) ∧
      ComputableInOWithOutput (fun x : (α × ℕ) × List Bool => P x.1.1 x.1.2 x.2)
        (encProd (encProd enc encNat) encBits) encBits
        (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp)
        (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp) ∧
      (∀ a j pref, (P a j pref).length ≤ moveLength (g (enc a).length) j) ∧
      IsAMPolyGameVerifier enc g V A ∧
      (∀ a ∈ A, evalNatWithProver (P a) (g (enc a).length) 0 []
          (fun t => (V (a, t)).toNat) = 2 ^ verifierBits (g (enc a).length)) ∧
      (∀ a ∉ A, 4 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
          2 ^ verifierBits (g (enc a).length)) := by
  classical
  obtain ⟨dec, ⟨tM, c', ⟨k, State, hfin, tm, htm⟩, -⟩, hdec⟩ :=
    exists_computableInSpace_of_mem_DSPACE hA
  let _ : Fintype State := Fintype.ofFinite State
  have hdecS := (htm.decidesInSpace hdec).1
  obtain ⟨_, hs0⟩ := hs
  have hsO := computableInO_unary_of_bigO (B := fun n => n + s n) hs0 fun _ => Nat.le_add_left _ _
  obtain ⟨_, hs1⟩ := computableInO_comp_length (enc := enc) hs0
  obtain ⟨_, hSO⟩ := computableInO_affine_unary c' hs1
  obtain ⟨C, hC⟩ : ∃ C : ℕ,
      C = ((48 * k + 16) * c' + stateBits State + (30 * k + 15) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨hV_pt, ⟨_, hP_O⟩, hfam⟩ := exists_publicCoin_of_family (configFamily tm)
    (configFamily_isPolyTime tm) (configFamily_rowSum tm)
  obtain ⟨Dg, hgO⟩ := cfgShape_bigO k State c' C hsO
  obtain ⟨Dv, hVO⟩ := computableInO_configPoly_comp tm hSO hV_pt
  obtain ⟨Dp, hPO⟩ := cfgProver_bigO tm hSO hP_O
  let ι (a : α) := (enc a, c' * (s (enc a).length + 1))
  let g (n : ℕ) := let m := configBits k State n (c' * (s n + 1))
    publicCoinShape m m (C * (s n + Nat.log2 (n + 2) + 1) ^ 2)
  let V (x : α × List Bool) := publicCoinVerify (configFamily tm) (configInstance tm (ι x.1)) x.2
  let P (a : α) := publicCoinProver (configFamily tm) (configInstance tm (ι a))
  have hinst (a : α) := by
    simpa only [configFamily_dim, configFamily_steps, configInstance_index] using
      hfam (configInstance tm (ι a))
        (C * (s (enc a).length + Nat.log2 ((enc a).length + 2) + 1) ^ 2) (by
          simpa only [configFamily_steps, configFamily_dim, configInstance_index, hC] using
            roundBudget_ge k State c' (enc a).length (s (enc a).length))
  have hiff (a : α) := (configInstance_holds_iff tm (hdecS a).1).trans (hdecS a).2.symm
  have hcomp (a : α) (ha : a ∈ A) := (hinst a).2.1 ((hiff a).mpr ha)
  have hsound (a : α) (ha : a ∉ A) := (hinst a).2.2 fun h => ha ((hiff a).mp h)
  refine ⟨g, V, P, C, Dg, Dv, Dp, fun n => Nat.mul_assoc 2 C _ ▸ publicCoinShape_map_fst _ _ _,
    hgO, hVO, hPO, fun a => (hinst a).1, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, hcomp, hsound⟩
  · have := hcomp a ha
    have := evalNatWithProver_le (P a) (g (enc a).length) 0 [] (fun t => (V (a, t)).toNat)
    dsimp only [g, V, P, ι] at *
    omega
  · have := hsound a ha
    dsimp only [g, V, ι] at *
    omega

/-- **Polynomial-time public-coin GKR specialization** (intermediate step): when `s` is unary
polynomial-time, both the dynamic shape `g` and deterministic verifier `V` run in
`ComputableInPolyTime`, while `P` keeps its `2 ^ O(s |enc a|) * poly(|enc (a, j, pref)|)` per-move
bound, completeness `1`, and soundness `≤ 1 / 4`. -/
theorem exists_publicCoin_of_mem_DSPACE_polyTime {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ (g : ℕ → GameShape) (V : α × List Bool → Bool) (P : α → ℕ → List Bool → List Bool)
        (C D : ℕ),
      (∀ n, (g n).map Prod.fst =
        GamePlayer.alternating .verifier (2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1)) ∧
      ComputableInPolyTime g encUnary encGameShape ∧
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
      ComputableInOWithOutput (fun x : (α × ℕ) × List Bool => P x.1.1 x.1.2 x.2)
        (encProd (encProd enc encNat) encBits) encBits
        (fun x => 2 ^ (D * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ D)
        (fun x => 2 ^ (D * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ D) ∧
      (∀ a j pref, (P a j pref).length ≤ moveLength (g (enc a).length) j) ∧
      IsAMPolyGameVerifier enc g V A ∧
      (∀ a ∈ A, evalNatWithProver (P a) (g (enc a).length) 0 []
          (fun t => (V (a, t)).toNat) = 2 ^ verifierBits (g (enc a).length)) ∧
      (∀ a ∉ A, 4 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
          2 ^ verifierBits (g (enc a).length)) := by
  obtain ⟨d, hsB⟩ := computableInO_of_polyTime_bound hs (B := fun n => n + s n)
    fun n => by enc_len
  obtain ⟨g, V, P, C, Dg, Dv, Dp, hpat, hgO, hVO, hPO, hlen, hAM, hcomp, hsound⟩ :=
    exists_publicCoin_of_mem_DSPACE hA ⟨d, hsB⟩
  exact ⟨g, V, P, C, Dp, hpat,
    hgO.computableInPolyTime (by growth_poly) (by growth_poly),
    hVO.computableInPolyTime (by growth_poly) (by growth_poly),
    hPO, hlen, hAM, hcomp, hsound⟩

/-- **`AMPolyRounds` membership for `DSPACE(s)`**: every `A ∈ DSPACE enc s` with unary
polynomial-time space bound `s` lies in `AMPolyRounds enc` with
`2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` alternating moves (Arthur first), via the direct
public-coin GKR protocol (no Goldwasser–Sipser compilation). -/
theorem mem_AMPolyRounds_of_mem_DSPACE_polyTime {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ C : ℕ, A ∈ AMPolyRounds enc
      (fun n => 2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1) :=
  let ⟨g, V, _, C, _, hpat, hg, hV, _, _, hAM, _, _⟩ :=
    exists_publicCoin_of_mem_DSPACE_polyTime hA hs
  ⟨C, g, V, hpat, hg, hV, hAM⟩

/-! ### Non-exported boundary witness -/

private example :
    let F : Family Unit :=
      { dim := fun _ => 0
        steps := fun _ => 0
        matrix := fun _ => 1
        evalBase := fun _ _ _ => 1
        evalBase_spec := fun _ _ _ _ => by
          symm
          rw [Subsingleton.elim (vecOfList _ _ _) (fun i => Cslib.BitString.bitVal _ (Fin.elim0 i)),
            Cslib.BitString.eval_multilinearExtension, table, Matrix.map_apply,
            Subsingleton.elim (Fin.elim0 ∘ Fin.natAdd 0) (Fin.elim0 ∘ Fin.castAdd 0),
            Matrix.one_apply_eq, Nat.cast_one] }
    ∃ _ : ComputableInPolyTime (fun x : Instance Unit × List Bool => publicCoinVerify F x.1 x.2)
        (encProd (encInstance Unit (encFinEnum Unit)) encBits) encBool,
      publicCoinVerify F ⟨(), [], []⟩ [] = true := by
  intro F
  have hF : F.IsPolyTime (encFinEnum Unit) :=
    ⟨ComputableInPolyTime.const 0, ComputableInPolyTime.const 0, ComputableInPolyTime.const 1⟩
  have hholds : (⟨(), [], []⟩ : Instance Unit).Holds F := ⟨rfl, rfl, by simp [F]⟩
  have hc := evalNatWithProver_publicCoin F ⟨(), [], []⟩ (K := 0) le_rfl hholds
  refine ⟨publicCoinVerify_pt F hF, ?_⟩
  simp only [F, publicCoinShape, Nat.mul_zero, zero_add, List.range_one, List.map_singleton,
    Nat.zero_mod, ↓reduceIte, evalNatWithProver, evalWithProver, List.ofFn_zero, List.nil_append,
    Finset.univ_unique, Finset.sum_singleton, verifierBits_verifier, verifierBits_nil, pow_zero]
    at hc
  exact Bool.toNat_eq_one.mp hc

end DSPACEPublicCoin

end Cslib.Interactive.GKR
