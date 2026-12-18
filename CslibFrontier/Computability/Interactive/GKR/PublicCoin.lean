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
  have hm_le : m + 1 ≤ K0 * (sn + Nat.log2 (n + 2) + 1) := by
    have hcb' := configBits_le k State n (c * (sn + 1))
    rw [← Nat.mul_assoc] at hcb'
    have h2 : (48 * k + 16) * c * (sn + 1) ≤ (48 * k + 16) * c * (sn + Nat.log2 (n + 2) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : stateBits State + (30 * k + 15) ≤
        (stateBits State + (30 * k + 15)) * (sn + Nat.log2 (n + 2) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h4 : Nat.log2 (n + 2) + 1 ≤ 2 * (sn + Nat.log2 (n + 2) + 1) := by omega
    dsimp only [K0, m]
    calc configBits k State n (c * (sn + 1)) + 1
        ≤ (48 * k + 16) * c * (sn + 1) + Nat.log2 (n + 2) + stateBits State +
            (30 * k + 15) + 1 := Nat.add_le_add_right hcb' 1
      _ ≤ (48 * k + 16) * c * (sn + Nat.log2 (n + 2) + 1) +
            (stateBits State + (30 * k + 15)) * (sn + Nat.log2 (n + 2) + 1) +
            2 * (sn + Nat.log2 (n + 2) + 1) := by omega
      _ = ((48 * k + 16) * c + stateBits State + (30 * k + 15) + 2) *
            (sn + Nat.log2 (n + 2) + 1) := by ring
  exact (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans
    ((sq (m + 1)).symm ▸ (Nat.pow_le_pow_left hm_le 2).trans_eq (Nat.mul_pow ..))

private theorem cfgShape_bigO (k : ℕ) (State : Type) [Fintype State] (c C : ℕ)
    {s : ℕ → ℕ} {d : ℕ}
    (hsO : ComputableInOWithOutput s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ∃ Dg : ℕ, ComputableInOWithOutput
      (fun n => let m := configBits k State n (c * (s n + 1))
        publicCoinShape m m (C * (s n + Nat.log2 (n + 2) + 1) ^ 2))
      encUnary encGameShape (fun n => (n + s n + 1) ^ Dg) (fun n => (n + s n + 1) ^ Dg) := by
  have hraw_pt : ComputableInPolyTime
      (fun q : ℕ × ℕ => let m := configBits k State q.1 (c * (q.2 + 1))
        publicCoinShape m m (C * (q.2 + Nat.log2 (q.1 + 2) + 1) ^ 2))
      (encProd encUnary encUnary) encGameShape := by
    open ComputableInPolyTime in
    have hm : ComputableInPolyTime (fun q : ℕ × ℕ => configBits k State q.1 (c * (q.2 + 1)))
        (encProd encUnary encUnary) encUnary :=
      ((configBits_pt k State).comp ((fst encUnary encUnary).prod
        (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => c * (q.2 + 1))
          (encProd encUnary encUnary) encUnary))).of_enc_eq fun _ => rfl
    have hlog : ComputableInPolyTime (fun q : ℕ × ℕ => Nat.log2 (q.1 + 2))
        (encProd encUnary encUnary) encUnary :=
      (unary_log_two.comp ((fst encUnary encUnary).unary_add' (const 2))).of_enc_eq fun q =>
        congrArg encUnary Nat.log2_eq_log_two
    have hsum := ((snd encUnary encUnary).unary_add' hlog).unary_add' (const 1)
    have hbud : ComputableInPolyTime
        (fun q : ℕ × ℕ => C * (q.2 + Nat.log2 (q.1 + 2) + 1) ^ 2)
        (encProd encUnary encUnary) encUnary :=
      ((const C).unary_mul' (hsum.unary_mul' hsum)).of_enc_eq fun q =>
        congrArg (fun z => encUnary (C * z)) (sq (q.2 + (q.1 + 2).log2 + 1))
    exact (publicCoinShape_pt.comp ((hm.prod hm).prod hbud)).of_enc_eq fun _ => rfl
  obtain ⟨dg, hgrO⟩ := hraw_pt.exists_computableInO_pow
  set Dg := max (max d 1) dg
  have hstep (n : ℕ) :
      (encUnary n).length + (n + s n + 1) ^ d +
          ((encProd encUnary encUnary (n, s n)).length + 1) ^ dg ≤
        (2 + 2 ^ dg) * ((n + s n + 1) ^ Dg + 1) := by
    have h1 : n ≤ (n + s n + 1) ^ Dg :=
      (by omega : n ≤ n + s n + 1).trans (Nat.le_self_pow (by omega : Dg ≠ 0) _)
    have h2 : (n + s n + 1) ^ d ≤ (n + s n + 1) ^ Dg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hlen : (encProd encUnary encUnary (n, s n)).length + 1 ≤ 2 * (n + s n + 1) := by enc_len
    have h3 : ((encProd encUnary encUnary (n, s n)).length + 1) ^ dg ≤
        2 ^ dg * (n + s n + 1) ^ Dg :=
      (Nat.pow_le_pow_left hlen dg).trans ((Nat.mul_pow ..).trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    simp only [encUnary_apply, List.length_replicate, Nat.add_mul, Nat.mul_add]
    omega
  exact ⟨Dg, (hgrO.comp ((ComputableInOWithOutput.of_eq fun _ => rfl).prod hsO)).mono
    (2 + 2 ^ dg) hstep hstep⟩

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
  let ER := encProd (encProd (encInstance ConfigIndex encConfigIndex) encNat) encBits
  have hprep_pt : ComputableInPolyTime
      (fun q : ConfigIndex × (ℕ × List Bool) => ((configInstance tm q.1, q.2.1), q.2.2))
      (encProd encConfigIndex (encProd encNat encBits)) ER := by
    open ComputableInPolyTime in
    exact (((configInstance_pt tm).comp (fst _ _)).prod
      ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _))
  obtain ⟨D0, hassoc⟩ := computableInO_configExp_comp k State (s := fun a => s (enc a).length)
    (Cf := 1) (Df := Df) hSO hprep_pt
    (fun w S _ => congrArg (fun idx : ConfigIndex => configBits k State idx.1.length idx.2)
      (configInstance_index tm (w, S)))
    (by simpa only [one_mul, configFamily_dim] using hP_O)
  have hr_pt : ComputableInPolyTime
      (fun y : (α × ℕ) × List Bool => (y.1.1, (y.1.2, y.2))) E EB := by polytime
  obtain ⟨dr, hrO⟩ := hr_pt.exists_computableInO_pow
  obtain ⟨cr, dr2, hcr⟩ := hr_pt.polyBounded_length.exists_le
  set Dp := max D0 (max dr (dr2 * D0))
  have hstep (y : (α × ℕ) × List Bool) :
      ((E y).length + 1) ^ dr + 2 ^ (D0 * s (enc y.1.1).length) *
          ((EB (y.1.1, (y.1.2, y.2))).length + 1) ^ D0 ≤
        (1 + (cr + 1) ^ D0) * (2 ^ (Dp * s (enc y.1.1).length) * ((E y).length + 1) ^ Dp + 1) := by
    have h1 := Nat.one_le_pow dr2 ((E y).length + 1) (Nat.succ_pos _)
    have hEB : (EB (y.1.1, (y.1.2, y.2))).length + 1 ≤ (cr + 1) * ((E y).length + 1) ^ dr2 := by
      have hy := hcr y
      linarith [Nat.mul_le_mul_left cr h1]
    have hpow : ((EB (y.1.1, (y.1.2, y.2))).length + 1) ^ D0 ≤
        (cr + 1) ^ D0 * ((E y).length + 1) ^ Dp :=
      (Nat.pow_le_pow_left hEB D0).trans ((Nat.mul_pow ..).trans_le (Nat.mul_le_mul_left _
        ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))))
    have h2 : 2 ^ (D0 * s (enc y.1.1).length) ≤ 2 ^ (Dp * s (enc y.1.1).length) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h3 : ((E y).length + 1) ^ dr ≤
        2 ^ (Dp * s (enc y.1.1).length) * ((E y).length + 1) ^ Dp :=
      (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_max_left _ _) (le_max_right _ _))).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    calc ((E y).length + 1) ^ dr + _
        ≤ 2 ^ (Dp * s (enc y.1.1).length) * ((E y).length + 1) ^ Dp +
            2 ^ (Dp * s (enc y.1.1).length) * ((cr + 1) ^ D0 * ((E y).length + 1) ^ Dp) :=
          Nat.add_le_add h3 (Nat.mul_le_mul h2 hpow)
      _ = (1 + (cr + 1) ^ D0) * (2 ^ (Dp * s (enc y.1.1).length) * ((E y).length + 1) ^ Dp) := by
          ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact ⟨Dp, (hassoc.comp hrO).mono (1 + (cr + 1) ^ D0) hstep hstep⟩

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
  have hdecS := htm.decidesInSpace hdec
  obtain ⟨d0, hs0⟩ := hs
  have hsO := computableInO_unary_of_bigO (B := fun n => n + s n) hs0 fun _ => Nat.le_add_left _ _
  obtain ⟨d1, hs1⟩ := computableInO_comp_length hs0
  obtain ⟨dS, hSO⟩ := computableInO_affine_unary c' hs1
  obtain ⟨C, hC⟩ : ∃ C : ℕ,
      C = ((48 * k + 16) * c' + stateBits State + (30 * k + 15) + 2) ^ 2 := ⟨_, rfl⟩
  have hV_pt := publicCoinVerify_pt (configFamily tm) (configFamily_isPolyTime tm)
  obtain ⟨Df, hP_O⟩ :=
    exists_computableInO_publicCoinProver (configFamily tm) (configFamily_isPolyTime tm)
  obtain ⟨Dg, hgO⟩ := cfgShape_bigO k State c' C hsO
  obtain ⟨Dv, hVO⟩ := computableInO_configPoly_comp tm hSO hV_pt
  obtain ⟨Dp, hPO⟩ := cfgProver_bigO tm hSO hP_O
  let g (n : ℕ) : GameShape :=
    let m := configBits k State n (c' * (s n + 1))
    publicCoinShape m m (C * (s n + Nat.log2 (n + 2) + 1) ^ 2)
  let V (x : α × List Bool) : Bool :=
    publicCoinVerify (configFamily tm) (configInstance tm (enc x.1, c' * (s (enc x.1).length + 1)))
      x.2
  let P (a : α) : ℕ → List Bool → List Bool :=
    publicCoinProver (configFamily tm) (configInstance tm (enc a, c' * (s (enc a).length + 1)))
  let ι (a : α) := (enc a, c' * (s (enc a).length + 1))
  have hK (a : α) : (configFamily tm).steps (configInstance tm (ι a)).index *
      ((configFamily tm).dim (configInstance tm (ι a)).index + 1) ≤
      C * (s (enc a).length + Nat.log2 ((enc a).length + 2) + 1) ^ 2 := by
    rw [configFamily_steps, configFamily_dim, configInstance_index, hC]
    exact roundBudget_ge k State c' (enc a).length (s (enc a).length)
  have hgs (a : α) : publicCoinShape ((configFamily tm).dim (configInstance tm (ι a)).index)
      ((configFamily tm).steps (configInstance tm (ι a)).index)
      (C * (s (enc a).length + Nat.log2 ((enc a).length + 2) + 1) ^ 2) = g (enc a).length := by
    dsimp only [g]
    rw [configFamily_dim, configFamily_steps, configInstance_index]
  have hiff (a : α) :
      (configInstance tm (ι a)).Holds (configFamily tm) ↔ a ∈ A :=
    (configInstance_holds_iff tm (hdecS.1 a).1).trans (hdecS.1 a).2.symm
  have hcomp : ∀ a ∈ A, evalNatWithProver (P a) (g (enc a).length) 0 []
      (fun t => (V (a, t)).toNat) = 2 ^ verifierBits (g (enc a).length) := fun a ha =>
    hgs a ▸ evalNatWithProver_publicCoin _ _ (hK a) ((hiff a).mpr ha)
  have hsound : ∀ a ∉ A, 4 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
      2 ^ verifierBits (g (enc a).length) := fun a ha =>
    hgs a ▸ publicCoinVerify_sound _ _ (hK a) (configFamily_rowSum tm _)
      fun h => ha ((hiff a).mp h)
  refine ⟨g, V, P, C, Dg, Dv, Dp,
    fun n => by
      rw [Nat.mul_assoc]
      exact publicCoinShape_map_fst _ _ _,
    hgO, hVO, hPO,
    fun a => hgs a ▸ length_publicCoinProver_le _ _ (hK a),
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩, hcomp, hsound⟩
  · have h1 := hcomp a ha
    have h2 := evalNatWithProver_le (P a) (g (enc a).length) 0 [] (fun t => (V (a, t)).toNat)
    omega
  · have h1 := hsound a ha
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
    fun n => by simp only [encUnary_apply, List.length_replicate, Nat.le_add_right]
  obtain ⟨g, V, P, C, Dg, Dv, Dp, hpat, hgO, hVO, hPO, hlen, hAM, hcomp, hsound⟩ :=
    exists_publicCoin_of_mem_DSPACE hA ⟨d, hsB⟩
  have _hsPB : PolyBounded (fun n => (encUnary n).length) s := by
    simpa only [encUnary_apply, List.length_replicate] using hs.polyBounded_length
  have hgPB : PolyBounded (fun n => (encUnary n).length) (fun n => (n + s n + 1) ^ Dg) := by
    have _hn : PolyBounded (fun n => (encUnary n).length) (fun n => n) := by
      simp only [encUnary_apply, List.length_replicate]
      exact PolyBounded.of_forall_le 1 1 fun n => by
        simp only [pow_one]
        omega
    growth_poly
  have _hsV : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => s (enc x.1).length) := by
    obtain ⟨cs, ds, hcs⟩ := hs.polyBounded_length.exists_le
    refine PolyBounded.of_forall_le cs ds fun x => ?_
    have hl := length_le_encProd_left enc encBits x
    have hcsx := hcs (enc x.1).length
    simp only [encUnary_apply, List.length_replicate] at hcsx
    exact hcsx.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
  have hVPB : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv) := by
    growth_poly
  exact ⟨g, V, P, C, Dp, hpat, hgO.computableInPolyTime hgPB hgPB,
    hVO.computableInPolyTime hVPB hVPB, hPO, hlen, hAM, hcomp, hsound⟩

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
