/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.WordRAM.NativeDegree
import CslibFrontier.Computability.WordRAM.Turing.Overhead
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Randomized word-RAM time gives probabilistic Turing-machine time

An original uniform simulation of a fixed randomized word-RAM program `p : WordRAM.Program B r`
at word size `width`, clocked for `steps` instructions. The resulting configuration can be
faulted, halted, or still running. The fair-coin multi-tape Turing implementation supplies
`Cslib.Probability.ComputesInTimeOn`, `IsPPTOn`, `Cslib.Crypto.Game.WithinUnboundedControlTime`,
and `Cslib.Crypto.Game.WithinUnboundedControlTimeUpTo` certificates with explicit polynomial
overhead:

`O(|encIn a| + Tw a + Te a + Ts a + Tp a + (steps a + 1) * ((|words a| + ...) * (w a + 1) +`
`prec a + 1) ^ max 3 d)`.

Two simulation regimes follow from this shared machine construction:

* **Exact dyadic fair-coin simulation (`prec = 0`).** Whenever every `ProbComp.unifFin n` range
  executed along `runRand` satisfies `IsDyadicDraw n` (`∃ k, n + 1 = 2 ^ k`, e.g. `rand(0)` and
  `rand(2 ^ k - 1)`), the fair-coin Turing simulator reproduces the exact output distribution of
  `WordRAM.runRand` with zero statistical error and `Tp = Sp = 0`.
* **General `unifFin` approximate fair-coin simulation.** For arbitrary `ProbComp.unifFin n`
  ranges, modular sampling at precision `prec a` incurs statistical distance at most
  `R a / 2 ^ prec a` across `R a` executed `rand` calls (`RandCallsBounded`), transferring concrete
  `Game.WithinUnboundedControlTimeUpTo` bounds and asymptotic
  `Game.IndistinguishableWithin`-to-`Negligible`
  game advantages (`negligible_game_advantage_of_withinTime_approx`) with an extra
  `2 * steps / 2 ^ n` error when `prec n = n` for single-sample games binding `adv n []` to fixed
  continuations (`hg1`, `hg2`).

## Main results

* `Cslib.WordRAM.runRandSim_computesInTimeOn_of_hasDegree`,
  `Cslib.WordRAM.runRandSim_computesInTimeOn_of_polyTime`: general `ComputesInTimeOn` simulation
  of `runRandSim` along any linear-degree `FiniteRandCfg` projection.
* `Cslib.WordRAM.computesInTimeOn_of_dyadic_of_hasDegree`,
  `Cslib.WordRAM.computesInTimeOn_of_dyadic_additive`,
  `Cslib.WordRAM.computesInTimeOn_of_dyadic_bits`,
  `Cslib.WordRAM.computesInTimeOn_of_dyadic_of_polyTime`: exact dyadic `ComputesInTimeOn`
  simulations, including `Basis.additive` (exponent `3`) and bit-list inputs with logarithmic
  word size.
* `Cslib.WordRAM.isPPTOn_of_dyadic_of_polyTime`,
  `Cslib.WordRAM.withinTime_of_dyadic`: uniform strict PPT and concrete
  `Game.WithinUnboundedControlTime`
  realizations in the exact dyadic regime.
* `Cslib.WordRAM.exists_sim_computesInTimeOn_and_closeTo_of_hasDegree`,
  `Cslib.WordRAM.exists_sim_computesInTimeOn_and_closeTo_bits`,
  `Cslib.WordRAM.exists_sim_isPPTOn_and_closeTo_of_polyTime`,
  `Cslib.WordRAM.exists_sim_withinTimeUpTo_and_advantage_le`,
  `Cslib.WordRAM.negligible_game_advantage_of_withinTime_approx`: approximate `ComputesInTimeOn`,
  `IsPPTOn`, `Game.WithinUnboundedControlTimeUpTo`, and single-sample game-advantage transfers for
  general
  `unifFin`.

## Background references

The deterministic polynomial-time Word-RAM-to-TM simulation [Cook and Reckhow][CookReckhow1973]
(Section 4, Theorem 2(a)) and single-draw fair-coin modular sampling distance
[Boneh and Shoup][BonehShoup2023] (v0.6, Section 3.11, Example 3.2, printed p. 86) serve as
background for this original randomized bridge:

* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973],
  Section 4, Theorem 2(a) (deterministic background).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  v0.6, Section 3.11, Example 3.2, printed p. 86.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Turing.MultiTapePTM Cslib.GenericRAM Cslib.Probability
open scoped ENNReal NNReal

section Helpers

variable {B : Basis} {r : ℕ} {α : Type} {encIn : α ↪ List Bool}

private theorem prep_inO_arith (r lenE Tw Te Ts Tp Lc Ls : ℕ) :
    Ts + (Tw + (Tp + (Ls + (lenE + ((lenE + r * lenE) + (lenE + (Te + (Lc + 1) ^ 3))))))) ≤
      (r + 16) * (lenE + Tw + Te + Ts + Tp + Lc ^ 3 + Ls + 1 + 1) := by
  have hcb : (Lc + 1) ^ 3 ≤ 8 * (Lc ^ 3 + 1) := by
    rcases Lc with _ | n
    · decide
    · have : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
      nlinarith
  have hexp : (r + 16) * (lenE + Tw + Te + Ts + Tp + Lc ^ 3 + Ls + 1 + 1) =
      r * lenE + 16 * (lenE + Tw + Te + Ts + Tp + Lc ^ 3 + Ls + 2) +
        r * (Tw + Te + Ts + Tp + Lc ^ 3 + Ls + 2) := by ring
  omega

private theorem prep_inO {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encIn encUnary Tp Sp) :
    let prep : α → LoopState B r :=
      fun a => ⟨steps a, width a, prec a, .running (initState B r (words a))⟩
    Turing.MultiTapeTM.ComputableInOWithOutput prep encIn (loopStateEnc B r)
      (fun a => (encIn a).length + Tw a + Te a + Ts a + Tp a +
        (encList encNat (words a)).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length + 1)
      (fun a => (encIn a).length + Sw a + Se a + Ss a + Sp a +
        (encList encNat (words a)).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length + 1) := by
  intro prep
  let memCert := initMemoryCertificate.comp
    (⟨Te, Se, hwords⟩ : NativeCertificate words encIn (encList encNat))
  let initCert := FiniteState.initConstCertificate (r := r) B.encoding
    (NativeCertificate.const 0) (NativeCertificate.const 0) memCert
  have hcfg0 : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun a => (FiniteRandCfg.running (initState B r (words a)) : FiniteRandCfg B r))
      encIn (FiniteRandCfg.encoding B r)
      (fun a => (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length +
        initCert.time a)
      (fun a => (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length +
        initCert.space a) :=
    (FiniteRandCfg.running_degree.inO_one.comp initCert.computes).mono 1
      (fun _ => by
        dsimp only [initState, Function.comp_apply]
        omega)
      (fun _ => by
        dsimp only [initState, Function.comp_apply]
        omega)
  have hall : Turing.MultiTapeTM.ComputableInOWithOutput prep encIn (loopStateEnc B r) _ _ :=
    loopStateEnc_mk_inO B r hsteps hwidth hprec hcfg0
  refine hall.mono (r + 16) (fun a => ?_) (fun a => ?_)
  · simp only [initCert, memCert, FiniteState.initConstCertificate, Basis.encoding,
      FiniteState.initCertificate_time, FiniteState.constRegsCertificate,
      NativeCertificate.const_time, NativeCertificate.comp_time, initMemoryCertificate_time,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact prep_inO_arith r (encIn a).length (Tw a) (Te a) (Ts a) (Tp a) _ _
  · simp only [initCert, memCert, FiniteState.initConstCertificate, Basis.encoding,
      FiniteState.initCertificate_space, FiniteState.constRegsCertificate,
      NativeCertificate.const_space, NativeCertificate.comp_space, initMemoryCertificate_space,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact prep_inO_arith r (encIn a).length (Sw a) (Se a) (Ss a) (Sp a) _ _

private theorem initCfg_boundedIn (p : Program B r) {w : ℕ} {words : List ℕ}
    (hfits : InputFits w words) :
    (FiniteRandCfg.running (initState B r words)).BoundedIn w (labelBound p.toGeneric)
      (words.length + 1) :=
  ⟨wordBounded_initState hfits, Nat.zero_le _, (length_entries_initState words).le⟩

private theorem length_encInitState_le (p : Program B r) {w : ℕ} {words : List ℕ}
    (hfits : InputFits w words) :
    (FiniteState.encoding (r := r) B.encoding (initState B r words)).length ≤
      randCfgBound r (labelBound p.toGeneric) w (words.length + 1) :=
  (FiniteRandCfg.length_state_le_running_encoding (initState B r words)).trans
    (FiniteRandCfg.length_encoding_le (initCfg_boundedIn p hfits))

private theorem poly_prep_and_sim_bound (p : Program B r) {words : List ℕ} {w : ℕ}
    (hfits : InputFits w words) (steps prec D : ℕ) (hD : 3 ≤ D) :
    let X := (words.length + steps + 1) * (w + 1) + prec + 1
    let L := loopBound r (labelBound p.toGeneric) w prec (words.length + 1) steps
    (encList encNat words).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r words)).length + 1 ≤
      (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 54) * (steps + 1) * X ^ D ∧
      (L + w + prec + 1) ^ D ≤
        (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) ^ D * X ^ D := by
  intro X L
  have hXpos : 1 ≤ X := by
    dsimp only [X]
    omega
  have henc : (encList encNat words).length ≤ 2 * X := by
    have := length_encList_le_of_inputFits hfits
    dsimp only [X]
    nlinarith
  have hcube : (encList encNat words).length ^ 3 ≤ 8 * X ^ D := by
    have h1 : (encList encNat words).length ^ 3 ≤ (2 * X) ^ 3 := Nat.pow_le_pow_left henc 3
    have h2 : X ^ 3 ≤ X ^ D := Nat.pow_le_pow_right hXpos hD
    nlinarith
  have hL : L ≤ (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 45) * X :=
    loopBound_le_mul p w steps prec
  have hinit : (FiniteState.encoding (r := r) B.encoding (initState B r words)).length ≤ L :=
    (length_encInitState_le p hfits).trans
      ((randCfgBound_mono (Nat.le_add_right _ _)).trans
        (randCfgBound_le_loopBound r (labelBound p.toGeneric) w prec (words.length + 1) steps))
  have hX1 : X ≤ X ^ D := Nat.le_self_pow (by omega) X
  have hXD : 1 ≤ X ^ D := Nat.one_le_pow D X hXpos
  refine ⟨?_, ?_⟩
  · have hsum : (encList encNat words).length ^ 3 +
        (FiniteState.encoding (r := r) B.encoding (initState B r words)).length + 1 ≤
        (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 54) * X ^ D := by nlinarith
    exact hsum.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos steps)))
  · have hwp : w + prec + 1 ≤ 2 * X := by
      dsimp only [X]
      nlinarith
    have hlin : L + w + prec + 1 ≤
        (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) * X := by nlinarith
    exact (Nat.pow_le_pow_left hlin D).trans_eq (mul_pow _ _ D)

private theorem polyBounded_width_of_computableInO {width Tw Sw : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hTw : PolyBounded (fun a => (encIn a).length) Tw) :
    PolyBounded (fun a => (encIn a).length) width := by
  obtain ⟨c, hc⟩ := hwidth.length_le_time
  refine ((PolyBounded.const c).mul (hTw.add (.const 1))).mono fun a => ?_
  simpa only [encUnary_apply, List.length_replicate] using hc a

private theorem polyBounded_words_of_computableInO {words : α → List ℕ} {Te Se : α → ℕ}
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hTe : PolyBounded (fun a => (encIn a).length) Te) :
    PolyBounded (fun a => (encIn a).length) (fun a => (words a).length) := by
  obtain ⟨c, hc⟩ := hwords.length_le_time
  refine ((PolyBounded.const c).mul (hTe.add (.const 1))).mono fun a => ?_
  exact (length_le_length_encList encNat (words a)).trans (hc a)

end Helpers

/-! ## Core clocked simulation of `runRandSim` -/

section Main

variable {B : Basis} {r : ℕ} {α γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}

private theorem randSim_time_arith
    {A lwords linit steps w prec D L Y K₀ K₁ Cp Cs ce : ℕ}
    (hD : 3 ≤ D) (hYpos : 1 ≤ Y)
    (hB1 : lwords ^ 3 + linit + 1 ≤ K₀ * (steps + 1) * Y ^ D)
    (hB2 : (L + w + prec + 1) ^ D ≤ K₁ * Y ^ D)
    (hL0 : L ≤ K₀ * Y) :
    2 * (2 * (Cp * (A + lwords ^ 3 + linit + 1 + 1)) +
        Cs * (steps + 1) * (L + w + prec + 1) ^ D + 4) + ce * (L + 1) + 4 ≤
      (4 * Cp * (K₀ + 2) + 2 * Cs * K₁ + ce * (K₀ + 1) + 12) * (A + (steps + 1) * Y ^ D) := by
  set S := (steps + 1) * Y ^ D
  have hYD : 1 ≤ Y ^ D := Nat.one_le_pow D Y hYpos
  have hSYD : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hL : L ≤ K₀ * S :=
    hL0.trans (Nat.mul_le_mul_left K₀
      ((Nat.le_self_pow (by omega) Y).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  have htsim : Cs * (steps + 1) * (L + w + prec + 1) ^ D ≤ Cs * K₁ * (A + S) :=
    ((Nat.mul_le_mul_left _ hB2).trans_eq (by ring)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left S A))
  have hB1' : lwords ^ 3 + linit + 1 ≤ K₀ * S := hB1.trans_eq (mul_assoc _ _ _)
  have htp : Cp * (A + lwords ^ 3 + linit + 1 + 1) ≤ Cp * (K₀ + 2) * (A + S) :=
    (Nat.mul_le_mul_left Cp (by nlinarith : _ ≤ (K₀ + 2) * (A + S))).trans_eq (by ring)
  have hce : ce * (L + 1) ≤ ce * (K₀ + 1) * (A + S) :=
    (Nat.mul_le_mul_left ce (by nlinarith : L + 1 ≤ (K₀ + 1) * (A + S))).trans_eq (by ring)
  nlinarith

private noncomputable def prepLoopState (B : Basis) (r : ℕ)
    (words : α → List ℕ) (width steps prec : α → ℕ)
    (p : Program B r) (hfits : ∀ a, InputFits (width a) (words a)) (a : α) :
    Subtype fun s : LoopState B r =>
      s.cfg.BoundedIn s.width (labelBound p.toGeneric) s.cfg.entryCount :=
  ⟨⟨steps a, width a, prec a, .running (initState B r (words a))⟩,
    (FiniteRandCfg.boundedIn_entryCount (initCfg_boundedIn p (hfits a))).1⟩

private theorem runRandSim_phase_compose
    {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D) {p : Program B r}
    (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e)
    {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ Cp Cs ce : ℕ, ComputesInTimeOn encIn encOut
      (fun a =>
        let prepT := (encIn a).length + Tw a + Te a + Ts a + Tp a +
          (encList encNat (words a)).length ^ 3 +
          (FiniteState.encoding (r := r) B.encoding (initState B r (words a))).length + 1
        let loopB := loopBound r (labelBound p.toGeneric) (width a) (prec a)
          ((FiniteRandCfg.running (initState B r (words a))).entryCount) (steps a)
        let fullB := loopBound r (labelBound p.toGeneric) (width a) (prec a)
          ((words a).length + 1) (steps a)
        2 * (2 * (Cp * (prepT + 1)) + Cs * (steps a + 1) * (loopB + width a + prec a + 1) ^ D + 4) +
          ce * (fullB + 1) + 4)
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (.running (initState B r (words a)))) := by
  let P : LoopState B r → Prop := fun s =>
    s.cfg.BoundedIn s.width (labelBound p.toGeneric) s.cfg.entryCount
  let encSub : Subtype P ↪ List Bool := (Function.Embedding.subtype P).trans (loopStateEnc B r)
  let prepSub := prepLoopState B r words width steps prec p hfits
  obtain ⟨Cp, hPrep, _⟩ := (prep_inO (B := B) (r := r) hwidth hwords hsteps hprec).of_enc_eq
    (encC := encSub) (g := prepSub) (fun _ => rfl)
  obtain ⟨Cs, hSim⟩ := runRandSim_computesInTimeOn (B := B) (r := r) hD he heD p hdet
  obtain ⟨ce, hExt⟩ := ComputableInDegree.one_one_iff.mp
    (extract_loop_degree (B := B) (r := r) (encOut := encOut) hext)
  have hmid := hSim.preprocess hPrep
  have hfull := (hmid.map hExt (tf' := fun a =>
      ce * (loopBound r (labelBound p.toGeneric) (width a) (prec a) ((words a).length + 1)
        (steps a) + 1)) (fun a s hs => by
      rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hs
      obtain ⟨cfg, hcfg, rfl⟩ := hs
      have hlen := length_loopStateEnc_le_add (prec := prec a) (Nat.zero_le _) le_rfl
        (runRandSim_boundedIn (initCfg_boundedIn p (hfits a)) hcfg)
      exact Nat.mul_le_mul_left ce (Nat.add_le_add_right hlen 1))).congr
    (program' := fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
      (.running (initState B r (words a)))) fun a => by
    simp [ProbComp.eval_map, prepSub, prepLoopState]
  exact ⟨Cp, Cs, ce, hfull⟩

private theorem runRandSim_computesInTimeOn_of_degree_aux
    {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D) {p : Program B r}
    (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e)
    {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ D))
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (.running (initState B r (words a)))) := by
  obtain ⟨Cp, Cs, ce, hcomp⟩ := runRandSim_phase_compose hD he heD hdet
    hwidth hwords hsteps hprec hfits hext
  let K₀ := 4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 54
  let K₁ := (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 47) ^ D
  refine ⟨4 * Cp * (K₀ + 2) + 2 * Cs * K₁ + ce * (K₀ + 1) + 12, hcomp.mono fun a => ?_⟩
  have hB := poly_prep_and_sim_bound p (hfits a) (steps a) (prec a) D hD
  have hL : loopBound r (labelBound p.toGeneric) (width a) (prec a) ((words a).length + 1)
      (steps a) ≤ K₀ * (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) :=
    (loopBound_le_mul p (width a) (steps a) (prec a)).trans
      (Nat.mul_le_mul_right _ (by
        dsimp only [K₀]
        omega))
  have hE : (FiniteRandCfg.running (initState B r (words a))).entryCount ≤ (words a).length + 1 :=
    (FiniteRandCfg.boundedIn_entryCount (initCfg_boundedIn p (hfits a))).2
  have hsimLe : Cs * (steps a + 1) * (loopBound r (labelBound p.toGeneric) (width a) (prec a)
        (FiniteRandCfg.running (initState B r (words a))).entryCount (steps a) +
          width a + prec a + 1) ^ D ≤
      Cs * (steps a + 1) * (loopBound r (labelBound p.toGeneric) (width a) (prec a)
        ((words a).length + 1) (steps a) + width a + prec a + 1) ^ D := by
    gcongr
    exact loopBound_mono hE
  have harith := randSim_time_arith (K₀ := K₀) (K₁ := K₁)
    (A := (encIn a).length + Tw a + Te a + Ts a + Tp a) (Cp := Cp) (Cs := Cs) (ce := ce)
    hD (by omega) hB.1 hB.2 hL
  dsimp only at hsimLe harith ⊢
  omega

/-- **Clocked fair-coin simulation of `runRandSim` under a basis primitive degree `d`.**
Computes `ext <$> runRandSim ...` on a fair-coin multi-tape Turing machine within time
`O(|encIn a| + Tw a + Te a + Ts a + Tp a + (steps a + 1) * ((|words a| + ...) * (w a + 1) +`
`prec a + 1) ^ max 3 d)`. -/
theorem runRandSim_computesInTimeOn_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ max 3 d))
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (.running (initState B r (words a)))) :=
  runRandSim_computesInTimeOn_of_degree_aux (le_max_left 3 d) le_rfl (by omega)
    (detStepFinite_degree_of_hasDegree N p hN) hwidth hwords hsteps hprec hfits hext

/-- Polynomial-degree simulation of `runRandSim` whenever every checked basis operation is
polynomial-time. -/
theorem runRandSim_computesInTimeOn_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ} {width steps prec Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ D ≥ 3, ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ D))
      (fun a => ext <$> runRandSim (width a) (prec a) p (steps a)
        (.running (initState B r (words a)))) := by
  obtain ⟨D, hD, hdet⟩ := detStepFinite_degree_of_polyTime hop p
  exact ⟨D, hD, runRandSim_computesInTimeOn_of_degree_aux hD (by omega) le_rfl hdet
    hwidth hwords hsteps hprec hfits hext⟩

end Main

/-! ## Exact dyadic fair-coin simulation -/

section Dyadic

variable {B : Basis} {r : ℕ} {α γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}

private theorem eval_dyadic_map_eq {w T : ℕ} {p : Program B r} {words : List ℕ}
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hdyadic : RandDyadicBounds w p (State.init words) T) :
    ProbComp.eval (ext <$> runRandSim w 0 p T (.running (initState B r words))) =
      ProbComp.eval (f <$> runRand w p T (.running (State.init words))) := by
  have h2 := eval_runRandSim_zero_eq_evalRand (B := B) (r := r) (w := w) (T := T)
    (p := p) (cfg := .running (initState B r words))
    (s := State.init words) (FiniteRandCfg.denote_running_initState words) hdyadic
  dsimp only [evalRand] at h2
  rw [ProbComp.eval_map, ProbComp.eval_map]
  have hm := congrArg (PMF.map f) h2
  rwa [PMF.map_comp, show f ∘ FiniteRandCfg.denote = ext from funext hden] at hm

private theorem bits_sim_time_le (C len rest : ℕ) :
    C * (len + ((len + 1) ^ 2 + ((len + 1) ^ 2 + rest))) ≤ 3 * C * ((len + 1) ^ 2 + rest) := by
  have : len ≤ (len + 1) ^ 2 := by nlinarith
  exact (Nat.mul_le_mul_left C
    (by omega : _ ≤ 3 * ((len + 1) ^ 2 + rest))).trans_eq (by ring)

private theorem computesInTimeOn_of_dyadic_of_degree_aux
    {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D) {p : Program B r}
    (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e)
    {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ D))
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) := by
  have hprec : Turing.MultiTapeTM.ComputableInOWithOutput (fun _ : α => (0 : ℕ)) encIn encUnary
      (fun a => (encIn a).length) (fun a => (encIn a).length) :=
    (ComputableInDegree.const (encIn := encIn) (encMid := encUnary) 0).inO_one
  obtain ⟨C, hcomp⟩ := runRandSim_computesInTimeOn_of_degree_aux hD he heD hdet
    hwidth hwords hsteps hprec hfits hext
  refine ⟨2 * C, (hcomp.congr fun a => eval_dyadic_map_eq hden (hdyadic a)).mono fun a => ?_⟩
  have hle : (encIn a).length + Tw a + Te a + Ts a + (encIn a).length +
      (steps a + 1) * (((words a).length + steps a + 1) * (width a + 1) + 0 + 1) ^ D ≤
      2 * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ D) := by
    simp only [Nat.add_zero]
    omega
  exact (Nat.mul_le_mul_left C hle).trans_eq (by ring)

/-- **Exact dyadic fair-coin simulation (`ComputesInTimeOn`).** When every `unifFin n` range
executed along `runRand` satisfies `IsDyadicDraw n` (`∃ k, n + 1 = 2 ^ k`), setting `prec = 0`
realizes `f <$> runRand ...` identically on a fair-coin Turing machine. -/
theorem computesInTimeOn_of_dyadic_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ max 3 d))
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) :=
  computesInTimeOn_of_dyadic_of_degree_aux (le_max_left 3 d) le_rfl (by omega)
    (detStepFinite_degree_of_hasDegree N p hN) hwidth hwords hsteps hfits hdyadic hden hext

/-- **Additive randomized word RAM, with exponent `3`.** -/
theorem computesInTimeOn_of_dyadic_additive
    {p : Program .additive r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg .additive r → γ}
    (hden : ∀ cfg : FiniteRandCfg .additive r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding .additive r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ 3))
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) :=
  computesInTimeOn_of_dyadic_of_hasDegree Basis.additive.quadraticPrimitives_hasDegree
    hwidth hwords hsteps hfits hdyadic hden hext

/-- **Bit-list input with logarithmic word size.** On a bit string `l : List Bool` fed as words
`l.map Bool.toNat` at word size `k * (Nat.size l.length + 1)` (`k ≥ 1`), both input word
conversion and word-size computation are quadratic in `|l|`, giving total step count
`O((|l| + 1)^2 + Ts l + (steps l + 1) * ((|l| + steps l + 1) * (k * (|l|.size + 1) + 1) + 1)^d')`
where `d' = max 3 d`. -/
theorem computesInTimeOn_of_dyadic_bits
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {k : ℕ} (hk : 1 ≤ k) {steps Ts Ss : List Bool → ℕ}
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encBits encNat Ts Ss)
    (hdyadic : ∀ l : List Bool, RandDyadicBounds (k * (Nat.size l.length + 1)) p
      (State.init (l.map Bool.toNat)) (steps l))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ C : ℕ, ComputesInTimeOn encBits encOut
      (fun l => C * ((l.length + 1) ^ 2 + Ts l + (steps l + 1) *
        ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + 1) ^ max 3 d))
      (fun l => f <$> runRand (k * (Nat.size l.length + 1)) p (steps l)
        (.running (State.init (l.map Bool.toNat)))) := by
  obtain ⟨C, hcomp⟩ := computesInTimeOn_of_dyadic_of_hasDegree hN
    (logWidthBound_degree k).inO bitsToNats_degree.inO hsteps
    (fun l => inputFits_map_toNat hk l) hdyadic hden hext
  refine ⟨3 * C, hcomp.mono fun l => ?_⟩
  simp only [encBits_apply, List.length_map, add_assoc]
  exact bits_sim_time_le C l.length _

/-- General polynomial-time basis instantiation for exact dyadic `ComputesInTimeOn`. -/
theorem computesInTimeOn_of_dyadic_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ D ≥ 3, ∃ C : ℕ, ComputesInTimeOn encIn encOut
      (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1) + 1) ^ D))
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) := by
  obtain ⟨D, hD, hdet⟩ := detStepFinite_degree_of_polyTime hop p
  exact ⟨D, hD, computesInTimeOn_of_dyadic_of_degree_aux hD (by omega) le_rfl hdet
    hwidth hwords hsteps hfits hdyadic hden hext⟩

/-- Uniform strict `IsPPTOn` for exact dyadic randomized word-RAM programs when `steps` and
schedule bounds `Tw`, `Te`, `Ts` are polynomially bounded in `|encIn a|` (unary `width` and framed
`words` lengths follow automatically via `ComputableInOWithOutput.length_le_time`). -/
theorem isPPTOn_of_dyadic_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ} {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hTw : PolyBounded (fun a => (encIn a).length) Tw)
    (hTe : PolyBounded (fun a => (encIn a).length) Te)
    (hTs : PolyBounded (fun a => (encIn a).length) Ts)
    (hsB : PolyBounded (fun a => (encIn a).length) steps)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    IsPPTOn encIn encOut
      (fun a => f <$> runRand (width a) p (steps a) (.running (State.init (words a)))) := by
  have hwB := polyBounded_width_of_computableInO hwidth hTw
  have hwordsB := polyBounded_words_of_computableInO hwords hTe
  obtain ⟨D, _, C, hcomp⟩ := computesInTimeOn_of_dyadic_of_polyTime hop hwidth hwords hsteps
    hfits hdyadic hden hext
  exact hcomp.isPPTOn (by growth_poly)

/-- Exact dyadic `Game.WithinUnboundedControlTime` realization on empty auxiliary input `[]`. -/
theorem withinTime_of_dyadic
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : ℕ × List Bool → List ℕ}
    {width steps Tw Sw Te Se Ts Ss : ℕ × List Bool → ℕ}
    (hwidth :
      Turing.MultiTapeTM.ComputableInOWithOutput width (encProd encUnary encBits) encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words (encProd encUnary encBits)
      (encList encNat) Te Se)
    (hsteps :
      Turing.MultiTapeTM.ComputableInOWithOutput steps (encProd encUnary encBits) encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hdyadic : ∀ a, RandDyadicBounds (width a) p (State.init (words a)) (steps a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1)
    (Bnd : ℕ → ℕ → ℕ)
    (hBnd : ∀ n (aux : List Bool),
      (encProd encUnary encBits (n, aux)).length + Tw (n, aux) + Te (n, aux) + Ts (n, aux) +
        (steps (n, aux) + 1) *
          (((words (n, aux)).length + steps (n, aux) + 1) * (width (n, aux) + 1) + 1) ^ max 3 d ≤
        Bnd n aux.length) :
    ∃ C : ℕ, ∀ n, Crypto.Game.WithinUnboundedControlTime encOut n (C * Bnd n 0)
      (fun n aux => f <$> runRand (width (n, aux)) p (steps (n, aux))
        (.running (State.init (words (n, aux))))) := by
  obtain ⟨C, hcomp⟩ := computesInTimeOn_of_dyadic_of_hasDegree hN hwidth hwords hsteps hfits
    hdyadic hden hext
  refine ⟨C, fun n => Crypto.Game.withinUnboundedControlTime_iff.mpr
    ⟨fun k m => C * Bnd k m, le_rfl, hcomp.mono fun a => Nat.mul_le_mul_left C (hBnd a.1 a.2)⟩⟩

end Dyadic

/-! ## General approximate fair-coin simulation for arbitrary `unifFin` -/

section Approx

variable {B : Basis} {r : ℕ} {α γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}

private theorem closeTo_eval_runRandSim_map {p : Program B r} {w prec T R : ℕ}
    {words : List ℕ} (hcalls : RandCallsBounded w p (State.init words) T R)
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg) :
    CloseTo
      (ProbComp.eval (f <$> runRand w p T (.running (State.init words))))
      (ProbComp.eval (ext <$> runRandSim w prec p T (.running (initState B r words))))
      ((R : ℝ≥0∞) / 2 ^ prec) := by
  have hc := (closeTo_evalRand_runRandSim (B := B) (r := r) (w := w) (prec := prec) (T := T)
    (R := R) (p := p) (cfg := .running (initState B r words)) (s := State.init words)
    (FiniteRandCfg.denote_running_initState words) hcalls).map f
  dsimp only [evalRand] at hc
  rw [PMF.map_comp] at hc
  rw [ProbComp.eval_map, ProbComp.eval_map]
  have hf : f ∘ FiniteRandCfg.denote = ext := funext hden
  rwa [hf] at hc

/-- **General `unifFin` approximate fair-coin simulation (`ComputesInTimeOn` + `CloseTo`).**
Exhibits a fair-coin Turing-computable sampler `sim` realizing `f <$> runRand ...` within
statistical distance `R a / 2 ^ prec a`, under call bound `RandCallsBounded`. -/
theorem exists_sim_computesInTimeOn_and_closeTo_of_hasDegree
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : α → List ℕ}
    {width steps prec R Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encIn encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ (sim : α → ProbComp γ) (C : ℕ),
      ComputesInTimeOn encIn encOut
        (fun a => C * ((encIn a).length + Tw a + Te a + Ts a + Tp a + (steps a + 1) *
          (((words a).length + steps a + 1) * (width a + 1) + prec a + 1) ^ max 3 d))
        sim ∧
      ∀ a, CloseTo
        (ProbComp.eval (f <$> runRand (width a) p (steps a) (.running (State.init (words a)))))
        (ProbComp.eval (sim a)) ((R a : ℝ≥0∞) / 2 ^ prec a) := by
  let sim : α → ProbComp γ := fun a =>
    ext <$> runRandSim (width a) (prec a) p (steps a) (.running (initState B r (words a)))
  obtain ⟨C, hcomp⟩ := runRandSim_computesInTimeOn_of_hasDegree hN hwidth hwords hsteps hprec hfits
    hext
  exact ⟨sim, C, hcomp, fun a => closeTo_eval_runRandSim_map (hcalls a) hden⟩

private theorem advantage_bind_le_of_closeTo_div_two_pow {β : Type}
    {p q : ProbComp β} {R prec : ℕ}
    (hcl : CloseTo (ProbComp.eval p) (ProbComp.eval q) ((R : ℝ≥0∞) / 2 ^ prec))
    (ctx : β → Crypto.Game) :
    Crypto.Game.advantage ((ProbComp.eval p).bind ctx) ((ProbComp.eval q).bind ctx) ≤
      (R : ℝ≥0) / 2 ^ prec := by
  have hcast : ((R : ℝ≥0∞) / 2 ^ prec) = (((R : ℝ≥0) / 2 ^ prec : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  exact Crypto.Game.advantage_bind_le_of_closeTo (hcast ▸ hcl) ctx

/-- Bit-list + logarithmic word-size approximate simulation for general `unifFin`. -/
theorem exists_sim_computesInTimeOn_and_closeTo_bits
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {k : ℕ} (hk : 1 ≤ k) {steps prec R Ts Ss Tp Sp : List Bool → ℕ}
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encBits encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encBits encUnary Tp Sp)
    (hcalls : ∀ l : List Bool, RandCallsBounded (k * (Nat.size l.length + 1)) p
      (State.init (l.map Bool.toNat)) (steps l) (R l))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ (sim : List Bool → ProbComp γ) (C : ℕ),
      ComputesInTimeOn encBits encOut
        (fun l => C * ((l.length + 1) ^ 2 + Ts l + Tp l + (steps l + 1) *
          ((l.length + steps l + 1) * (k * (Nat.size l.length + 1) + 1) + prec l + 1) ^ max 3 d))
        sim ∧
      ∀ l : List Bool, CloseTo
        (ProbComp.eval (f <$> runRand (k * (Nat.size l.length + 1)) p (steps l)
          (.running (State.init (l.map Bool.toNat)))))
        (ProbComp.eval (sim l)) ((R l : ℝ≥0∞) / 2 ^ prec l) := by
  obtain ⟨sim, C, hcomp, hclose⟩ := exists_sim_computesInTimeOn_and_closeTo_of_hasDegree hN
    (logWidthBound_degree k).inO bitsToNats_degree.inO hsteps hprec
    (fun l => inputFits_map_toNat hk l) hcalls hden hext
  refine ⟨sim, 3 * C, hcomp.mono fun l => ?_, hclose⟩
  simp only [encBits_apply, List.length_map, add_assoc]
  exact bits_sim_time_le C l.length _

/-- General polynomial-time basis instantiation yielding an `IsPPTOn` approximate sampler
within `R a / 2 ^ prec a` statistical distance (unary `width`/`prec` and framed `words`
bounds follow automatically via `ComputableInOWithOutput.length_le_time`). -/
theorem exists_sim_isPPTOn_and_closeTo_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    {p : Program B r} {words : α → List ℕ}
    {width steps prec R Tw Sw Te Se Ts Ss Tp Sp : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words encIn (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (hprec : Turing.MultiTapeTM.ComputableInOWithOutput prec encIn encUnary Tp Sp)
    (hTw : PolyBounded (fun a => (encIn a).length) Tw)
    (hTe : PolyBounded (fun a => (encIn a).length) Te)
    (hTs : PolyBounded (fun a => (encIn a).length) Ts)
    (hTp : PolyBounded (fun a => (encIn a).length) Tp)
    (hsB : PolyBounded (fun a => (encIn a).length) steps)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ∃ sim : α → ProbComp γ,
      IsPPTOn encIn encOut sim ∧
      ∀ a, CloseTo
        (ProbComp.eval (f <$> runRand (width a) p (steps a) (.running (State.init (words a)))))
        (ProbComp.eval (sim a)) ((R a : ℝ≥0∞) / 2 ^ prec a) := by
  have hwB := polyBounded_width_of_computableInO hwidth hTw
  have hwordsB := polyBounded_words_of_computableInO hwords hTe
  have hpB := polyBounded_width_of_computableInO hprec hTp
  let sim : α → ProbComp γ := fun a =>
    ext <$> runRandSim (width a) (prec a) p (steps a) (.running (initState B r (words a)))
  obtain ⟨D, _, C, hcomp⟩ := runRandSim_computesInTimeOn_of_polyTime hop hwidth hwords hsteps hprec
    hfits hext
  exact ⟨sim, hcomp.isPPTOn (by growth_poly), fun a => closeTo_eval_runRandSim_map (hcalls a) hden⟩

/-- Concrete `Game.WithinUnboundedControlTimeUpTo` + `Game.advantage` transfer for approximate
`unifFin` simulation on `(n, aux)`. -/
theorem exists_sim_withinTimeUpTo_and_advantage_le
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {words : ℕ × List Bool → List ℕ}
    {width steps prec R Tw Sw Te Se Ts Ss Tp Sp : ℕ × List Bool → ℕ}
    (hwidth :
      Turing.MultiTapeTM.ComputableInOWithOutput width (encProd encUnary encBits) encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words (encProd encUnary encBits)
      (encList encNat) Te Se)
    (hsteps :
      Turing.MultiTapeTM.ComputableInOWithOutput steps (encProd encUnary encBits) encNat Ts Ss)
    (hprec :
      Turing.MultiTapeTM.ComputableInOWithOutput prec (encProd encUnary encBits) encUnary Tp Sp)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hcalls : ∀ a, RandCallsBounded (width a) p (State.init (words a)) (steps a) (R a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1)
    (auxLen : ℕ → ℕ) (Bnd : ℕ → ℕ → ℕ) (hMono : ∀ n, Monotone (Bnd n))
    (hBnd : ∀ n (aux : List Bool),
      (encProd encUnary encBits (n, aux)).length + Tw (n, aux) + Te (n, aux) + Ts (n, aux) +
        Tp (n, aux) + (steps (n, aux) + 1) *
          (((words (n, aux)).length + steps (n, aux) + 1) * (width (n, aux) + 1) +
            prec (n, aux) + 1) ^ max 3 d ≤ Bnd n aux.length) :
    ∃ (sim : ℕ → List Bool → ProbComp γ) (C : ℕ),
      (∀ n, Crypto.Game.WithinUnboundedControlTimeUpTo encOut auxLen n
        (C * Bnd n (auxLen n)) sim) ∧
      ∀ n aux (ctx : γ → Crypto.Game),
        Crypto.Game.advantage
          ((ProbComp.eval (f <$> runRand (width (n, aux)) p (steps (n, aux))
            (.running (State.init (words (n, aux)))))).bind ctx)
          ((ProbComp.eval (sim n aux)).bind ctx) ≤
          (R (n, aux) : ℝ≥0) / 2 ^ prec (n, aux) := by
  obtain ⟨sim, C, hcomp, hclose⟩ := exists_sim_computesInTimeOn_and_closeTo_of_hasDegree
    hN hwidth hwords hsteps hprec hfits hcalls hden hext
  refine ⟨fun n aux => sim (n, aux), C, fun n => ⟨fun k m => C * Bnd k m,
    fun m hm => Nat.mul_le_mul_left C (hMono n hm),
    hcomp.mono fun a => Nat.mul_le_mul_left C (hBnd a.1 a.2)⟩,
    fun n aux ctx => advantage_bind_le_of_closeTo_div_two_pow (hclose (n, aux)) ctx⟩

/-- **Asymptotic game-security transfer for single-sample games from `Game.IndistinguishableWithin`
on fair-coin machines to arbitrary randomized word-RAM programs.** Applies to pairs of games
`(game1, game2)` that each take a single sample from `adv n []` and bind it to fixed continuations
`ctx1 n` and `ctx2 n` (`hg1`, `hg2`). At precision `prec (n, aux) = n` using `steps` as the
instruction-call bound, any `WithinUnboundedControlTime`-secure `(game1, game2)` pair retains
negligible advantage against the fixed uniform word-RAM program `p`. -/
theorem negligible_game_advantage_of_withinTime_approx
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {game1 game2 : (ℕ → List Bool → ProbComp γ) → ℕ → Crypto.Game}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Crypto.Game.IndistinguishableWithin game1 game2
      (Crypto.Game.WithinUnboundedControlTime encOut) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Crypto.Negligible (fun n => ε n (T n)))
    (ctx1 ctx2 : ℕ → γ → Crypto.Game)
    (hg1 : ∀ adv n, game1 adv n = (ProbComp.eval (adv n [])).bind (ctx1 n))
    (hg2 : ∀ adv n, game2 adv n = (ProbComp.eval (adv n [])).bind (ctx2 n))
    {p : Program B r} {words : ℕ × List Bool → List ℕ}
    {width steps Tw Sw Te Se Ts Ss : ℕ × List Bool → ℕ}
    (hwidth :
      Turing.MultiTapeTM.ComputableInOWithOutput width (encProd encUnary encBits) encUnary Tw Sw)
    (hwords : Turing.MultiTapeTM.ComputableInOWithOutput words (encProd encUnary encBits)
      (encList encNat) Te Se)
    (hsteps :
      Turing.MultiTapeTM.ComputableInOWithOutput steps (encProd encUnary encBits) encNat Ts Ss)
    (hfits : ∀ a, InputFits (width a) (words a))
    {f : RandCfg r → γ} {ext : FiniteRandCfg B r → γ}
    (hden : ∀ cfg : FiniteRandCfg B r, f cfg.denote = ext cfg)
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1)
    (Bnd : ℕ → ℕ → ℕ)
    (hBnd : ∀ n (aux : List Bool),
      (encProd encUnary encBits (n, aux)).length + Tw (n, aux) + Te (n, aux) + Ts (n, aux) +
        (encProd encUnary encBits (n, aux)).length + (steps (n, aux) + 1) *
          (((words (n, aux)).length + steps (n, aux) + 1) * (width (n, aux) + 1) + n + 1) ^
            max 3 d ≤ Bnd n aux.length)
    (hBndPoly : PolynomiallyBounded (fun n => Bnd n 0)) :
    let raw : ℕ → List Bool → ProbComp γ := fun n aux =>
      f <$> runRand (width (n, aux)) p (steps (n, aux)) (.running (State.init (words (n, aux))))
    Crypto.Negligible (fun n => Crypto.Game.advantage (game1 raw n) (game2 raw n)) := by
  intro raw
  have hprec : Turing.MultiTapeTM.ComputableInOWithOutput (fun a : ℕ × List Bool => a.1)
      (encProd encUnary encBits) encUnary
      (fun a => (encProd encUnary encBits a).length)
      (fun a => (encProd encUnary encBits a).length) :=
    (ComputableInDegree.fst encUnary encBits).inO_one
  obtain ⟨sim0, C, hcomp, hclose⟩ := exists_sim_computesInTimeOn_and_closeTo_of_hasDegree hN
    hwidth hwords hsteps hprec hfits
    (fun a => runRand_isQueryBounded_steps (width a) (steps a) p (State.init (words a)))
    hden hext
  let sim : ℕ → List Bool → ProbComp γ := fun n aux => sim0 (n, aux)
  have hWithin : ∀ n, Crypto.Game.WithinUnboundedControlTime encOut n (C * Bnd n 0) sim := fun n =>
    Crypto.Game.withinUnboundedControlTime_iff.mpr ⟨fun k m => C * Bnd k m, le_rfl,
      hcomp.mono fun a => Nat.mul_le_mul_left C (hBnd a.1 a.2)⟩
  have hStepsPoly : PolynomiallyBounded (fun n => steps (n, [])) :=
    hBndPoly.mono (Filter.Eventually.of_forall fun n => by
      have hpos : 1 ≤ (((words (n, [])).length + steps (n, []) + 1) *
          (width (n, []) + 1) + n + 1) ^ max 3 d :=
        Nat.one_le_pow _ _ (by omega)
      have hmul : steps (n, []) ≤ (steps (n, []) + 1) *
          (((words (n, [])).length + steps (n, []) + 1) * (width (n, []) + 1) + n + 1) ^
            max 3 d := by nlinarith
      have hle : (steps (n, []) + 1) *
          (((words (n, [])).length + steps (n, []) + 1) * (width (n, []) + 1) + n + 1) ^
            max 3 d ≤ Bnd n 0 := by
        simpa only [List.length_nil] using (Nat.le_add_left _ _).trans (hBnd n [])
      exact hmul.trans hle)
  have hSimNeg : Crypto.Negligible (fun n => ε n (C * Bnd n 0)) :=
    hneg (fun n => C * Bnd n 0) ((PolynomiallyBounded.const C).mul hBndPoly)
  negligible using fun n =>
    show _ ≤ ε n (C * Bnd n 0) + 2 * ((steps (n, []) : ℝ≥0) / 2 ^ n) by
      have hadv (ctx : γ → Crypto.Game) :
          Crypto.Game.advantage ((ProbComp.eval (raw n [])).bind ctx)
            ((ProbComp.eval (sim n [])).bind ctx) ≤ (steps (n, []) : ℝ≥0) / 2 ^ n :=
        advantage_bind_le_of_closeTo_div_two_pow (hclose (n, [])) ctx
      game_trans using [(hg1 raw n).symm ▸ (hg1 sim n).symm ▸ hadv (ctx1 n),
        hsec n (C * Bnd n 0) sim (hWithin n),
        (hg2 raw n).symm ▸ (hg2 sim n).symm ▸ hadv (ctx2 n)]

end Approx

end Cslib.WordRAM
