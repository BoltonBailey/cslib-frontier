/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Rational.Runtime.HermiteCramer
public import CslibFrontier.Computability.PolyTime.CommonCountingAccum.GroupJetSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Streaming group-sum and outer Taylor-jet accumulators with Cramer recovery

Proposition 3.4 (§3.3–3.5, pp. 22–26), Proposition 5.3 (§5.3–5.4, pp. 37–38), and Appendix B.2–B.3
(pp. 48–50) of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] evaluate
`H_t(z) = H(t + z) mod z^J` over `ℚ[V]/(V^ℓ)[z]/(z^J)` in streaming stages over fixed-denominator
`J × ℓ` integer arrays (`JetRows`), followed by confluent Hermite Cramer recovery.

This umbrella module re-exports the `JetRows ↔ JetTable` bridge and Cauchy products
(`CommonCountingAccum.JetBridge`) and the streaming `2 ^ d` group-sum stage
(`CommonCountingAccum.GroupJetSum`), and develops Stage 4 (`streamOuterJetAccum`) and confluent
Hermite Cramer recovery (`recoverOuterJetSumModPowTwo`).

`toJetTable`, `ofJetTable`, `taylorOuterVJet`, `groupSumBody`, `streamGroupJetSumPrefix`,
`combineOuterRound`, `outerAccumBody`, and `streamOuterJetAccumPrefix` provide unencoded algebraic
and prefix-fold specifications (`JetRows ↔ JetTable J ℓ ℤ`, `R[T][V] →+* JetTable J ℓ R`), whereas
`extractCoordNodeJets`, `extractAllCoordNodeJets`, `prodJet`, `weightedProdJet`, and
`recoverOuterJetSumModPowTwo` carry plain `ComputableInPolyTime` (`@[fun_prop]`) certificates, and
`streamGroupJetSum` / `streamOuterJetAccum` carry uniform `NativeCertificate`,
`ComputableInOWithOutput`, and
plain `ComputableInPolySpace` bounds (never claiming whole-loop `PolyTime`). Out-of-range entry and
node lookups return `0` and `[]`; `ofJetTable` returns `[]` for `J = 0` and `List.replicate J []`
for `ℓ = 0`; `prodJet` returns `constJet J ℓ 1` on `[]`; `weightedProdJet` returns `zeroJet J ℓ`
when `w = 0`; clearing theorems hold in any `CommRing K`; and Cramer recovery requires `Ω ≠ 0` and
`nodes.Nodup`, returning `0` via `Int.ediv` when `Ω = 0`, `ℓ = 0`, or `detRows = 0`.

## Main definitions

* `Cslib.CommonCountingAccum.combineOuterRound`, `Cslib.CommonCountingAccum.outerAccumBody`,
  `Cslib.CommonCountingAccum.streamOuterJetAccumPrefix`,
  `Cslib.CommonCountingAccum.streamOuterJetAccum`,
  `Cslib.CommonCountingAccum.outerJetAccumCertificate`: streaming `T_rounds` outer round
  accumulator (`IndexFold`) and uniform `NativeCertificate`.
* `Cslib.CommonCountingAccum.recoverOuterJetSumModPowTwo`: multi-coordinate Hermite Cramer count
  recovery `Cslib.ForMathlib.Int.modPowTwo (∑_{u < ℓ} H_u(0)) ℓ` across `Q` evaluation nodes.

## Main results

* `Cslib.CommonCountingAccum.cast_streamOuterJetAccum_cleared`,
  `Cslib.CommonCountingAccum.cast_streamOuterJetAccum_taylorOuterVJet`,
  `Cslib.CommonCountingAccum.length_encJetRows_streamOuterJetAccumPrefix_le`,
  `Cslib.CommonCountingAccum.computableInO_outerJetAccumCertificate`,
  `Cslib.CommonCountingAccum.computableInPolySpace_streamOuterJetAccum`: Stage-4 outer accumulation.
* `Cslib.CommonCountingAccum.hermiteRecoverZero_extractCoordNodeJets_eq`,
  `Cslib.CommonCountingAccum.recoverOuterJetSumModPowTwo_eq`,
  `Cslib.CommonCountingAccum.recoverOuterJetSumModPowTwo_streamOuterJetAccum_eq`,
  `Cslib.CommonCountingAccum.computableInPolyTime_recoverOuterJetSumModPowTwo`: Cramer recovery.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §3.3–3.5, §5.3–5.4, B.2–B.3
-/

public section

namespace Cslib.CommonCountingAccum

open Cslib.BitString Cslib.GenericRAM Turing.MultiTapeTM
open Cslib.ForMathlib.Int (modPowTwo modPowTwo_eq_of_dvd_sub)

-- Local performance shortcut: bypass repeated `Module ℚ≥0`/`Module ℚ` instance searches.
private local instance (priority := 10000) {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B] :
    AddMonoidHomClass (A →+* B) A B := RingHomClass.toAddMonoidHomClass

-- Local performance shortcut: resolve `Fin` bounds directly without `Std.Rcc.mem_iff` scans.
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact Fin.isLt _)

/-! ### 1. Cross-group `r`-fold product and outer round accumulator (`streamOuterJetAccum`) -/

section OuterJetAccum

variable {ι α : Type} {encIn : ι ↪ List Bool} {encCtx : α ↪ List Bool}

/-- Add `weightedProdJet J ℓ wy.1 wy.2` into `acc` (`ℤ × List JetRows` round payload combiner). -/
@[expose] def combineOuterRound (J ℓ : ℕ) (acc : JetRows) (wy : ℤ × List JetRows) : JetRows :=
  addJet J ℓ acc (weightedProdJet J ℓ wy.1 wy.2)

section Spec
variable (evalRound : α × ℕ → ℤ × List JetRows)

/-- Single-round body for `streamOuterJetAccum` (eq. (3.13) and Appendix B.2, p. 49). -/
@[expose] def outerAccumBody (p : ℕ × (((ℕ × ℕ) × α) × JetRows)) : ((ℕ × ℕ) × α) × JetRows :=
  let (idx, (((J, ℓ), ctx), acc)) := p
  (((J, ℓ), ctx), combineOuterRound J ℓ acc (evalRound (ctx, idx)))

/-- Live `(J × ℓ)` jet accumulator after the first `j` outer rounds (`T_j(z, V)`). -/
@[expose] def streamOuterJetAccumPrefix (J ℓ j : ℕ) (ctx : α) : JetRows :=
  let (_, (_, acc)) := IndexFold.run (outerAccumBody evalRound) j (((J, ℓ), ctx), zeroJet J ℓ)
  acc

/-- Streaming outer round accumulator over `T_rounds` binary-indexed steps via `IndexFold.run`
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Proposition 3.4 eq. (3.13)
and Appendix B.2, pp. 49–50). -/
@[expose] def streamOuterJetAccum (J ℓ T_rounds : ℕ) (ctx : α) : JetRows :=
  streamOuterJetAccumPrefix evalRound J ℓ T_rounds ctx

private theorem streamOuterJetAccumRunPrefix_snd_foldl (J ℓ j : ℕ) (ctx : α) :
    (IndexFold.run (outerAccumBody evalRound) j (((J, ℓ), ctx), zeroJet J ℓ)).2 =
      (((J, ℓ), ctx), rangeAddJet J ℓ j fun idx =>
        weightedProdJet J ℓ (evalRound (ctx, idx)).1 (evalRound (ctx, idx)).2) :=
  (IndexFold.run_accumulator (outerAccumBody evalRound) j _).trans
    (List.foldl_keep_fst (fun (par : (ℕ × ℕ) × α) acc idx =>
      combineOuterRound par.1.1 par.1.2 acc (evalRound (par.2, idx)))
      ((J, ℓ), ctx) (List.range j) (zeroJet J ℓ))

theorem streamOuterJetAccumPrefix_eq_foldl (J ℓ j : ℕ) (ctx : α) :
    streamOuterJetAccumPrefix evalRound J ℓ j ctx =
      (List.range j).foldl
        (fun acc idx =>
          addJet J ℓ acc (weightedProdJet J ℓ (evalRound (ctx, idx)).1 (evalRound (ctx, idx)).2))
        (zeroJet J ℓ) :=
  congrArg Prod.snd (streamOuterJetAccumRunPrefix_snd_foldl evalRound J ℓ j ctx)

@[simp] theorem streamOuterJetAccum_zero (J ℓ : ℕ) (ctx : α) :
    streamOuterJetAccum evalRound J ℓ 0 ctx = zeroJet J ℓ := rfl

theorem toJetTable_streamOuterJetAccumPrefix (J ℓ j : ℕ) (ctx : α) :
    toJetTable J ℓ (streamOuterJetAccumPrefix evalRound J ℓ j ctx) =
      ∑ idx ∈ Finset.range j,
        (evalRound (ctx, idx)).1 • ((evalRound (ctx, idx)).2.map (toJetTable J ℓ)).prod := by
  rw [streamOuterJetAccumPrefix_eq_foldl]; exact (toJetTable_rangeAddJet J ℓ j _).trans
    (Finset.sum_congr rfl fun idx _ => toJetTable_weightedProdJet J ℓ _ _)

theorem toJetTable_streamOuterJetAccum (J ℓ T_rounds : ℕ) (ctx : α) :
    toJetTable J ℓ (streamOuterJetAccum evalRound J ℓ T_rounds ctx) =
      ∑ idx ∈ Finset.range T_rounds,
        (evalRound (ctx, idx)).1 • ((evalRound (ctx, idx)).2.map (toJetTable J ℓ)).prod :=
  toJetTable_streamOuterJetAccumPrefix evalRound J ℓ T_rounds ctx

theorem isTableShape_streamOuterJetAccumPrefix (J ℓ j : ℕ) (ctx : α) :
    IsTableShape J ℓ (streamOuterJetAccumPrefix evalRound J ℓ j ctx) := by
  rw [streamOuterJetAccumPrefix_eq_foldl]; exact isTableShape_rangeAddJet J ℓ j _

theorem isTableShape_streamOuterJetAccum (J ℓ T_rounds : ℕ) (ctx : α) :
    IsTableShape J ℓ (streamOuterJetAccum evalRound J ℓ T_rounds ctx) :=
  isTableShape_streamOuterJetAccumPrefix evalRound J ℓ T_rounds ctx

/-- All-prefix bit-length bound for `streamOuterJetAccumPrefix` (Appendix B.2, pp. 49–50). -/
theorem length_encJetRows_streamOuterJetAccumPrefix_le {J ℓ T_rounds j M_prod : ℕ} (ctx : α)
    (hj : j ≤ T_rounds) (hM : ∀ idx < T_rounds, ∀ j' < J, ∀ u' < ℓ,
      (rowEntry (weightedProdJet J ℓ (evalRound (ctx, idx)).1 (evalRound (ctx, idx)).2)
        j' u').natAbs ≤ M_prod) :
    (encIntTable (streamOuterJetAccumPrefix evalRound J ℓ j ctx)).length ≤
      J * (2 * (ℓ * (2 * ((encNat T_rounds).length + M_prod.size) + 3)) + 1) := by
  have hsz : (encNat T_rounds).length = T_rounds.size := Nat.size_eq_bits_len T_rounds
  rw [streamOuterJetAccumPrefix_eq_foldl, hsz]
  exact length_encJetRows_rangeAddJet_le hj fun idx hidx => hM idx (Nat.lt_of_lt_of_le hidx hj)

end Spec

/-- Fixed-denominator `Ω = Γ ^ m` clearing for `streamOuterJetAccum` (Appendix B.2, p. 49). -/
theorem cast_streamOuterJetAccum_cleared {J ℓ r m T_rounds : ℕ} {K : Type*} [CommRing K]
    (Γ : ℤ) (evalRound : α × ℕ → ℤ × List JetRows) (ctx : α)
    (w : ℕ → ℤ) (m_group : ℕ → Fin r → ℕ)
    (H_rat : ℕ → Fin r → JetTable J ℓ K) (H_int : ℕ → Fin r → JetRows)
    (hround : ∀ idx < T_rounds, evalRound (ctx, idx) = (w idx, List.ofFn (H_int idx)))
    (hm : ∀ idx < T_rounds, ∑ g : Fin r, m_group idx g = m)
    (hH : ∀ idx < T_rounds, ∀ g : Fin r, (Γ ^ m_group idx g) • H_rat idx g =
      JetTable.castRingHom K (toJetTable J ℓ (H_int idx g))) :
    (Γ ^ m) • (∑ idx ∈ Finset.range T_rounds, w idx • ∏ g : Fin r, H_rat idx g) =
      JetTable.castRingHom K
        (toJetTable J ℓ (streamOuterJetAccum evalRound J ℓ T_rounds ctx)) := by
  rw [toJetTable_streamOuterJetAccum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  have hlt := Finset.mem_range.mp hidx
  rw [hround idx hlt, map_zsmul, smul_comm (Γ ^ m) (w idx)]; congr 1; rw [← toJetTable_prodJet]
  exact cast_prodJet_ofFn_cleared Γ (m_group idx) (hm idx hlt) (H_rat idx) (H_int idx) (hH idx hlt)

/-- Direct `taylorOuterVJet` clearing for `streamOuterJetAccum` (unconditional in `K`). -/
theorem cast_streamOuterJetAccum_taylorOuterVJet {J ℓ r m T_rounds : ℕ} {K : Type*} [CommRing K]
    (Γ : ℤ) (t : K) (evalRound : α × ℕ → ℤ × List JetRows) (ctx : α)
    (w : ℕ → ℤ) (m_group : ℕ → Fin r → ℕ)
    (P_rat : ℕ → Fin r → Polynomial (Polynomial K)) (H_int : ℕ → Fin r → JetRows)
    (hround : ∀ idx < T_rounds, evalRound (ctx, idx) = (w idx, List.ofFn (H_int idx)))
    (hm : ∀ idx < T_rounds, ∑ g : Fin r, m_group idx g = m)
    (hP : ∀ idx < T_rounds, ∀ g : Fin r,
      (Γ ^ m_group idx g) • taylorOuterVJet J ℓ t (P_rat idx g) =
        JetTable.castRingHom K (toJetTable J ℓ (H_int idx g))) :
    (Γ ^ m) • taylorOuterVJet J ℓ t
        (∑ idx ∈ Finset.range T_rounds, w idx • ∏ g : Fin r, P_rat idx g) =
      JetTable.castRingHom K
        (toJetTable J ℓ (streamOuterJetAccum evalRound J ℓ T_rounds ctx)) := by
  rw [map_sum]; simp only [map_zsmul, map_prod]
  exact cast_streamOuterJetAccum_cleared Γ evalRound ctx w m_group
    (fun idx g => taylorOuterVJet J ℓ t (P_rat idx g)) H_int hround hm hP

theorem combineOuterRound_polyTime :
    ComputableInPolyTime
      (fun ((((J, ℓ), acc), wy) : ((ℕ × ℕ) × JetRows) × (ℤ × List JetRows)) =>
        combineOuterRound J ℓ acc wy)
      (encProd encJetWithDims encRoundOutput) encIntTable := by
  polytime [combineOuterRound, encJetWithDims, encRoundOutput]

/-- Single-step `IndexFold` body certificate for `streamOuterJetAccum`. -/
noncomputable abbrev outerAccumBodyCertificate {evalRound : α × ℕ → ℤ × List JetRows}
    (cround : NativeCertificate evalRound (encProd encCtx encNat) encRoundOutput) :
    NativeCertificate (outerAccumBody evalRound)
      (encProd encNat (encJetAccum encCtx)) (encJetAccum encCtx) :=
  accumStepBodyCertificate (ρ := ℤ × List JetRows)
    (fun p acc wy => combineOuterRound p.1 p.2 acc wy) combineOuterRound_polyTime cround

/-- Uniform `NativeCertificate` for `streamOuterJetAccum`, built via `IndexFold.certificate`. -/
@[expose] noncomputable def outerJetAccumCertificate {J ℓ T_rounds : ι → ℕ} {ctx : ι → α}
    {evalRound : α × ℕ → ℤ × List JetRows}
    (cJ : NativeCertificate J encIn encUnary) (cℓ : NativeCertificate ℓ encIn encUnary)
    (cT : NativeCertificate T_rounds encIn encNat) (cctx : NativeCertificate ctx encIn encCtx)
    (cround : NativeCertificate evalRound (encProd encCtx encNat) encRoundOutput) :
    NativeCertificate (fun x => streamOuterJetAccum evalRound (J x) (ℓ x) (T_rounds x) (ctx x))
      encIn encIntTable :=
  NativeCertificate.snd (NativeCertificate.snd
    (IndexFold.certificate cT (initJetStateCertificate cJ cℓ cctx)
      (outerAccumBodyCertificate cround)))

/-- Explicit `ComputableInOWithOutput` bound for `streamOuterJetAccum` from certificate components
in time
`O((T_rounds + 1) * (R_round + P))` and space `O(P)`. -/
theorem computableInO_outerJetAccumCertificate {J ℓ T_rounds : ι → ℕ} {ctx : ι → α}
    {evalRound : α × ℕ → ℤ × List JetRows}
    (cJ : NativeCertificate J encIn encUnary) (cℓ : NativeCertificate ℓ encIn encUnary)
    (cT : NativeCertificate T_rounds encIn encNat) (cctx : NativeCertificate ctx encIn encCtx)
    (cround : NativeCertificate evalRound (encProd encCtx encNat) encRoundOutput)
    (hcJ : cJ.IsPolynomial) (hcℓ : cℓ.IsPolynomial)
    (hcT : cT.IsPolynomial) (hcctx : cctx.IsPolynomial)
    (hcround_space : PolyBounded (fun q => (encProd encCtx encNat q).length) cround.space)
    (R_round : ι → ℕ)
    (hR : ∀ x idx, idx ≤ T_rounds x → cround.time (ctx x, idx) ≤ R_round x) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput
        (fun x => streamOuterJetAccum evalRound (J x) (ℓ x) (T_rounds x) (ctx x))
        encIn encIntTable (fun x => (T_rounds x + 1) * (R_round x + P x)) P := by
  have h1 := ComputableInPolyTime.fst (encProd encUnary encUnary) encRoundOutput
  have h2 := ComputableInPolyTime.snd (encProd encUnary encUnary) encRoundOutput
  have hwp_pt := computableInPolyTime_weightedProdJet h1.fst' h1.snd' h2.fst' h2.snd'
  obtain ⟨co, do_, hout_le⟩ :=
    (NativeCertificate.polyBounded_length_of_space hcround_space).exists_le
  let inRoundLen : ι → ℕ := fun x =>
    2 * (encCtx (ctx x)).length + 1 * (encNat (T_rounds x)).length + 1
  let R_out : ι → ℕ := fun x => co * (inRoundLen x + 1) ^ do_
  obtain ⟨M_bits, hM_pb, hM_le⟩ := exists_natAbs_rowEntry_le_two_pow hwp_pt.polyBounded_length
    (L := fun x => (4 * J x + 2 * ℓ x + 3) + R_out x) (by growth_poly)
  let B_acc : ι → ℕ := fun x =>
    J x * (2 * (ℓ x * (2 * ((encNat (T_rounds x)).length + (M_bits x + 1)) + 3)) + 1)
  let B_state : ι → ℕ := fun x =>
    (8 * J x + 4 * ℓ x + 0) + (2 * (encCtx (ctx x)).length + 1 * B_acc x + 7)
  have hBstate_pb : PolyBounded (fun x => (encIn x).length) B_state := by growth_poly
  let runO (x : ι) (j : ℕ) := IndexFold.run (outerAccumBody evalRound) j
    (((J x, ℓ x), ctx x), zeroJet (J x) (ℓ x))
  have hB : ∀ x j, j ≤ T_rounds x → (encJetAccum encCtx (runO x j).2).length ≤ B_state x :=
    fun x j hj => by
      have hacc_len :
          (encIntTable (streamOuterJetAccumPrefix evalRound (J x) (ℓ x) j (ctx x))).length ≤
            B_acc x := by
        have h := length_encJetRows_streamOuterJetAccumPrefix_le evalRound
          (J := J x) (ℓ := ℓ x) (M_prod := 2 ^ M_bits x) (ctx x) hj fun idx hlt j' _ u' _ =>
            hM_le x ((J x, ℓ x), evalRound (ctx x, idx)) (by
              have hrin : (encProd encCtx encNat (ctx x, idx)).length ≤ inRoundLen x := by
                have := length_encNat_mono hlt.le; enc_len [inRoundLen]
              have hr := (hout_le (ctx x, idx)).trans
                (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (Nat.add_le_add_right hrin 1) do_))
              enc_len [inRoundLen, R_out] at hr ⊢) j' u'
        rwa [Nat.size_pow] at h
      have hf := congrArg Prod.fst
        (streamOuterJetAccumRunPrefix_snd_foldl evalRound (J x) (ℓ x) j (ctx x))
      have hpar : (runO x j).2 =
          (((J x, ℓ x), ctx x), streamOuterJetAccumPrefix evalRound (J x) (ℓ x) j (ctx x)) :=
        Prod.ext hf rfl
      rw [hpar]; dsimp only [B_state, B_acc] at hacc_len ⊢; enc_len
  obtain ⟨c_b, d_b, hbody_t⟩ := exists_accumStepBodyCertificate_time_le
    (fun p acc wy => combineOuterRound p.1 p.2 acc wy) combineOuterRound_polyTime hcround_space
  obtain ⟨P, hP_pb, hcomp⟩ := computableInO_snd_indexFold_polyOverhead cT
    (initJetStateCertificate cJ cℓ cctx) (outerAccumBodyCertificate cround) hcT
    (initJetStateCertificate_isPolynomial hcJ hcℓ hcctx)
    (hasPolySpace_accumStepBodyCertificate
      (fun p acc wy => combineOuterRound p.1 p.2 acc wy) combineOuterRound_polyTime hcround_space)
    hBstate_pb hB R_round c_b d_b fun x j hj => by
      have hidx : (runO x j).1 = j := IndexFold.run_index _ _ _
      have hpar : (runO x j).2.1 = ((J x, ℓ x), ctx x) :=
        congrArg Prod.fst (streamOuterJetAccumRunPrefix_snd_foldl evalRound (J x) (ℓ x) j (ctx x))
      have hst : runO x j = (j, (((J x, ℓ x), ctx x), (runO x j).2.2)) :=
        Prod.ext hidx (Prod.ext hpar rfl)
      have hb := hbody_t j (J x, ℓ x) (ctx x) (runO x j).2.2
      rw [← hst] at hb
      exact hb.trans (Nat.add_le_add_right (hR x j hj) _)
  exact ⟨P, hP_pb, (NativeCertificate.snd (⟨_, _, hcomp⟩ : NativeCertificate _ encIn _)).computes⟩

/-- Explicit `(T_rounds + 1) * P` `ComputableInOWithOutput` bound for `streamOuterJetAccum` when
`evalRound`
is computable in polynomial time. -/
theorem computableInO_streamOuterJetAccum {J ℓ T_rounds : ι → ℕ} {ctx : ι → α}
    {evalRound : α × ℕ → ℤ × List JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hT : ComputableInPolyTime T_rounds encIn encNat) (hctx : ComputableInPolyTime ctx encIn encCtx)
    (hround : ComputableInPolyTime evalRound (encProd encCtx encNat) encRoundOutput) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput
        (fun x => streamOuterJetAccum evalRound (J x) (ℓ x) (T_rounds x) (ctx x))
        encIn encIntTable (fun x => (T_rounds x + 1) * P x) P := by
  have hcround := NativeCertificate.ofPolyTime_isPolynomial hround
  obtain ⟨ct, dt, ht_le⟩ := hcround.1.exists_le
  let inRoundLen : ι → ℕ := fun x =>
    2 * (encCtx (ctx x)).length + 1 * (encNat (T_rounds x)).length + 1
  let R_round : ι → ℕ := fun x => ct * (inRoundLen x + 1) ^ dt
  obtain ⟨P, hP_pb, hcomp⟩ := computableInO_outerJetAccumCertificate
    (.ofPolyTime hJ) (.ofPolyTime hℓ) (.ofPolyTime hT) (.ofPolyTime hctx) (.ofPolyTime hround)
    (NativeCertificate.ofPolyTime_isPolynomial hJ) (NativeCertificate.ofPolyTime_isPolynomial hℓ)
    (NativeCertificate.ofPolyTime_isPolynomial hT) (NativeCertificate.ofPolyTime_isPolynomial hctx)
    hcround.2 R_round fun x idx hidx => by
      have hrin : (encProd encCtx encNat (ctx x, idx)).length ≤ inRoundLen x := by
        have := length_encNat_mono hidx
        enc_len [inRoundLen]
      exact (ht_le (ctx x, idx)).trans
        (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (Nat.add_le_add_right hrin 1) dt))
  exact ⟨fun x => R_round x + P x, by growth_poly,
    hcomp.mono_le (fun _ => le_rfl) fun _ => Nat.le_add_left _ _⟩

/-- Plain `ComputableInPolySpace` guarantee for `streamOuterJetAccum` when `evalRound` is
computable in polynomial space. -/
@[fun_prop] theorem computableInPolySpace_streamOuterJetAccum {J ℓ T_rounds : ι → ℕ} {ctx : ι → α}
    {evalRound : α × ℕ → ℤ × List JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hT : ComputableInPolyTime T_rounds encIn encNat) (hctx : ComputableInPolyTime ctx encIn encCtx)
    (hround : ComputableInPolySpace evalRound (encProd encCtx encNat) encRoundOutput) :
    ComputableInPolySpace (fun x => streamOuterJetAccum evalRound (J x) (ℓ x) (T_rounds x) (ctx x))
      encIn encIntTable := by
  obtain ⟨cround, hcround_space⟩ := exists_cert_of_polySpace hround
  obtain ⟨P, hP_pb, hcomp⟩ := computableInO_outerJetAccumCertificate
    (.ofPolyTime hJ) (.ofPolyTime hℓ) (.ofPolyTime hT) (.ofPolyTime hctx) cround
    (NativeCertificate.ofPolyTime_isPolynomial hJ) (NativeCertificate.ofPolyTime_isPolynomial hℓ)
    (NativeCertificate.ofPolyTime_isPolynomial hT) (NativeCertificate.ofPolyTime_isPolynomial hctx)
    hcround_space (fun x => listMax (fun i => cround.time (ctx x, i)) (List.range (T_rounds x + 1)))
    fun x idx hidx => le_listMax (f := fun i => cround.time (ctx x, i))
      (List.mem_range.mpr (Nat.lt_succ_of_le hidx))
  exact NativeCertificate.computableInPolySpace ⟨_, _, hcomp⟩ hP_pb

end OuterJetAccum

/-! ### 2. Confluent Hermite Cramer recovery from per-node outer jets -/

section HermiteRecovery

/-- Recover `modPowTwo (∑_{u < ℓ} H_u(0)) ℓ` from per-node `J × ℓ` `Ω`-scaled Taylor-jet arrays
`nodeJets` at `nodes` via `extractAllCoordNodeJets` and `Cslib.Circuits.Rational.hermiteRecoverZero`
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], eq. (5.5) and Appendix B.3,
p. 50; returns `0` when `ℓ = 0`, `Ω = 0`, or `detRows (hermiteRows nodes J) = 0`). -/
@[expose] def recoverOuterJetSumModPowTwo (nodes : List ℤ) (J ℓ : ℕ) (Ω : ℤ)
    (nodeJets : List JetRows) : ℤ :=
  modPowTwo ((extractAllCoordNodeJets J ℓ nodeJets).map
    (Cslib.Circuits.Rational.hermiteRecoverZero nodes J Ω)).sum ℓ

@[simp] theorem recoverOuterJetSumModPowTwo_zero_cols (nodes : List ℤ) (J : ℕ) (Ω : ℤ)
    (nodeJets : List JetRows) : recoverOuterJetSumModPowTwo nodes J 0 Ω nodeJets = 0 := rfl

/-- Single-coordinate confluent Hermite Cramer recovery of `(P.coeff u).eval 0 = H_zero`. -/
theorem hermiteRecoverZero_extractCoordNodeJets_eq {J ℓ : ℕ} {Ω H_zero : ℤ} {nodes : List ℤ}
    (hnodup : nodes.Nodup) (hΩ : Ω ≠ 0) (nodeJets : List JetRows)
    (hlen : nodeJets.length = nodes.length) (P : Polynomial (Polynomial ℚ))
    (hclear : ∀ i : Fin nodes.length, Ω • taylorOuterVJet J ℓ (nodes[i] : ℚ) P =
      JetTable.castRingHom ℚ (toJetTable J ℓ (nodeJets[i.val]'(hlen.symm ▸ i.isLt))))
    (u : Fin ℓ) (hdeg : (P.coeff u).natDegree < nodes.length * J)
    (hH0 : (P.coeff u).eval 0 = (H_zero : ℚ)) :
    Cslib.Circuits.Rational.hermiteRecoverZero nodes J Ω (extractCoordNodeJets J u nodeJets) =
      H_zero := by
  have hshape := isTableShape_extractCoordNodeJets J u nodeJets
  exact Cslib.Circuits.Rational.hermiteRecoverZero_eq_of_rowEntry hnodup hΩ hdeg hH0 hshape.2
    (rowEntry_extractCoordNodeJets_eq_taylor Ω nodes nodeJets hlen P hclear u)

/-- Full multi-coordinate modular count recovery from `Ω`-scaled per-node outer Taylor jets
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], eq. (5.5) and Appendix B.3,
p. 50). Suppose `Ω ≠ 0`, `nodeJets` are the `Ω`-scaled outer Taylor jets of `P` at the distinct
`nodes`, and, for `u < ℓ`, `P.coeff u` has degree below `nodes.length * J` and value `H_zero u` at
`0`. Then `recoverOuterJetSumModPowTwo` returns the `count` with `0 ≤ count < 2 ^ ℓ` and
`∑ u, H_zero u ≡ count (mod 2 ^ ℓ)`. -/
theorem recoverOuterJetSumModPowTwo_eq {J ℓ : ℕ} {Ω count : ℤ} {nodes : List ℤ}
    (hnodup : nodes.Nodup) (hΩ : Ω ≠ 0) (nodeJets : List JetRows)
    (hlen : nodeJets.length = nodes.length) (P : Polynomial (Polynomial ℚ)) (H_zero : Fin ℓ → ℤ)
    (hclear : ∀ i : Fin nodes.length, Ω • taylorOuterVJet J ℓ (nodes[i] : ℚ) P =
      JetTable.castRingHom ℚ (toJetTable J ℓ (nodeJets[i.val]'(hlen.symm ▸ i.isLt))))
    (hdeg : ∀ u : Fin ℓ, (P.coeff u).natDegree < nodes.length * J)
    (hH0 : ∀ u : Fin ℓ, (P.coeff u).eval 0 = (H_zero u : ℚ))
    (hcount₀ : 0 ≤ count) (hcount₁ : count < (2 : ℤ) ^ ℓ)
    (hdvd : (2 : ℤ) ^ ℓ ∣ (∑ u : Fin ℓ, H_zero u) - count) :
    recoverOuterJetSumModPowTwo nodes J ℓ Ω nodeJets = count := by
  have hsum : ((extractAllCoordNodeJets J ℓ nodeJets).map
      (Cslib.Circuits.Rational.hermiteRecoverZero nodes J Ω)).sum = ∑ u : Fin ℓ, H_zero u := by
    rw [extractAllCoordNodeJets, List.map_map, Function.comp_def, List.sum_map_range]
    exact Finset.sum_congr rfl fun u _ =>
      hermiteRecoverZero_extractCoordNodeJets_eq hnodup hΩ nodeJets hlen P hclear u (hdeg u) (hH0 u)
  exact (congrArg (modPowTwo · ℓ) hsum).trans (modPowTwo_eq_of_dvd_sub hcount₀ hcount₁ hdvd)

/-- Outer-round accumulation plus Cramer count recovery from supplied cleared group payloads at
the distinct `nodes`. Suppose `Γ ≠ 0` and, for each round `idx < T_rounds` and node `i`,
`evalRound (nodeCtx i, idx)` returns the weight `w idx` and payloads `H_int i idx g` that are the
`Γ ^ m_group idx g`-scaled outer Taylor jets of `P_rat idx g` at `nodes[i]`, with
`∑ g, m_group idx g = m`. Suppose also that, for `u < ℓ`, the `u`th coefficient of the accumulated
polynomial `∑ idx < T_rounds, w idx • ∏ g, P_rat idx g` has degree below `nodes.length * J` and
value `H_zero u` at `0`. Then `recoverOuterJetSumModPowTwo` with scale `Γ ^ m`, applied to the
`streamOuterJetAccum` outputs, returns the `count` with `0 ≤ count < 2 ^ ℓ` and
`∑ u, H_zero u ≡ count (mod 2 ^ ℓ)`. -/
theorem recoverOuterJetSumModPowTwo_streamOuterJetAccum_eq {α : Type} {J ℓ r m T_rounds : ℕ}
    {Γ count : ℤ} {nodes : List ℤ} (hnodup : nodes.Nodup) (hΓ : Γ ≠ 0)
    (evalRound : α × ℕ → ℤ × List JetRows) (nodeCtx : Fin nodes.length → α)
    (w : ℕ → ℤ) (m_group : ℕ → Fin r → ℕ) (P_rat : ℕ → Fin r → Polynomial (Polynomial ℚ))
    (H_int : Fin nodes.length → ℕ → Fin r → JetRows) (H_zero : Fin ℓ → ℤ)
    (hround : ∀ i idx, idx < T_rounds →
      evalRound (nodeCtx i, idx) = (w idx, List.ofFn (H_int i idx)))
    (hm : ∀ idx < T_rounds, ∑ g : Fin r, m_group idx g = m)
    (hP : ∀ (i : Fin nodes.length) idx, idx < T_rounds → ∀ g : Fin r,
      (Γ ^ m_group idx g) • taylorOuterVJet J ℓ (nodes[i] : ℚ) (P_rat idx g) =
        JetTable.castRingHom ℚ (toJetTable J ℓ (H_int i idx g)))
    (hdeg : ∀ u : Fin ℓ, ((∑ idx ∈ Finset.range T_rounds, w idx • ∏ g : Fin r, P_rat idx g).coeff
      u).natDegree < nodes.length * J)
    (hH0 : ∀ u : Fin ℓ, ((∑ idx ∈ Finset.range T_rounds, w idx • ∏ g : Fin r, P_rat idx g).coeff
      u).eval 0 = (H_zero u : ℚ))
    (hcount₀ : 0 ≤ count) (hcount₁ : count < (2 : ℤ) ^ ℓ)
    (hdvd : (2 : ℤ) ^ ℓ ∣ (∑ u : Fin ℓ, H_zero u) - count) :
    recoverOuterJetSumModPowTwo nodes J ℓ (Γ ^ m)
      (List.ofFn fun i => streamOuterJetAccum evalRound J ℓ T_rounds (nodeCtx i)) = count := by
  refine recoverOuterJetSumModPowTwo_eq hnodup (pow_ne_zero m hΓ) _ (List.length_ofFn)
    (∑ idx ∈ Finset.range T_rounds, w idx • ∏ g : Fin r, P_rat idx g) H_zero (fun i => ?_)
    hdeg hH0 hcount₀ hcount₁ hdvd
  simpa only [List.getElem_ofFn] using cast_streamOuterJetAccum_taylorOuterVJet Γ
    (nodes[i] : ℚ) evalRound (nodeCtx i) w m_group P_rat (H_int i) (hround i) hm (hP i)

@[fun_prop] theorem computableInPolyTime_recoverOuterJetSumModPowTwo {α : Type}
    {encIn : α ↪ List Bool} {nodes : α → List ℤ} {J ℓ : α → ℕ} {Ω : α → ℤ}
    {nodeJets : α → List JetRows} (hnodes : ComputableInPolyTime nodes encIn (encList encIntBin))
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hΩ : ComputableInPolyTime Ω encIn encIntBin)
    (hnodeJets : ComputableInPolyTime nodeJets encIn (encList encIntTable)) :
    ComputableInPolyTime
      (fun x => recoverOuterJetSumModPowTwo (nodes x) (J x) (ℓ x) (Ω x) (nodeJets x))
      encIn encIntBin := by unfold recoverOuterJetSumModPowTwo; fun_prop

end HermiteRecovery

end Cslib.CommonCountingAccum
