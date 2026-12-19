/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Security
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Core

import CslibFrontier.Tactic.SuppCases

/-!
# Zero-Hint HintlessPIR `OfflineOnlineCPIR`: Protocol, Wire Bounds, and Correctness

Defines the scaled-parameter zero-hint HintlessPIR `OfflineOnlineCPIR` instantiation
(`hintlessPIROfflineOnline`, motivated by [LiMicciancioRaykovaSchultzWu2024], tracked under
`#12909`), proves its exact unframed concrete wire bounds (`0` setup upload, `0` offline hint,
`hintlessUploadBits` upload, `hintlessDownloadBits` download) and unbounded-query zero-error
correctness (`isCorrect_hintlessPIROfflineOnline`), and defines the per-query wire and RLWE noise
distributions shared by concrete and asymptotic privacy reductions.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.hintlessParams`: per-`κ` `HintlessPIRParams` record for
  fixed `(r, c, B)` and parameter schedules `(n, w, m, Q)`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline`: scaled-parameter zero-hint
  HintlessPIR `OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B))` protocol with centered LWE secret
  lift `s_int k = (s k).valMinAbs`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessRLWEPolyNoise`,
  `hintlessRLWEErrorLaw`, `hintlessQueryWordLaw`, `hintlessSimOf`, `hintlessSimQueryWord`:
  per-query wire, RLWE noise, and index-independent simulator laws.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.hasSetupUploadBound_hintlessPIROfflineOnline`,
  `hasHintBound_hintlessPIROfflineOnline`, `hasUploadBound_hintlessPIROfflineOnline`,
  `hasDownloadBound_hintlessPIROfflineOnline`: exact unframed concrete wire bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_hintlessPIROfflineOnline`: unbounded-query
  zero-error correctness (`IsCorrect`).

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Probability

/-! ### 1. Zero-Hint HintlessPIR `OfflineOnlineCPIR` Definition -/

/-- Parameter record `HintlessPIRParams` at security parameter `κ` for fixed `(r, c, B)` and
parameter schedules `(n, w, m, Q)`. -/
abbrev hintlessParams (n w m Q : ℕ → ℕ) (r c B : ℕ) (κ : ℕ) : HintlessPIRParams :=
  { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ }

/-- Scaled-parameter zero-hint HintlessPIR instantiated as an `OfflineOnlineCPIR` protocol on a
single shared sampler:
* `CRS`: public `c × n κ` matrix `A` over `ZMod (2 ^ w κ)` (`LWE.sampleMatrix`).
* `clientSetup`: empty (`0` setup upload bits).
* `serverPreprocess`: deterministically precomputes and caches `H = simplePIRHint D A` inside
  `ServerState` and sends `hintWire = []` (`0` offline hint bits).
* `query`: draws `s ← LWE.sampleVector (n κ) (w κ)` (lifted via centered `valMinAbs`, giving
  `|s_int k| ≤ 2 ^ w κ / 2`), `e ← replicateFin c (sampleCenteredBinomial (η κ))`, uniform RLWE
  secret `s_r`, uniform RLWE mask `A_r`, and centered-binomial RLWE noise `e_r` with parameter
  `η_rlwe κ`, then serializes `hintlessQuery` via `serializeHintlessQueryFixed`.
* `answer` / `reconstruct`: decode fixed-width wires, evaluate the server-cached hint homomorphic
  product via `hintlessAnswerOfHint`, and reconstruct via `hintlessDecode`. -/
@[expose] noncomputable def hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) : OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  CRS κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))
  ClientSetupState _ := Unit
  ServerState κ := _root_.Matrix (Fin r) (Fin (n κ)) (ZMod (2 ^ w κ))
  ClientState κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))
  QueryState κ := Negacyclic (ZMod (Q κ)) (2 ^ m κ)
  sampleCRS κ := LWE.sampleMatrix c (n κ) (w κ)
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ D A _ := (simplePIRHint D A, [])
  clientInit _ _ A _ := A
  query κ A idx := do
    let P := hintlessParams n w m Q r c B κ
    let s ← LWE.sampleVector (n κ) (w κ)
    let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
    let s_r ← ProbComp.uniform (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ))
    let A_r ← ProbComp.uniform (_root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    let e_r ← OracleComp.replicateFin (n κ)
      (OracleComp.replicateFin (2 ^ m κ) (ProbComp.sampleCenteredBinomial (η_rlwe κ)))
    let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
      (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
      (fun k => Negacyclic.ofCoeffs (e_r k))
    return (A, Negacyclic.ofCoeffs (s_r 0), serializeHintlessQueryFixed q)
  answer κ D H qWord :=
    let P := hintlessParams n w m Q r c B κ
    let q := deserializeHintlessQueryFixed P qWord
    (H, serializeHintlessAnswerFixed (hintlessAnswerOfHint P D H q))
  reconstruct κ idx _ s_rlwe aWord :=
    hintlessDecode (hintlessParams n w m Q r c B κ) s_rlwe
      (deserializeHintlessAnswerFixed (hintlessParams n w m Q r c B κ) aWord) idx.1

/-! ### 2. Concrete Wire Communication Bounds -/

/-- `hintlessPIROfflineOnline` sends `0` client-to-server setup upload bits. -/
theorem hasSetupUploadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `hintlessPIROfflineOnline` sends `0` offline database-hint bits (the server caches
`simplePIRHint D A` locally and transmits `[]`, so `clientInit_db_indep_of_hintBound_zero`
applies). -/
theorem hasHintBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasHintBound 0 := by
  intro κ D crs cst0 setupWire _ _
  simp [hintlessPIROfflineOnline]

private theorem hintlessPIROfflineOnline_wireBounds (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasUploadBound numQueries
        (fun κ => hintlessUploadBits (hintlessParams n w m Q r c B κ)) ∧
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasDownloadBound numQueries
        (fun κ => hintlessDownloadBits (hintlessParams n w m Q r c B κ)) := by
  have htrace : ∀ κ D (is : Fin numQueries → Fin r × Fin c)
      (tr : ExecutionTrace (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries),
      tr ∈ (ProbComp.eval
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).runTrace κ D numQueries is)).support →
      (∀ k, (tr.queryWires k).length ≤ hintlessUploadBits (hintlessParams n w m Q r c B κ)) ∧
        ∀ k, (tr.answerWires k).length ≤ hintlessDownloadBits (hintlessParams n w m Q r c B κ) := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨A, _, r1, _, st, hst, rfl⟩
    exact OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (fun _ _ _ _ _ _ _ qW hq => by
        simp only [hintlessPIROfflineOnline] at hq
        supp_cases hq with ⟨s, _, e, _, s_r, A_r, e_r, _, rfl, rfl, rfl⟩
        simp [hintlessPIROfflineOnline, hintlessAnswerOfHint, serializeHintlessQueryFixed,
          serializeHintlessAnswerFixed, Cslib.Matrix.length_toBinary,
          length_serializeRLWECtVecFixed, hintlessUploadBits, hintlessDownloadBits])
      numQueries le_rfl st hst
  exact ⟨fun κ D is tr htr => (htrace κ D is tr htr).1,
    fun κ D is tr htr => (htrace κ D is tr htr).2⟩

/-- `hintlessPIROfflineOnline` uploads `hintlessUploadBits` bits per online query. -/
theorem hasUploadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasUploadBound numQueries
      (fun κ => hintlessUploadBits (hintlessParams n w m Q r c B κ)) :=
  (hintlessPIROfflineOnline_wireBounds n w η m Q η_rlwe r c B numQueries).1

/-- `hintlessPIROfflineOnline` downloads `hintlessDownloadBits` bits per online query. -/
theorem hasDownloadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasDownloadBound numQueries
      (fun κ => hintlessDownloadBits (hintlessParams n w m Q r c B κ)) :=
  (hintlessPIROfflineOnline_wireBounds n w η m Q η_rlwe r c B numQueries).2

/-! ### 3. Unbounded-Query Exact Correctness -/

/-- **Unbounded-query zero-error correctness of `hintlessPIROfflineOnline`**: under pointwise outer
SimplePIR noise bound `2 * 2^B * (c * (2^B - 1) * η κ) < 2 ^ w κ` and inner RLWE noise bound
`2 * (2 ^ w κ * (n κ * 2 ^ m κ * (2 ^ w κ / 2) * η_rlwe κ) + (Q κ % 2 ^ w κ) * (n κ * (2 ^ w κ /
2) * (2 ^ w κ / 2))) < Q κ`, every supported `Q`-query execution reconstructs `D (is k)`. -/
theorem isCorrect_hintlessPIROfflineOnline {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {r c B : ℕ}
    (hBw : ∀ κ, B < w κ)
    (hLWE_noise : ∀ κ, 2 * 2 ^ B * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ)
    (hQ_noise : ∀ κ,
      2 * (2 ^ w κ * (n κ * 2 ^ m κ * (2 ^ w κ / 2) * η_rlwe κ) +
        (Q κ % 2 ^ w κ) * (n κ * (2 ^ w κ / 2) * (2 ^ w κ / 2))) < Q κ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).IsCorrect := by
  intro numQueries
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨A, _, r1, hr1, st, hst, rfl⟩
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr1
  rcases Set.mem_singleton_iff.mp hr1 with rfl
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
    (Inv := fun _ cst sst => cst = A ∧ sst = simplePIRHint D A) ⟨rfl, rfl⟩
    (fun k hk cst sst qs ⟨hcst, hsst⟩ cst' qst qW hq => by
      rcases hcst with rfl
      rcases hsst with rfl
      simp only [hintlessPIROfflineOnline] at hq
      supp_cases hq with ⟨s, _, e, he, s_r, A_r, e_r, he_r, rfl, rfl, rfl⟩
      dsimp only [hintlessPIROfflineOnline]
      rw [deserializeHintlessQueryFixed_serialize, deserializeHintlessAnswerFixed_serialize]
      refine ⟨⟨rfl, rfl⟩, hintlessPIR_correct (hintlessParams n w m Q r c B κ) D cst s
        (fun u => (s u).valMinAbs) e (Negacyclic.ofCoeffs (s_r 0))
        (fun u => Negacyclic.ofCoeffs (A_r u 0)) (fun u => Negacyclic.ofCoeffs (e_r u))
        _ _ (η κ) (2 ^ w κ / 2) (η_rlwe κ) (hBw κ)
        (fun u => (ProbComp.mem_support_sampleCenteredBinomial_iff _ _).mp
          ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he u))
        (fun u => ZMod.coe_valMinAbs (s u))
        (fun u => Int.natCast_natAbs (s u).valMinAbs ▸
          Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (s u)))
        (fun u t => by
          rw [Negacyclic.coeffs_ofCoeffs, ← Int.natCast_natAbs]
          exact Int.ofNat_le.mpr ((ProbComp.mem_support_sampleCenteredBinomial_iff _ _).mp
            ((ProbComp.mem_support_replicateFin_iff _ _ _).mp
              ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he_r u) t)))
        (hLWE_noise κ) (hQ_noise κ)⟩)
    numQueries le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

/-! ### 4. Per-Query Wire, RLWE Noise, and Simulator Laws -/

/-- Centered-binomial single-polynomial RLWE error law over `Fin d → ZMod Q`. -/
@[expose] noncomputable def hintlessRLWEPolyNoise (d Q η_rlwe : ℕ) : PMF (Fin d → ZMod Q) :=
  (ProbComp.eval (OracleComp.replicateFin d (ProbComp.sampleCenteredBinomial η_rlwe))).map
    fun e t => (e t : ZMod Q)

/-- Product centered-binomial Module-LWE error law over `Fin n → Fin d → ZMod Q`. -/
@[expose] noncomputable def hintlessRLWEErrorLaw (n d Q η_rlwe : ℕ) [NeZero Q] :
    PMF (Fin n → Fin d → ZMod Q) :=
  PMF.pi fun _ : Fin n => hintlessRLWEPolyNoise d Q η_rlwe

/-- Stateless per-query wire sampler for `hintlessPIROfflineOnline` on public matrix `A`. -/
@[expose] noncomputable def hintlessQueryWordLaw {r : ℕ} (n w η m Q η_rlwe c B : ℕ) [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    ProbComp (List Bool) := do
  let s ← LWE.sampleVector n w
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  let s_r ← ProbComp.uniform (Fin 1 → Fin (2 ^ m) → ZMod Q)
  let A_r ← ProbComp.uniform (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
  let e_r ← OracleComp.replicateFin n
    (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
  let P : HintlessPIRParams := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
  let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
    (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
    (fun k => Negacyclic.ofCoeffs (e_r k))
  return serializeHintlessQueryFixed q

/-- Generic index-independent query-wire simulator combining a uniform `c × w` LWE vector word
with an RLWE ciphertext-vector word sampled from `ctSamp`. -/
@[expose] noncomputable def hintlessSimOf (c w : ℕ) (ctSamp : ProbComp (List Bool)) :
    ProbComp (List Bool) := do
  let u ← LWE.sampleVector c w
  let ctW ← ctSamp
  return LWE.serializeSecret u ++ ctW

/-- Exact index-independent uniform query wire simulator for `hintlessPIROfflineOnline`. -/
@[expose] noncomputable def hintlessSimQueryWord (n w m Q c : ℕ) [NeZero Q] :
    ProbComp (List Bool) :=
  hintlessSimOf c w
    ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
      ProbComp.uniform ((Fin n → Fin (2 ^ m) → ZMod Q) × (Fin n → Fin (2 ^ m) → ZMod Q)))

end Cslib.Crypto.Protocols.PIR.Computational
