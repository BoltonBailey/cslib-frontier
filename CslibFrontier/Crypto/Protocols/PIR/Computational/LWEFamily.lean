/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Family
public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import CslibFrontier.Foundations.Data.BitString.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Growing LWE Block-Matrix Single-Server cPIR Families

Security-parameter-indexed families of one-round single-server computational Private Information
Retrieval (cPIR) protocols built from `lweBlockMatrixCPIR`, tracked under #12909: at security
parameter `κ`, a flat database of `N κ = s κ ^ 2` blocks of `B κ` bits each (`Fin (B κ) → Bool`,
converted via `Cslib.BitString.equivFin`) is arranged in an `s κ × s κ` matrix in row-major order
and queried under `DecisionLWE` with dimension `n κ`, `s κ` samples, modulus `2 ^ w κ`, and
centered-binomial noise parameter `η κ`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.lweBlockFamily`: the growing LWE block-matrix family
  over flat indices `Fin (s κ ^ 2)` and `B κ`-bit blocks `Fin (B κ) → Bool`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_lweBlockFamily`: zero-error correctness
  whenever `B κ < w κ` and `2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ` for every `κ`.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.decisionLWE_chosenIndexPrivate`:
  generic two-hop `DecisionLWE` lift to adaptive chosen-index family privacy.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_lweBlockFamily`: adaptive
  chosen-index (hence uniform query-level via `.isCompPrivate`) computational privacy via a two-hop
  reduction to `DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_lweBlockFamily`: worst-case one-round
  wire bound `2 * s κ * (n κ + 1) * w κ` bits.
* `Cslib.Crypto.Protocols.PIR.Computational.lweBlockFamilyComm_lt_dbBits`,
  `Cslib.Crypto.Protocols.PIR.Computational.eventually_lweBlockFamilyComm_lt_dbBits`: nontrivial
  communication `2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ` (strictly below database bit size)
  whenever `2 * (n κ + 1) * w κ < s κ * B κ`.
* `Cslib.Crypto.Protocols.PIR.Computational.lweBlockFamilyComm_isLittleO_dbBits`: asymptotic
  `o(N)` sublinear communication `2 * s κ * (n κ + 1) * w κ = o(s κ ^ 2 * B κ)` whenever
  `2 * (n κ + 1) * w κ = o(s κ * B κ)`.
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_query_lweBlockFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_answer_lweBlockFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_reconstruct_lweBlockFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.isEfficient_lweBlockFamily`: full honest-party
  efficiency (`SingleServerCPIRFamily.IsEfficient`).
* `Cslib.Crypto.Protocols.PIR.Computational.lweBlockFamily_secure_nontrivial_efficient`:
  simultaneous theorem combining correctness, adaptive chosen-index privacy, worst-case
  communication bound, eventual nontrivial communication `< s κ ^ 2 * B κ`, and full honest-party
  efficiency.

## References

This module is an **original** asymptotic growing-family formalization of stateless 2D block-matrix
LWE cPIR extending `CslibFrontier.Crypto.Protocols.PIR.Computational.LWE` (motivated by SimplePIR,
Regev, and Kushilevitz–Ostrovsky; no internal theorem numbers from
[HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023] are claimed).

* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023,
  pp. 3889–3905.
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], JACM 56(6) (2009), Article 34, pp. 1–40.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-- **Growing LWE block-matrix single-server cPIR family**: at security parameter `κ`, a flat
database of `s κ ^ 2` blocks of `B κ` bits is viewed via `BitString.equivFin (B κ)` as an
`s κ × s κ` matrix of `B κ`-bit integers and queried with `lweBlockMatrixCPIR`. -/
@[expose] noncomputable def lweBlockFamily (n w η s B : ℕ → ℕ) :
    SingleServerCPIRFamily (fun κ => Fin (s κ ^ 2)) (fun κ => Fin (B κ) → Bool) :=
  SingleServerCPIRFamily.ofSeq fun κ =>
    (lweBlockMatrixCPIR n w η (s κ) (s κ) (B κ)).comap
      (flatToMatrixIdx (s κ))
      (fun x p => BitString.equivFin (B κ) (flatToMatrixDb (s κ) x p))
      (BitString.equivFin (B κ)).symm

private noncomputable def lweQuerySerialized (n c w η B j : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keys ← LWE.keyGenSerialized n c w η
  return (keys.2, addScaleToCol0 n c w B j keys.1)

/-! ### 1. Zero-Error Correctness -/

/-- **Zero-error correctness of `lweBlockFamily`**: whenever `B κ < w κ` and
`2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ` for every `κ`, every execution recovers the
exact requested `B κ`-bit block. -/
theorem isCorrect_lweBlockFamily {n w η s B : ℕ → ℕ}
    (h : ∀ κ, B κ < w κ ∧ 2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ) :
    (lweBlockFamily n w η s B).IsCorrect := by
  intro κ x i
  have hmem : (lweBlockMatrixCPIR (fun _ => n κ) (fun _ => w κ) (fun _ => η κ)
      (s κ) (s κ) (B κ)).IsCorrect :=
    isCorrect_lweBlockMatrixCPIR fun _ => h κ
  have hcomap := hmem.comap (e := flatToMatrixIdx (s κ))
    (embed := fun y p => BitString.equivFin (B κ) (flatToMatrixDb (s κ) y p))
    (proj := (BitString.equivFin (B κ)).symm)
    fun y idx => by simp
  simpa only [lweBlockFamily, SingleServerCPIRFamily.run_eq, SingleServerCPIRFamily.query_ofSeq,
    SingleServerCPIRFamily.answer_ofSeq, SingleServerCPIRFamily.reconstruct_ofSeq,
    SingleServerCPIR.run_eq, SingleServerCPIR.query_comap, SingleServerCPIR.answer_comap,
    SingleServerCPIR.reconstruct_comap, lweBlockMatrixCPIR] using hcomap κ x i

/-! ### 2. Two-Hop `DecisionLWE` Privacy -/

/-- The server query of `lweBlockFamily` at a flat index `i` is the encoded real LWE matrix with a
scaled unit added to column `0` of row `i.val % s κ`. -/
theorem eval_serverQuery_lweBlockFamily (n w η s B : ℕ → ℕ) (κ : ℕ) (i : Fin (s κ ^ 2)) :
    ProbComp.eval ((lweBlockFamily n w η s B).serverQuery κ i) =
      (LWE.realEnsemble n s w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
        (addScaleToCol0 (n κ) (s κ) (w κ) (B κ) (i.val % s κ)) := by
  rw [lweBlockFamily, SingleServerCPIRFamily.serverQuery_ofSeq, SingleServerCPIR.serverQuery_comap,
    eval_serverQuery_lweBlockMatrixCPIR, val_flatToMatrixIdx_snd]
  rfl

namespace SingleServerCPIRFamily

/-- **`DecisionLWE` implies adaptive chosen-index family privacy**: if a `SingleServerCPIRFamily`'s
server query at `i : ι κ` is the encoded real LWE matrix (with centered-binomial noise
`LWE.noiseLaw (w κ) (η κ)`) shifted in column `0` at a polynomial-time row `colOf κ (encIdx κ i)`,
and `n, m, w, B` are computable in unary polynomial time, then `DecisionLWE` implies
`P.IsChosenIndexPrivate encIdx`. -/
theorem decisionLWE_chosenIndexPrivate {ι β : ℕ → Type} {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ κ, ι κ ↪ List Bool} {n m w η B : ℕ → ℕ}
    {colOf : ℕ → List Bool → ℕ}
    (hLWE : DecisionLWE n m w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hcol : ComputableInPolyTime (fun p : ℕ × List Bool => colOf p.1 p.2)
      (encProd encUnary encBits) encNat)
    (hquery : ∀ κ i, ProbComp.eval (P.serverQuery κ i) =
      (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
        (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) (colOf κ (encIdx κ i)))) :
    P.IsChosenIndexPrivate encIdx := by
  let Q : SingleServerCPIR (List Bool) Unit :=
    { query := fun κ word => lweQuerySerialized (n κ) (m κ) (w κ) (η κ) (B κ) (colOf κ word)
      answer := fun _ _ _ => []
      reconstruct := fun _ _ _ _ => () }
  have hQq : ∀ κ word, ProbComp.eval (Q.serverQuery κ word) =
      (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
        (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) (colOf κ word)) := fun κ word => by
    rw [← LWE.eval_keyGenSerialized_publicWord n m w η κ]
    simp only [Q, SingleServerCPIR.serverQuery_eq, lweQuerySerialized, pmf_norm, Function.comp_def]
    rfl
  have hQ : Q.IsChosenIndexPrivate encBits :=
    Computational.decisionLWE_chosenIndexPrivate (P := Q) (B := B) (colOf := colOf)
      hLWE hn hm hw hB hcol hQq
  exact isChosenIndexPrivate_of_serverQuery hQ fun κ i =>
    (hquery κ i).trans (hQq κ (encIdx κ i)).symm

end SingleServerCPIRFamily

/-- **Adaptive chosen-index computational privacy of `lweBlockFamily`**: two-hop reduction to
`DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))` for binary-encoded flat indices
`encFinNat (s κ ^ 2)` (and implies `IsCompPrivate` via `.isCompPrivate`). -/
theorem isChosenIndexPrivate_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hLWE : DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (lweBlockFamily n w η s B).IsChosenIndexPrivate fun κ => encFinNat (s κ ^ 2) :=
  SingleServerCPIRFamily.decisionLWE_chosenIndexPrivate
    (colOf := fun κ word => ofBits word % s κ)
    hLWE hn hs hw hB (by realize_ppt) fun κ i => by
      simpa only [encFinNat_apply, ofBits_encNat] using
        eval_serverQuery_lweBlockFamily n w η s B κ i

/-! ### 3. Communication Bounds, Nontriviality, and Asymptotic Sublinearity -/

/-- **Worst-case one-round wire bound of `lweBlockFamily`**: `2 * s κ * (n κ + 1) * w κ` bits. -/
theorem hasCommBound_lweBlockFamily (n w η s B : ℕ → ℕ) :
    (lweBlockFamily n w η s B).HasCommBound fun κ => 2 * s κ * (n κ + 1) * w κ := by
  refine (SingleServerCPIRFamily.hasCommBound_ofSeq fun κ =>
    (hasCommBound_lweBlockMatrixCPIR n w η (s κ) (s κ) (B κ)).comap).mono fun κ => ?_
  linarith

/-- **Nontrivial communication of `lweBlockFamily`**: whenever `2 * (n κ + 1) * w κ < s κ * B κ`,
the worst-case wire bound `2 * s κ * (n κ + 1) * w κ` is strictly less than the database bit size
`s κ ^ 2 * B κ`. -/
theorem lweBlockFamilyComm_lt_dbBits {n w s B : ℕ → ℕ} {κ : ℕ}
    (h : 2 * (n κ + 1) * w κ < s κ * B κ) :
    2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ := by
  have hs : 0 < s κ := by
    by_contra hs0
    have : s κ = 0 := by omega
    rw [this, zero_mul] at h
    omega
  calc 2 * s κ * (n κ + 1) * w κ = s κ * (2 * (n κ + 1) * w κ) := by ring
    _ < s κ * (s κ * B κ) := Nat.mul_lt_mul_of_pos_left h hs
    _ = s κ ^ 2 * B κ := by ring

/-- **Eventual nontrivial communication of `lweBlockFamily`** (strictly below database bit size
`s κ ^ 2 * B κ`; `< s κ ^ 2 * B κ` alone still admits `Θ(s κ ^ 2 * B κ)` schedules, see
`lweBlockFamilyComm_isLittleO_dbBits` for `o(N)` sublinearity). -/
theorem eventually_lweBlockFamilyComm_lt_dbBits {n w s B : ℕ → ℕ}
    (h : ∀ᶠ κ in Filter.atTop, 2 * (n κ + 1) * w κ < s κ * B κ) :
    ∀ᶠ κ in Filter.atTop, 2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ :=
  h.mono fun _ hκ => lweBlockFamilyComm_lt_dbBits hκ

/-- **Asymptotic `o(N)` sublinear communication of `lweBlockFamily`**: whenever
`2 * (n κ + 1) * w κ = o(s κ * B κ)`, the worst-case wire bound `2 * s κ * (n κ + 1) * w κ` is
`o(s κ ^ 2 * B κ)` in the database bit size. -/
theorem lweBlockFamilyComm_isLittleO_dbBits {n w s B : ℕ → ℕ}
    (h : (fun κ => ((2 * (n κ + 1) * w κ : ℕ) : ℝ)) =o[Filter.atTop]
      (fun κ => ((s κ * B κ : ℕ) : ℝ))) :
    (fun κ => ((2 * s κ * (n κ + 1) * w κ : ℕ) : ℝ)) =o[Filter.atTop]
      (fun κ => ((s κ ^ 2 * B κ : ℕ) : ℝ)) := by
  have hmul := (Asymptotics.isBigO_refl (fun κ => (s κ : ℝ)) Filter.atTop).mul_isLittleO h
  refine hmul.congr' (Filter.Eventually.of_forall fun κ => ?_)
    (Filter.Eventually.of_forall fun κ => ?_)
  · push_cast
    ring
  · push_cast
    ring

/-! ### 4. Honest-Party Efficiency -/

/-- Query generation of `lweBlockFamily` is uniform strict PPT on `(1^κ, i)` (realized via
`LWE.keyGenSerialized` and `addScaleToCol0`). -/
theorem isPPTOn_query_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun κ => encFinNat (s κ ^ 2)) (encProd encBits encBits)
      (fun ⟨κ, i⟩ => (lweBlockFamily n w η s B).query κ i) := by
  let g : ℕ × ℕ → ProbComp (List Bool × List Bool) := fun ⟨κ, i⟩ =>
    lweQuerySerialized (n κ) (s κ) (w κ) (η κ) (B κ) (i % s κ)
  have hg : IsPPTOn (encProd encUnary encNat) (encProd encBits encBits) g := by
    have hkey : IsPPTOn (encProd encUnary encNat) (encProd encBits encBits)
        (fun ⟨κ, _⟩ => LWE.keyGenSerialized (n κ) (s κ) (w κ) (η κ)) :=
      LWE.isPPTOn_keyGenSerialized (hn.comp (.fst _ _)) (hs.comp (.fst _ _))
        (hw.comp (.fst _ _)) (hη.comp (.fst _ _))
    dsimp only [g, lweQuerySerialized]
    realize_ppt
  have hview : ComputableInPolyTime (fun (x : Σ κ, Fin (s κ ^ 2)) => (x.1, x.2.val))
      (encSigma encUnary fun κ => encFinNat (s κ ^ 2)) (encProd encUnary encNat) :=
    ComputableInPolyTime.sigmaView encUnary encNat (enc := fun κ => encFinNat (s κ ^ 2))
      (fun _ (i : Fin _) => i.val) fun _ _ => rfl
  refine (hg.preprocess hview).congr fun ⟨κ, i⟩ => ?_
  symm
  dsimp only [g, lweBlockFamily]
  rw [SingleServerCPIRFamily.query_ofSeq, SingleServerCPIR.query_comap,
    eval_query_lweBlockMatrixCPIR_eq_keyGenSerialized, val_flatToMatrixIdx_snd]
  rfl

private def lweAnswerWord (n s w : ℕ) (vals : List ℕ) (qWord : List Bool) : List Bool :=
  (List.range s).flatMap fun a =>
    (List.range (n + 1)).flatMap fun col =>
      Cslib.BitString.lowBits w
        (((List.range s).map fun k =>
          vals.getD (a * s + k) 0 * Cslib.Matrix.binaryEntry (n + 1) w qWord k col).sum % 2 ^ w)

private theorem answer_lweBlockFamily_eq (n w η s B : ℕ → ℕ) (κ : ℕ)
    (x : Fin (s κ ^ 2) → Fin (B κ) → Bool) (qWord : List Bool) :
    (lweBlockFamily n w η s B).answer κ x qWord =
      lweAnswerWord (n κ) (s κ) (w κ) ((List.ofFn x).map fun v => ofBits (List.ofFn v)) qWord := by
  simp only [lweBlockFamily, SingleServerCPIRFamily.answer_ofSeq, SingleServerCPIR.answer_comap,
    lweBlockMatrixCPIR, lweAnswerWord]
  rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun a => ?_))
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  rw [Cslib.BitString.lowBits_mod_two_pow, Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1 with t
  congr 2
  rw [List.sum_ofFn, _root_.Matrix.mul_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlt : a.val * s κ + k.val < s κ ^ 2 := by
    have ha := a.isLt
    have hk := k.isLt
    rw [sq]
    nlinarith
  have hget : ((List.ofFn x).map fun v => ofBits (List.ofFn v)).getD (a.val * s κ + k.val) 0 =
      (BitString.equivFin (B κ) (flatToMatrixDb (s κ) x (a, k))).val := by
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Function.comp_apply, Option.getD_some, ofBits_ofFn, flatToMatrixDb]
    congr 3
    ext
    simp [finProdFinEquiv_apply_val]
    ring
  rw [hget, Nat.cast_mul, Cslib.Matrix.ofBinary_apply]
  rfl

/-- The server answer of `lweBlockFamily` is polynomial-time on `(1^κ, database, query)`. -/
theorem computableInPolyTime_answer_lweBlockFamily {n w s : ℕ → ℕ} (η B : ℕ → ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ κ, (Fin (s κ ^ 2) → Fin (B κ) → Bool) × List Bool) =>
        (lweBlockFamily n w η s B).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun κ => encProd (encFinFn (s κ ^ 2) (encFinFn (B κ) encBool)) encBits)
      encBits := by
  let E := encProd encUnary (encProd (encList (encList encBool)) encBits)
  have hview := ComputableInPolyTime.sigmaView encUnary (encProd (encList (encList encBool))
    encBits) (enc := fun κ => encProd (encFinFn (s κ ^ 2) (encFinFn (B κ) encBool)) encBits)
    (fun _ xq => ((List.ofFn xq.1).map List.ofFn, xq.2)) fun _ _ => by
      simp only [encProd_apply, encFinFn_apply]
      rw [encList_eq_encList_bits_map (encList encBool),
        encList_eq_encList_bits_map (encFinFn _ encBool), List.map_map]
      rfl
  have hvals : ComputableInPolyTime (fun ⟨_, dbs, _⟩ => dbs.map ofBits) E (encList encNat) :=
    ComputableInPolyTime.mapWith (par := id)
      (ComputableInPolyTime.bitsToNat.comp' ((bits_encList_polyTime encBool).2.comp' (.snd E _)))
      (by realize_ppt) (by realize_ppt)
  have hG : ComputableInPolyTime
      (fun ⟨κ, dbs, q⟩ => lweAnswerWord (n κ) (s κ) (w κ) (dbs.map ofBits) q) E encBits := by
    realize_ppt [lweAnswerWord]
  convert hG.comp' hview using 1
  funext ⟨κ, x, q⟩
  dsimp only
  rw [answer_lweBlockFamily_eq, List.map_map]
  rfl

private def lweReconstructWord (n w B row : ℕ) (sk ans : List Bool) : List Bool :=
  encList encBool ((List.range B).map fun t =>
    decide (lweDecodeBlock w B (LWE.secretProductResidue n w row sk ans) / 2 ^ t % 2 = 1))

private theorem reconstruct_lweBlockFamily_eq (n w η s B : ℕ → ℕ) (κ : ℕ)
    (i : Fin (s κ ^ 2)) (sk ans : List Bool) :
    encFinFn (B κ) encBool ((lweBlockFamily n w η s B).reconstruct κ i sk ans) =
      lweReconstructWord (n κ) (w κ) (B κ) (i.val / s κ) sk ans := by
  simp only [lweBlockFamily, SingleServerCPIRFamily.reconstruct_ofSeq,
    SingleServerCPIR.reconstruct_comap, lweBlockMatrixCPIR, lweReconstructWord, encFinFn_apply,
    val_flatToMatrixIdx_fst]
  congr 1
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range,
    BitString.equivFin_symm_apply, Nat.testBit_eq_decide_div_mod_eq]

/-- Client reconstruction of `lweBlockFamily` is polynomial-time on
`(1^κ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_lweBlockFamily {n w s B : ℕ → ℕ} (η : ℕ → ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ κ, Fin (s κ ^ 2) × List Bool × List Bool) =>
        let (i, sk, ans) := x.2
        encFinFn (B x.1) encBool ((lweBlockFamily n w η s B).reconstruct x.1 i sk ans))
      (encSigma encUnary fun κ => encProd (encFinNat (s κ ^ 2)) (encProd encBits encBits))
      encBits := by
  let S := encSigma encUnary fun κ => encProd (encFinNat (s κ ^ 2)) (encProd encBits encBits)
  let E := encProd encUnary (encProd encNat (encProd encBits encBits))
  let E' := encProd encUnary (encProd encUnary (encProd encBits encBits))
  have hview : ComputableInPolyTime
      (fun (x : Σ κ, Fin (s κ ^ 2) × List Bool × List Bool) => (x.1, x.2.1.val, x.2.2)) S E :=
    ComputableInPolyTime.sigmaView encUnary (encProd encNat (encProd encBits encBits))
      (enc := fun κ => encProd (encFinNat (s κ ^ 2)) (encProd encBits encBits))
      (fun _ (y : Fin _ × List Bool × List Bool) => (y.1.val, y.2)) fun _ _ => by
        simp only [encProd_apply, encFinNat_apply]
  have hrow : ComputableInPolyTime
      (fun (x : Σ κ, Fin (s κ ^ 2) × List Bool × List Bool) => x.2.1.val / s x.1) S encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      ((by realize_ppt : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool =>
        p.2.1 / s p.1) E encNat).comp hview)
      ((by realize_ppt : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool =>
        s p.1) E encUnary).comp hview)
      fun x => (Nat.div_lt_of_lt_mul (by simpa [sq] using x.2.1.isLt)).le
  have hview' : ComputableInPolyTime
      (fun (x : Σ κ, Fin (s κ ^ 2) × List Bool × List Bool) => (x.1, x.2.1.val / s x.1, x.2.2))
      S E' := by
    have _ : ComputableInPolyTime (fun x : Σ κ, Fin (s κ ^ 2) × List Bool × List Bool => x.2.2)
        S (encProd encBits encBits) :=
      (by realize_ppt : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool => p.2.2)
        E (encProd encBits encBits)).comp hview
    realize_ppt [E']
  have hword : ComputableInPolyTime
      (fun ⟨κ, row, sk, ans⟩ => lweReconstructWord (n κ) (w κ) (B κ) row sk ans) E' encBits := by
    realize_ppt [lweReconstructWord]
  convert hword.comp' hview' using 1
  funext ⟨κ, i, sk, ans⟩
  exact reconstruct_lweBlockFamily_eq n w η s B κ i sk ans

/-- **Full honest-party efficiency of `lweBlockFamily`**: for unary-polynomial-time parameters
`n, w, η, s, B`, query generation is strict PPT and server answer and client reconstruction are
polynomial-time. -/
theorem isEfficient_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (lweBlockFamily n w η s B).IsEfficient (fun κ => encFinNat (s κ ^ 2))
      (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool)) (fun κ => encFinFn (B κ) encBool) where
  query_isPPT := isPPTOn_query_lweBlockFamily hn hw hη hs hB
  answer_polyTime := computableInPolyTime_answer_lweBlockFamily η B hn hw hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_lweBlockFamily η hn hw hs hB

/-! ### 5. Simultaneous Security, Nontriviality, and Efficiency Theorem -/

/-- **Secure, nontrivial-communication, efficient growing LWE block-matrix cPIR family**:
simultaneously establishes zero-error correctness, adaptive chosen-index privacy over
`Fin (s κ ^ 2)` (via a two-hop reduction to
`DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))`), worst-case wire bound
`2 * s κ * (n κ + 1) * w κ`, eventual nontrivial communication strictly below database bit size
`s κ ^ 2 * B κ` (pair with `lweBlockFamilyComm_isLittleO_dbBits` when
`2 * (n κ + 1) * w κ = o(s κ * B κ)` for `o(N)` sublinearity), and full honest-party efficiency
(`IsEfficient`). -/
theorem lweBlockFamily_secure_nontrivial_efficient {n w η s B : ℕ → ℕ}
    (hnoise : ∀ κ, B κ < w κ ∧ 2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ)
    (hLWE : DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hsub : ∀ᶠ κ in Filter.atTop, 2 * (n κ + 1) * w κ < s κ * B κ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    let P := lweBlockFamily n w η s B
    let C := fun κ => 2 * s κ * (n κ + 1) * w κ
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun κ => encFinNat (s κ ^ 2)) ∧ P.HasCommBound C ∧
      (∀ᶠ κ in Filter.atTop, C κ < s κ ^ 2 * B κ) ∧
      P.IsEfficient (fun κ => encFinNat (s κ ^ 2))
        (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool))
        (fun κ => encFinFn (B κ) encBool) :=
  ⟨isCorrect_lweBlockFamily hnoise,
    isChosenIndexPrivate_lweBlockFamily hLWE hn hw hs hB,
    hasCommBound_lweBlockFamily n w η s B,
    eventually_lweBlockFamilyComm_lt_dbBits hsub,
    isEfficient_lweBlockFamily hn hw hη hs hB⟩

end Cslib.Crypto.Protocols.PIR.Computational
