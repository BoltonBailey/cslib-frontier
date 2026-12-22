/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Crypto.Protocols.PIR.Computational.PartitionedSecurity
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Crypto.Computational.RLWE.Automorphism.Native
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# ReInsPIRe (`t = 1`) Security: `PartitionedCPIR` & Palette / Palette² Privacy

Security reduction and `PartitionedCPIR` instantiation layered over
`CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core`:

* `ReInsPIReFamily`, `ReInsPIReFamily.IsPolyTime`, `ReInsPIReFamily.ValidMargin`:
  asymptotic parameter families supporting both uniform secrets (`ηS = none`, literal
  `DecisionModuleLWE`) and short centered-binomial secrets (`ηS = some η`,
  `DecisionModuleLWEWith`).
* `reinspireSingleServerCPIR`, `reinspirePartitionedCPIR`: native-residue strict-PPT query
  sampler (`reinspireQuerySamp`), InspiRING-encoded server evaluation, and client
  reconstruction packaged as `P` independent single-table `P = 1` instances.
* `reinspire_isPartitionedCPIR_of_automorphCircularSecure`,
  `reinspire_palette_and_palette2_private_with_of_automorphCircularSecure`,
  `reinspire_palette_and_palette2_private_of_automorphCircularSecure`: zero-error correctness and
  1-round / 2-round adaptive `PartitionedCPIR` computational privacy under rank-1
  `DecisionModuleLWE` / `DecisionModuleLWEWith` and our novel
  `InspiRING.AutomorphCircularSecure` assumption.

## Scope and modeling boundaries

* **Security model & architecture**: Proofs treat `P` independent single-table `P = 1` instances
  (whereas `ReInsPIRe.Core` also shares a 2-KSK key bundle across all `P` tables) under static
  `PartitionedSecurity` / honest-but-curious server at fixed `(P, N, W)` (or fixed
  `(P₁, P₂, N₁, N₂, W₁, W₂)`, `D₁`, `(i₁, i₁')`), with `qA = q` for `ηS = none` when `q ≥ 3`.
* **Novel assumption**: `InspiRING.AutomorphCircularSecure` is marked novel; no `References`
  paper-theorem citation, scan-time bound, or `HasCommBound` asymptotic claim is made.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## References

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ## Section 4: `PartitionedCPIR` Instantiation & Palette / Palette² Privacy -/

/-- Asymptotic ReInsPIRe (`t = 1`) family supporting uniform secrets (`ηS = none`, literal
`DecisionModuleLWE`) and short `CBD` secrets (`ηS = some η`, `DecisionModuleLWEWith`). -/
structure ReInsPIReFamily where
  /-- Ring degree exponent `m κ` (`d κ = 2 ^ m κ`). -/
  m : ℕ → ℕ
  /-- Odd ciphertext modulus `q κ`. -/
  q : ℕ → ℕ
  /-- Fixed plaintext modulus `p` (`0 < p`). -/
  p : ℕ
  /-- Gadget bit-width `b_dec κ`. -/
  bDec : ℕ → ℕ
  /-- Gadget length `ℓ κ`. -/
  ℓ : ℕ → ℕ
  /-- Response modulus `q_a κ`. -/
  qA : ℕ → ℕ
  /-- Response modulus `q_b κ`. -/
  qB : ℕ → ℕ
  /-- Secret-key distribution (`none` = uniform mod `q`, `some η` = `CBD_{η κ}`). -/
  ηS : Option (ℕ → ℕ)
  /-- KSK centered-binomial noise parameter `η_ksk κ`. -/
  ηKsk : ℕ → ℕ
  /-- Query centered-binomial noise parameter `η_e κ`. -/
  ηE : ℕ → ℕ

namespace ReInsPIReFamily

/-- Negacyclic ring degree `d κ = 2 ^ m κ`. -/
abbrev d (F : ReInsPIReFamily) (κ : ℕ) : ℕ := 2 ^ F.m κ

/-- Single-table (`P = 1`, height `N`, width `W`) `ReInsPIReParams` at security parameter `κ`. -/
abbrev singleParams (F : ReInsPIReFamily) (N W κ : ℕ) : ReInsPIReParams where
  m := F.m κ; q := F.q κ; p := F.p; bDec := F.bDec κ; ℓ := F.ℓ κ
  qA := F.qA κ; qB := F.qB κ; qReq := F.q κ; P := 1; N := fun _ => N; W := W

/-- Deterministic `ℓ_∞` secret-key bound `B_s`. -/
@[expose] def secretBound (F : ReInsPIReFamily) (κ : ℕ) : ℕ :=
  match F.ηS with | none => F.q κ / 2 | some η => η κ

/-- Centered-binomial distribution reduced modulo `q`. -/
@[expose] noncomputable def cbdZModLaw (q η : ℕ) : PMF (ZMod q) :=
  (ProbComp.eval (ProbComp.sampleCenteredBinomial η)).map (Int.cast : ℤ → ZMod q)

/-- Exact rank-1 secret distribution (`PMF.uniformOfFintype` or i.i.d. `CBD_{η κ}`). -/
@[expose] noncomputable def secretLaw (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    PMF (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
  match F.ηS with
  | none => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ))
  | some η => PMF.pi fun _ => PMF.pi fun _ => cbdZModLaw (F.q κ) (η κ)

/-- InspiRING KSK error polynomial distribution (`CBD_{η_ksk κ}^d`). -/
@[expose] noncomputable def kskErrorLaw (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    PMF (Negacyclic (ZMod (F.q κ)) (2 ^ F.m κ)) :=
  (PMF.pi fun _ : Fin (2 ^ F.m κ) => cbdZModLaw (F.q κ) (F.ηKsk κ)).map Negacyclic.ofCoeffs

/-- Per-sample polynomial noise distribution (`CBD_{η_e κ}^d`). -/
@[expose] noncomputable def queryNoiseLaw (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    PMF (Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
  PMF.pi fun _ : Fin (2 ^ F.m κ) => cbdZModLaw (F.q κ) (F.ηE κ)

/-- Joint `Q`-sample polynomial query error distribution. -/
@[expose] noncomputable def queryErrorLaw (F : ReInsPIReFamily) (Q κ : ℕ) [NeZero (F.q κ)] :
    PMF (Fin Q → Fin (2 ^ F.m κ) → ZMod (F.q κ)) := PMF.pi fun _ : Fin Q => F.queryNoiseLaw κ

/-- Polynomial-time computability of the family parameters from unary `κ`. -/
structure IsPolyTime (F : ReInsPIReFamily) : Prop where
  /-- Ring dimension `2 ^ m κ` in unary. -/
  d_poly : ComputableInPolyTime (fun κ => 2 ^ F.m κ) encUnary encUnary
  /-- Ciphertext modulus `q κ` in binary. -/
  q_poly : ComputableInPolyTime F.q encUnary encNat
  /-- Gadget bit-width `bDec κ` in unary. -/
  bDec_poly : ComputableInPolyTime F.bDec encUnary encUnary
  /-- Gadget length `ℓ κ` in unary. -/
  ℓ_poly : ComputableInPolyTime F.ℓ encUnary encUnary
  /-- KSK noise parameter `ηKsk κ` in unary. -/
  ηKsk_poly : ComputableInPolyTime F.ηKsk encUnary encUnary
  /-- Query noise parameter `ηE κ` in unary. -/
  ηE_poly : ComputableInPolyTime F.ηE encUnary encUnary
  /-- Secret noise parameter `η κ` in unary when `ηS = some η`. -/
  ηS_poly : ∀ η, F.ηS = some η → ComputableInPolyTime η encUnary encUnary

/-- Validity and deterministic noise-margin certificate for a table of height `N`, width `W`. -/
@[expose] def ValidMargin (F : ReInsPIReFamily) (N W : ℕ) : Prop :=
  ∀ κ, (F.singleParams N W κ).Valid ∧
    let B_pack := InspiRING.packNoiseBound (F.m κ) (F.bDec κ) (F.ℓ κ) (F.ηKsk κ)
    let B_ms := asymModSwitchNoiseBound (F.q κ) (F.qA κ) (F.qB κ) (F.d κ) (F.secretBound κ)
    2 * F.p * (N * (F.p - 1) * F.ηE κ + B_pack + B_ms) +
      2 * (F.p - 1) * (F.q κ % F.p) < F.q κ

end ReInsPIReFamily

/-! ### Native Residue Arithmetic & Modular Fair-Coin Strict-PPT Query Sampler -/

private def buildKskResidues (d q b_dec ℓ k : ℕ) (s : List ℕ) (kskA e : List (List ℕ)) :
    List (List (List ℕ)) :=
  let gs := galoisAutomorphResidues d q k s
  (List.range ℓ).map fun j =>
    let aj := kskA.getD j []; let c := 2 ^ (j * b_dec) % q
    [aj, addResidues q (addResidues q (negacyclicMulResidues d q aj s)
      (gs.map fun x => (c * x) % q)) (e.getD j [])]

private def buildKeyBundleWord (d q b_dec ℓ : ℕ) (s : List ℕ) (kskA2 e2 : List (List (List ℕ))) :
    List Bool :=
  encList (encList (encList (encList encNat)))
    [buildKskResidues d q b_dec ℓ 5 s (kskA2.getD 0 []) (e2.getD 0 []),
     buildKskResidues d q b_dec ℓ (2 * d - 1) s (kskA2.getD 1 []) (e2.getD 1 [])]

private def buildQueriesWord (q Q : ℕ) (s : List ℕ) (aRows : List (List ℕ))
    (eL msgCoeffs : List ℕ) : List Bool :=
  let bL := (List.range Q).map fun r =>
    ((((aRows.getD r []).zip s).map fun x => (x.1 * x.2) % q).sum % q +
      eL.getD r 0 + msgCoeffs.getD r 0) % q
  encProd (encList (encList encNat)) (encList encNat) (aRows, bL)

private theorem buildKskResidues_eq {d q b_dec ℓ k : ℕ} [NeZero q] (_hd : d ≠ 0) (hk : Odd k)
    (s : Negacyclic (ZMod q) d) (kskA e : Fin ℓ → Negacyclic (ZMod q) d) :
    buildKskResidues d q b_dec ℓ k (polyResidues s.coeffs)
        (List.ofFn fun j => polyResidues (kskA j).coeffs)
        (List.ofFn fun j => polyResidues (e j).coeffs) =
      List.ofFn fun j : Fin ℓ =>
        let ct : Ciphertext d q :=
          ⟨kskA j, kskA j * s + (2 ^ (j.val * b_dec) : ZMod q) • galoisAutomorph k hk s + e j⟩
        List.ofFn fun c : Fin 2 =>
          polyResidues (if c.val = 0 then ct.mask.coeffs else ct.body.coeffs) := by
  have hgs := galoisAutomorphResidues_polyResidues k hk s
  apply List.ext_getElem (by simp [buildKskResidues]) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa [buildKskResidues] using hj
  set jf : Fin ℓ := ⟨j, hjℓ⟩
  simp only [buildKskResidues, hgs, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hjℓ, Option.getD_some]
  have hsc : (polyResidues (galoisAutomorph k hk s).coeffs).map
        (fun x => (2 ^ (j * b_dec) % q * x) % q) =
      polyResidues (((2 ^ (j * b_dec) : ZMod q) • galoisAutomorph k hk s).coeffs) :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp only [polyResidues, List.getElem_map, List.getElem_ofFn, Negacyclic.coeffs_smul,
        Pi.smul_apply, smul_eq_mul, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        ZMod.natCast_zmod_val]
  have hmul : negacyclicMulResidues d q (polyResidues (kskA jf).coeffs) (polyResidues s.coeffs) =
      polyResidues (kskA jf * s).coeffs :=
    negacyclicMulResidues_ofFn (NeZero.pos q) (kskA jf).coeffs s.coeffs
  rw [hsc, hmul, addResidues_polyResidues, addResidues_polyResidues]
  apply List.ext_getElem (by simp) fun c hc _ => ?_
  have hc2 : c < 2 := by simpa using hc
  interval_cases c <;> simp [jf, Negacyclic.coeffs_add]

private theorem buildKeyBundleWord_eq {m q b_dec ℓ : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) (2 ^ m)) (kskA2 e2 : Fin 2 → Fin ℓ → Negacyclic (ZMod q) (2 ^ m)) :
    let kb : InspiRING.KeyBundle (2 ^ m) q ℓ :=
      { ksk5 := ⟨fun j => ⟨kskA2 0 j, kskA2 0 j * s + (2 ^ (j.val * b_dec) : ZMod q) •
          galoisAutomorph 5 odd_five s + e2 0 j⟩⟩
        kskNeg := ⟨fun j => ⟨kskA2 1 j, kskA2 1 j * s + (2 ^ (j.val * b_dec) : ZMod q) •
          galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s + e2 1 j⟩⟩ }
    buildKeyBundleWord (2 ^ m) q b_dec ℓ (polyResidues s.coeffs)
        (List.ofFn fun k => List.ofFn fun j => polyResidues (kskA2 k j).coeffs)
        (List.ofFn fun k => List.ofFn fun j => polyResidues (e2 k j).coeffs) =
      InspiRING.encodeKeyBundle kb := by
  dsimp only [buildKeyBundleWord, InspiRING.encodeKeyBundle]; congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show 0 < 2 by decide,
    show 1 < 2 by decide, ↓reduceDIte, Option.getD_some,
    buildKskResidues_eq (Nat.two_pow_pos m).ne' odd_five,
    buildKskResidues_eq (Nat.two_pow_pos m).ne' (odd_two_mul_two_pow_sub_one m)]
  apply List.ext_getElem (by simp) fun k hk _ => ?_
  have hk2 : k < 2 := by simpa using hk
  interval_cases k <;>
    (refine List.ext_getElem (by simp) fun j _ _ => List.ext_getElem (by simp) fun c hc _ => ?_
     have hc2 : c < 2 := by simpa using hc
     interval_cases c <;> simp [InspiRING.keyBundleArray, polyResidues])

private theorem buildQueriesWord_eq {d Q q : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (a : Fin Q → Fin d → ZMod q) (e msg : Fin Q → ZMod q) :
    buildQueriesWord q Q (polyResidues s.coeffs) (List.ofFn fun r => polyResidues (a r))
        (List.ofFn fun r => (e r).val) (InspiRING.msgCoeffs msg) =
      InspiRING.encodeLWEQueries (InspiRING.encryptLWEQueries s a e msg) := by
  dsimp only [buildQueriesWord, InspiRING.encodeLWEQueries, InspiRING.encryptLWEQueries]
  congr 1; refine Prod.ext rfl ?_
  apply List.ext_getElem (by simp) fun r hr _ => ?_
  have hrQ : r < Q := by simpa using hr
  simp only [InspiRING.msgCoeffs, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hrQ, Option.getD_some]
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  congr 1; congr 1; congr 1
  have hzip : ((polyResidues (a ⟨r, hrQ⟩)).zip (polyResidues s.coeffs)).map
      (fun x => (x.1 * x.2) % q) =
      List.ofFn fun i : Fin d => ((a ⟨r, hrQ⟩ i).val * (s.coeffs i).val) % q :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  rw [hzip, List.sum_ofFn, ZMod.natCast_mod, Nat.cast_sum, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by simp

@[fun_prop]
private theorem computableInPolyTime_buildKskResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_dec ℓ k : α → ℕ} {s : α → List ℕ} {kskA e : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b_dec enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime kskA enc (encList (encList encNat)))
    (he : ComputableInPolyTime e enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => buildKskResidues (d x) (q x) (b_dec x) (ℓ x) (k x) (s x) (kskA x) (e x))
      enc (encList (encList (encList encNat))) := by
  realize_ppt [buildKskResidues]

private noncomputable def sampleCbdResidue (q η : ℕ) : ProbComp ℕ :=
  (fun z : ℤ => (z % (q : ℤ)).toNat) <$> ProbComp.sampleCenteredBinomial η

@[fun_prop]
private theorem isPPTOn_sampleCbdResidue {α : Type} {enc : α ↪ List Bool} {q η : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hη : ComputableInPolyTime η enc encUnary) :
    IsPPTOn enc encNat (fun x => sampleCbdResidue (q x) (η x)) := by
  realize_ppt [sampleCbdResidue]

private noncomputable def sampleSecretResidues (d q prec : ℕ) : Option ℕ → ProbComp (List ℕ)
  | none => OracleComp.replicate d (ProbComp.sampleModNat (q.size + prec) q)
  | some η => OracleComp.replicate d (sampleCbdResidue q η)

private noncomputable def sampleKeyBundleWord (F : ReInsPIReFamily) (κ : ℕ) (sL : List ℕ) :
    ProbComp (List Bool) :=
  OracleComp.replicate 2 (OracleComp.replicate (F.ℓ κ)
    (OracleComp.replicate (F.d κ) (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ)))) >>=
  fun kskA2 => (fun e2 => buildKeyBundleWord (F.d κ) (F.q κ) (F.bDec κ) (F.ℓ κ) sL kskA2 e2) <$>
    OracleComp.replicate 2 (OracleComp.replicate (F.ℓ κ)
      (OracleComp.replicate (F.d κ) (sampleCbdResidue (F.q κ) (F.ηKsk κ))))

private noncomputable def sampleQueriesWord (F : ReInsPIReFamily) (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (κ : ℕ) (sL : List ℕ) : ProbComp (List Bool) :=
  OracleComp.replicate Q (OracleComp.replicate (F.d κ)
    (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ))) >>=
  fun aL => (fun eL => buildQueriesWord (F.q κ) Q sL aL eL (InspiRING.msgCoeffs (msg κ))) <$>
    OracleComp.replicate Q (sampleCbdResidue (F.q κ) (F.ηE κ))

/-- Executable fair-coin strict-PPT `(stateWord, queryWord)` sampler for ReInsPIRe (`t = 1`). -/
private noncomputable def reinspireQuerySamp (F : ReInsPIReFamily) (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (κ : ℕ) : ProbComp (List Bool × List Bool) := do
  let sL ← sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ))
  let kbW ← sampleKeyBundleWord F κ sL; let qW ← sampleQueriesWord F Q msg κ sL
  return (encList encNat sL, encProd encBits encBits (kbW, qW))

@[fun_prop]
private theorem isPPTOn_sampleModNat_prec {α : Type} {enc : α ↪ List Bool} {q sec : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hsec : ComputableInPolyTime sec enc encUnary) :
    IsPPTOn enc encNat (fun x => ProbComp.sampleModNat ((q x).size + sec x) (q x)) :=
  isPPTOn_sampleModNat (width := fun x => (q x).size + sec x) (by realize_ppt) hq

private theorem isPPTOn_sampleSecretResidues (F : ReInsPIReFamily) (hF : F.IsPolyTime) :
    IsPPTOn encUnary (encList encNat)
      (fun κ => sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ))) := by
  have := hF.d_poly; have := hF.q_poly
  cases hopt : F.ηS with
  | none =>
    simp only [Option.map_none, sampleSecretResidues]
    realize_ppt
  | some η =>
    have := hF.ηS_poly η hopt
    simp only [Option.map_some, sampleSecretResidues]
    realize_ppt

@[fun_prop]
private theorem computableInPolyTime_buildKeyBundleWord {α : Type} {enc : α ↪ List Bool}
    {d q b_dec ℓ : α → ℕ} {s : α → List ℕ} {kskA2 e2 : α → List (List (List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b_dec enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime kskA2 enc (encList (encList (encList encNat))))
    (he : ComputableInPolyTime e2 enc (encList (encList (encList encNat)))) :
    ComputableInPolyTime
      (fun x => buildKeyBundleWord (d x) (q x) (b_dec x) (ℓ x) (s x) (kskA2 x) (e2 x))
      enc encBits := by
  realize_ppt [buildKeyBundleWord]

@[fun_prop]
private theorem computableInPolyTime_buildQueriesWord {α : Type} {enc : α ↪ List Bool}
    {q Q : α → ℕ} {s : α → List ℕ} {aRows : α → List (List ℕ)} {eL msgC : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hQ : ComputableInPolyTime Q enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime aRows enc (encList (encList encNat)))
    (he : ComputableInPolyTime eL enc (encList encNat))
    (hmsg : ComputableInPolyTime msgC enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => buildQueriesWord (q x) (Q x) (s x) (aRows x) (eL x) (msgC x))
      enc encBits := by
  realize_ppt [buildQueriesWord]

private theorem isPPTOn_sampleKeyBundleWord (F : ReInsPIReFamily) (hF : F.IsPolyTime) :
    IsPPTOn (encProd encUnary (encList encNat)) encBits
      (fun p => sampleKeyBundleWord F p.1 p.2) := by
  let E0 := encProd encUnary (encList encNat)
  let EA := encList (encList (encList encNat))
  have := hF.d_poly; have := hF.q_poly; have := hF.ℓ_poly; have := hF.ηKsk_poly
  have hA2 : IsPPTOn encUnary EA (fun κ => OracleComp.replicate 2 (OracleComp.replicate (F.ℓ κ)
      (OracleComp.replicate (F.d κ) (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ))))) := by
    realize_ppt
  have he2 : IsPPTOn encUnary EA (fun κ => OracleComp.replicate 2 (OracleComp.replicate (F.ℓ κ)
      (OracleComp.replicate (F.d κ) (sampleCbdResidue (F.q κ) (F.ηKsk κ))))) := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × List (List (List ℕ))) × List (List (List ℕ)) =>
        let ⟨⟨⟨κ, sL⟩, kskA2⟩, e2⟩ := x
        buildKeyBundleWord (F.d κ) (F.q κ) (F.bDec κ) (F.ℓ κ) sL kskA2 e2)
      (encProd (encProd E0 EA) EA) encBits :=
    computableInPolyTime_buildKeyBundleWord (hF.d_poly.comp (by realize_ppt))
      (hF.q_poly.comp (by realize_ppt)) (hF.bDec_poly.comp (by realize_ppt))
      (hF.ℓ_poly.comp (by realize_ppt)) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (hA2.preprocess (by realize_ppt)).bind_with
    ((he2.preprocess (by realize_ppt)).map_with hpost)

private theorem isPPTOn_sampleQueriesWord (F : ReInsPIReFamily) (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (hF : F.IsPolyTime)
    (hmsg : ComputableInPolyTime (fun κ => InspiRING.msgCoeffs (msg κ)) encUnary (encList encNat)) :
    IsPPTOn (encProd encUnary (encList encNat)) encBits
      (fun p => sampleQueriesWord F Q msg p.1 p.2) := by
  let E0 := encProd encUnary (encList encNat)
  let Ea := encList (encList encNat)
  have := hF.d_poly; have := hF.q_poly; have := hF.ηE_poly
  have haL : IsPPTOn encUnary Ea (fun κ => OracleComp.replicate Q
      (OracleComp.replicate (F.d κ) (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ)))) := by
    realize_ppt
  have heL : IsPPTOn encUnary (encList encNat)
      (fun κ => OracleComp.replicate Q (sampleCbdResidue (F.q κ) (F.ηE κ))) := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × List (List ℕ)) × List ℕ =>
        let ⟨⟨⟨κ, sL⟩, aRows⟩, eL⟩ := x
        buildQueriesWord (F.q κ) Q sL aRows eL (InspiRING.msgCoeffs (msg κ)))
      (encProd (encProd E0 Ea) (encList encNat)) encBits :=
    computableInPolyTime_buildQueriesWord (hF.q_poly.comp (by realize_ppt)) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (hmsg.comp (by realize_ppt))
  exact (haL.preprocess (by realize_ppt)).bind_with
    ((heL.preprocess (by realize_ppt)).map_with hpost)

private theorem isPPTOn_reinspireServerQuerySamp (F : ReInsPIReFamily) (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (hF : F.IsPolyTime)
    (hmsg : ComputableInPolyTime (fun κ => InspiRING.msgCoeffs (msg κ)) encUnary (encList encNat)) :
    IsPPTOn encUnary encBits (fun κ => Prod.snd <$> reinspireQuerySamp F Q msg κ) := by
  let sampler : ℕ → ProbComp (List Bool) := fun κ => do
    let sL ← sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ))
    let kbW ← sampleKeyBundleWord F κ sL
    let qW ← sampleQueriesWord F Q msg κ sL
    return encProd encBits encBits (kbW, qW)
  have := isPPTOn_sampleSecretResidues F hF
  have := isPPTOn_sampleKeyBundleWord F hF
  have := isPPTOn_sampleQueriesWord F Q msg hF hmsg
  have hsam : IsPPTOn encUnary encBits sampler := by realize_ppt [sampler]
  exact hsam.congr fun κ => by
    simp only [sampler, reinspireQuerySamp, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem closeTo_uniform_polyMod (d q prec : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Negacyclic (ZMod q) d))
      ((PMF.pi fun _ : Fin d =>
        (ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map
          (Nat.cast : ℕ → ZMod q)).map Negacyclic.ofCoeffs)
      ((d : ℝ≥0∞) * (1 / 2 ^ prec)) := by
  have hu : (PMF.uniformOfFintype (Fin d → ZMod q)).map Negacyclic.ofCoeffs =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
    PMF.uniformOfFintype_map_equiv (Negacyclic.coeffsEquiv (R := ZMod q) (n := d)).symm
  simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, hu] using
    ((closeTo_uniform_sampleModNat_residue q prec).iid d).map Negacyclic.ofCoeffs

private noncomputable def sampleCbdZMod (q η : ℕ) : ProbComp (ZMod q) :=
  (Int.cast : ℤ → ZMod q) <$> ProbComp.sampleCenteredBinomial η

private theorem eval_sampleCbdZMod (q η : ℕ) :
    ProbComp.eval (sampleCbdZMod q η) = ReInsPIReFamily.cbdZModLaw q η := by
  simp [sampleCbdZMod, ReInsPIReFamily.cbdZModLaw]

private theorem eval_sampleCbdResidue (q η : ℕ) [NeZero q] :
    ProbComp.eval (sampleCbdResidue q η) = (ProbComp.eval (sampleCbdZMod q η)).map ZMod.val := by
  simp only [sampleCbdResidue, sampleCbdZMod, ProbComp.eval_map, PMF.map_comp]
  congr 1 with z : 1
  simp only [Function.comp_apply]
  zify; rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast NeZero.ne q)),
    ZMod.val_intCast]

private theorem eval_replicate_negacyclic_map {q : ℕ} {encoded : ProbComp ℕ}
    {source : ProbComp (ZMod q)} (h : ProbComp.eval encoded = (ProbComp.eval source).map ZMod.val)
    (d : ℕ) :
    ProbComp.eval (OracleComp.replicate d encoded) =
      (ProbComp.eval (Negacyclic.ofCoeffs <$> OracleComp.replicateFin d source)).map
        fun s => polyResidues s.coeffs := by
  rw [ProbComp.eval_replicateFin_map h d, ProbComp.eval_map, PMF.map_comp]; rfl

private theorem pmf_pi_fin2 {α : Type*} [Finite α] (μ : PMF α) :
    (PMF.pi fun _ : Fin 2 => μ) =
      μ.bind fun x0 => μ.map fun x1 => Fin.cons x0 (Fin.cons x1 Fin.elim0) := by
  have h0 : (PMF.pi fun _ : Fin 0 => μ) = PMF.pure Fin.elim0 := by
    ext f; simp [Subsingleton.elim f Fin.elim0]
  rw [PMF.pi_fin_succ, PMF.pi_fin_succ, h0]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private noncomputable def approxSecretLaw (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] (κ : ℕ) :
    PMF (Negacyclic (ZMod (F.q κ)) (F.d κ)) :=
  match F.ηS with
  | none => (PMF.pi fun _ : Fin (F.d κ) => (ProbComp.eval
      (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ))).map (Nat.cast : ℕ → ZMod (F.q κ))).map
      Negacyclic.ofCoeffs
  | some η => (PMF.pi fun _ : Fin (F.d κ) => ReInsPIReFamily.cbdZModLaw (F.q κ) (η κ)).map
      Negacyclic.ofCoeffs

private theorem closeTo_approxSecretLaw (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] (κ : ℕ) :
    CloseTo ((F.secretLaw κ).map fun s => Negacyclic.ofCoeffs (s 0)) (approxSecretLaw F κ)
      ((F.d κ : ℝ≥0∞) * (1 / 2 ^ κ)) := by
  cases hopt : F.ηS with
  | none =>
    have hsE : (F.secretLaw κ).map (fun s => Negacyclic.ofCoeffs (s 0)) =
        PMF.uniformOfFintype (Negacyclic (ZMod (F.q κ)) (F.d κ)) := by
      simp only [ReInsPIReFamily.secretLaw, hopt]
      exact PMF.uniformOfFintype_map_equiv
        ((Equiv.funUnique (Fin 1) (Fin (F.d κ) → ZMod (F.q κ))).trans
          Negacyclic.coeffsEquiv.symm)
    simpa only [approxSecretLaw, hopt, hsE] using closeTo_uniform_polyMod (F.d κ) (F.q κ) κ
  | some η =>
    simp only [ReInsPIReFamily.secretLaw, approxSecretLaw, hopt]
    rw [show (fun s : Fin 1 → Fin (F.d κ) → ZMod (F.q κ) => Negacyclic.ofCoeffs (s 0)) =
        Negacyclic.ofCoeffs ∘ (fun s => s 0) from rfl, ← PMF.map_comp, PMF.pi_map_eval]
    exact (CloseTo.refl _).mono (by positivity)

private theorem eval_sampleSecretResidues (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] (κ : ℕ) :
    ProbComp.eval (sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ))) =
      (approxSecretLaw F κ).map (fun s => polyResidues s.coeffs) := by
  cases hopt : F.ηS with
  | none =>
    have h := eval_replicate_negacyclic_map
      (ProbComp.eval_sampleModNat_eq_map_val ((F.q κ).size + κ) (F.q κ)) (F.d κ)
    simp only [ProbComp.eval_map, ProbComp.eval_replicateFin] at h
    simpa only [approxSecretLaw, Option.map_none, sampleSecretResidues, hopt] using h
  | some η =>
    have h := eval_replicate_negacyclic_map (eval_sampleCbdResidue (F.q κ) (η κ)) (F.d κ)
    simp only [ProbComp.eval_map, ProbComp.eval_replicateFin, eval_sampleCbdZMod] at h
    simpa only [approxSecretLaw, Option.map_some, sampleSecretResidues, hopt] using h

private theorem kskLaw_eq_bind {m q b_dec ℓ : ℕ} [NeZero q]
    (err : PMF (Negacyclic (ZMod q) (2 ^ m))) (s s_in : Negacyclic (ZMod q) (2 ^ m)) :
    RLWE.kskLaw ℓ b_dec err s s_in =
      (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) (2 ^ m))).bind fun kskA =>
        (PMF.pi fun _ : Fin ℓ => err).map fun e => ⟨fun j =>
          ⟨kskA j, kskA j * s + (2 ^ (j.val * b_dec) : ZMod q) • s_in + e j⟩⟩ := by
  change (PMF.pi fun j : Fin ℓ => (PMF.uniformOfFintype _).bind fun a => err.map fun e =>
    (a, a * s + (2 ^ (j.val * b_dec) : ZMod q) • s_in + e)).map _ = _
  rw [PMF.pi_bind, PMF.pi_uniformOfFintype, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun kskA => ?_)
  rw [PMF.pi_map]; simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private def encKeyBundleOfCoeffs (bDec : ℕ) {m q ℓ : ℕ} (s : Negacyclic (ZMod q) (2 ^ m))
    (kskA2 e2 : Fin 2 → Fin ℓ → Negacyclic (ZMod q) (2 ^ m)) : List Bool :=
  InspiRING.encodeKeyBundle
    ⟨⟨fun j => ⟨kskA2 0 j, kskA2 0 j * s + (2 ^ (j.val * bDec) : ZMod q) •
        galoisAutomorph 5 odd_five s + e2 0 j⟩⟩,
     ⟨fun j => ⟨kskA2 1 j, kskA2 1 j * s + (2 ^ (j.val * bDec) : ZMod q) •
        galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s +
          e2 1 j⟩⟩⟩

private theorem closeTo_sampleKeyBundleWord (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] (κ : ℕ)
    (s : Negacyclic (ZMod (F.q κ)) (F.d κ)) :
    CloseTo ((InspiRING.keyBundleLaw (F.bDec κ) (F.ℓ κ) (F.kskErrorLaw κ) s).map
        InspiRING.encodeKeyBundle)
      (ProbComp.eval (sampleKeyBundleWord F κ (polyResidues s.coeffs)))
      ((2 : ℝ≥0∞) * ((F.ℓ κ : ℝ≥0∞) * ((F.d κ : ℝ≥0∞) * (1 / 2 ^ κ)))) := by
  let polyMod := (PMF.pi fun _ : Fin (F.d κ) => (ProbComp.eval
    (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ))).map (Nat.cast : ℕ → ZMod (F.q κ))).map
    Negacyclic.ofCoeffs
  let kskA2Mod := PMF.pi fun _ : Fin 2 => PMF.pi fun _ : Fin (F.ℓ κ) => polyMod
  let e2Law := PMF.pi fun _ : Fin 2 => PMF.pi fun _ : Fin (F.ℓ κ) => F.kskErrorLaw κ
  have hL : (InspiRING.keyBundleLaw (F.bDec κ) (F.ℓ κ) (F.kskErrorLaw κ) s).map
        InspiRING.encodeKeyBundle =
      (PMF.uniformOfFintype (Fin 2 → Fin (F.ℓ κ) → Negacyclic (ZMod (F.q κ)) (F.d κ))).bind
        fun kskA2 => e2Law.map fun e2 => encKeyBundleOfCoeffs (F.bDec κ) s kskA2 e2 := by
    unfold InspiRING.keyBundleLaw
    dsimp only [e2Law, ReInsPIReFamily.d]
    rw [kskLaw_eq_bind (F.kskErrorLaw κ), kskLaw_eq_bind (F.kskErrorLaw κ),
      ← PMF.pi_uniformOfFintype (ι := Fin 2), pmf_pi_fin2, pmf_pi_fin2]
    pmf_swap
  have hR : ProbComp.eval (sampleKeyBundleWord F κ (polyResidues s.coeffs)) =
      kskA2Mod.bind fun kskA2 => e2Law.map fun e2 =>
        encKeyBundleOfCoeffs (F.bDec κ) s kskA2 e2 := by
    have hA1 := eval_replicate_negacyclic_map
      (ProbComp.eval_sampleModNat_eq_map_val ((F.q κ).size + κ) (F.q κ)) (F.d κ)
    have he1 := eval_replicate_negacyclic_map (eval_sampleCbdResidue (F.q κ) (F.ηKsk κ)) (F.d κ)
    simp only [sampleKeyBundleWord, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_replicateFin_map (ProbComp.eval_replicateFin_map hA1 (F.ℓ κ)) 2,
      ProbComp.eval_replicateFin_map (ProbComp.eval_replicateFin_map he1 (F.ℓ κ)) 2,
      ProbComp.eval_replicateFin, ProbComp.eval_map, eval_sampleCbdZMod, PMF.bind_map,
      PMF.map_comp, Function.comp_def, kskA2Mod, e2Law]
    exact congrArg (PMF.bind _) (funext fun A => congrArg (PMF.map · _) (funext fun E =>
      buildKeyBundleWord_eq s A E))
  rw [hL, hR]
  exact CloseTo.bind_left (by simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, Nat.cast_ofNat]
    using ((closeTo_uniform_polyMod (F.d κ) (F.q κ) κ).iid (F.ℓ κ)).iid 2) _

private theorem queryErrorLaw_map_coord0 (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (Q κ : ℕ) :
    (F.queryErrorLaw Q κ).map (fun e r => e r ⟨0, Nat.two_pow_pos (F.m κ)⟩) =
      PMF.pi fun _ : Fin Q => ReInsPIReFamily.cbdZModLaw (F.q κ) (F.ηE κ) := by
  rw [ReInsPIReFamily.queryErrorLaw, ← PMF.pi_map (p := fun _ : Fin Q => F.queryNoiseLaw κ)
    (f := fun _ e => e ⟨0, Nat.two_pow_pos (F.m κ)⟩)]
  exact congrArg PMF.pi (funext fun _ => PMF.pi_map_eval _ _)

private theorem closeTo_sampleQueriesWord (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (κ : ℕ) (s : Negacyclic (ZMod (F.q κ)) (F.d κ)) :
    let qReal : PMF (List Bool) :=
      (PMF.uniformOfFintype (Fin Q → Fin (F.d κ) → ZMod (F.q κ))).bind fun a =>
        (F.queryErrorLaw Q κ).map fun e => InspiRING.encodeLWEQueries
          (InspiRING.encryptLWEQueries s a (fun r => e r ⟨0, Nat.two_pow_pos (F.m κ)⟩) (msg κ))
    CloseTo qReal (ProbComp.eval (sampleQueriesWord F Q msg κ (polyResidues s.coeffs)))
      ((Q : ℝ≥0∞) * ((F.d κ : ℝ≥0∞) * (1 / 2 ^ κ))) := by
  dsimp only
  let eQLaw := PMF.pi fun _ : Fin Q => ReInsPIReFamily.cbdZModLaw (F.q κ) (F.ηE κ)
  have hL : ((PMF.uniformOfFintype (Fin Q → Fin (F.d κ) → ZMod (F.q κ))).bind fun a =>
      (F.queryErrorLaw Q κ).map fun e => InspiRING.encodeLWEQueries
        (InspiRING.encryptLWEQueries s a (fun r => e r ⟨0, Nat.two_pow_pos (F.m κ)⟩) (msg κ))) =
      (PMF.uniformOfFintype (Fin Q → Fin (F.d κ) → ZMod (F.q κ))).bind fun a =>
        eQLaw.map fun e => InspiRING.encodeLWEQueries
          (InspiRING.encryptLWEQueries s a e (msg κ)) :=
    congrArg (PMF.bind _) (funext fun a => by
      dsimp only [eQLaw]; rw [← queryErrorLaw_map_coord0 F Q κ, PMF.map_comp]; rfl)
  have hR : ProbComp.eval (sampleQueriesWord F Q msg κ (polyResidues s.coeffs)) =
      (PMF.pi fun _ : Fin Q => PMF.pi fun _ : Fin (F.d κ) => (ProbComp.eval
        (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ))).map
        (Nat.cast : ℕ → ZMod (F.q κ))).bind fun a => eQLaw.map fun e =>
          InspiRING.encodeLWEQueries (InspiRING.encryptLWEQueries s a e (msg κ)) := by
    have ha1 := ProbComp.eval_replicateFin_map
      (ProbComp.eval_sampleModNat_eq_map_val ((F.q κ).size + κ) (F.q κ)) (F.d κ)
    simp only [sampleQueriesWord, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_replicateFin_map ha1 Q,
      ProbComp.eval_replicateFin_map (eval_sampleCbdResidue (F.q κ) (F.ηE κ)) Q,
      ProbComp.eval_replicateFin, ProbComp.eval_map, eval_sampleCbdZMod, PMF.bind_map,
      PMF.map_comp, Function.comp_def, eQLaw]
    exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.map · _) (funext fun e =>
      buildQueriesWord_eq s a e (msg κ)))
  rw [hL, hR]
  exact CloseTo.bind_left (by simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] using
    ((closeTo_uniform_sampleModNat_residue (F.q κ) κ).iid (F.d κ)).iid Q) _

private theorem closeTo_reinspireServerQuerySamp_clientView (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (Q : ℕ) (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (κ : ℕ) :
    CloseTo
      (InspiRING.clientViewEnsemble F.m (fun _ => Q) F.q F.bDec F.ℓ
        (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k) (fun k => F.queryErrorLaw Q k) msg κ)
      (ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg κ))
      ((((2 * F.ℓ κ + Q + 1) * F.d κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  have hExact : InspiRING.clientViewEnsemble F.m (fun _ => Q) F.q F.bDec F.ℓ
      (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k) (fun k => F.queryErrorLaw Q k) msg κ =
      ((F.secretLaw κ).map fun s => Negacyclic.ofCoeffs (s 0)).bind fun s =>
        ((InspiRING.keyBundleLaw (F.bDec κ) (F.ℓ κ) (F.kskErrorLaw κ) s).map
          InspiRING.encodeKeyBundle).bind fun kbW =>
            ((PMF.uniformOfFintype (Fin Q → Fin (F.d κ) → ZMod (F.q κ))).bind fun a =>
              (F.queryErrorLaw Q κ).map fun e => InspiRING.encodeLWEQueries
                (InspiRING.encryptLWEQueries s a (fun r => e r ⟨0, Nat.two_pow_pos (F.m κ)⟩)
                  (msg κ))).map fun qW => encProd encBits encBits (kbW, qW) := by
    simp only [InspiRING.clientViewEnsemble, InspiRING.clientViewLaw, InspiRING.encodeClientView,
      PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
  have hApprox : ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg κ) =
      (approxSecretLaw F κ).bind fun s =>
        (ProbComp.eval (sampleKeyBundleWord F κ (polyResidues s.coeffs))).bind fun kbW =>
          (ProbComp.eval (sampleQueriesWord F Q msg κ (polyResidues s.coeffs))).map
            fun qW => encProd encBits encBits (kbW, qW) := by
    simp only [reinspireQuerySamp, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleSecretResidues F κ, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hExact, hApprox]
  refine ((closeTo_approxSecretLaw F κ).bind fun s _ =>
    (closeTo_sampleKeyBundleWord F κ s).bind fun kbW _ =>
    (closeTo_sampleQueriesWord F Q msg κ s).map fun qW => encProd encBits encBits (kbW, qW)).mono
      ?_
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]; push_cast; simp only [div_eq_mul_inv, one_mul]; exact le_of_eq (by ring)

private theorem reinspireServerQuerySamp_indistinguishable (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (Q : ℕ) (msg₀ msg₁ : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (hF : F.IsPolyTime)
    (hmsg₀ : ComputableInPolyTime (fun κ => InspiRING.msgCoeffs (msg₀ κ)) encUnary (encList encNat))
    (hmsg₁ : ComputableInPolyTime (fun κ => InspiRING.msgCoeffs (msg₁ κ)) encUnary (encList encNat))
    (hcirc : InspiRING.AutomorphCircularSecure F.m (fun _ => Q) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw Q κ))
    (hlwe : DecisionModuleLWEWith (fun _ => Q) (fun _ => 1) (fun κ => 2 ^ F.m κ) F.q
      (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw Q κ)) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg₀ κ))
      (fun κ => ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg₁ κ)) := by
  have hε : Negligible (fun κ => (((2 * F.ℓ κ + Q + 1) * F.d κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
    have := hF.ℓ_poly; have := hF.d_poly
    negligible
  have hc {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℝ≥0} (h : ∀ κ, CloseTo (X κ) (Y κ) (ε κ))
      (he : Negligible ε) : ComputationallyIndistinguishable X Y :=
    fun _ _ => negligible_of_le he fun κ => Game.advantage_bind_le_of_closeTo (h κ) _
  exact ((hc (fun κ => (closeTo_reinspireServerQuerySamp_clientView F Q msg₀ κ).symm)
    hε).trans (InspiRING.fixedQueries_indistinguishable_of_automorphCircularSecure F.m (fun _ => Q)
      F.q F.bDec F.ℓ (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw Q κ) msg₀ msg₁ hF.d_poly (.const Q) hF.ℓ_poly hF.q_poly hmsg₀
      hmsg₁ hcirc hlwe)).trans
    (hc (fun κ => closeTo_reinspireServerQuerySamp_clientView F Q msg₁ κ) hε)

/-! ### `SingleServerCPIR` & `PartitionedCPIR` Wrappers, Palette & Palette² Theorems -/

/-- Decoded client query view `(kb, queries)` passed to `reinspireAnswer`. -/
@[ext]
private structure DecodedClientView (d Q q ℓ : ℕ) where
  kb : InspiRING.KeyBundle d q ℓ
  queries : InspiRING.LWEQueries Q d q

private def decodePolyResidues (d q : ℕ) (l : List ℕ) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun i => (l.getD i.val 0 : ZMod q)

private def decodeClientView (d Q q ℓ : ℕ) (w : List Bool) : DecodedClientView d Q q ℓ :=
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let kbL := (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode pair.1
  let qPair := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list Decoder.nat)).decode pair.2
  let getCt (k : ℕ) (j : Fin ℓ) : Ciphertext d q :=
    let ctL := (kbL.getD k []).getD j.val []
    ⟨decodePolyResidues d q (ctL.getD 0 []), decodePolyResidues d q (ctL.getD 1 [])⟩
  { kb := ⟨⟨getCt 0⟩, ⟨getCt 1⟩⟩
    queries :=
      { masks := fun r i => ((qPair.1.getD r.val []).getD i.val 0 : ZMod q)
        bodies := fun r => (qPair.2.getD r.val 0 : ZMod q) } }

private theorem decodePolyResidues_polyResidues {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) :
    decodePolyResidues d q (polyResidues p.coeffs) = p := by
  ext i; simp [decodePolyResidues, polyResidues, List.getD_eq_getElem?_getD]

private theorem decodeClientView_encode {d Q q ℓ : ℕ} [NeZero q]
    (kb : InspiRING.KeyBundle d q ℓ) (qs : InspiRING.LWEQueries Q d q) :
    decodeClientView d Q q ℓ (InspiRING.encodeClientView (kb, qs)) = ⟨kb, qs⟩ := by
  unfold decodeClientView InspiRING.encodeClientView InspiRING.encodeKeyBundle
    InspiRING.encodeLWEQueries
  simp only [Decoder.decode_enc]
  refine DecodedClientView.ext ?_ (InspiRING.LWEQueries.ext ?_ ?_)
  · refine InspiRING.KeyBundle.ext ?_ ?_ <;>
      · refine congrArg KeySwitchKey.mk (funext fun j => ?_)
        apply Ciphertext.ext <;> ext i <;>
          simp [decodePolyResidues, InspiRING.keyBundleArray, List.getD_eq_getElem?_getD, j.isLt]
  · funext r i; simp [List.getD_eq_getElem?_getD, r.isLt, i.isLt]
  · funext r; simp [List.getD_eq_getElem?_getD, r.isLt]

/-- Single-table ReInsPIRe (`t = 1`) as a stateless `SingleServerCPIR (Fin N) (Fin W → ZMod F.p)`.
-/
noncomputable def reinspireSingleServerCPIR (F : ReInsPIReFamily) (N W : ℕ) :
    SingleServerCPIR (Fin N) (Fin W → ZMod F.p) where
  query κ idx :=
    reinspireQuerySamp F N (fun k r => if r = idx then ((F.q k / F.p : ℕ) : ZMod (F.q k)) else 0) κ
  answer κ D qWord :=
    let prm := F.singleParams N W κ
    let view := decodeClientView prm.d N prm.q prm.ℓ qWord
    encodeReInsPIReDownload prm (reinspireAnswer prm (fun _ => D)
      (fun _ => view.queries.masks) ⟨view.kb, fun _ => view.queries.bodies⟩)
  reconstruct κ _ sWord aWord :=
    let prm := F.singleParams N W κ
    let s := decodePolyResidues prm.d prm.q ((Decoder.list Decoder.nat).decode sWord)
    reinspireDecode prm s (decodeReInsPIReDownload prm aWord) ⟨0, Nat.zero_lt_one⟩

private theorem reinspireSingleServerCPIR_query (F : ReInsPIReFamily) (N W κ : ℕ) (idx : Fin N) :
    (reinspireSingleServerCPIR F N W).query κ idx =
      reinspireQuerySamp F N
        (fun k r => if r = idx then ((F.q k / F.p : ℕ) : ZMod (F.q k)) else 0) κ := by rfl

/-- Exact server response on an encoded `(kb, qs)` client query view. -/
theorem reinspireSingleServerCPIR_answer_encode (F : ReInsPIReFamily) (N W κ : ℕ)
    [NeZero (F.q κ)] (D : Fin N → Fin W → ZMod F.p)
    (kb : InspiRING.KeyBundle (F.d κ) (F.q κ) (F.ℓ κ))
    (qs : InspiRING.LWEQueries N (F.d κ) (F.q κ)) :
    (reinspireSingleServerCPIR F N W).answer κ D (InspiRING.encodeClientView (kb, qs)) =
      encodeReInsPIReDownload (F.singleParams N W κ)
        (reinspireAnswer (F.singleParams N W κ) (fun _ => D) (fun _ => qs.masks)
          ⟨kb, fun _ => qs.bodies⟩) := by
  change encodeReInsPIReDownload (F.singleParams N W κ) _ = _
  rw [decodeClientView_encode]

/-- Exact client reconstruction on an encoded secret state `polyResidues s.coeffs`. -/
theorem reinspireSingleServerCPIR_reconstruct_encode (F : ReInsPIReFamily) (N W κ : ℕ)
    [NeZero (F.q κ)] (idx : Fin N) (s : Negacyclic (ZMod (F.q κ)) (F.d κ))
    (aWord : List Bool) :
    (reinspireSingleServerCPIR F N W).reconstruct κ idx
        (encList encNat (polyResidues s.coeffs)) aWord =
      reinspireDecode (F.singleParams N W κ) s
        (decodeReInsPIReDownload (F.singleParams N W κ) aWord) ⟨0, Nat.zero_lt_one⟩ := by
  change reinspireDecode (F.singleParams N W κ) _ _ _ = _
  rw [Decoder.decode_enc, decodePolyResidues_polyResidues]

/-- **`PartitionedCPIR` instantiation of ReInsPIRe** (`P` independent single-table `P = 1`
instances: each partition `c` samples its own fresh 2-KSK InspiRING bundle and packs
`⌈W / d⌉` response ciphertexts; contrast Section 2's multi-table scheme which shares one key
bundle across all `P` tables into `⌈(P * W) / d⌉` blocks). -/
noncomputable def reinspirePartitionedCPIR (F : ReInsPIReFamily) {P : ℕ}
    (N : Fin P → ℕ) (W : ℕ) : PartitionedCPIR P (fun c => Fin (N c)) (Fin W → ZMod F.p) where
  proto c := reinspireSingleServerCPIR F (N c) W

/-- Unfolding equation for `(reinspirePartitionedCPIR F N W).proto c`. -/
theorem reinspirePartitionedCPIR_proto (F : ReInsPIReFamily) {P : ℕ}
    (N : Fin P → ℕ) (W : ℕ) (c : Fin P) :
    (reinspirePartitionedCPIR F N W).proto c = reinspireSingleServerCPIR F (N c) W := by rfl

private theorem computableInPolyTime_oneHotMsg (F : ReInsPIReFamily) (N : ℕ)
    (hq : ComputableInPolyTime F.q encUnary encNat) (idx : Fin N) :
    ComputableInPolyTime (fun κ => InspiRING.msgCoeffs
        (fun r : Fin N => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0))
      encUnary (encList encNat) := by
  have heq : (fun κ => InspiRING.msgCoeffs
      (fun r : Fin N => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0)) =
      fun κ => (List.range N).map fun r => if r = idx.val then (F.q κ / F.p) % F.q κ else 0 := by
    funext κ; apply List.ext_getElem (by simp [InspiRING.msgCoeffs]) fun r _ _ => ?_
    simp only [InspiRING.msgCoeffs, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    by_cases hri : r = idx.val
    · simp [hri, ZMod.val_natCast]
    · simp [Fin.ext_iff, hri]
  suffices h : ∀ k : ℕ, ComputableInPolyTime
      (fun κ => (List.range N).map fun r => if r = k then (F.q κ / F.p) % F.q κ else 0)
      encUnary (encList encNat) from heq ▸ h idx.val
  intro k
  have hk : ComputableInPolyTime (fun _ : ℕ × ℕ => k) (encProd encUnary encUnary) encUnary :=
    .const k
  realize_ppt

private theorem support_replicate_choose {α β : Type} {p : ProbComp α} {n : ℕ}
    {P : β → Prop} {g : β → α} {l : List α}
    (h1 : ∀ x ∈ (ProbComp.eval p).support, ∃ y, P y ∧ g y = x)
    (hl : l ∈ (ProbComp.eval (OracleComp.replicate n p)).support) :
    ∃ f : Fin n → β, (∀ i, P (f i)) ∧ (List.ofFn fun i => g (f i)) = l := by
  obtain ⟨hlen, hall⟩ := (ProbComp.mem_support_replicate_iff n p l).mp hl
  choose f hf hgf using fun i : Fin n => h1 (l[i.val]'(by omega)) (hall _ (List.getElem_mem _))
  exact ⟨f, hf, List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [hgf ⟨i, by omega⟩]⟩

private theorem mem_support_sampleModNat_val {q w x : ℕ}
    (hx : x ∈ (ProbComp.eval (ProbComp.sampleModNat w q)).support) :
    ∃ z : ZMod q, z.val = x := by
  rw [ProbComp.eval_sampleModNat_eq_map_val, ProbComp.eval_map, PMF.mem_support_map_iff] at hx
  obtain ⟨z, _, rfl⟩ := hx; exact ⟨z, rfl⟩

private theorem mem_support_sampleCbdResidue {q η x : ℕ} [NeZero q]
    (hx : x ∈ (ProbComp.eval (sampleCbdResidue q η)).support) :
    ∃ z : ℤ, |z| ≤ η ∧ (z : ZMod q).val = x := by
  rw [eval_sampleCbdResidue, eval_sampleCbdZMod, ReInsPIReFamily.cbdZModLaw,
    PMF.mem_support_map_iff] at hx
  obtain ⟨_, ha, rfl⟩ := hx; rw [PMF.mem_support_map_iff] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  have hbd := Int.ofNat_le.mpr ((ProbComp.mem_support_sampleCenteredBinomial_iff η z).mp hz)
  exact ⟨z, by simpa only [← Int.natCast_natAbs] using hbd, rfl⟩

private theorem mem_support_rep_modPoly {d q w : ℕ} {L : List ℕ}
    (hL : L ∈ (ProbComp.eval (OracleComp.replicate d (ProbComp.sampleModNat w q))).support) :
    ∃ p : Negacyclic (ZMod q) d, polyResidues p.coeffs = L := by
  obtain ⟨f, _, rfl⟩ := support_replicate_choose
    (fun x hx => by obtain ⟨z, hz⟩ := mem_support_sampleModNat_val hx; exact ⟨z, trivial, hz⟩) hL
  exact ⟨Negacyclic.ofCoeffs f, rfl⟩

private theorem mem_support_rep_cbdPoly {d q η : ℕ} [NeZero q] {L : List ℕ}
    (hL : L ∈ (ProbComp.eval (OracleComp.replicate d (sampleCbdResidue q η))).support) :
    ∃ p : Negacyclic ℤ d,
      (∀ i, |p.coeffs i| ≤ η) ∧ polyResidues (castPoly (q := q) p).coeffs = L := by
  obtain ⟨f, hf, rfl⟩ := support_replicate_choose (fun _ => mem_support_sampleCbdResidue) hL
  exact ⟨Negacyclic.ofCoeffs f, hf, by simp [polyResidues, coeffs_mapPoly]⟩

private theorem mem_support_reinspireQuerySamp (F : ReInsPIReFamily) (N κ : ℕ) [NeZero (F.q κ)]
    (msg : (k : ℕ) → Fin N → ZMod (F.q k)) (sW qWord : List Bool)
    (hsamp : (sW, qWord) ∈ (ProbComp.eval (reinspireQuerySamp F N msg κ)).support) :
    ∃ (s_int : Negacyclic ℤ (F.d κ)) (kb : InspiRING.KeyBundle (F.d κ) (F.q κ) (F.ℓ κ))
      (e5 eNeg : Fin (F.ℓ κ) → Negacyclic ℤ (F.d κ))
      (a : Fin N → Fin (F.d κ) → ZMod (F.q κ)) (e : Fin N → ℤ),
      (∀ i, |s_int.coeffs i| ≤ F.secretBound κ) ∧
      InspiRING.IsKeyBundle (F.bDec κ) (castPoly (q := F.q κ) s_int) kb e5 eNeg ∧
      (∀ j i, |(e5 j).coeffs i| ≤ F.ηKsk κ) ∧ (∀ j i, |(eNeg j).coeffs i| ≤ F.ηKsk κ) ∧
      (∀ r, |e r| ≤ F.ηE κ) ∧
      sW = encList encNat (polyResidues (castPoly (q := F.q κ) s_int).coeffs) ∧
      qWord = InspiRING.encodeClientView (kb,
        InspiRING.encryptLWEQueries (castPoly (q := F.q κ) s_int) a
          (fun r => (e r : ZMod (F.q κ))) (msg κ)) := by
  supp_cases hsamp [reinspireQuerySamp, sampleKeyBundleWord, sampleQueriesWord] with
    ⟨sL, hsL, kbW, ⟨kskA2L, hkskA2, e2L, he2L, rfl⟩, qW, ⟨aL, haL, eL, heL, rfl⟩, rfl, rfl⟩
  obtain ⟨s_int, hs_bd, hsL_eq⟩ : ∃ s_int : Negacyclic ℤ (F.d κ),
      (∀ i, |s_int.coeffs i| ≤ F.secretBound κ) ∧
      polyResidues (castPoly (q := F.q κ) s_int).coeffs = sL := by
    cases hopt : F.ηS with
    | none =>
      simp only [sampleSecretResidues, hopt] at hsL
      obtain ⟨sp, rfl⟩ := mem_support_rep_modPoly hsL
      exact ⟨Negacyclic.ofCoeffs fun i => (sp.coeffs i).valMinAbs, fun i => by
        simpa only [ReInsPIReFamily.secretBound, hopt, Negacyclic.coeffs_ofCoeffs,
          ← Int.natCast_natAbs] using Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (sp.coeffs i)),
        by simp [polyResidues, coeffs_mapPoly]⟩
    | some η =>
      simp only [sampleSecretResidues, hopt] at hsL
      obtain ⟨s_int, hbd, rfl⟩ := mem_support_rep_cbdPoly hsL
      exact ⟨s_int, fun i => by simpa [ReInsPIReFamily.secretBound, hopt] using hbd i, rfl⟩
  let s := castPoly (q := F.q κ) s_int
  obtain ⟨kskA2, _, hkskA2_eq⟩ := support_replicate_choose (fun _ hL => support_replicate_choose
    (fun _ h => by obtain ⟨p, hp⟩ := mem_support_rep_modPoly h; exact ⟨p, trivial, hp⟩) hL) hkskA2
  obtain ⟨e2, he2_bd, he2_eq⟩ := support_replicate_choose
    (fun _ hL => support_replicate_choose (fun _ => mem_support_rep_cbdPoly) hL) he2L
  obtain ⟨afP, _, ha_eq⟩ := support_replicate_choose
    (fun _ h => by obtain ⟨p, hp⟩ := mem_support_rep_modPoly h; exact ⟨p, trivial, hp⟩) haL
  obtain ⟨ef, hef_bd, heL_eq⟩ :=
    support_replicate_choose (fun _ => mem_support_sampleCbdResidue) heL
  let kb : InspiRING.KeyBundle (F.d κ) (F.q κ) (F.ℓ κ) :=
    ⟨⟨fun j => ⟨kskA2 0 j, kskA2 0 j * s + (2 ^ (j.val * F.bDec κ) : ZMod (F.q κ)) •
        galoisAutomorph 5 odd_five s + castPoly (e2 0 j)⟩⟩,
     ⟨fun j => ⟨kskA2 1 j, kskA2 1 j * s + (2 ^ (j.val * F.bDec κ) : ZMod (F.q κ)) •
        galoisAutomorph (2 * 2 ^ F.m κ - 1) (odd_two_mul_two_pow_sub_one (F.m κ)) s +
          castPoly (e2 1 j)⟩⟩⟩
  have hkb_w := buildKeyBundleWord_eq (b_dec := F.bDec κ) s kskA2 (fun k j => castPoly (e2 k j))
  rw [hsL_eq, hkskA2_eq, he2_eq] at hkb_w
  have hq_w := buildQueriesWord_eq s (fun r => (afP r).coeffs)
    (fun r => (ef r : ZMod (F.q κ))) (msg κ)
  rw [hsL_eq, ha_eq, heL_eq] at hq_w
  refine ⟨s_int, kb, e2 0, e2 1, fun r => (afP r).coeffs, ef, hs_bd,
    ⟨fun _ => by simp only [kb, Ciphertext.phase]; rw [add_assoc, add_sub_cancel_left],
     fun _ => by simp only [kb, Ciphertext.phase]; rw [add_assoc, add_sub_cancel_left]⟩,
    he2_bd 0, he2_bd 1, hef_bd, congrArg (encList encNat) hsL_eq.symm, ?_⟩
  change encProd encBits encBits _ =
    encProd encBits encBits (InspiRING.encodeKeyBundle kb, InspiRING.encodeLWEQueries _)
  rw [hkb_w, hq_w]

private theorem isCorrect_reinspireSingleServerCPIR (F : ReInsPIReFamily) (N W : ℕ)
    (hmargin : F.ValidMargin N W) : (reinspireSingleServerCPIR F N W).IsCorrect := by
  rw [SingleServerCPIR.isCorrect_iff_forall_mem_support]
  intro κ D idx out hout; rcases hmargin κ with ⟨hval, hnoise⟩
  let : NeZero (F.q κ) := hval.neZero_q
  let : NeZero (F.qA κ) := ⟨hval.qAPos.ne'⟩; let : NeZero (F.qB κ) := ⟨hval.qBPos.ne'⟩
  rw [SingleServerCPIR.run_eq, reinspireSingleServerCPIR_query] at hout
  supp_cases hout with ⟨⟨sW, qWord⟩, hsupp, hout_eq⟩
  obtain ⟨s_int, kb, e5, eNeg, a, e, hs_bd, hkb, he5, heNeg, he_bd, rfl, rfl⟩ :=
    mem_support_reinspireQuerySamp F N κ _ sW qWord hsupp
  rw [hout_eq, reinspireSingleServerCPIR_answer_encode,
    reinspireSingleServerCPIR_reconstruct_encode, decodeReInsPIReDownload_encode]
  have hmax : (F.singleParams N W κ).maxHeight = N :=
    Finset.sup_const (s := (Finset.univ : Finset (Fin 1))) Finset.univ_nonempty N
  have hqry : (⟨kb, fun _ => (InspiRING.encryptLWEQueries (castPoly (q := F.q κ) s_int) a
      (fun r => (e r : ZMod (F.q κ)))
      (fun r => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0)).bodies⟩ :
      ReInsPIReQuery (F.singleParams N W κ)) =
      reinspireQuery (F.singleParams N W κ) (castPoly (q := F.q κ) s_int) kb
        (fun _ => a) (fun _ => e) (fun _ => idx) := by
    rw [reinspireQuery_eq]; rfl
  have hmasks : (fun _ : Fin 1 => (InspiRING.encryptLWEQueries (castPoly (q := F.q κ) s_int) a
      (fun r => (e r : ZMod (F.q κ)))
      (fun r => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0)).masks) =
      fun _ => a := rfl
  rw [hqry, hmasks]
  exact congrFun (reinspire_correct (F.singleParams N W κ) hval (F.secretBound κ) (F.ηKsk κ)
    (F.ηE κ) s_int hs_bd kb e5 eNeg hkb he5 heNeg (fun _ => D) (fun _ => a) (fun _ => e)
    (fun _ => he_bd) (fun _ => idx) (by rw [hmax]; exact hnoise)) ⟨0, Nat.zero_lt_one⟩

/-- Original `PartitionedCPIR` instantiation of ReInsPIRe (`t = 1`), proved zero-error
correct and uniform strict-PPT under our novel `InspiRING.AutomorphCircularSecure` assumption and
rank-1 `DecisionModuleLWEWith` (`P` independent `P = 1` instances; pairwise static `IsCompPrivate`
for an honest-but-curious server at fixed `(P, N, W)`, with `qA = q` for `ηS = none`, `q ≥ 3`). -/
theorem reinspire_isPartitionedCPIR_of_automorphCircularSecure (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] {P : ℕ} (N : Fin P → ℕ) (W : ℕ) (hF : F.IsPolyTime)
    (hmargin : ∀ c : Fin P, F.ValidMargin (N c) W)
    (hcirc : ∀ c : Fin P, InspiRING.AutomorphCircularSecure F.m (fun _ => N c) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N c) κ))
    (hlwe : ∀ c : Fin P, DecisionModuleLWEWith (fun _ => N c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ)
      (fun κ => F.queryErrorLaw (N c) κ)) :
    let S := reinspirePartitionedCPIR F N W
    (∀ κ (D : PartitionedDB P (fun c => Fin (N c)) (Fin W → ZMod F.p)) idx,
      ProbComp.eval (batchRun S κ D idx) = PMF.pure (fun c => D c (idx c))) ∧
    (∀ c : Fin P, (S.proto c).IsCompPrivate) ∧
    (∀ c i, IsPPTOn encUnary encBits (fun κ => (S.proto c).serverQuery κ i)) :=
  ⟨isCorrect_partitionedCPIR _ fun c => by
      rw [reinspirePartitionedCPIR_proto]
      exact isCorrect_reinspireSingleServerCPIR F (N c) W (hmargin c),
   fun c i₀ i₁ => by
     simp only [reinspirePartitionedCPIR_proto, SingleServerCPIR.serverQuery_eq,
       reinspireSingleServerCPIR_query]
     exact reinspireServerQuerySamp_indistinguishable F (N c) _ _ hF
       (computableInPolyTime_oneHotMsg F (N c) hF.q_poly i₀)
       (computableInPolyTime_oneHotMsg F (N c) hF.q_poly i₁) (hcirc c) (hlwe c),
   fun c i => (isPPTOn_reinspireServerQuerySamp F (N c) _ hF
       (computableInPolyTime_oneHotMsg F (N c) hF.q_poly i)).congr fun κ => by
     rw [reinspirePartitionedCPIR_proto, SingleServerCPIR.serverQuery_eq,
       reinspireSingleServerCPIR_query]⟩

/-- Original 1-round Palette and 2-round adaptive Palette² privacy under our novel
`InspiRING.AutomorphCircularSecure` assumption and rank-1 `DecisionModuleLWEWith`, supporting
short CBD secrets with lossy `(q_a, q_b)` modulus switching (`P` independent `P = 1` instances;
honest-but-curious server, fixed `(P₁, P₂, N₁, N₂, W₁, W₂)`, fixed `D₁`, fixed `(i₁, i₁')`,
with `qA = q` for `ηS = none` when `q ≥ 3`). -/
theorem reinspire_palette_and_palette2_private_with_of_automorphCircularSecure
    (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] {P₁ P₂ : ℕ} (N₁ : Fin P₁ → ℕ) (N₂ : Fin P₂ → ℕ)
    (W₁ W₂ : ℕ) (nextIdx : (Fin P₁ → Fin W₁ → ZMod F.p) → (c : Fin P₂) → Fin (N₂ c))
    (hF : F.IsPolyTime) (hmargin₁ : ∀ c : Fin P₁, F.ValidMargin (N₁ c) W₁)
    (hmargin₂ : ∀ c : Fin P₂, F.ValidMargin (N₂ c) W₂)
    (hcirc₁ : ∀ c : Fin P₁, InspiRING.AutomorphCircularSecure F.m (fun _ => N₁ c) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₁ c) κ))
    (hcirc₂ : ∀ c : Fin P₂, InspiRING.AutomorphCircularSecure F.m (fun _ => N₂ c) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₂ c) κ))
    (hlwe₁ : ∀ c : Fin P₁, DecisionModuleLWEWith (fun _ => N₁ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw (N₁ c) κ))
    (hlwe₂ : ∀ c : Fin P₂, DecisionModuleLWEWith (fun _ => N₂ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw (N₂ c) κ)) :
    let S₁ := reinspirePartitionedCPIR F N₁ W₁; let S₂ := reinspirePartitionedCPIR F N₂ W₂
    S₁.toSingleServerCPIR.IsCompPrivate ∧
    (∀ κ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p))
      (D₂ : PartitionedDB P₂ (fun c => Fin (N₂ c)) (Fin W₂ → ZMod F.p)) i₁,
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p)) i₁ i₁',
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encProd encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encProd encBits encBits))) := by
  obtain ⟨_, hpriv₁, hppt₁⟩ :=
    reinspire_isPartitionedCPIR_of_automorphCircularSecure F N₁ W₁ hF hmargin₁ hcirc₁ hlwe₁
  obtain ⟨_, hpriv₂, hppt₂⟩ :=
    reinspire_isPartitionedCPIR_of_automorphCircularSecure F N₂ W₂ hF hmargin₂ hcirc₂ hlwe₂
  have hc₁ := fun c => isCorrect_reinspireSingleServerCPIR F (N₁ c) W₁ (hmargin₁ c)
  exact ⟨isCompPrivate_toSingleServerCPIR _ hpriv₁ hppt₁,
    fun κ D₁ D₂ i₁ => twoHopRun_partitionedCPIR_correct _ _ nextIdx hc₁
      (fun c => isCorrect_reinspireSingleServerCPIR F (N₂ c) W₂ (hmargin₂ c)) κ D₁ D₂ i₁,
    fun D₁ i₁ i₁' => isCompPrivate_twoHop_partitionedCPIR _ _ nextIdx hc₁
      hpriv₁ hpriv₂ hppt₁ hppt₂ D₁ i₁ i₁'⟩

/-- Original 1-round Palette and 2-round adaptive Palette² privacy from standard rank-1
`DecisionModuleLWE` and our novel `InspiRING.AutomorphCircularSecure` assumption
(`ηS = none`, `P` independent `P = 1` instances; honest-but-curious server, fixed
`(P₁, P₂, N₁, N₂, W₁, W₂)`, fixed `D₁`, fixed `(i₁, i₁')`, with `qA = q` for `q ≥ 3`). -/
theorem reinspire_palette_and_palette2_private_of_automorphCircularSecure
    (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] (hunif : F.ηS = none) {P₁ P₂ : ℕ}
    (N₁ : Fin P₁ → ℕ) (N₂ : Fin P₂ → ℕ) (W₁ W₂ : ℕ)
    (nextIdx : (Fin P₁ → Fin W₁ → ZMod F.p) → (c : Fin P₂) → Fin (N₂ c)) (hF : F.IsPolyTime)
    (hmargin₁ : ∀ c : Fin P₁, F.ValidMargin (N₁ c) W₁)
    (hmargin₂ : ∀ c : Fin P₂, F.ValidMargin (N₂ c) W₂)
    (hcirc₁ : ∀ c : Fin P₁, InspiRING.AutomorphCircularSecure F.m (fun _ => N₁ c) F.q F.bDec F.ℓ
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)))
      (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₁ c) κ))
    (hcirc₂ : ∀ c : Fin P₂, InspiRING.AutomorphCircularSecure F.m (fun _ => N₂ c) F.q F.bDec F.ℓ
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)))
      (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₂ c) κ))
    (hlwe₁ : ∀ c : Fin P₁, DecisionModuleLWE (fun _ => N₁ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.queryNoiseLaw κ))
    (hlwe₂ : ∀ c : Fin P₂, DecisionModuleLWE (fun _ => N₂ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.queryNoiseLaw κ)) :
    let S₁ := reinspirePartitionedCPIR F N₁ W₁; let S₂ := reinspirePartitionedCPIR F N₂ W₂
    S₁.toSingleServerCPIR.IsCompPrivate ∧
    (∀ κ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p))
      (D₂ : PartitionedDB P₂ (fun c => Fin (N₂ c)) (Fin W₂ → ZMod F.p)) i₁,
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p)) i₁ i₁',
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encProd encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encProd encBits encBits))) := by
  have hsec : (fun κ => F.secretLaw κ) =
      fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
    funext fun κ => by simp [ReInsPIReFamily.secretLaw, hunif]
  exact reinspire_palette_and_palette2_private_with_of_automorphCircularSecure F N₁ N₂ W₁ W₂
    nextIdx hF hmargin₁ hmargin₂ (fun c => by simpa only [hsec] using hcirc₁ c)
    (fun c => by simpa only [hsec] using hcirc₂ c)
    (fun c => by simpa only [hsec, ReInsPIReFamily.queryErrorLaw] using
      (decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp (hlwe₁ c))
    (fun c => by simpa only [hsec, ReInsPIReFamily.queryErrorLaw] using
      (decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp (hlwe₂ c))

end Cslib.Crypto.Protocols.PIR.Computational
