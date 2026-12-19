/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxySignature.ForkPass
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Two-Order Forking Adversary for Proxy Signatures

This module constructs the strict-PPT two-order forking discrete-logarithm extractor
`Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyForkingAdversary` and its uniform PPT
certificate `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_proxyForkingAdversary`, together
with its two internal extraction branches under `Cslib.Crypto.ProxySignature.Internal`:

* `proxyForkE1`: two-pass extractor for the `iM < iW` query order (forking at `iW`).
* `proxyForkInnerBranch` and `proxyForkE2`: four-pass nested extractor for the `iW < iM` query
  order (inner forking at `iM`, outer rewinding at `iW`).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyForkingAdversary`: strict-PPT two-order
  forking discrete-logarithm adversary.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_proxyForkingAdversary`: strict-PPT
  certificate for `proxyForkingAdversary`.
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.ProxySignature Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Turing.MultiTapeTM

namespace ProxySignature.Internal

private abbrev encTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

private abbrev encE1In (F : DecodablePrimeOrderGroupFamily) :
    (ℕ × F.Desc × ℕ × List Bool × List Bool × List (List Bool × List Bool × List Bool)) ↪
      List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encUnary
    (encProd encBits (encProd encBits (encList encTriple)))))

/-- Two-pass extractor for the `iM < iW` query order: runs `proxyForkPass` once, forks the
hash-answer tape at `out₁.tagW - 1`, and extracts `xO` from the two proxy signatures. -/
@[expose] noncomputable def proxyForkE1 (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD m : ℕ) (d : F.Desc) (n : ℕ) (keysWord tape : List Bool)
    (trs : List (List Bool × List Bool × List Bool)) : ProbComp (List Bool) := do
  let q := savedCoinBudget c e keyC keyD n + 2
  let ans₁ ← OracleComp.replicate q (BitString.sampleList m)
  let out₁ ← F.proxyForkPass machine c e keyC keyD d ⟨n, keysWord, tape, ⟨trs, ans₁⟩⟩
  let ans₁' ← OracleComp.replicate q (BitString.sampleList m)
  let jW := out₁.tagW - 1
  let out₂ ← F.proxyForkPass machine c e keyC keyD d
    ⟨n, keysWord, tape, ⟨trs, ans₁.take jW ++ ans₁'.drop jW⟩⟩
  let n₁ := ofBits out₁.chalM * ofBits out₁.chalW
  let n₂ := ofBits out₂.chalM * ofBits out₂.chalW
  pure (F.proxyExtractOriginalSk d n₁.bits out₁.sigS n₂.bits out₂.sigS)

private theorem isPPTOn_proxyForkE1 (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encE1In F) encBits
      (fun x => proxyForkE1 F machine c e keyC keyD x.1 x.2.1 x.2.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have := @isPPTOn_sampleList
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := F.isPPTOn_proxyForkPass machine c e keyC keyD
  have := @encSchnorrForkBanks_mk_polyTime
  have := @encProxyForkPassInput_mk_polyTime
  realize_ppt [proxyForkE1]

/-- Inner two-pass branch of the `iW < iM` extractor: fixes the answer prefix `pre.take g` and
challenge `t` at index `g`, forks the post-`g` suffix at `outA.tagM - (g + 2)`, and returns the
resolved `H_w` challenge together with the extracted proxy secret scalar. -/
@[expose] noncomputable def proxyForkInnerBranch (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD m : ℕ) (d : F.Desc) (n : ℕ) (keysWord tape : List Bool)
    (trs : List (List Bool × List Bool × List Bool)) (g : ℕ)
    (pre : List (List Bool)) (t : List Bool) : ProbComp (List Bool × List Bool) := do
  let q := savedCoinBudget c e keyC keyD n + 2
  let r ← OracleComp.replicate q (BitString.sampleList m)
  let r' ← OracleComp.replicate q (BitString.sampleList m)
  let ansA := pre.take g ++ t :: r.take (q - (g + 1))
  let outA ← F.proxyForkPass machine c e keyC keyD d ⟨n, keysWord, tape, ⟨trs, ansA⟩⟩
  let j := outA.tagM - (g + 2)
  let ansB := pre.take g ++ t :: (r.take j ++ r'.drop j).take (q - (g + 1))
  let outB ← F.proxyForkPass machine c e keyC keyD d ⟨n, keysWord, tape, ⟨trs, ansB⟩⟩
  pure (outA.chalW, F.proxyExtractOriginalSk d outA.chalM outA.sigS outB.chalM outB.sigS)

private theorem isPPTOn_proxyForkInnerBranch (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn
      (encProd (encE1In F) (encProd encUnary (encProd (encList encBits) encBits)))
      (encProd encBits encBits)
      (fun x => proxyForkInnerBranch F machine c e keyC keyD x.1.1 x.1.2.1 x.1.2.2.1
        x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2) := by
  have := @isPPTOn_sampleList
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := F.isPPTOn_proxyForkPass machine c e keyC keyD
  have := @encSchnorrForkBanks_mk_polyTime
  have := @encProxyForkPassInput_mk_polyTime
  realize_ppt [proxyForkInnerBranch]

/-- Four-pass nested extractor for the `iW < iM` query order: samples a shared answer prefix `pre`
and two independent `H_w` challenges `t₁, t₂`, runs `proxyForkInnerBranch` on each to extract two
proxy secrets, and recovers `xO` from their difference. -/
@[expose] noncomputable def proxyForkE2 (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD m : ℕ) (d : F.Desc) (n : ℕ) (keysWord tape : List Bool)
    (trs : List (List Bool × List Bool × List Bool)) (g : ℕ) : ProbComp (List Bool) := do
  let q := savedCoinBudget c e keyC keyD n + 2
  let pre ← OracleComp.replicate q (BitString.sampleList m)
  let t₁ ← BitString.sampleList m
  let t₂ ← BitString.sampleList m
  let p₁ ← proxyForkInnerBranch F machine c e keyC keyD m d n keysWord tape trs g pre t₁
  let p₂ ← proxyForkInnerBranch F machine c e keyC keyD m d n keysWord tape trs g pre t₂
  pure (F.proxyExtractOriginalSk d p₁.1 p₁.2 p₂.1 p₂.2)

private theorem isPPTOn_proxyForkE2 (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd (encE1In F) encUnary) encBits
      (fun x => proxyForkE2 F machine c e keyC keyD x.1.1 x.1.2.1 x.1.2.2.1
        x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2) := by
  have := @isPPTOn_sampleList
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := isPPTOn_proxyForkInnerBranch F machine c e keyC keyD
  realize_ppt [proxyForkE2]

end ProxySignature.Internal

namespace DecodablePrimeOrderGroupFamily

open ProxySignature.Internal

/-- Strict-PPT two-order forking discrete-logarithm adversary built from a word-level proxy
signature forger `machine`. Samples a selector bit choosing between the 2-pass `iM < iW`
extractor (`proxyForkE1`) and the 4-pass `iW < iM` nested extractor (`proxyForkE2`). -/
@[expose] noncomputable def proxyForkingAdversary (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let d := input.1
  let pkO := input.2
  let m := width n
  let budget := savedCoinBudget c e keyC keyD n
  let q := budget + 2
  let modeBits ← BitString.sampleList 1
  let kp ← F.schnorrSigKeyGen n d
  let tape ← BitString.sampleList budget
  let trs ← OracleComp.replicate (2 * budget) (F.schnorrSimulatedTranscript n d pkO m)
  let g ← ProbComp.sampleDyadicIndex q
  let keysWord := encProxyWarrantKeys { pkO := pkO, pkP := kp.1, skP := kp.2 }
  if g < q then
    if modeBits.headD false then
      proxyForkE2 F machine c e keyC keyD m d n keysWord tape trs g
    else
      proxyForkE1 F machine c e keyC keyD m d n keysWord tape trs
  else
    pure []

/-- `proxyForkingAdversary` runs in strict probabilistic polynomial time when `width` is
computable in polynomial time. -/
theorem isPPTOn_proxyForkingAdversary (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.proxyForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have := @isPPTOn_sampleList
  have := @isPPTOn_sampleDyadicIndex
  have := F.isPPTOn_schnorrSigKeyGen
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := @encProxyWarrantKeys_mk_polyTime
  have := isPPTOn_proxyForkE1 F machine c e keyC keyD
  have := isPPTOn_proxyForkE2 F machine c e keyC keyD
  have htr : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encTriple
      (fun input : ℕ × F.Desc × List Bool =>
        F.schnorrSimulatedTranscript input.1 input.2.1 input.2.2 (width input.1)) :=
    F.isPPTOn_schnorrSimulatedTranscript (by polytime) (by polytime) (by polytime) (by polytime)
  realize_ppt [proxyForkingAdversary]

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
