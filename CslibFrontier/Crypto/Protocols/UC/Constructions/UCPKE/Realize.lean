/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup.Decodable
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.Encryption.DecryptionBound
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Admissible-Tester UC Emulation of Public-Key Encryption from IND-CCA2

This module establishes admissible-tester computational UC emulation over `pkeSourceProfile` for
the canonical public-key encryption protocol `pkeProtocol E` against `fpke E.validMsg E.dummy`—the
`cslib-frontier` single-session, pull-port variant of plain $\mathcal{F}_{\mathrm{pke}}$ (see
`CslibFrontier.Crypto.Protocols.UC.Functionality.PKE` for exact observable differences from the
Canetti–Herzog 2011, Appendix B.2, Figure 14 functionality: first-write-wins ciphertext collisions,
recording only honest-owner encryptions under the registered key, and per-request backdoor
delivery where `pkeSim E` serves unrecorded decryption misses with its saved secret key). The
emulation theorems here are original results in `cslib-frontier`'s pull-based strict-PPT UC model,
motivated by the IND-CCA2 characterization of $\mathcal{F}_{\mathrm{pke}}$; no unrestricted ITM UC
theorem is claimed (#5293, #8377).

Given a perfectly correct, strict-PPT `WordPKEScheme` `E` satisfying `E.LeakagePPT` and
single-challenge `Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt`:

* Every strict-PPT adversary `A` is eligible in `pkeSourceProfile E control`.
* For static corruption sets with `(0 : Fin 2) ∈ C` (`{0}` and `{0, 1}`), every strict-PPT
  environment `Z` is admitted unconditionally, and the real and ideal output laws agree identically
  (`advantage = 0`) by `eval_exec_pkeProtocol_of_mem` (without using `E.Correct`, `INDCCA2On`,
  `AdversaryCap`, or `PKEReplyFit`). **Sealed-key corruption model:** `pkeProtocol E` ignores `C`,
  seals `(pk, sk)` inside `RealPKEState` (`pending0` before `.deliver0`, `keys` thereafter), and
  discards key-generation coins without exposing them on any port, so a statically corrupted
  decryptor (`(0 : Fin 2) ∈ C`) is controlled only through party `0`'s typed input/output port via
  `corruptRouter C`: it neither learns `sk` or key-generation coins nor chooses `pk` (honest
  `E.keyGen κ` still runs), and can only invoke `E.decrypt κ sk c` black-box through
  `.decrypt`/`.deliver0`/`.poll` (strictly weaker than Canetti–Herzog Byzantine decryptor
  corruption with key exposure).
* For static corruption sets with `(0 : Fin 2) ∉ C` (`∅` and `{1}`), `pkeSourceProfile E control`
  restricts to strict-PPT environments `Z` satisfying `Computational.AdversaryCap` and `PKEReplyFit`
  (polynomial-time `Computational.ReplyCap` bounds on both the real protocol `pkeProtocol E` and
  the ideal execution `execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E)` running the
  designated simulator `pkeSim E`, so the admitted tester class depends on `pkeSim E`; tracked in
  #5293 and #8377). Absorbing `A` into `Z`, combining the two endpoint caps via `max`, lowering
  both endpoints directly, compiling to a saved-coin `MultiTapePTM` via
  `IsOraclePPTOn.exists_savedCoins`, and telescoping `hybridWordGame` from `0` to the polynomial
  query budget `savedCoinBudget` via `Game.succProbability_hybrid_reduction` reduces the UC
  distinguishing advantage with loss `dyadicSize (hops κ)` to a single uniform strict-PPT 1CCA
  adversary `pkeCCA2Adversary` (certified by `isPPT_pkeCCA2Adversary`).

The module also specializes the generic theorem to standard bit-word `Encryption.WordINDCCA2`
(`fpkeWord`) and instantiates it in the standard model with multiplicative Cramer–Shoup over any
`DecodablePrimeOrderGroupFamily` under DDH for the fixed description family (which also discharges
the negligible inverse group order via `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`)
and full collision resistance of `F.withKey.cramerShoupHashMod H` on well-formed inputs (as in
`DecodablePrimeOrderGroupFamily.DDH.indcca2On_cramerShoup`; see #5293 and #8377).

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeTargetProfile`: ideal-world computational UC profile for `fpke`,
  unconstrained beyond strict PPT of the simulator and environment.
* `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme`: bundles multiplicative Cramer–Shoup over
  a `DecodablePrimeOrderGroupFamily` as a `WordPKEScheme` with `F.isElem` validity and constant
  generator-encoding leakage `dummy`.

## Main results

* `Cslib.Crypto.Protocols.UC.witness_pkeProtocol`: designated `Computational.Witness` showing
  `compSim (pkeSim E) A` witnesses emulation of `fpke E.validMsg E.dummy` by `pkeProtocol E` for
  every strict-PPT adversary `A` and every tester admitted by `pkeSourceProfile E control`.
* `Cslib.Crypto.Protocols.UC.emulatesOn_pkeProtocol_admissibleTesters`: `Computational.EmulatesOn`
  over `pkeSourceProfile E control` for any perfectly correct, strict-PPT, `INDCCA2On`-secure
  `WordPKEScheme`.
* `Cslib.Crypto.Protocols.UC.emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`: direct
  specialization to `Encryption.WordINDCCA2` and `fpkeWord` (all bit strings valid, length-only
  leakage).
* `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme_isPPT`,
  `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme_leakagePPT`,
  `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme_correct`: strict-PPT, leakage-efficiency,
  and perfect decryption correctness properties of `cramerShoupWordPKEScheme`.
* `Cslib.Crypto.Protocols.UC.emulatesOn_cramerShoup_admissibleTesters`: concrete standard-model
  admissible-tester UC emulation of `fpke` by multiplicative Cramer–Shoup over `pkeSourceProfile`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74), for the
  PID-wise static-corruption and delayed-output conventions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14), for the plain
  $\mathcal{F}_{\mathrm{pke}}$ functionality that `fpke` adapts.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 12.1 and 12.5, and Exercise 12.27 (printed pp. 467–469,
  489–493, 521–522).
* [R. Cramer, V. Shoup, *A Practical Public Key Cryptosystem Provably Secure against Adaptive
  Chosen Ciphertext Attack*][CramerShoup1998], Section 3.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Sections 6.1–6.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ideal-world target profile -/

/-- Library construction (no cited definition): ideal-world computational UC profile for `fpke`,
unconstrained beyond strict PPT of the simulator and environment. -/
@[expose] def pkeTargetProfile (Q R : Type) :
    Computational.Profile 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R :=
  Computational.Profile.all pkeIdealNetPort

/-! ### Generic admissible-tester UC emulation from single-challenge IND-CCA2 -/

private theorem close_pkeProtocol_of_notMem {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : A.IsPPT pkeRealNetPort control)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEInput PKEOutput Q R)
    (hZ : (pkeSourceProfile E control).Tests pkePartyPort control A C Z) :
    Computational.Close (exec (pkeProtocol E) A C Z)
      (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) := by
  obtain ⟨hZ_ppt, hZ_adm⟩ := hZ
  obtain ⟨hcapA, ⟨LR, hLR, hfitR⟩, ⟨LI, hLI, hfitI⟩⟩ := hZ_adm h0
  let LH : EnvParam → ℕ := fun e => max (LR e) (LI e)
  have hZ'_ppt : (absorbAdversary C A Z).IsPPT pkePartyPort pkeRealNetPort :=
    hZ_ppt.absorbAdversary_of_reachable hA C hcapA
  have hprog : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => (absorbAdversary C A Z p.1 p.2).lowerWith pkeExecWire (LH ⟨p.1, 0, p.2⟩)) :=
    hZ'_ppt.preprocess (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => ⟨p.1, LH ⟨p.1, 0, p.2⟩, p.2⟩) (by realize_ppt [LH])
  obtain ⟨cq, dq, hqProg⟩ := hprog.query_bounds
  obtain ⟨k, Control, _, machine, cm, dm, _, hsaved⟩ := hprog.exists_savedCoins
  obtain ⟨decBound, hdecB, hdecSat⟩ :=
    Encryption.exists_decryption_length_bound hPPT.keyGen hPPT.decrypt
  let clk : ℕ → List Bool → ℕ :=
    fun κ aux => cm * ((encProd encUnary encBits (κ, aux)).length + 1) ^ dm
  have hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encProd encUnary encBits) encUnary := by
    have _ := ComputableInPolyTime.encoding_length (encProd encUnary encBits)
    realize_ppt [clk]
  intro draw hdraw
  obtain ⟨cz, dz, hauxLen⟩ := hdraw.length_le
  let hops : ℕ → ℕ := savedCoinBudget cq dq cz dz
  have hhopsPB : PolynomiallyBounded (fun κ => dyadicSize (hops κ)) :=
    dyadicSize_polynomiallyBounded.comp (polynomiallyBounded_savedCoinBudget cq dq cz dz)
  let adv := pkeCCA2Adversary E C draw clk decBound machine hops
  have hneg : Negligible fun κ => Game.advantage
      (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval
      (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv true κ).eval :=
    hCCA adv (isPPT_pkeCCA2Adversary hPPT hLeak C machine hdraw hclk hdecB
      (computableInPolyTime_savedCoinBudget cq dq cz dz))
  have hadvEq : ∀ κ, Game.advantage
      (Computational.sampled (exec (pkeProtocol E) A C Z) draw κ)
      (Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ) =
      dyadicSize (hops κ) * Game.advantage
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv true κ).eval :=
    fun κ => advantage_pkeProtocol_eq_cca2 hCorr A h0 Z
      (fun aux => LH ⟨κ, 0, aux⟩) draw clk decBound hops machine κ
      (hLeak.dummy_valid κ) (hLeak.dummy_idem κ) (fun aux _ => hsaved (κ, aux))
      (fun aux _ s0 hs0 =>
        (hfitR ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0).mono_cap (Nat.le_max_left _ _))
      (fun aux _ s0 hs0 =>
        (hfitI ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0).mono_cap (Nat.le_max_right _ _))
      (fun aux haux => (hqProg (κ, aux)).1.mono
        (clock_le_savedCoinBudget cq dq cz dz κ (by simpa using hauxLen κ aux haux)))
      (hdecSat κ)
  change Negligible fun κ => Game.advantage _ _
  simp_rw [hadvEq]
  negligible

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): designated simulator witness showing `compSim (pkeSim E) A` witnesses
emulation of `fpke E.validMsg E.dummy` (a single-session pull-port variant of the Canetti–Herzog
2011, Appendix B.2, Figure 14 functionality) by `pkeProtocol E` for every strict-PPT `WordPKEScheme`
`E` satisfying `E.LeakagePPT`, `E.Correct`, and `Encryption.INDCCA2On`, and every strict-PPT
adversary `A` across all static corruption sets `C ⊆ Fin 2`. When `(0 : Fin 2) ∈ C`, every
strict-PPT environment `Z` is admitted unconditionally with zero advantage
(`eval_exec_pkeProtocol_of_mem`), under `pkeProtocol`'s sealed-key corruption model:
`pkeProtocol E` ignores `C`, seals `(pk, sk)` inside `RealPKEState` (`pending0` before `.deliver0`,
`keys` thereafter), and discards key-generation coins without exposing them on any port, so a
corrupted decryptor only controls party `0`'s port interface via `corruptRouter C` and neither
learns `sk`/coins nor chooses `pk` (strictly weaker than Canetti–Herzog Byzantine decryptor
corruption with key exposure). When `(0 : Fin 2) ∉ C`,
`pkeSourceProfile E control` restricts to strict-PPT testers satisfying
`Computational.AdversaryCap` and `PKEReplyFit`. Because `PKEReplyFit` caps replies of both
`pkeProtocol E` and `execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E)` running the
designated simulator `pkeSim E`, the admitted tester class depends on `pkeSim E` (#5293, #8377). -/
theorem witness_pkeProtocol {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeSourceProfile E control).Eligible control A) :
    Computational.Witness pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol
      A (compSim (pkeSim E) A) where
  eligible := ⟨compSim_pkeSim_isPPT hPPT hA.1, trivial⟩
  carry _ _ hZ := ⟨hZ.1, trivial⟩
  close C Z hZ := by
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact Computational.Close.of_eval_eq fun κ aux =>
        eval_exec_pkeProtocol_of_mem E A h0 Z κ aux
    · exact close_pkeProtocol_of_notMem hPPT hLeak hCorr hCCA control A hA.1 h0 Z hZ

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): every perfectly correct, strict-PPT `WordPKEScheme` `E` with `E.LeakagePPT`
and single-challenge `INDCCA2On` security computationally emulates `fpke E.validMsg E.dummy` (a
single-session pull-port variant of the Canetti–Herzog 2011, Appendix B.2, Figure 14 functionality)
against `pkeSourceProfile E control` (all strict-PPT adversaries; all strict-PPT environments
unconditionally when `(0 : Fin 2) ∈ C`; strict-PPT environments satisfying
`Computational.AdversaryCap` and `PKEReplyFit` when `(0 : Fin 2) ∉ C`). For `(0 : Fin 2) ∈ C`,
`pkeProtocol E` uses a sealed-key corruption model (ignoring `C`, sealing `(pk, sk)` inside
`RealPKEState` (`pending0` before `.deliver0`, `keys` thereafter), and discarding key-generation
coins without exposing them on any port), so a corrupted decryptor only drives party `0`'s port
interface via `corruptRouter C` and neither learns `sk`/coins nor chooses `pk` (strictly weaker
than Canetti–Herzog Byzantine decryptor corruption with key exposure). Because
`PKEReplyFit` caps replies of both `pkeProtocol E` and
`execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E)` running the designated simulator
`pkeSim E`, the admitted tester class depends on `pkeSim E` (#5293, #8377). -/
theorem emulatesOn_pkeProtocol_admissibleTesters {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol :=
  fun A hA => ⟨compSim (pkeSim E) A, witness_pkeProtocol hPPT hLeak hCorr hCCA control A hA⟩

/-! ### Specialization to bit-word `WordINDCCA2` and `fpkeWord` -/

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): specializes `emulatesOn_pkeProtocol_admissibleTesters` to
`Encryption.WordINDCCA2` and `fpkeWord` (all bit strings valid, length-only leakage
`dummy _ m = List.replicate m.length false`, discharging `E.LeakagePPT` automatically). Under
`pkeSourceProfile E control`, strict-PPT environments are admitted unconditionally when
`(0 : Fin 2) ∈ C`—under `pkeProtocol`'s sealed-key corruption model, where `pkeProtocol E` ignores
`C`, seals `(pk, sk)` inside `RealPKEState` (`pending0` before `.deliver0`, `keys` thereafter), and
discards key-generation coins without exposing them on any port, so a corrupted decryptor only
drives party `0`'s port interface via `corruptRouter C` and neither learns `sk`/coins nor chooses
`pk` (strictly weaker than Canetti–Herzog Byzantine decryptor corruption with key exposure)—and
restricted to `Computational.AdversaryCap` and `PKEReplyFit` when
`(0 : Fin 2) ∉ C`. Because `PKEReplyFit` caps replies of both `pkeProtocol E` and
`execMachine fpkeWord.toProtocol (pkeSim E)` running the designated simulator `pkeSim E`, the
admitted tester class depends on `pkeSim E` (#5293, #8377). -/
theorem emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    (hCCA : Encryption.WordINDCCA2 keyGen encrypt decrypt)
    {Q R : Type} (control : WordPort Q R) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) fpkeWord.toProtocol := by
  let E : WordPKEScheme := { keyGen, encrypt, decrypt }
  have hPPT : E.IsPPT := ⟨hKeyGen, hEncrypt, hDecrypt⟩
  have hLeak : E.LeakagePPT :=
    ⟨.const true, by realize_ppt [E], fun _ _ _ => rfl, fun _ m _ => by simp [E]⟩
  exact emulatesOn_pkeProtocol_admissibleTesters hPPT hLeak hCorr
    ((wordPKEScheme_validPair (keyGen := keyGen) (encrypt := encrypt) (decrypt := decrypt)) ▸ hCCA)
    control

/-! ### Standard-model instantiation: multiplicative Cramer–Shoup -/

/-- Library construction (no cited definition): multiplicative Cramer–Shoup over a
`DecodablePrimeOrderGroupFamily` packaged as a `WordPKEScheme`, with `F.isElem (d n, m)` message
validity and fixed encoded generator `F.encode (d n) (F.generator (d n))` leakage `dummy`. -/
@[expose] noncomputable def cramerShoupWordPKEScheme (F : DecodablePrimeOrderGroupFamily)
    (H : F.withKey.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) :
    WordPKEScheme where
  keyGen := F.cramerShoupKeyGenProb d keyLen
  encrypt := F.cramerShoupEncryptProb H d
  decrypt := F.cramerShoupDecryptOpt H d
  validMsg n m := F.isElem (d n, m)
  dummy n _ := F.encode (d n) (F.generator (d n))

/-- Uniform strict-PPT certificate for `cramerShoupWordPKEScheme` whenever `H`, `d`, and `keyLen`
are computable in polynomial time. -/
theorem cramerShoupWordPKEScheme_isPPT {F : DecodablePrimeOrderGroupFamily}
    {H : F.withKey.Desc × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    (cramerShoupWordPKEScheme F H d keyLen).IsPPT :=
  ⟨F.toPrimeOrderGroupFamily.isPPTOn_cramerShoupKeyGenProb hd hkeyLen,
   F.toPrimeOrderGroupFamily.isPPTOn_cramerShoupEncryptProb hH hd,
   F.toPrimeOrderGroupFamily.computableInPolyTime_cramerShoupDecryptOpt hH
     F.computableInPolyTime_isElem hd⟩

/-- Leakage efficiency and self-consistency (`LeakagePPT`) for `cramerShoupWordPKEScheme` whenever
the group-description selector `d` is computable in polynomial time. -/
theorem cramerShoupWordPKEScheme_leakagePPT {F : DecodablePrimeOrderGroupFamily}
    (H : F.withKey.Desc × List Bool → List Bool) {d : ℕ → F.Desc} (keyLen : ℕ → ℕ)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (cramerShoupWordPKEScheme F H d keyLen).LeakagePPT := by
  exact ⟨by realize_ppt [cramerShoupWordPKEScheme], by realize_ppt [cramerShoupWordPKEScheme],
    fun n _ _ => (F.isElem_eq_true_iff (d n) _).mpr ⟨F.generator (d n), rfl⟩, fun _ _ _ => rfl⟩

/-- Perfect decryption correctness (`WordPKEScheme.Correct`) for `cramerShoupWordPKEScheme` on all
supported keys and valid encoded group elements. -/
theorem cramerShoupWordPKEScheme_correct (F : DecodablePrimeOrderGroupFamily)
    (H : F.withKey.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) :
    (cramerShoupWordPKEScheme F H d keyLen).Correct := by
  intro n keys hkeys m hm c hc
  dsimp only [cramerShoupWordPKEScheme] at hkeys hm hc ⊢
  obtain ⟨mVal, rfl⟩ := (F.isElem_eq_true_iff (d n) m).mp hm
  supp_cases hkeys [PrimeOrderGroupFamily.cramerShoupKeyGenProb] with ⟨hk, -, a, -, sk, -, rfl⟩
  supp_cases hc [PrimeOrderGroupFamily.cramerShoupEncryptProb] with ⟨b, -, rfl⟩
  simp only [DecodablePrimeOrderGroupFamily.cramerShoupDecryptOpt,
    PrimeOrderGroupFamily.cramerShoupDecryptOpt, PrimeOrderGroupFamily.cramerShoupADDecryptOpt,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    PrimeOrderGroupFamily.decodeCramerShoupSK_encCramerShoupSK,
    PrimeOrderGroupFamily.cramerShoupPkHashKey_encodeCramerShoupPublicKey]
  rw [show F.smul (d n, a, F.encode (d n) (F.generator (d n))) =
      F.withKey.encode (d n, hk) ((a : ZMod (F.order (d n))) • F.withKey.generator (d n, hk)) from
      F.smul_encode (d n) a (F.generator (d n)),
    PrimeOrderGroupFamily.encodeCramerShoupPublicKey_encode]
  simp only [PrimeOrderGroupFamily.encodeCramerShoupPublicKeyValues, encProd_apply,
    dropDelimited_delimit_append,
    PrimeOrderGroupFamily.decodeCramerShoupPublicKeyWords_encCramerShoupPublicKeyWords]
  rw [show F.encode (d n) mVal = F.withKey.encode (d n, hk) mVal from rfl,
    PrimeOrderGroupFamily.encodeCramerShoupEncrypt_encode]
  have hmem : ∀ dp x, F.toPrimeOrderGroupFamily.isElemWithKey F.isElem (dp, x) = true ↔
      x ∈ Set.range (F.withKey.encode dp) := fun ⟨d', _⟩ x => F.isElem_eq_true_iff d' x
  exact F.withKey.decodeCramerShoup_cramerShoupEncrypt H
    (F.toPrimeOrderGroupFamily.isElemWithKey F.isElem) hmem (d n, hk)
    (a : ZMod (F.order (d n))) (b : ZMod (F.order (d n))) sk mVal []

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): standard-model instantiation of `emulatesOn_pkeProtocol_admissibleTesters`
with multiplicative Cramer–Shoup over any `DecodablePrimeOrderGroupFamily` with polynomial-time
group selector `d`, key length `keyLen`, and keyed hash `H`. Assumes (1) DDH for
`fun n => PMF.pure (d n)` (which also discharges negligible `1 / F.order (d n)` via
`PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`) and (2) full collision resistance of
the keyed hash `(p, x) ↦ (ofBits (H (p, x)) : ZMod (F.order p.1))` on well-formed inputs (as in
[BonehShoup2023], Exercise 12.27, stronger than target collision resistance in
[CramerShoup1998]/[CramerShoup2003]); `E.IsPPT`, `E.LeakagePPT`, and `E.Correct` are discharged
automatically. Under `pkeSourceProfile E control`, strict-PPT environments are admitted
unconditionally when `(0 : Fin 2) ∈ C`—under `pkeProtocol`'s sealed-key corruption model, where
`pkeProtocol E` ignores `C`, seals `(pk, sk)` inside `RealPKEState` (`pending0` before `.deliver0`,
`keys` thereafter), and discards key-generation coins without exposing them on any port, so a
corrupted decryptor only drives party `0`'s port interface via `corruptRouter C` and neither learns
`sk`/coins nor chooses `pk` (strictly weaker than Canetti–Herzog Byzantine decryptor corruption with
key exposure)—and restricted to `Computational.AdversaryCap` and `PKEReplyFit` when
`(0 : Fin 2) ∉ C`. Because `PKEReplyFit` caps replies of both `pkeProtocol E` and
`execMachine (fpke ...) (pkeSim E)` running the designated simulator `pkeSim E`, the admitted tester
class depends on `pkeSim E` (#5293, #8377). -/
theorem emulatesOn_cramerShoup_admissibleTesters {F : DecodablePrimeOrderGroupFamily}
    {H : (F.Desc × List Bool) × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd F.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
      (fun _ p => F.toPrimeOrderGroupFamily.isCramerShoupHashInput false F.isElem p.1))
    {Q R : Type} (control : WordPort Q R) :
    let E := cramerShoupWordPKEScheme F H d keyLen
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E)
      (fpke (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n)))).toProtocol := by
  let E := cramerShoupWordPKEScheme F H d keyLen
  have hinv : Negligible fun n => (1 / F.order (d n) : ℝ≥0) := by
    simpa only [one_div] using hDDH.negligible_inv_order
  have hCCA := DecodablePrimeOrderGroupFamily.DDH.indcca2On_cramerShoup
    hH hd hkeyLen hDDH hCR (fun n => (F.prime_order (d n)).pos) (fun _ => le_rfl) hinv
  have hval : E.validPair = F.cramerShoupValid d := by
    funext n pk m₀ m₁
    simp [WordPKEScheme.validPair, E, cramerShoupWordPKEScheme,
      DecodablePrimeOrderGroupFamily.cramerShoupValid, PrimeOrderGroupFamily.cramerShoupValid]
  exact emulatesOn_pkeProtocol_admissibleTesters
    (cramerShoupWordPKEScheme_isPPT hH hd hkeyLen)
    (cramerShoupWordPKEScheme_leakagePPT H keyLen hd)
    (cramerShoupWordPKEScheme_correct F H d keyLen) (hval ▸ hCCA) control

end Cslib.Crypto.Protocols.UC
