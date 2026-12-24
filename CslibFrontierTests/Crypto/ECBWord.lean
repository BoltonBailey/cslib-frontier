/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.ECB.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Crypto.Computational.PseudorandomPermutation.Concrete
import CslibFrontier.Tactic.PolyTime

/-!
# ECB Mode and Word-Level ECB Tests

Consolidated fixed-domain and word-level ECB mode regression tests.
-/

set_option linter.privateModule false

section

namespace Cslib.Tests.ECB

open Cslib Cslib.Crypto Cslib.Crypto.ECB

/-- The ECB cipher of a uniformly random permutation: the key is the permutation itself. -/
abbrev idealECB (D : Type) : Cipher (Equiv.Perm D) (List D) (List D) :=
  Cipher.ecb fun π : Equiv.Perm D => π

/-- Against a uniformly random permutation the block-cipher advantage of every adversary is `0`:
the real and the ideal experiments are the same program. -/
theorem prpAdvantage_id_eq_zero {D : Type} [Fintype D] [DecidableEq D] (B : PRF.Adversary D D) :
    PRP.advantage (fun π : Equiv.Perm D => π) B = 0 := by
  simp [PRP.advantage, PRP.realExperiment, PRF.realExperiment, PRP.idealExperiment]

/-- Theorem 4.1 for the ideal block cipher: on sequences of distinct blocks, ECB of a uniformly
random permutation is perfectly secure, for every one-time adversary. -/
example {D σ : Type} [Fintype D] [DecidableEq D] (ℓ : ℕ)
    (A : TwoStage Unit (MessagePair (List D)) (List D) Bool σ) :
    Experiment.advantage
      ((idealECB D).oneTimeExperiment (ProbComp.uniform _) (distinctAdmissible ℓ) A false)
      ((idealECB D).oneTimeExperiment (ProbComp.uniform _) (distinctAdmissible ℓ) A true) = 0 := by
  rw [advantage_eq_two_mul_prpAdvantage, prpAdvantage_id_eq_zero, mul_zero]

/-- The restriction to distinct blocks is needed in Theorem 4.1: on `X^{≤2}` the two-block attack
has advantage `1` against the ECB cipher of a uniformly random permutation of `Fin 2`, while every
block-cipher adversary has advantage `0` against that permutation (`prpAdvantage_id_eq_zero`). -/
example :
    Experiment.advantage
      ((idealECB (Fin 2)).oneTimeExperiment (ProbComp.uniform _) (admissible 2)
        (twoBlockAdversary 0 1) false)
      ((idealECB (Fin 2)).oneTimeExperiment (ProbComp.uniform _) (admissible 2)
        (twoBlockAdversary 0 1) true) = 1 :=
  advantage_twoBlockAdversary _ _ le_rfl (by decide)

/-- `2 ≤ ℓ` is needed: with `ℓ = 1` the two-block pair is not admissible and the attack has
advantage `0`. -/
example {Key : Type} (E : Key → Equiv.Perm (Fin 2)) (sampleKey : ProbComp Key) :
    Experiment.advantage
      ((Cipher.ecb E).oneTimeExperiment sampleKey (admissible 1) (twoBlockAdversary 0 1) false)
      ((Cipher.ecb E).oneTimeExperiment sampleKey (admissible 1) (twoBlockAdversary 0 1) true) =
      0 := by
  simp [Cipher.oneTimeExperiment, lrExperiment, twoBlockAdversary, admissible]

/-- `x ≠ y` is needed: with `x = y` the two messages are equal and the attack has advantage `0`. -/
example {Key : Type} (E : Key → Equiv.Perm (Fin 2)) (sampleKey : ProbComp Key) :
    Experiment.advantage
      ((Cipher.ecb E).oneTimeExperiment sampleKey (admissible 2) (twoBlockAdversary 0 0) false)
      ((Cipher.ecb E).oneTimeExperiment sampleKey (admissible 2) (twoBlockAdversary 0 0) true) =
      0 := by
  simp [Cipher.oneTimeExperiment, lrExperiment, twoBlockAdversary, MessagePair.select]

/-- A one-block adversary against the identity cipher on `Fin 2`, which tells `[0]` from `[1]`. -/
def oneBlock : TwoStage Unit (MessagePair (List (Fin 2))) (List (Fin 2)) Bool Unit where
  choose _ := pure (⟨[0], [1]⟩, ())
  guess _ c := pure (decide (c[0]? = some 1))

/-- The identity block cipher on `Fin 2`, with a single key. -/
abbrev idE : Unit → Equiv.Perm (Fin 2) := fun _ => Equiv.refl _

/-- Theorem 4.1 with nonzero sides: `oneBlock` has advantage `1` against ECB of the identity
cipher, so `ECB.reduction 1 oneBlock` has block-cipher advantage `1 / 2`. -/
example : 2 * PRP.advantage idE (reduction 1 oneBlock) = 1 := by
  have hconst (c : Bool) :
      (Probability.PMF.uniformOfFintype Unit).map (fun _ => c) = PMF.pure c :=
    PMF.map_const _ _
  have h₀ : ProbComp.eval ((Cipher.ecb idE).oneTimeExperiment (ProbComp.uniform Unit)
      (distinctAdmissible 1) oneBlock false) = PMF.pure false := by
    simp [Cipher.oneTimeExperiment, lrExperiment, oneBlock, Cipher.ecb, distinctAdmissible,
      hconst]
  have h₁ : ProbComp.eval ((Cipher.ecb idE).oneTimeExperiment (ProbComp.uniform Unit)
      (distinctAdmissible 1) oneBlock true) = PMF.pure true := by
    simp [Cipher.oneTimeExperiment, lrExperiment, oneBlock, Cipher.ecb, distinctAdmissible,
      hconst]
  rw [← advantage_eq_two_mul_prpAdvantage, Experiment.advantage, h₀, h₁]
  simp [Game.advantage, Game.succProbability]

end Cslib.Tests.ECB

end

section

namespace Cslib.Tests.ECBWord

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- The key-masking cipher on `n`-bit keys and blocks. -/
def xorCipher : BlockCipher where
  keyLen := id
  blockLen := id
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.id'
  encrypt _ key block := List.zipWith Bool.xor key block
  decrypt _ key block := List.zipWith Bool.xor key block
  encrypt_polyTime := by polytime
  decrypt_polyTime := by polytime
  length_encrypt _ _ _ hkey hblock := by simp [hkey, hblock]
  length_decrypt _ _ _ hkey hblock := by simp [hkey, hblock]
  decrypt_encrypt _ key block hkey hblock :=
    BitString.zipWith_xor_self_left key block (by simp [hkey, hblock])
  encrypt_decrypt _ key block hkey hblock :=
    BitString.zipWith_xor_self_left key block (by simp [hkey, hblock])

/-- ECB of the key-masking cipher at `n = 2` masks each 2-bit block with the key. -/
example : xorCipher.ecbEncrypt 2 [true, false] [false, false, true, true] =
    pure [true, false, false, true] :=
  congrArg pure (by decide)

/-- `0 1 ‖ 0 1` has two equal 2-bit blocks, so it is admissible on `X^{≤2}` but not on
`X_*^{≤2}`. -/
example : xorCipher.ecbAdmissible (fun _ => 2) 2 [] [false, true, false, true]
    [false, true, true, false] = true ∧
    xorCipher.ecbValid (fun _ => 2) 2 [] [false, true, false, true]
      [false, true, true, false] = false := by
  decide

/-- A pair of three-block messages exceeds the bound `ℓ = 2`. -/
example : xorCipher.ecbAdmissible (fun _ => 2) 1 [] [false, true, true]
    [true, false, false] = false := by
  decide

/-- ECB drops a final partial block: the third bit of a 3-bit message is not encrypted. -/
example : xorCipher.ecbEncrypt 2 [true, false] [false, false, true] = pure [true, false] :=
  congrArg pure (by decide)

/-- A pair whose messages end in a partial block is not admissible. -/
example : xorCipher.ecbAdmissible (fun _ => 2) 2 [] [false, false, true]
    [true, true, false] = false := by
  decide

/-- A pair of messages of different lengths is not admissible. -/
example : xorCipher.ecbAdmissible (fun _ => 2) 2 [] [false, true]
    [false, true, true, false] = false := by
  decide

/-- Theorem 4.1 for a secure block cipher, with the block bound `ℓ = id`. -/
example {E : BlockCipher} (hE : E.PRP) :
    Encryption.DEMOneTimeKeyINDCPAOn (E.ecbValid id) encBits E.keyLen E.ecbEncrypt :=
  hE.ecb_demOneTimeKeyINDCPAOn ComputableInPolyTime.id'

/-- Theorem 4.1 for a secure block cipher, with a constant block bound. -/
example {E : BlockCipher} (hE : E.PRP) :
    Encryption.DEMOneTimeKeyINDCPAOn (E.ecbValid fun _ => 3) encBits E.keyLen E.ecbEncrypt :=
  hE.ecb_demOneTimeKeyINDCPAOn (by fun_prop)

/-- Equation (4.3) on words, and the certificate of the reduction for a PPT adversary. -/
example (E : BlockCipher) {A : Encryption.AdversaryOf (List Bool)} (hA : A.IsPPT encBits)
    (n : ℕ) :
    Game.advantage
        (ProbComp.eval (Encryption.demKeyGameOn (E.ecbValid id) E.keyLen E.ecbEncrypt A false n))
        (ProbComp.eval (Encryption.demKeyGameOn (E.ecbValid id) E.keyLen E.ecbEncrypt A true n)) =
      2 * Game.advantage (ProbComp.eval (E.prpRealGame (E.ecbToPrpDistinguisher id A) n))
        (ProbComp.eval (prpIdealGame E.blockLen (E.ecbToPrpDistinguisher id A) n)) ∧
    IsOraclePPT encBool (E.ecbToPrpDistinguisher id A) :=
  ⟨E.advantage_demKeyGameOn_ecbEncrypt id A n,
    E.isOraclePPT_ecbToPrpDistinguisher ComputableInPolyTime.id' hA⟩

/-- On `xorCipher` at `n ≥ 1` and `ℓ = fun _ => 2`, `ecbTwoBlockAdversary` is PPT and has
one-time advantage `1`. -/
example {n : ℕ} (hn : 1 ≤ n) :
    xorCipher.ecbTwoBlockAdversary.IsPPT encBits ∧
    Game.advantage
      (ProbComp.eval (Encryption.demKeyGameOn (xorCipher.ecbAdmissible fun _ => 2)
        xorCipher.keyLen xorCipher.ecbEncrypt xorCipher.ecbTwoBlockAdversary false n))
      (ProbComp.eval (Encryption.demKeyGameOn (xorCipher.ecbAdmissible fun _ => 2)
        xorCipher.keyLen xorCipher.ecbEncrypt xorCipher.ecbTwoBlockAdversary true n)) = 1 :=
  ⟨xorCipher.isPPT_ecbTwoBlockAdversary,
    xorCipher.advantage_demKeyGameOn_ecbTwoBlockAdversary le_rfl hn⟩

/-- `xorCipher` fails one-time semantic security on `ecbAdmissible` at both `ℓ = id` and
`ℓ = fun _ => 2`. -/
example :
    ¬ Encryption.DEMOneTimeKeyINDCPAOn (xorCipher.ecbAdmissible id) encBits xorCipher.keyLen
        xorCipher.ecbEncrypt ∧
    ¬ Encryption.DEMOneTimeKeyINDCPAOn (xorCipher.ecbAdmissible fun _ => 2) encBits
        xorCipher.keyLen xorCipher.ecbEncrypt :=
  ⟨xorCipher.not_demOneTimeKeyINDCPAOn_ecbEncrypt
      (((Filter.eventually_ge_atTop 2).mono fun _ hn => ⟨hn, le_trans (by decide) hn⟩).frequently),
    xorCipher.not_demOneTimeKeyINDCPAOn_ecbEncrypt
      (((Filter.eventually_ge_atTop 1).mono fun _ hn => ⟨le_rfl, hn⟩).frequently)⟩

/-- Even a secure block cipher (`E.PRP`) with `blockLen = id` fails one-time semantic security on
`ecbAdmissible` at both `ℓ = id` and `ℓ = fun _ => 2`. -/
example {E : BlockCipher} (_hE : E.PRP) (hblock : E.blockLen = id) :
    ¬ Encryption.DEMOneTimeKeyINDCPAOn (E.ecbAdmissible id) encBits E.keyLen E.ecbEncrypt ∧
    ¬ Encryption.DEMOneTimeKeyINDCPAOn (E.ecbAdmissible fun _ => 2) encBits E.keyLen
        E.ecbEncrypt :=
  ⟨E.not_demOneTimeKeyINDCPAOn_ecbEncrypt
      (((Filter.eventually_ge_atTop 2).mono fun _ hn =>
        ⟨hn, by simp only [hblock, id_eq]; omega⟩).frequently),
    E.not_demOneTimeKeyINDCPAOn_ecbEncrypt
      (((Filter.eventually_ge_atTop 1).mono fun _ hn =>
        ⟨le_rfl, by simp only [hblock, id_eq]; exact hn⟩).frequently)⟩

/-- Necessity of `2 ≤ ℓ n`: at `ℓ = fun _ => 1`, ECB of any secure block cipher is one-time
semantically secure on `ecbAdmissible` (§4.1.4, pp. 102, 104). -/
example {E : BlockCipher} (hE : E.PRP) :
    Encryption.DEMOneTimeKeyINDCPAOn (E.ecbAdmissible fun _ => 1) encBits E.keyLen E.ecbEncrypt :=
  hE.ecb_demOneTimeKeyINDCPAOn_one

/-- The degenerate block cipher on `0`-bit blocks, demonstrating necessity of `1 ≤ E.blockLen n` in
`not_demOneTimeKeyINDCPAOn_ecbEncrypt`. -/
private def zeroBlockCipher : BlockCipher where
  keyLen := id
  blockLen := fun _ => 0
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.const 0
  encrypt _ _ _ := []
  decrypt _ _ _ := []
  encrypt_polyTime := ComputableInPolyTime.const []
  decrypt_polyTime := ComputableInPolyTime.const []
  length_encrypt _ _ _ _ _ := rfl
  length_decrypt _ _ _ _ _ := rfl
  decrypt_encrypt _ _ _ _ hblock := List.length_eq_zero_iff.mp hblock ▸ rfl
  encrypt_decrypt _ _ _ _ hblock := List.length_eq_zero_iff.mp hblock ▸ rfl

/-- At `blockLen = 0`, any non-empty message fails `blockPairValid 0`, and `zeroBlockCipher` is a
`PRP` that still satisfies `DEMOneTimeKeyINDCPAOn (zeroBlockCipher.ecbAdmissible fun _ => 2)`. -/
example :
    blockPairValid 0 [false] [true] = false ∧
    zeroBlockCipher.PRP ∧
    Encryption.DEMOneTimeKeyINDCPAOn (zeroBlockCipher.ecbAdmissible fun _ => 2) encBits
      zeroBlockCipher.keyLen zeroBlockCipher.ecbEncrypt := by
  refine ⟨by decide, fun D _ => ?_, fun A _ => ?_⟩
  · have hgame (n : ℕ) :
        ProbComp.eval (zeroBlockCipher.prpRealGame D n) =
          ProbComp.eval (prpIdealGame zeroBlockCipher.blockLen D n) := by
      simp [BlockCipher.prpRealGame, BlockCipher.prpOracle, prpIdealGame, randomPermOracle,
        randomFunctionOracle, zeroBlockCipher, PMF.bind_const]
    have hzero : (fun n => Game.advantage
        (ProbComp.eval (zeroBlockCipher.prpRealGame D n))
        (ProbComp.eval (prpIdealGame zeroBlockCipher.blockLen D n))) = fun _ => 0 := by
      ext n
      simp [hgame n, Game.advantage]
    rw [hzero]
    exact negligible_zero
  · have hgame (n : ℕ) :
        Encryption.demKeyGameOn (zeroBlockCipher.ecbAdmissible fun _ => 2) zeroBlockCipher.keyLen
            zeroBlockCipher.ecbEncrypt A false n =
          Encryption.demKeyGameOn (zeroBlockCipher.ecbAdmissible fun _ => 2) zeroBlockCipher.keyLen
            zeroBlockCipher.ecbEncrypt A true n := by
      have henc (k m : List Bool) : zeroBlockCipher.ecbEncrypt n k m = pure [] := by
        simp [BlockCipher.ecbEncrypt, BlockCipher.ecbBlocks, zeroBlockCipher]
      simp only [Encryption.demKeyGameOn, henc]
    have hzero : (fun n => Game.advantage
        (ProbComp.eval (Encryption.demKeyGameOn (zeroBlockCipher.ecbAdmissible fun _ => 2)
          zeroBlockCipher.keyLen zeroBlockCipher.ecbEncrypt A false n))
        (ProbComp.eval (Encryption.demKeyGameOn (zeroBlockCipher.ecbAdmissible fun _ => 2)
          zeroBlockCipher.keyLen zeroBlockCipher.ecbEncrypt A true n))) = fun _ => 0 := by
      ext n
      simp [hgame n, Game.advantage]
    rw [hzero]
    exact negligible_zero

/-- External-module unfolding witnesses for `ecbTwoBlockAdversary`, `ecbToPrpDistinguisher`,
`ecbTypedAdversary`, and `ecbKeyPerm`. -/
example (E : BlockCipher) (n : ℕ) (pk st ct : List Bool) :
    E.ecbTwoBlockAdversary.choose n pk = pure ({
      msg₀ := List.replicate (2 * E.blockLen n) false,
      msg₁ := List.replicate (E.blockLen n) false ++ List.replicate (E.blockLen n) true,
      state := [] }) ∧
    E.ecbTwoBlockAdversary.guess n st ct =
      pure (decide (ct.take (E.blockLen n) = ct.drop (E.blockLen n))) :=
  ⟨rfl, rfl⟩

example (E : BlockCipher) (ℓ : ℕ → ℕ) (A : Encryption.AdversaryOf (List Bool)) (n : ℕ)
    (aux st : List Bool) (c : List (BitString (E.blockLen n))) (k : BitString (E.keyLen n)) :
    E.ecbToPrpDistinguisher ℓ A n aux =
      ProbOracleComp.simulate
        (fun x : BitString (E.blockLen n) =>
          BitString.ofList _ <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), List.ofFn x))
        (ECB.reduction (ℓ n) (E.ecbTypedAdversary ℓ A n)) ∧
    (E.ecbTypedAdversary ℓ A n).guess st c = A.guess n st (c.flatMap List.ofFn) ∧
    E.ecbKeyPerm n k = E.permEquiv n (List.ofFn k) List.length_ofFn :=
  ⟨rfl, rfl, rfl⟩

/-- External-module witnesses for the word-to-typed and two-block evaluation bridges. -/
example (E : BlockCipher) (ℓ : ℕ → ℕ) (A : Encryption.AdversaryOf (List Bool)) (n : ℕ)
    (bit : Bool) (hℓ : 2 ≤ ℓ n) (hw : 1 ≤ E.blockLen n) :
    ProbComp.eval (E.prpRealGame (E.ecbToPrpDistinguisher ℓ A) n) =
      ProbComp.eval (PRP.realExperiment (E.ecbKeyPerm n)
        (ECB.reduction (ℓ n) (E.ecbTypedAdversary ℓ A n))) ∧
    prpIdealGame E.blockLen (E.ecbToPrpDistinguisher ℓ A) n =
      PRP.idealExperiment (ECB.reduction (ℓ n) (E.ecbTypedAdversary ℓ A n)) ∧
    ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen E.ecbEncrypt
        E.ecbTwoBlockAdversary bit n) = PMF.pure (!bit) :=
  ⟨E.eval_prpRealGame_ecbToPrpDistinguisher ℓ A n,
    E.prpIdealGame_ecbToPrpDistinguisher ℓ A n,
    E.eval_demKeyGameOn_ecbTwoBlockAdversary hℓ hw bit⟩

/-- Positive single-block `BlockCipher` concrete witness: `xorCipher` (`keyLen = blockLen = id`)
achieves exact `0` PRP advantage against every `≤ 1`-query distinguisher, so
`ecb_indistinguishableWithin_oneQuery` gives exact `0 < 1` one-time ECB security on
`xorCipher.ecbAdmissible (fun _ => 1)`. -/
example :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (xorCipher.ecbAdmissible fun _ => 1)
        xorCipher.keyLen xorCipher.ecbEncrypt A false n))
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn (xorCipher.ecbAdmissible fun _ => 1)
        xorCipher.keyLen xorCipher.ecbEncrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧ (0 : ℝ≥0) < 1 := by
  refine ⟨?_, zero_lt_one⟩
  have hPRP : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (xorCipher.prpRealGame D n))
      (fun D n => ProbComp.eval (prpIdealGame xorCipher.blockLen D n))
      (fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D) (fun _ _ => 0) := by
    intro n q D ⟨hq1, hq⟩
    have hq' : (D n []).IsQueryBounded 1 := hq.mono hq1
    have hprf : Game.advantage (ProbComp.eval (xorCipher.prpRealGame D n))
        (ProbComp.eval (prfIdealGame id id D n)) = 0 := by
      rw [eval_prpRealGame_eq_eval_prfRealGame rfl]
      exact PRF.advantage_prf_zipWithXor_oneQuery_eq_zero id le_rfl hq'
    have hsw : Game.advantage (ProbComp.eval (prfIdealGame id id D n))
        (ProbComp.eval (prpIdealGame xorCipher.blockLen D n)) = 0 := by
      rw [Game.advantage_comm]
      have hle := advantage_prpIdealGame_prfIdealGame_le xorCipher.blockLen D n 1 hq'
      have h0 : (Game.advantage (ProbComp.eval (prpIdealGame xorCipher.blockLen D n))
          (ProbComp.eval (prfIdealGame xorCipher.blockLen xorCipher.blockLen D n)) : ℝ) ≤ 0 := by
        simpa using hle
      exact le_antisymm (NNReal.coe_le_coe.mp h0) zero_le
    exact (Game.advantage_triangle _ (ProbComp.eval (prfIdealGame id id D n)) _).trans
      (by simp only [hprf, hsw, add_zero, le_rfl])
  simpa only [mul_zero] using
    xorCipher.ecb_indistinguishableWithin_oneQuery (fun _ => 1) (fun _ => le_rfl) hPRP

/-- Negative multi-block collapse witness on `xorCipher`: at `n = 2` no `Game.WithinQueries` PRP
bound can satisfy `2 * εPRP 2 q < 1` for `2 ≤ q`, and at `n = 3` none can satisfy
`2 * εPRP 3 q < 3 / 2` (forcing the ECB bound `2 * εPRP` strictly above `1`). -/
example {εPRP : ℕ → ℕ → ℝ≥0} {q : ℕ} (hq : 2 ≤ q) :
    (2 * εPRP 2 q < 1 →
      ¬ Game.IndistinguishableWithin
          (fun D m => ProbComp.eval (xorCipher.prpRealGame D m))
          (fun D m => ProbComp.eval (prpIdealGame xorCipher.blockLen D m))
          Game.WithinQueries εPRP) ∧
    (2 * εPRP 3 q < 3 / 2 →
      ¬ Game.IndistinguishableWithin
          (fun D m => ProbComp.eval (xorCipher.prpRealGame D m))
          (fun D m => ProbComp.eval (prpIdealGame xorCipher.blockLen D m))
          Game.WithinQueries εPRP) := by
  have hrefute (n : ℕ) {d : ℝ≥0} (hge : 1 ≤ n) (hd : (d : ℝ) = 2 * (1 - 2 / (2 : ℝ) ^ n))
      (hlt : 2 * εPRP n q < d) :
      ¬ Game.IndistinguishableWithin
          (fun D m => ProbComp.eval (xorCipher.prpRealGame D m))
          (fun D m => ProbComp.eval (prpIdealGame xorCipher.blockLen D m))
          Game.WithinQueries εPRP :=
    xorCipher.not_prp_indistinguishableWithin_queries_of_keyLen_le_blockLen le_rfl hq <| by
      refine NNReal.coe_lt_coe.mp ?_
      have hle : (2 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]
        simpa only [pow_one] using pow_le_pow_right₀ (a := (2 : ℝ≥0)) (by norm_num) hge
      rw [show xorCipher.blockLen n = n from rfl, NNReal.coe_sub hle]
      have hlt' := NNReal.coe_lt_coe.mpr hlt
      push_cast at hlt' ⊢
      linarith
  exact ⟨hrefute 2 (by omega) (by push_cast; norm_num),
    hrefute 3 (by omega) (by push_cast; norm_num)⟩

/-- Negative repeated-block concrete witness on `xorCipher`: at `n ≥ 1` and `ℓ = fun _ => 2`,
`ecbTwoBlockAdversary` refutes every concrete bound `< 1` on `xorCipher.ecbAdmissible`. -/
example {n : ℕ} (hn : 1 ≤ n) {ε : ℕ → Unit → ℝ≥0} (hε : ε n () < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (xorCipher.ecbAdmissible fun _ => 2)
        xorCipher.keyLen xorCipher.ecbEncrypt A false m))
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (xorCipher.ecbAdmissible fun _ => 2)
        xorCipher.keyLen xorCipher.ecbEncrypt A true m))
      (fun _ (_ : Unit) _ => True) ε :=
  Game.IndistinguishableWithin.not_of_lt n () xorCipher.ecbTwoBlockAdversary trivial <|
    hε.trans_eq (xorCipher.advantage_demKeyGameOn_ecbTwoBlockAdversary le_rfl hn).symm

end Cslib.Tests.ECBWord

end
