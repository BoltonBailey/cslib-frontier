/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.HigherResiduosity
public import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.NaccacheStern.Concrete
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Naccache–Stern encryption on binary words and IND-CPA security step

The probabilistic Naccache–Stern public-key encryption scheme on binary words (after Naccache and
Stern, CCS 1998), built over valid key descriptors (`NaccacheStern.KeyDesc`), together with an
asymptotic IND-CPA security step (`Encryption.INDCPAOn`) under the library's novel decisional
higher-residuosity assumption (`HigherResiduosityHard`).

On every valid key tuple `(modulus, sigma, genVal)` and coprime challenge `challenge`, the
certified word distinguisher `hrDistinguisher A bit n` directly invokes the fixed-modulus typed
reduction `nsCpaToSigmaRes` of `CslibFrontier/Crypto/Computational/NaccacheStern/Concrete.lean`,
so `eval_nsSigmaResRandomGame_nsCpaToSigmaRes` discharges the random-world hop directly.

## Scope and honest caveats

* `keyGen` wraps an abstract caller-supplied descriptor generator `gen : ℕ → ProbComp KeyDesc`;
  exhibiting a concrete PPT generator meeting the prime-size hypothesis `hsize` of
  `HigherResiduosityHard.indcpaOn`, certifying polynomial-time decryption (`decryptDesc`), and
  primary-source theorem-level registration remain tracked in `#5293`.
* `HigherResiduosityHard` is a novel assumption in this library (no local cited source states this
  exact `(N, σ, gVal)` distinguishing game over an arbitrary `setup : ℕ → PMF KeyDesc`).
* Encryption randomness uses dyadic `ProbComp.sampleModNat` + `unitOrOne` rather than exact uniform
  sampling from `ℤ_N^*`, which is why `hsize` is needed.

## Main definitions

* `Cslib.Crypto.NaccacheStern.validMessages`: message-pair admissibility `m₀ < σ ∧ m₁ < σ`.
* `Cslib.Crypto.NaccacheStern.keyGen`, `Cslib.Crypto.NaccacheStern.encrypt`,
  `Cslib.Crypto.NaccacheStern.decryptDesc`: key generation, encryption, and decryption over words.
* `Cslib.Crypto.NaccacheStern.hrDistinguisher`: explicit uniform strict PPT reduction from
  IND-CPA distinguishing to `HigherResiduosityHard`.

## Main results

* `Cslib.Crypto.NaccacheStern.isPPTOn_keyGen`, `Cslib.Crypto.NaccacheStern.isPPTOn_encrypt`,
  `Cslib.Crypto.NaccacheStern.isPPTOn_hrDistinguisher`: uniform strict PPT certificates.
* `Cslib.Crypto.NaccacheStern.decryptDesc_encrypt`: correctness of word decryption under valid
  descriptors.
* `Cslib.Crypto.NaccacheStern.HigherResiduosityHard.indcpaOn`: asymptotic IND-CPA security step for
  Naccache–Stern encryption under `HigherResiduosityHard` when key primes eventually have at least
  `n` bits.
-/

public section

namespace Cslib.Crypto.NaccacheStern

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Crypto.Encryption

/-! ### Public-key projections and scheme algorithms -/

/-- Modulus `N` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkModulus (pk : List Bool) : ℕ := ofBits (undelimit pk)

/-- Message modulus `σ` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkSigma (pk : List Bool) : ℕ := ofBits (undelimit (dropDelimited pk))

/-- Generator `gVal` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkGen (pk : List Bool) : ℕ := ofBits (dropDelimited (dropDelimited pk))

theorem pkModulus_encPK (N σ gVal : ℕ) : pkModulus (encPK (N, σ, gVal)) = N := by
  simp [pkModulus, encPK]

theorem pkSigma_encPK (N σ gVal : ℕ) : pkSigma (encPK (N, σ, gVal)) = σ := by
  simp [pkSigma, encPK]

theorem pkGen_encPK (N σ gVal : ℕ) : pkGen (encPK (N, σ, gVal)) = gVal := by
  simp [pkGen, encPK]

/-- Challenge-pair admissibility for Naccache–Stern IND-CPA: both messages lie below `pkSigma pk`.
-/
@[expose] def validMessages (_ : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < pkSigma pk ∧ m₁ < pkSigma pk)

/-- Naccache–Stern ciphertext formula `g ^ m * r ^ σ mod N` computed with `powMod`. -/
@[expose] def ciphertext (N σ gVal m r : ℕ) : ℕ :=
  powMod N gVal m * powMod N r σ % N

/-- Naccache–Stern key generation over a descriptor generator `gen`: draw `d ← gen n` and output
`pk = encPK (d.modulus, d.sigma, d.gVal)` and `sk = encKeyDesc d`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp KeyDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (encPK (d.modulus, d.sigma, d.gVal), encKeyDesc d)

/-- Naccache–Stern probabilistic encryption of `m` under `pk`: draw `r < N` from `n + |N|` fair
coins, replace non-units by `1` (`unitOrOne`), and output `g ^ m * r' ^ σ mod N`. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) := do
  let N := pkModulus pk
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (ciphertext N (pkSigma pk) (pkGen pk) m (unitOrOne N r))

/-- Decryption of a binary ciphertext word `ct` using a key descriptor `d`. -/
@[expose] def decryptDesc (d : KeyDesc) (ct : List Bool) : Option ℕ :=
  if hc : Nat.Coprime (ofBits ct) d.modulus then
    dec d.p d.q (listFactors d.s) d.gen (ZMod.unitOfCoprime (ofBits ct) hc)
  else
    none

/-! ### Efficiency and correctness -/

attribute [local fun_prop] computableInPolyTime_powMod computableInPolyTime_unitOrOne
  isPPTOn_sampleModNat

/-- `keyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp KeyDesc} (hgen : IsPPTOn encUnary encKeyDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  have hd : ComputableInPolyTime KeyDesc.toTuple encKeyDesc
      (encProd encNat (encProd encNat (encProd (encList encNat) encNat))) :=
    .of_eq fun _ => rfl
  have hp : ComputableInPolyTime KeyDesc.p encKeyDesc encNat := hd.fst'
  have hq : ComputableInPolyTime KeyDesc.q encKeyDesc encNat := hd.snd'.fst'
  have hs : ComputableInPolyTime KeyDesc.s encKeyDesc (encList encNat) := hd.snd'.snd'.fst'
  have hg : ComputableInPolyTime KeyDesc.gVal encKeyDesc encNat := hd.snd'.snd'.snd'
  unfold keyGen
  simp only [KeyDesc.modulus, KeyDesc.sigma_eq_prod]
  realize_ppt

/-- `encrypt` is uniformly strict PPT. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  realize_ppt [encrypt, pkModulus, pkSigma, pkGen, ciphertext]

/-- **Perfect correctness of Naccache–Stern word encryption**: for any `m < d.sigma` and any
ciphertext `ct` in the support of `encrypt n (encPK (d.modulus, d.sigma, d.gVal)) m`, decrypting
with `d` returns `some m`. -/
theorem decryptDesc_encrypt {d : KeyDesc} {n m : ℕ} (hm : m < d.sigma) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal)) m)).support) :
    decryptDesc d ct = some m := by
  simp only [encrypt, pkModulus_encPK, pkSigma_encPK, pkGen_encPK, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  set r' := unitOrOne d.modulus r
  have hr' : r'.Coprime d.modulus := coprime_unitOrOne d.modulus r
  have hcop_ct : (ciphertext d.modulus d.sigma d.gVal m r').Coprime d.modulus := by
    rw [ciphertext, Nat.Coprime, (Nat.mod_modEq _ d.modulus).gcd_eq]
    exact (coprime_powMod d.g_coprime m).mul_left (coprime_powMod hr' d.sigma)
  have hc_eq : ZMod.unitOfCoprime (ofBits (encNat (ciphertext d.modulus d.sigma d.gVal m r')))
      (by rwa [ofBits_encNat]) =
      enc d.p d.q (listFactors d.s) d.gen m (ZMod.unitOfCoprime r' hr') := by
    simp only [Units.ext_iff, ZMod.coe_unitOfCoprime, ofBits_encNat, ciphertext,
      powMod_of_ne_zero (NeZero.ne _), ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, enc,
      Units.val_mul, Units.val_pow_eq_pow_val, ← d.gen_val, ZMod.natCast_zmod_val]
  rw [decryptDesc, dite_eq_left_of_eq_true (eq_true (by rwa [ofBits_encNat])), hc_eq]
  exact dec_enc d.validKey hm (ZMod.unitOfCoprime r' hr')

/-! ### Higher-residuosity reduction to IND-CPA -/

/-- The word adversary `A` read at raw public-key tuple `(modulus, sigma, genVal)` as a
fixed-modulus `NsCpaAdversary` modulo `modulus * 1`. -/
private noncomputable def wordNsAdversary (A : Encryption.AdversaryOf ℕ)
    (modulus sigma genVal : ℕ) :
    NsCpaAdversary (fun _ => modulus) (fun _ => 1) (List Bool) where
  choose n := do
    let choice ← A.choose n (encPK (modulus, sigma, genVal))
    return ⟨choice.msg₀, choice.msg₁, choice.state⟩
  guess n st c := A.guess n st (encNat (c : ZMod (modulus * 1)).val)

/-- Explicit uniform strict PPT higher-residuosity distinguisher built from an IND-CPA adversary
`A` and fixed challenge bit `bit`, invoking the typed reduction `nsCpaToSigmaRes` on valid
coprime inputs. -/
noncomputable def hrDistinguisher (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (input : (ℕ × ℕ × ℕ) × ℕ) : ProbComp Bool :=
  let ((modulus, sigma, genVal), challenge) := input
  if h : modulus ≠ 0 ∧ genVal.Coprime modulus ∧ challenge.Coprime modulus then
    nsCpaToSigmaRes (fun _ => modulus) (fun _ => 1) (fun _ (_ : Fin 1) => sigma)
      (fun _ => ZMod.unitOfCoprime genVal (by rw [mul_one]; exact h.2.1)) bit
      (wordNsAdversary A modulus sigma genVal) n
      (ZMod.unitOfCoprime challenge (by rw [mul_one]; exact h.2.2))
  else
    return false

private theorem powMod_mul_eq_val {N gVal challenge : ℕ} (hN : N ≠ 0)
    (hg : gVal.Coprime N) (hc : challenge.Coprime N) (m : ℕ) :
    powMod N gVal m * challenge % N =
      ((ZMod.unitOfCoprime gVal (by rwa [mul_one]) ^ m *
          ZMod.unitOfCoprime challenge (by rwa [mul_one]) :
        (ZMod (N * 1))ˣ) : ZMod (N * 1)).val := by
  have : NeZero N := ⟨hN⟩
  have hcast : ∀ a : ℕ, ((a : ZMod (N * 1))).val = a % N := fun a => by
    rw [ZMod.val_natCast, mul_one]
  rw [← hcast (powMod N gVal m * challenge)]
  congr 1
  simp only [powMod_of_ne_zero hN, Nat.cast_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime]
  have hmod : ((gVal ^ m % N : ℕ) : ZMod (N * 1)) = (gVal : ZMod (N * 1)) ^ m := by
    simpa only [mul_one, Nat.cast_pow] using ZMod.natCast_mod (gVal ^ m) (N * 1)
  rw [hmod]

private theorem hrDistinguisher_eq_word (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (input : (ℕ × ℕ × ℕ) × ℕ) :
    hrDistinguisher A bit n input =
      let ((modulus, sigma, genVal), challenge) := input
      if modulus ≠ 0 ∧ Nat.gcd genVal modulus = 1 ∧ Nat.gcd challenge modulus = 1 then do
        let pk := encPK (modulus, sigma, genVal)
        let choice ← A.choose n pk
        if validMessages n pk choice.msg₀ choice.msg₁ then
          let m := if bit then choice.msg₁ else choice.msg₀
          let ct := encNat (powMod modulus genVal m * challenge % modulus)
          A.guess n choice.state ct
        else
          return false
      else
        return false := by
  rcases input with ⟨⟨modulus, sigma, genVal⟩, challenge⟩
  dsimp only [hrDistinguisher]
  by_cases h : modulus ≠ 0 ∧ genVal.Coprime modulus ∧ challenge.Coprime modulus
  · have hg : modulus ≠ 0 ∧ Nat.gcd genVal modulus = 1 ∧ Nat.gcd challenge modulus = 1 := h
    rw [dite_eq_left h, ite_eq_left hg]
    have hsig : msgModulus (fun _ : Fin 1 => sigma) = sigma := by
      simp [msgModulus]
    simp only [nsCpaToSigmaRes, wordNsAdversary, validMessages, pkSigma_encPK, hsig,
      bind_assoc, pure_bind]
    refine congrArg _ (funext fun choice => ?_)
    by_cases hv : choice.msg₀ < sigma ∧ choice.msg₁ < sigma
    · cases bit <;> simp only [hv, and_self, decide_true, Bool.and_self, ↓reduceIte,
        Bool.cond_false, Bool.cond_true, Bool.false_eq_true, powMod_mul_eq_val h.1 h.2.1 h.2.2]
    · have hband : (decide (choice.msg₀ < sigma) && decide (choice.msg₁ < sigma)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact not_and_or.mp hv
      simp only [hv, decide_false, hband, Bool.false_eq_true, ↓reduceIte]
  · have hg : ¬ (modulus ≠ 0 ∧ Nat.gcd genVal modulus = 1 ∧ Nat.gcd challenge modulus = 1) := h
    rw [dite_eq_right h, ite_eq_right hg]

/-- `hrDistinguisher A bit` is uniform strict PPT whenever `A` is uniform strict PPT over
`encNat`. -/
theorem isPPTOn_hrDistinguisher {A : Encryption.AdversaryOf ℕ} (hA : A.IsPPT encNat)
    (bit : Bool) :
    IsPPTOn encHigherResiduosityInput encBool
      (fun input => hrDistinguisher A bit input.1 input.2) := by
  refine IsPPTOn.congr (program := fun input =>
      let ((modulus, sigma, genVal), challenge) := input.2
      if modulus ≠ 0 ∧ Nat.gcd genVal modulus = 1 ∧ Nat.gcd challenge modulus = 1 then do
        let pk := encPK (modulus, sigma, genVal)
        let choice ← A.choose input.1 pk
        if decide (choice.msg₀ < sigma ∧ choice.msg₁ < sigma) then
          let m := if bit then choice.msg₁ else choice.msg₀
          let ct := encNat (powMod modulus genVal m * challenge % modulus)
          A.guess input.1 choice.state ct
        else
          return false
      else
        return false)
      (by realize_ppt [encHigherResiduosityInput]) fun x => congrArg ProbComp.eval ?_
  rw [hrDistinguisher_eq_word]
  simp only [validMessages, pkSigma_encPK]

private theorem ciphertext_val_coe_unit (d : KeyDesc) (m : ℕ) (u : (ZMod d.modulus)ˣ) :
    ciphertext d.modulus d.sigma d.gVal m (unitOrOne d.modulus (u : ZMod d.modulus).val) =
      powMod d.modulus d.gVal m * (u ^ d.sigma : (ZMod d.modulus)ˣ).val.val % d.modulus := by
  simp only [unitOrOne_val_coe_unit, ciphertext, powMod_of_ne_zero (NeZero.ne _)]
  exact (ZMod.natCast_eq_natCast_iff' _ _ d.modulus).mp (by
    simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val,
      Units.val_pow_eq_pow_val])

private theorem advantage_encrypt_hrReal_le (d : KeyDesc) (A : Encryption.AdversaryOf ℕ)
    (bit : Bool) {n : ℕ} (hpn : n ≤ d.p.size) (hqn : n ≤ d.q.size) :
    Game.advantage
      (do
        let choice ← ProbComp.eval (A.choose n (encPK (d.modulus, d.sigma, d.gVal)))
        if validMessages n (encPK (d.modulus, d.sigma, d.gVal))
            choice.msg₀ choice.msg₁ then
          let ct ← ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal))
            (if bit then choice.msg₁ else choice.msg₀))
          ProbComp.eval (A.guess n choice.state ct)
        else
          pure false)
      (ProbComp.eval (hrRealExperiment d fun y =>
        hrDistinguisher A bit n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val))) ≤
      5 / 2 ^ n := by
  have hk := d.validKey
  set pk := encPK (d.modulus, d.sigma, d.gVal)
  let cont : ℕ → Game := fun r => do
    let choice ← ProbComp.eval (A.choose n pk)
    if validMessages n pk choice.msg₀
        choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let ct := encNat (ciphertext d.modulus d.sigma d.gVal m (unitOrOne d.modulus r))
      ProbComp.eval (A.guess n choice.state ct)
    else
      pure false
  have hlhs : (do
      let choice ← ProbComp.eval (A.choose n pk)
      if validMessages n pk choice.msg₀
          choice.msg₁ then
        let ct ← ProbComp.eval (encrypt n pk
          (if bit then choice.msg₁ else choice.msg₀))
        ProbComp.eval (A.guess n choice.state ct)
      else
        pure false) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
        cont := by
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pk, cont]
    peel_binds choice
    by_cases hv : validMessages n (encPK (d.modulus, d.sigma, d.gVal))
        choice.msg₀ choice.msg₁
    · simp only [hv, ↓reduceIte, encrypt, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    · simp only [eq_false hv, ↓reduceIte, PMF.bind_const]
  have hrhs : ProbComp.eval (hrRealExperiment d fun y =>
        hrDistinguisher A bit n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)) =
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind (fun u => cont (u : ZMod d.modulus).val) := by
    unfold hrRealExperiment
    simp only [hrDistinguisher_eq_word, ProbComp.eval_bind, ProbComp.eval_uniform]
    peel_binds u
    have hu : d.modulus ≠ 0 ∧ Nat.gcd d.gVal d.modulus = 1 ∧
        Nat.gcd ((u ^ d.sigma : (ZMod d.modulus)ˣ) : ZMod d.modulus).val d.modulus = 1 :=
      ⟨NeZero.ne _, d.g_coprime, ZMod.val_coe_unit_coprime _⟩
    simp only [ite_eq_left hu, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, apply_ite ProbComp.eval, pk, cont]
    peel_binds choice
    by_cases hv : validMessages n (encPK (d.modulus, d.sigma, d.gVal))
        choice.msg₀ choice.msg₁
    · simp only [hv, ↓reduceIte, ciphertext_val_coe_unit]
    · simp only [eq_false hv, ↓reduceIte]
  rw [hlhs, hrhs]
  exact Game.advantage_sampleModNat_units_le hk.p_prime hk.q_prime hk.p_ne_q hpn hqn cont

private theorem advantage_gameOn_hrRealGame_le (gen : ℕ → ProbComp KeyDesc)
    (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Game.advantage (ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encrypt A bit n))
      (higherResiduosityRealGame (fun k => ProbComp.eval (gen k))
        (hrDistinguisher A bit) n) ≤ 5 / 2 ^ n := by
  have heval_game : ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encrypt A bit n) =
      (ProbComp.eval (gen n)).bind (fun d => do
        let choice ← ProbComp.eval (A.choose n (encPK (d.modulus, d.sigma, d.gVal)))
        if validMessages n (encPK (d.modulus, d.sigma, d.gVal))
            choice.msg₀ choice.msg₁ then
          let ct ← ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal))
            (if bit then choice.msg₁ else choice.msg₀))
          ProbComp.eval (A.guess n choice.state ct)
        else
          pure false) := by
    rw [Encryption.eval_gameOn]
    simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
    congr 1
    ext d
    have hfst : (PMF.pure (encPK (d.modulus, d.sigma, d.gVal), encKeyDesc d)).map Prod.fst =
        PMF.pure (encPK (d.modulus, d.sigma, d.gVal)) := PMF.ext fun _ => by simp
    rw [hfst, PMF.pure_bind]
  rw [heval_game]
  unfold higherResiduosityRealGame Game.withSetup
  exact Game.advantage_bind_le_of_support _ _ _ fun d hd =>
    advantage_encrypt_hrReal_le d A bit (hsize d hd).1 (hsize d hd).2

private theorem hrRandomGame_hrDistinguisher_false_eq_true (setup : ℕ → PMF KeyDesc)
    (A : Encryption.AdversaryOf ℕ) (n : ℕ) :
    higherResiduosityRandomGame setup (hrDistinguisher A false) n =
      higherResiduosityRandomGame setup (hrDistinguisher A true) n := by
  simp only [higherResiduosityRandomGame, Game.withSetup, hrRandomExperiment]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  have : ∀ _ : ℕ, NeZero (d.modulus * 1) := fun _ => ⟨by simpa only [mul_one] using NeZero.ne _⟩
  let e : (ZMod d.modulus)ˣ ≃ (ZMod (d.modulus * 1))ˣ :=
    Equiv.cast (congrArg (fun k => (ZMod k)ˣ) (mul_one d.modulus).symm)
  have he (y : (ZMod d.modulus)ˣ) :
      ZMod.unitOfCoprime (y : ZMod d.modulus).val
          (by simpa only [mul_one] using ZMod.val_coe_unit_coprime y) = e y := by
    have haux : ∀ (m : ℕ) (hm : d.modulus = m) (hcop : (y : ZMod d.modulus).val.Coprime m),
        ZMod.unitOfCoprime (y : ZMod d.modulus).val hcop =
          Equiv.cast (congrArg (fun k => (ZMod k)ˣ) hm) y := by
      rintro m rfl hcop
      exact Units.ext (by simp)
    exact haux (d.modulus * 1) (mul_one d.modulus).symm _
  have hworld (bit : Bool) :
      ProbComp.eval (do
          let y ← ProbComp.uniform (ZMod d.modulus)ˣ
          hrDistinguisher A bit n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)) =
        nsSigmaResRandomGame (fun _ => d.modulus) (fun _ => 1)
          (nsCpaToSigmaRes (fun _ => d.modulus) (fun _ => 1) (fun _ (_ : Fin 1) => d.sigma)
            (fun _ => ZMod.unitOfCoprime d.gVal (by simpa only [mul_one] using d.g_coprime)) bit
            (wordNsAdversary A d.modulus d.sigma d.gVal)) n := by
    simp only [nsSigmaResRandomGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    relabel_uniform e with y
    have hy : d.modulus ≠ 0 ∧ d.gVal.Coprime d.modulus ∧
        (y : ZMod d.modulus).val.Coprime d.modulus :=
      ⟨NeZero.ne _, d.g_coprime, ZMod.val_coe_unit_coprime y⟩
    simp only [hrDistinguisher, dite_eq_left hy, he]
  rw [hworld false, hworld true]
  exact eval_nsSigmaResRandomGame_nsCpaToSigmaRes (fun _ => d.modulus) (fun _ => 1)
    (fun _ (_ : Fin 1) => d.sigma)
    (fun _ => ZMod.unitOfCoprime d.gVal (by simpa only [mul_one] using d.g_coprime))
    (wordNsAdversary A d.modulus d.sigma d.gVal) n

/-- **Step toward Naccache–Stern IND-CPA security** (after Naccache and Stern, CCS 1998; closing the
remaining concrete key-generator, decryption-efficiency, and primary-source registration gaps is
tracked in `#5293`): under the library's novel `HigherResiduosityHard` assumption, when both key
primes eventually have at least `n` bits, `(keyGen gen, encrypt)` satisfies
`Encryption.INDCPAOn validMessages encNat`. -/
theorem HigherResiduosityHard.indcpaOn {gen : ℕ → ProbComp KeyDesc}
    (hhr : HigherResiduosityHard (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Encryption.INDCPAOn validMessages encNat (keyGen gen) encrypt := by
  intro A hA
  have _ := hhr (hrDistinguisher A false) (isPPTOn_hrDistinguisher hA false)
  have h1 := hhr (hrDistinguisher A true) (isPPTOn_hrDistinguisher hA true)
  simp_rw [Game.advantage_comm (higherResiduosityRealGame _ _ _)] at h1
  negligible eventually (hsize.mono fun n hn => by
    game_trans using [advantage_gameOn_hrRealGame_le gen A false n hn, le_rfl,
      hrRandomGame_hrDistinguisher_false_eq_true (fun k => ProbComp.eval (gen k)) A n, le_rfl,
      advantage_gameOn_hrRealGame_le gen A true n hn]
    exact le_rfl)

end Cslib.Crypto.NaccacheStern
