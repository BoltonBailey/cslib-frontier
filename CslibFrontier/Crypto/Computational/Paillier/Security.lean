/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Computational.Paillier.Finite
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Paillier encryption is IND-CPA secure under DCR

[KatzLindell2020], Theorem 15.13 (locator not verified): if the decisional composite residuosity
problem is hard relative to the modulus generator, Paillier encryption is CPA-secure. We prove
this for `Paillier.keyGen` and `Paillier.encrypt` with the strict-PPT game `Encryption.INDCPAOn`.

For a chosen-message adversary `A` and a challenge bit `b`, the distinguisher
`dcrDistinguisher A b` on input `(N, y)` runs `A` on the public key `N` and, for an admissible
pair, answers with `(1 + N) ^ m_b * y mod N ^ 2`, as in the book's proof. The proof has four
hops:

1. The real IND-CPA experiment for bit `b` is within `5 / 2 ^ n` of the DCR real game of
   `dcrDistinguisher A b`. In the DCR real game `y = s ^ N` for `s` uniform in
   `(ZMod (N ^ 2))ˣ`, and `s ^ N` depends only on `s mod N`; reduction modulo `N` pushes the
   uniform law on `(ZMod (N ^ 2))ˣ` to the uniform law on `(ZMod N)ˣ`. The encryption
   randomness is `unitOrOne N r` for `r` from `ProbComp.sampleModNat`, which is within
   `N / 2 ^ (n + |N|) + (N - φ(N)) / N` of uniform on the units.
2. The DCR real and random games of `dcrDistinguisher A b` differ by its DCR advantage.
3. The DCR random games for `b = false` and `b = true` are equal: multiplying a uniform unit by
   the unit `(1 + N) ^ m` gives a uniform unit, whatever `m` is.
4. Hops 1 and 2 again, for the other bit.

On every input that the DCR games give it, the modulus `N` and the least representative of a unit
`y` modulo `N ^ 2`, `dcrDistinguisher A b` is the typed reduction `paillierToDCR` of
`CslibFrontier.Crypto.Computational.Paillier.Finite` for bit `b` on `y`, played by `A` read at
modulus `N`, with an inadmissible pair answered by `false`. Hop 3 is that reduction's
`eval_dcrRandomExperiment_paillierToDCR`.

The book's encryption samples `r` uniformly from `ℤ*_N`. Our encryption samples from
`ProbComp.sampleModNat` and replaces a non-unit by `1`; the extra statistical distance
`(N - φ(N)) / N ≤ 1 / p + 1 / q` is negligible only when the primes grow with `n`. This is the
hypothesis `hsize` of `DCR.indcpaOn_paillier`: every modulus the generator outputs at parameter
`n` has primes of at least `n` bits, as in the book's `GenModulus`.

## Main results

* `Cslib.Crypto.Paillier.isPPTOn_dcrDistinguisher`: the reduction distinguishers are uniform
  strict PPT.
* `Cslib.Crypto.Paillier.DCR.indcpaOn_paillier`: DCR implies IND-CPA security of Paillier
  encryption ([KatzLindell2020], Theorem 15.13, locator not verified, with the hypothesis
  `hsize`).
* `Cslib.Crypto.Paillier.advantage_gameOn_le_dcr_of_closeTo`,
  `Cslib.Crypto.Paillier.DCR.indcpaOn_of_closeTo`: concrete and asymptotic step of a
  DCR-to-IND-CPA transfer for any key generator whose public-key marginal is `CloseTo` a `Desc`
  setup law.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Theorem 15.13 (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Admissible challenge pairs: both messages are below the modulus `N` of the public key. -/
def validMessages (_n : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < ofBits pk ∧ m₁ < ofBits pk)

/-- The DCR distinguisher built from a chosen-message adversary and a challenge bit: on `(N, y)`,
it runs the adversary on the public key `N` and answers its challenge with
`(1 + N) ^ m * y mod N ^ 2` ([KatzLindell2020], proof of Theorem 15.13, locator not
verified). -/
noncomputable def dcrDistinguisher (adversary : AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (input : ℕ × ℕ) : ProbComp Bool := do
  let choice ← adversary.choose n (encNat input.1)
  if validMessages n (encNat input.1) choice.msg₀ choice.msg₁ then
    let m := if bit then choice.msg₁ else choice.msg₀
    adversary.guess n choice.state
      (encNat (powMod (input.1 ^ 2) (1 + input.1) m * input.2 % input.1 ^ 2))
  else
    return false

attribute [local fun_prop] computableInPolyTime_powMod

/-- The reduction distinguishers are uniform strict PPT. -/
theorem isPPTOn_dcrDistinguisher {adversary : AdversaryOf ℕ} (hA : adversary.IsPPT encNat)
    (bit : Bool) :
    IsPPTOn (encProd encUnary (encProd encNat encNat)) encBool
      (fun input => dcrDistinguisher adversary bit input.1 input.2) := by
  realize_ppt [dcrDistinguisher, validMessages]

/-! ### Algebra of the reduction -/

/-- Multiplying the challenge `y` by `(1 + N) ^ m` is multiplication by a unit. -/
private theorem powMod_mul_eq_val (N : ℕ) [NeZero N] (m y : ℕ) (hy : y.Coprime N) :
    powMod (N ^ 2) (1 + N) m * y % N ^ 2 =
      ((oneAddUnit N ^ m * ZMod.unitOfCoprime y (hy.pow_right 2) :
        (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val := by
  rw [← ZMod.val_natCast]
  congr 1
  simp only [powMod_of_ne_zero (pow_ne_zero 2 (NeZero.ne N)), ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, Units.val_mul, Units.val_pow_eq_pow_val,
    coe_oneAddUnit, ZMod.coe_unitOfCoprime]

/-- With `y = s ^ N`, the distinguisher's challenge is the Paillier ciphertext of `m` with
randomness `s mod N`. -/
private theorem powMod_mul_val_pow_eq_ciphertext (N : ℕ) [NeZero N] (m : ℕ)
    (s : (ZMod (N ^ 2))ˣ) :
    powMod (N ^ 2) (1 + N) m * ((s ^ N : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val % N ^ 2 =
      ciphertext N m (unitOrOne N
        ((ZMod.unitsMap (dvd_pow_self N two_ne_zero) s : ZMod N)).val) := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (NeZero.ne N)
  rw [unitOrOne_val_coe_unit]
  refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
    (Nat.mod_lt _ (Nat.pos_of_ne_zero hN2)) ?_
  · rw [natCast_ciphertext (NeZero.ne N), ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast,
      ← ZMod.natCast_pow_self_mod, ZMod.natCast_zmod_val]
    simp only [powMod_of_ne_zero hN2, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  · unfold ciphertext
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hN2)

/-! ### The typed reduction -/

/-- The word adversary at parameter `n` as a two-stage adversary against Paillier encryption at
modulus `N`, the typed adversary that `dcrDistinguisher` plays. It runs
`adversary.restrict validMessages`: message selection receives the public key as `encNat pk`, and
its saved state starts with the bit `validMessages n (encNat pk) m₀ m₁`. The chosen messages are
read modulo `N`, and the guess receives a ciphertext as `encNat` of its least representative
modulo `N ^ 2`; it is `false` when the saved bit is `false`. -/
private noncomputable def typedAdversary (adversary : AdversaryOf ℕ) (n N : ℕ) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool (List Bool) where
  choose pk := (fun choice : ChoiceOut ℕ =>
      (⟨((choice.msg₀ : ℕ) : ZMod N), ((choice.msg₁ : ℕ) : ZMod N)⟩,
        choice.state)) <$>
    (adversary.restrict validMessages).choose n (encNat pk)
  guess state c := (adversary.restrict validMessages).guess n state (encNat (c : ZMod (N ^ 2)).val)

/-- Certified word-level DCR distinguisher invoking the typed reduction `paillierToDCR` on every
valid modulus and coprime challenge. -/
private noncomputable def paillierToDCRWord (adversary : AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (input : ℕ × ℕ) : ProbComp Bool :=
  if h : input.1 ≠ 0 ∧ input.2.Coprime input.1 then
    letI : NeZero input.1 := ⟨h.1⟩
    paillierToDCR input.1 (typedAdversary adversary n input.1) bit
      (ZMod.unitOfCoprime input.2 (h.2.pow_right 2))
  else
    return false

private theorem paillierToDCRWord_eq_ite_dcrDistinguisher (adversary : AdversaryOf ℕ) (bit : Bool)
    (n : ℕ) (input : ℕ × ℕ) :
    paillierToDCRWord adversary bit n input =
      if input.1 ≠ 0 ∧ Nat.gcd input.2 input.1 = 1 then
        dcrDistinguisher adversary bit n input
      else
        return false := by
  unfold paillierToDCRWord
  by_cases h : input.1 ≠ 0 ∧ input.2.Coprime input.1
  · have hg : input.1 ≠ 0 ∧ Nat.gcd input.2 input.1 = 1 := h
    rw [dite_eq_left h, ite_eq_left hg]
    have : NeZero input.1 := ⟨h.1⟩
    simp only [dcrDistinguisher, paillierToDCR, lrExperiment, typedAdversary, AdversaryOf.restrict,
      map_bind, map_pure, bind_assoc, pure_bind, ↓reduceIte, List.headD_cons, List.tail_cons]
    refine congrArg _ (funext fun choice => ?_)
    by_cases hv : validMessages n (encNat input.1) choice.msg₀ choice.msg₁
    · cases bit <;> simp only [hv, ↓reduceIte, Bool.false_eq_true, MessagePair.select_false,
        MessagePair.select_true, oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
        ← oneAddUnit_pow_mod, powMod_mul_eq_val input.1 _ input.2 h.2]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  · have hg : ¬ (input.1 ≠ 0 ∧ Nat.gcd input.2 input.1 = 1) := h
    rw [dite_eq_right h, ite_eq_right hg]

private theorem isPPTOn_paillierToDCRWord {adversary : AdversaryOf ℕ} (hA : adversary.IsPPT encNat)
    (bit : Bool) :
    IsPPTOn (encProd encUnary (encProd encNat encNat)) encBool
      (fun input => paillierToDCRWord adversary bit input.1 input.2) := by
  have _ := isPPTOn_dcrDistinguisher hA bit
  refine IsPPTOn.congr (program := fun input =>
      if input.2.1 ≠ 0 ∧ Nat.gcd input.2.2 input.2.1 = 1 then
        dcrDistinguisher adversary bit input.1 input.2
      else
        return false) (by realize_ppt) fun x =>
    congrArg ProbComp.eval (paillierToDCRWord_eq_ite_dcrDistinguisher adversary bit x.1 x.2).symm

private theorem paillierToDCRWord_eq_paillierToDCR (adversary : AdversaryOf ℕ) (bit : Bool)
    (n N : ℕ) [NeZero N] (y : (ZMod (N ^ 2))ˣ) :
    paillierToDCRWord adversary bit n (N, (y : ZMod (N ^ 2)).val) =
      paillierToDCR N (typedAdversary adversary n N) bit y := by
  have hy : (y : ZMod (N ^ 2)).val.Coprime N :=
    (ZMod.val_coe_unit_coprime y).coprime_dvd_right (dvd_pow_self N two_ne_zero)
  rw [paillierToDCRWord, dite_eq_left ⟨NeZero.ne N, hy⟩]
  congr 1
  exact Units.ext (by simp)

private theorem paillierToDCRWord_eq_dcrDistinguisher_of_unit (adversary : AdversaryOf ℕ)
    (bit : Bool) (n N : ℕ) [NeZero N] (y : (ZMod (N ^ 2))ˣ) :
    paillierToDCRWord adversary bit n (N, (y : ZMod (N ^ 2)).val) =
      dcrDistinguisher adversary bit n (N, (y : ZMod (N ^ 2)).val) := by
  have hy : N ≠ 0 ∧ Nat.gcd (y : ZMod (N ^ 2)).val N = 1 :=
    ⟨NeZero.ne N, (ZMod.val_coe_unit_coprime y).coprime_dvd_right (dvd_pow_self N two_ne_zero)⟩
  rw [paillierToDCRWord_eq_ite_dcrDistinguisher, ite_eq_left hy]

/-! ### The hops -/

/-- Ingredient of the proof of [KatzLindell2020], Theorem 15.13 (locator not verified): once the
adversary has chosen its messages, encrypting `m` is within `5 / 2 ^ n` of answering with
`(1 + N) ^ m * s ^ N` for a uniform unit `s`, for a modulus with `n`-bit primes. -/
private theorem advantage_encrypt_dcrReal_le (d : Desc) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (adversary : AdversaryOf ℕ) (state : List Bool)
    (m : ℕ) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
        fun r => ProbComp.eval (adversary.guess n state
          (encNat (ciphertext d.modulus m (unitOrOne d.modulus r)))))
      ((PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).bind fun s =>
        ProbComp.eval (adversary.guess n state
          (encNat (powMod (d.modulus ^ 2) (1 + d.modulus) m *
            ((s ^ d.modulus : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)).val %
              d.modulus ^ 2)))) ≤
      5 / 2 ^ n := by
  let K : ℕ → Game := fun x => ProbComp.eval (adversary.guess n state
    (encNat (ciphertext d.modulus m (unitOrOne d.modulus x))))
  -- Reduction modulo `N` sends the uniform unit modulo `N ^ 2` to the uniform unit modulo `N`.
  convert Game.advantage_sampleModNat_units_le
    d.property.prime_fst d.property.prime_snd d.property.fst_ne_snd
    hsize.1 hsize.2 K using 2
  rw [← Probability.PMF.uniformOfFintype_map_monoidHom
    (ZMod.unitsMap (dvd_pow_self d.modulus two_ne_zero)) (ZMod.unitsMap_surjective _),
    PMF.bind_map]
  exact congrArg _ (funext fun s => by
    simp only [Function.comp_apply, K, powMod_mul_val_pow_eq_ciphertext])

/-- Ingredient of the proof of [KatzLindell2020], Theorem 15.13 (locator not verified; the case
`y` uniform): the DCR random games of the two reduction distinguishers are equal, because they run
the typed reduction, whose random experiment does not depend on the challenge bit. -/
private theorem dcrRandomGame_dcrDistinguisher_false_eq_true (setup : ℕ → PMF Desc)
    (adversary : AdversaryOf ℕ) (n : ℕ) :
    dcrRandomGame setup (dcrDistinguisher adversary false) n =
      dcrRandomGame setup (dcrDistinguisher adversary true) n := by
  simp only [dcrRandomGame, Game.withSetup, ← paillierToDCRWord_eq_dcrDistinguisher_of_unit,
    paillierToDCRWord_eq_paillierToDCR]
  exact congrArg _ (funext fun d => eval_dcrRandomExperiment_paillierToDCR _ false true)

/-- For any balanced-modulus law `setup : ℕ → PMF Desc` whose primes at parameter `n` have at
least `n` bits, the public-key IND-CPA experiment on `(setup n).map (fun d => encNat d.modulus)` is
within `5 / 2 ^ n` of `dcrRealGame setup (dcrDistinguisher adversary bit) n`. -/
private theorem advantage_publicKeyGameOn_dcrRealGame_le {setup : ℕ → PMF Desc} {n : ℕ}
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) (bit : Bool) :
    Game.advantage
      (publicKeyGameOn validMessages ((setup n).map fun d => encNat d.modulus)
        encrypt adversary bit n)
      (dcrRealGame setup (dcrDistinguisher adversary bit) n) ≤ 5 / 2 ^ n := by
  simp only [publicKeyGameOn, encrypt, dcrRealGame, Game.withSetup, dcrRealExperiment,
    dcrDistinguisher, ProbComp.eval_uniform, pmf_norm, apply_ite ProbComp.eval, ofBits_encNat]
  peel_binds d choice
  by_cases hv : validMessages n (encNat d.modulus) choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte]
    exact advantage_encrypt_dcrReal_le d n (hsize d d_mem) adversary choice.state _
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const, Game.advantage_self, zero_le]

/-- Step toward Paillier IND-CPA security via `CloseTo` (after [KatzLindell2020], Theorem
15.13, locator not verified; tracked in #5293): if the public-key marginal of `keyGen n` is within
`ε` statistical distance (`CloseTo`) of `(setup n).map (fun d => encNat d.modulus)`, where all
`setup n` primes have at least `n` bits, then the IND-CPA advantage of `adversary` at `n` is at
most the sum of the two DCR distinguishing advantages of `dcrDistinguisher` plus
`2 * ε + 10 / 2 ^ n`. -/
theorem advantage_gameOn_le_dcr_of_closeTo
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {setup : ℕ → PMF Desc} {n : ℕ} {ε : ℝ≥0}
    (hclose : CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) ε)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Encryption.advantage (gameOn validMessages keyGen encrypt adversary) n ≤
      Game.advantage (dcrRealGame setup (dcrDistinguisher adversary false) n)
        (dcrRandomGame setup (dcrDistinguisher adversary false) n) +
      Game.advantage (dcrRealGame setup (dcrDistinguisher adversary true) n)
        (dcrRandomGame setup (dcrDistinguisher adversary true) n) +
      (2 * ε + 10 / 2 ^ n) := by
  have hclose_hop (bit : Bool) :
      Game.advantage (ProbComp.eval (gameOn validMessages keyGen encrypt adversary bit n))
        (publicKeyGameOn validMessages ((setup n).map fun d => encNat d.modulus)
          encrypt adversary bit n) ≤ ε := by
    rw [eval_gameOn_eq_publicKeyGameOn]
    simp only [publicKeyGameOn, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    exact Game.advantage_bind_le_of_closeTo hclose _
  game_trans using [hclose_hop false,
    advantage_publicKeyGameOn_dcrRealGame_le hsize adversary false, le_rfl,
    dcrRandomGame_dcrDistinguisher_false_eq_true setup adversary n, le_rfl,
    advantage_publicKeyGameOn_dcrRealGame_le hsize adversary true, hclose_hop true]

/-- Step toward Paillier IND-CPA security under `DCR` via `CloseTo` (after [KatzLindell2020],
Theorem 15.13, locator not verified; tracked in #5293): if a key generator's public-key marginal
is within negligible statistical distance (`CloseTo`) of a balanced-modulus law `setup` whose
primes have at least `n` bits, and DCR is hard relative to `setup`, then `(keyGen, encrypt)` is
`INDCPAOn validMessages encNat`. -/
theorem DCR.indcpaOn_of_closeTo
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {setup : ℕ → PMF Desc} {ε : ℕ → ℝ≥0}
    (hclose : ∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) (ε n))
    (hneg : Negligible ε)
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR setup) :
    INDCPAOn validMessages encNat keyGen encrypt := by
  intro adversary hA
  have hD (bit : Bool) : Negligible fun n =>
      Game.advantage (dcrRealGame setup (dcrDistinguisher adversary bit) n)
        (dcrRandomGame setup (dcrDistinguisher adversary bit) n) := by
    have hreal (n : ℕ) : dcrRealGame setup (paillierToDCRWord adversary bit) n =
        dcrRealGame setup (dcrDistinguisher adversary bit) n := by
      simp only [dcrRealGame, Game.withSetup, dcrRealExperiment,
        paillierToDCRWord_eq_dcrDistinguisher_of_unit]
    have hrand (n : ℕ) : dcrRandomGame setup (paillierToDCRWord adversary bit) n =
        dcrRandomGame setup (dcrDistinguisher adversary bit) n := by
      simp only [dcrRandomGame, Game.withSetup, paillierToDCRWord_eq_dcrDistinguisher_of_unit]
    simpa only [hreal, hrand] using
      hDCR (paillierToDCRWord adversary bit) (isPPTOn_paillierToDCRWord hA bit)
  negligible using fun n => advantage_gameOn_le_dcr_of_closeTo (hclose n) (hsize n) adversary

/-- Step toward Paillier IND-CPA security under DCR (after [KatzLindell2020], Theorem 15.13,
locator not verified; source audit and registration tracked in #5293, #6060): if the decisional
composite residuosity problem is hard relative to the generator's law, then `(keyGen gen, encrypt)`
satisfies `Encryption.INDCPAOn validMessages encNat`. The hypothesis `hsize` (primes of at least
`n` bits) makes the statistical distance between our encryption randomness and a uniform unit of
`ZMod N` negligible; the book's encryption samples a uniform unit directly and needs no such
hypothesis. -/
theorem DCR.indcpaOn_paillier {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn validMessages encNat (keyGen gen) encrypt :=
  DCR.indcpaOn_of_closeTo (fun n => by
    have hpk : (ProbComp.eval (keyGen gen n)).map Prod.fst =
        (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
      simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      exact PMF.bind_pure_comp _ _
    rw [hpk]
    exact CloseTo.refl _) negligible_zero hsize hDCR

end Cslib.Crypto.Paillier
