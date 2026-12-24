/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.EncodedROM
public import CslibFrontier.Computability.Interactive.Security.Oracle -- shake: keep
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString

/-!
# Actual Schnorr sampling in the adaptive random-oracle game

`schnorrEncodedROMScheme` takes its key law and scalar-nonce law as parameters. The native
scheme `schnorrNativeROMScheme` samples with `schnorrSigKeyGen` and `sampleExp`, each within
statistical distance `2⁻ⁿ` of the ideal uniform law, and the sampled-simulator word bound
(`succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le`) is proved for the ideal game. This
module moves a forger from the actual laws to the ideal ones in the existing EUF-CMA game:

* each signing call pays one nonce error, with the forger's output, the shared hash cache and the
  signing log all retained; hash calls pay nothing, because their transitions are identical;
* key generation pays one more error, before the exact ideal representation bridge
  `eufCmaGame_schnorrEncodedROMScheme_eq` applies.

For a forger making at most `Qs` signing calls the total is `(Qs + 1) / 2 ^ n`. For a native
oracle-PPT forger and a deterministic group family whose encoded descriptions have polynomial
length, the saved-coin adapter of `WordRandomOracle` supplies the call budget, so the bound needs
no assumed query cap. These are statistical transport laws for the existing games; they do not
certify the forking reduction.

## Main results

* `closeTo_runWith_schnorrEncodedROMScheme`: adaptive joint-state nonce replacement.
* `closeTo_eufCmaGame_schnorrNativeROMScheme`: actual key and nonce sampling versus the ideal game.
* `exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme`: native forgers with a derived polynomial
  query budget, for deterministic descriptions of polynomial encoded length.

## References

Original compositions of the existing sampler, stateful replacement and representation laws.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Interactive Protocols Protocols.ROMSignature OracleComp Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily) (d : F.Desc) (n m : ℕ)

/-- Adaptive signing pays one sampler error per signing request, retaining all output and state.
The secret key is an arbitrary word, and the cache and log may already contain entries. -/
theorem closeTo_runWith_schnorrEncodedROMScheme
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.schnorrEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk) program state)
      (runWith (handler (F.schnorrEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk) program state)
      (Qs * (1 / 2 ^ n : ℝ≥0)) := by
  apply h.closeTo_runWith
  intro q state
  cases q with
  | inl msg =>
    simpa only [signingCost, Nat.cast_one, one_mul, handler, schnorrEncodedROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      OracleComp.runWith_eq_run_interpret] using
      (F.closeTo_uniform_sampleExp n d).symm.bind_left (fun r => do
        let signed ← runWith (oracle (BitString m))
          ((F.schnorrEncodedROMScheme d m keyLaw
            (PMF.uniformOfFintype (ZMod (F.order d)))).sign sk msg r) state.1
        return (signed.1, (signed.2, msg :: state.2)))
  | inr word =>
    simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using
      CloseTo.refl (handler (F.schnorrEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk (Sum.inr word) state)

/-- Replacing any key law `keyLaw` within statistical distance `δkey` of `F.schnorrIdealKeyGen d`
and replacing `F.sampleExp n d` by uniform nonces in `schnorrEncodedROMScheme` costs at most
`δkey + Qs / 2 ^ n` in the adaptive EUF-CMA game, targeting `F.schnorrWordROMScheme d m`. -/
theorem closeTo_eufCmaGame_schnorrEncodedROMScheme_of_closeTo
    (keyLaw : PMF (List Bool × List Bool)) {δkey : ℝ≥0}
    (hkey : CloseTo keyLaw (F.schnorrIdealKeyGen d) ↑δkey)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo
      (eufCmaGame (F.schnorrEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) A)
      (eufCmaGame (F.schnorrWordROMScheme d m) (F.schnorrDecodedForger d A))
      ↑(δkey + Qs * (1 / 2 ^ n : ℝ≥0)) := by
  rw [← F.eufCmaGame_schnorrEncodedROMScheme_eq d A]
  have hhandler (sk : List Bool) :
      handler (F.schnorrEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk =
      handler (F.schnorrEncodedROMScheme d m (F.schnorrIdealKeyGen d)
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk :=
    funext fun q => funext fun _ => by cases q <;> rfl
  have hcontains (log : List (List Bool)) (msg : List Bool) :
      @List.contains (List Bool) instBEqOfDecidableEq log msg = log.contains msg :=
    Bool.eq_iff_iff.mpr (by simp)
  unfold eufCmaGame
  simp only [PMF.monad_bind_eq_bind, hhandler, hcontains]
  simpa only [schnorrEncodedROMScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    OracleComp.runWith_eq_run_interpret] using
    hkey.bind (δ := Qs * (1 / 2 ^ n : ℝ≥0)) fun keys _ =>
      CloseTo.bind_right A.coins fun coins _ =>
        (F.closeTo_runWith_schnorrEncodedROMScheme d n m (F.schnorrIdealKeyGen d) keys.2
          (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left fun forged => do
            let verified ← runWith (oracle (BitString m))
              ((F.schnorrEncodedROMScheme d m (F.schnorrIdealKeyGen d)
                (PMF.uniformOfFintype (ZMod (F.order d)))).verify
                  keys.1 forged.1.1 forged.1.2) forged.2.1
            return verified.1 && !(forged.2.2.contains forged.1.1)

/-- The actual key and nonce distributions of the native scheme cost at most one key error plus
one error per signing call. The final verification uses the same cache; repeated signing requests
remain allowed. The right side is the existing canonical word game, with total outer signature
decoding. -/
theorem closeTo_eufCmaGame_schnorrNativeROMScheme
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.schnorrNativeROMScheme n d m) A)
      (eufCmaGame (F.schnorrWordROMScheme d m) (F.schnorrDecodedForger d A))
      ((Qs + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  have h := F.closeTo_eufCmaGame_schnorrEncodedROMScheme_of_closeTo d n m
    (ProbComp.eval (F.schnorrSigKeyGen n d)) (F.closeTo_schnorrSigKeyGen n d).symm A hA
  unfold schnorrNativeROMScheme
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, add_comm] using h

/-- An actual native forger gets one efficient replay and one parameter-only polynomial query
budget from actual key-generation support. Descriptions here are a fixed deterministic family whose
encoded length is polynomial in the security parameter; the family need not be computable, and
this does not assert a random-setup routing theorem. The word forger's game retains the actual key
and nonce laws of the native scheme before statistical transport. -/
theorem exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n)) (program n))
          (eufCmaGame (F.schnorrWordROMScheme (description n) (width n))
            (F.schnorrDecodedForger (description n) A))
          ((budget + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger (gen := fun n => F.schnorrSigKeyGen n (description n))
      (program := program)
      (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgenLength (n, description n) keys hkeys).trans (hinputBound n)))
      hprogram
  exact ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n =>
    let ⟨hbudget, heq⟩ := hgame n (BitString (width n)) (encBitString (width n))
      (F.schnorrNativeROMScheme n (description n) (width n)) rfl
    ⟨hbudget, heq ▸ F.closeTo_eufCmaGame_schnorrNativeROMScheme (description n) n (width n)
      _ hbudget⟩⟩

end Cslib.Crypto.PrimeOrderGroupFamily
