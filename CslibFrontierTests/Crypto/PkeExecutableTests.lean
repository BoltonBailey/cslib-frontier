/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.BGN
import CslibFrontier.Crypto.Computational.BGWBroadcastEnc
import CslibFrontier.Crypto.Computational.Benaloh
import CslibFrontier.Crypto.Computational.CocksIBE.Concrete
import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Concrete
import CslibFrontier.Crypto.Protocols.BurmesterDesmedt
import CslibFrontier.Crypto.Protocols.CatalanoFioreVC.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import Mathlib.Tactic.NormNum.Prime

/-!
# Executable tests for public-key encryption, IBE, vector commitments, and group key agreement

Consolidated concrete `decide` checks and boundary witnesses for BGN, Benaloh, BGW broadcast
encryption, Cocks IBE, Catalano–Fiore VC, Burmester–Desmedt, and Okamoto–Uchiyama.
-/

set_option linter.privateModule false

/-! ## BGN -/

section BGNSection

namespace CslibFrontierTests.Crypto.BGN

open Cslib.Crypto.BGN

/-! ### `n = 15` -/

/-- `n = 15 = 3 * 5` with `g = 1`, so `h = 5`, `gT = 1` and `hT = 5`. -/
def toy15 : Params 15 (ZMod 15) (ZMod 15) where
  q₁ := 3
  q₂ := 5
  mul_eq := rfl
  g := 1
  a := 1
  pair := LinearMap.mul (ZMod 15) (ZMod 15)

example : toy15.h = 5 ∧ toy15.gT = 1 ∧ toy15.hT = 5 := by decide

/-- Every message below `5` is recovered, for every randomness. -/
example : ∀ (m : Fin 5) (r : ZMod 15),
    (toy15.decrypt (toy15.enc m.val r)).map Fin.val = some m.val := by
  decide

/-- The sum of encryptions of `2` and `1` decrypts to `3`. -/
example : (toy15.decrypt (toy15.enc 2 7 + toy15.enc 1 11)).map Fin.val = some 3 := by decide

/-- The product of encryptions of `2` and `2` decrypts to `4`, and the product of encryptions of
`2` and `3` to `6 % 5 = 1`: products wrap around too. -/
example :
    (toy15.decryptT (toy15.mul (toy15.enc 2 7) (toy15.enc 2 13) 4)).map Fin.val = some 4 ∧
      (toy15.decryptT (toy15.mul (toy15.enc 2 7) (toy15.enc 3 11) 4)).map Fin.val = some 1 := by
  decide

/-- The formula `(x₀ ∧ x₁) ∨ (x₂ ∧ ¬x₃) ∨ (¬x₀ ∧ x₃)`. -/
def formula : List (Clause (Fin 4)) :=
  [⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨2, true⟩, ⟨3, false⟩⟩, ⟨⟨0, false⟩, ⟨3, true⟩⟩]

/-- An assignment satisfying the first two clauses. -/
def twoClauses : Fin 4 → Bool := ![true, true, true, false]

/-- An assignment satisfying no clause. -/
def noClause : Fin 4 → Bool := ![false, true, false, false]

/-- Randomness of the four input ciphertexts. -/
def inputRand : Fin 4 → ZMod 15 := ![3, 14, 8, 6]

example : satisfiedCount formula twoClauses = 2 ∧ satisfiedCount formula noClause = 0 := by
  decide

/-- Evaluating `formula` on encrypted bits and decrypting counts the satisfied clauses: `2` for
`twoClauses` and `0`, so the formula is false, for `noClause`. -/
example :
    (toy15.decryptT (toy15.evalDNF formula
        (fun i => toy15.enc ((twoClauses i).toNat : ZMod 15) (inputRand i)) 9)).map Fin.val =
        some 2 ∧
      (toy15.decryptT (toy15.evalDNF formula
        (fun i => toy15.enc ((noClause i).toNat : ZMod 15) (inputRand i)) 9)).map Fin.val =
        some 0 := by
  decide

/-- Non-vacuity of the generator order hypotheses on `toy15`. -/
theorem toy15_g_injective : Function.Injective fun x : ZMod 15 => x • toy15.g := by decide

theorem toy15_gT_injective : Function.Injective fun x : ZMod 15 => x • toy15.gT := by decide

/-- A message of at least `q₂ = 5` wraps around modulo `q₂`: `8 ↦ 3`. -/
example : (toy15.decrypt (toy15.enc 8 7)).map Fin.val = some 3 := by decide

/-- The factor `q₂ = 5` is not a decryption key: multiplying by it does not remove the blinding
term, while `q₁ = 3` does. -/
example :
    (5 : ZMod 15) • toy15.enc 1 1 ≠ (5 : ZMod 15) • toy15.enc 1 0 ∧
      (3 : ZMod 15) • toy15.enc 1 1 = (3 : ZMod 15) • toy15.enc 1 0 := by
  decide

/-! ### The order hypotheses are needed -/

/-- `toy15` with the generator `5`, of order `3`: then `q₁ • g = 0`. -/
def lowOrder15 : Params 15 (ZMod 15) (ZMod 15) :=
  { toy15 with g := 5 }

/-- With a generator of order `3`, the hypothesis of `decrypt_enc` fails and every message
decrypts to `0`. -/
example :
    ¬ Function.Injective (fun x : ZMod 15 => x • lowOrder15.g) ∧
      ∀ (m : Fin 5) (r : ZMod 15),
        (lowOrder15.decrypt (lowOrder15.enc m.val r)).map Fin.val = some 0 := by
  decide

/-- `toy15` with the zero pairing. -/
def zeroPairing15 : Params 15 (ZMod 15) (ZMod 15) :=
  { toy15 with pair := 0 }

/-- With the zero pairing, source decryption still works, the hypothesis of `decryptT_encT`
fails, and the product of encryptions of `1` and `1` decrypts to `0`. -/
example :
    (zeroPairing15.decrypt (zeroPairing15.enc 1 7)).map Fin.val = some 1 ∧
      ¬ Function.Injective (fun x : ZMod 15 => x • zeroPairing15.gT) ∧
      (zeroPairing15.decryptT
        (zeroPairing15.mul (zeroPairing15.enc 1 7) (zeroPairing15.enc 1 2) 4)).map Fin.val =
        some 0 := by
  decide

/-! ### `n = 21` with a generator and an exponent other than `1` -/

/-- `n = 21 = 3 * 7` with `g = 2` and second generator `2 • g`, so `h = 7`, `gT = 4` and
`hT = 14`. -/
def toy21 : Params 21 (ZMod 21) (ZMod 21) where
  q₁ := 3
  q₂ := 7
  mul_eq := rfl
  g := 2
  a := 2
  pair := LinearMap.mul (ZMod 21) (ZMod 21)

example : toy21.h = 7 ∧ toy21.gT = 4 ∧ toy21.hT = 14 := by decide

example : ∀ (m : Fin 7) (r : ZMod 21),
    (toy21.decrypt (toy21.enc m.val r)).map Fin.val = some m.val := by
  decide

/-- `2 * 3 = 6` is below `q₂ = 7` and is recovered; `3 * 5 = 15` wraps to `1`. -/
example :
    (toy21.decryptT (toy21.mul (toy21.enc 2 19) (toy21.enc 3 5) 11)).map Fin.val = some 6 ∧
      (toy21.decryptT (toy21.mul (toy21.enc 3 19) (toy21.enc 5 5) 11)).map Fin.val = some 1 := by
  decide

/-- The explicit randomness of `pair_enc_enc`, with the term from `a * q₂ = 14`, on concrete
values. -/
example :
    toy21.pair (toy21.enc 2 19) (toy21.enc 3 5) =
      toy21.encT 6 (2 * 5 + 19 * 3 + 2 * 7 * 19 * 5) := by
  decide

/-! ### Coprime factors are not needed for correctness -/

/-- `n = 9 = 3 * 3`: the two factors are equal. -/
def toy9 : Params 9 (ZMod 9) (ZMod 9) where
  q₁ := 3
  q₂ := 3
  mul_eq := rfl
  g := 1
  a := 1
  pair := LinearMap.mul (ZMod 9) (ZMod 9)

/-- Three-clause 2-DNF formula matching `toy9.q₂ = 3`. -/
private def formula3 : List (Clause (Fin 3)) :=
  [⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨0, true⟩, ⟨2, true⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩]

/-- All-true assignment for `formula3`. -/
private def allTrue3 : Fin 3 → Bool := ![true, true, true]

/-- Decryption and the homomorphic product are correct although `gcd q₁ q₂ = 3`; however, when
`φ.length = toy9.q₂ = 3` and all three clauses hold, `decryptT` wraps `3 % 3` to `0`. -/
example :
    (∀ (m : Fin 3) (r : ZMod 9), (toy9.decrypt (toy9.enc m.val r)).map Fin.val = some m.val) ∧
      (toy9.decryptT (toy9.mul (toy9.enc 2 4) (toy9.enc 1 7) 5)).map Fin.val = some 2 ∧
      formula3.length = toy9.q₂ ∧
      (∀ c ∈ formula3, c.holds allTrue3 = true) ∧
      (toy9.decryptT (toy9.evalDNF formula3
        (fun i => toy9.enc ((allTrue3 i).toNat : ZMod 9) 4) 5)).map Fin.val = some 0 := by
  decide

end CslibFrontierTests.Crypto.BGN

end BGNSection

/-! ## Benaloh -/

section BenalohSection

namespace CslibFrontierTests.Crypto.Benaloh

open Cslib.Crypto.Benaloh
open Cslib.ForMathlib.ZMod (units_pow_div_eq_one_of_dvd_sub_one)

/-- Helper constructing a unit in `(ZMod n)ˣ` from a literal coprime residue. -/
def mkUnit (n a : ℕ) (h : a.Coprime n := by decide) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime a h

/-! ### Prime `r = 3`: `p = 7, q = 5, n = 35` -/

/-- Valid Benaloh parameters with `p = 7, q = 5, r = 3, n = 35, y = 2`. -/
def params35 : BenalohParams :=
  BenalohParams.ofPrime 7 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (mkUnit 35 2) (by decide)

/-- Executable checks for `n = 35, r = 3, y = 2`: `decBase = 11`, exact decryption for
`m = 0, 1, 2`, homomorphic addition with wraparound `2 + 2 ≡ 1 (mod 3)`, scalar multiplication
`2 * 2 ≡ 1 (mod 3)`, re-randomization, and `m ≥ 3` wraparound (`m = 3, 4, 5`). -/
theorem benaloh_35_r3_exec_and_homomorphic :
    params35.decBase = mkUnit 35 11 ∧
    params35.decBase ^ 2 = mkUnit 35 16 ∧
    params35.decBase ^ 3 = 1 ∧
    params35.decrypt (encrypt params35.y 3 0 (mkUnit 35 3)) = some 0 ∧
    params35.decrypt (encrypt params35.y 3 1 (mkUnit 35 4)) = some 1 ∧
    params35.decrypt (encrypt params35.y 3 2 (mkUnit 35 6)) = some 2 ∧
    params35.decrypt
      (encrypt params35.y 3 2 (mkUnit 35 3) * encrypt params35.y 3 2 (mkUnit 35 4)) = some 1 ∧
    params35.decrypt ((encrypt params35.y 3 2 (mkUnit 35 3)) ^ 2) = some 1 ∧
    params35.decrypt
      (encrypt (mkUnit 35 2) 3 1 (mkUnit 35 2) * (mkUnit 35 9) ^ 3) = some 1 ∧
    params35.decrypt (encrypt params35.y 3 3 (mkUnit 35 2)) = some 0 ∧
    params35.decrypt (encrypt params35.y 3 4 (mkUnit 35 2)) = some 1 ∧
    params35.decrypt (encrypt params35.y 3 5 (mkUnit 35 2)) = some 2 := by
  change
    (mkUnit 35 2) ^ 8 = mkUnit 35 11 ∧
    ((mkUnit 35 2) ^ 8) ^ 2 = mkUnit 35 16 ∧
    ((mkUnit 35 2) ^ 8) ^ 3 = 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 0 (mkUnit 35 3)) = some 0 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 1 (mkUnit 35 4)) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 2 (mkUnit 35 6)) = some 2 ∧
    decryptRaw (mkUnit 35 2) 3 8
      (encrypt (mkUnit 35 2) 3 2 (mkUnit 35 3) * encrypt (mkUnit 35 2) 3 2 (mkUnit 35 4)) =
        some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 ((encrypt (mkUnit 35 2) 3 2 (mkUnit 35 3)) ^ 2) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8
      (encrypt (mkUnit 35 2) 3 1 (mkUnit 35 2) * (mkUnit 35 9) ^ 3) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 3 (mkUnit 35 2)) = some 0 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 4 (mkUnit 35 2)) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 5 (mkUnit 35 2)) = some 2
  decide

/-! ### Composite `r = 15`: `p = 31, q = 17, n = 527` (positive and sharpness witnesses) -/

/-- Valid composite-`r` Benaloh parameters with `p = 31, q = 17, r = 15, n = 527, y = 3`. -/
def params527 : BenalohParams where
  p := 31
  q := 17
  r := 15
  prime_p := by decide
  prime_q := by decide
  p_ne_q := by decide
  two_lt_q := by decide
  two_le_r := by decide
  r_dvd_p_sub_one := by decide
  coprime_r_p_div := by decide
  coprime_r_q_sub_one := by decide
  y := mkUnit 527 3
  y_pow_ne_one f hf hfr := by
    have hle : f ≤ 15 := Nat.le_of_dvd (by decide) hfr
    interval_cases f
    all_goals first
      | exact absurd hf (by decide)
      | exact absurd hfr (by decide)
      | decide

/-- Composite `r = 15` (`n = 527`): `y = 3` decrypts `9`, `11`, and their wrapped homomorphic sum
`9 + 11 ≡ 5 (mod 15)`; by contrast, `y = 2` passes `2 ^ (480 / 15) = 35 ≠ 1` yet fails
`2 ^ (480 / 3) = 1`, colliding `m = 0` and `m = 5` to `some 0` under `decryptRaw`. -/
theorem benaloh_527_composite_r15_and_sharpness :
    params527.decBase = mkUnit 527 443 ∧
    params527.decrypt (encrypt params527.y 15 9 (mkUnit 527 2)) = some 9 ∧
    params527.decrypt (encrypt params527.y 15 11 (mkUnit 527 4)) = some 11 ∧
    params527.decrypt
      (encrypt params527.y 15 9 (mkUnit 527 2) * encrypt params527.y 15 11 (mkUnit 527 4)) =
        some 5 ∧
    (mkUnit 527 2) ^ 32 = mkUnit 527 35 ∧
    (mkUnit 527 2) ^ 32 ≠ 1 ∧
    (mkUnit 527 2) ^ 160 = 1 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 0 (mkUnit 527 4)) = some 0 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 5 (mkUnit 527 4)) = some 0 := by
  change
    (mkUnit 527 3) ^ 32 = mkUnit 527 443 ∧
    decryptRaw (mkUnit 527 3) 15 32 (encrypt (mkUnit 527 3) 15 9 (mkUnit 527 2)) = some 9 ∧
    decryptRaw (mkUnit 527 3) 15 32 (encrypt (mkUnit 527 3) 15 11 (mkUnit 527 4)) = some 11 ∧
    decryptRaw (mkUnit 527 3) 15 32
      (encrypt (mkUnit 527 3) 15 9 (mkUnit 527 2) * encrypt (mkUnit 527 3) 15 11 (mkUnit 527 4)) =
        some 5 ∧
    (mkUnit 527 2) ^ 32 = mkUnit 527 35 ∧
    (mkUnit 527 2) ^ 32 ≠ 1 ∧
    (mkUnit 527 2) ^ 160 = 1 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 0 (mkUnit 527 4)) = some 0 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 5 (mkUnit 527 4)) = some 0
  decide

/-! ### Negative parameter-violation witnesses -/

/-- Choosing `y = 2 ^ 3 = 8` (a `3`-rd residue mod `35`) collapses plaintexts: `encrypt 8 3 0 2`
equals `encrypt 8 3 1 1`, and `decryptRaw` maps `m = 0, 1, 2` all to `some 0`. -/
theorem neg_y_rth_residue_collapses_35 :
    IsRthResidue 35 3 (mkUnit 35 8) ∧
    encrypt (mkUnit 35 8) 3 0 (mkUnit 35 2) = encrypt (mkUnit 35 8) 3 1 (mkUnit 35 1) ∧
    decryptRaw (mkUnit 35 8) 3 8 (encrypt (mkUnit 35 8) 3 0 (mkUnit 35 3)) = some 0 ∧
    decryptRaw (mkUnit 35 8) 3 8 (encrypt (mkUnit 35 8) 3 1 (mkUnit 35 3)) = some 0 ∧
    decryptRaw (mkUnit 35 8) 3 8 (encrypt (mkUnit 35 8) 3 2 (mkUnit 35 3)) = some 0 := by
  refine ⟨⟨mkUnit 35 2, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- Violating `Nat.Coprime r (q - 1)` at `p = 7, q = 13, r = 3, n = 91` (`φ = 72, φ / 3 = 24`):
every unit `c` satisfies `c ^ 24 = 1`, so `decryptRaw` collapses `m = 0, 1, 2` to `some 0`. -/
theorem neg_not_coprime_q_sub_one_collapses_91 :
    ¬ Nat.Coprime 3 (13 - 1) ∧
    (∀ c : (ZMod 91)ˣ, c ^ 24 = 1) ∧
    decryptRaw (mkUnit 91 2) 3 24 (encrypt (mkUnit 91 2) 3 0 (mkUnit 91 3)) = some 0 ∧
    decryptRaw (mkUnit 91 2) 3 24 (encrypt (mkUnit 91 2) 3 1 (mkUnit 91 3)) = some 0 ∧
    decryptRaw (mkUnit 91 2) 3 24 (encrypt (mkUnit 91 2) 3 2 (mkUnit 91 3)) = some 0 := by
  refine ⟨by decide, fun c =>
    units_pow_div_eq_one_of_dvd_sub_one (p := 7) (q := 13) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) c,
    by decide, by decide, by decide⟩

/-- Violating `Nat.Coprime r ((p - 1) / r)` at `p = 19, q = 5, r = 3, n = 95` (`(p - 1) / 3 = 6`,
`φ / 3 = 24`): `x = 2 ^ 24 = 26 ≠ 1` yet `26 = 6 ^ 3` IS a `3`-rd residue (`IsRthResidue 95 3 26`),
breaking `⟨x⟩ ∩ R_3 = {1}`; taking `x = 26` as base collapses `decryptRaw` to `some 0`, whereas
raw `decryptRaw` with non-cube `y = 2` still separates `m = 0, 1, 2`. -/
theorem neg_not_coprime_p_div_breaks_splitting_95 :
    ¬ Nat.Coprime 3 ((19 - 1) / 3) ∧
    (mkUnit 95 2) ^ 24 = mkUnit 95 26 ∧
    mkUnit 95 26 ≠ 1 ∧
    IsRthResidue 95 3 (mkUnit 95 26) ∧
    decryptRaw (mkUnit 95 26) 3 24 (encrypt (mkUnit 95 26) 3 1 (mkUnit 95 3)) = some 0 ∧
    decryptRaw (mkUnit 95 2) 3 24 (encrypt (mkUnit 95 2) 3 0 (mkUnit 95 3)) = some 0 ∧
    decryptRaw (mkUnit 95 2) 3 24 (encrypt (mkUnit 95 2) 3 1 (mkUnit 95 3)) = some 1 ∧
    decryptRaw (mkUnit 95 2) 3 24 (encrypt (mkUnit 95 2) 3 2 (mkUnit 95 3)) = some 2 := by
  refine ⟨by decide, by decide, by decide, ⟨mkUnit 95 6, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-! ### `r = 2` quadratic-residuosity boundary (`p = 5, q = 3, n = 15`) -/

/-- At `r = 2, n = 5 * 3 = 15`: `4 = 2 ^ 2` is a `2`-nd residue and square, `2` is neither, and
every unit satisfies `c ^ 4 = 1` (`φ(15) / 2 = 4`). -/
theorem r_eq_two_boundary_15 :
    IsRthResidue 15 2 (mkUnit 15 4) ∧
    IsSquare (mkUnit 15 4) ∧
    ¬ IsRthResidue 15 2 (mkUnit 15 2) ∧
    ¬ IsSquare (mkUnit 15 2) ∧
    (∀ c : (ZMod 15)ˣ, c ^ 4 = 1) := by
  have h4 : IsRthResidue 15 2 (mkUnit 15 4) := ⟨mkUnit 15 2, by decide⟩
  have h2 : ¬ IsRthResidue 15 2 (mkUnit 15 2) := by
    rintro ⟨u, hu⟩
    have hv : u.val ^ 2 = (2 : ZMod 15) := by
      have := congrArg Units.val hu
      simpa only [Units.val_pow_eq_pow_val, mkUnit, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
        using this
    have hall : ∀ x : ZMod 15, x ^ 2 ≠ 2 := by decide
    exact hall u.val hv
  refine ⟨h4, (isRthResidue_two_iff 15 _).mp h4, h2,
    fun h => h2 ((isRthResidue_two_iff 15 _).mpr h),
    fun c => units_pow_div_eq_one_of_dvd_sub_one (p := 5) (q := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) c⟩

end CslibFrontierTests.Crypto.Benaloh

end BenalohSection

/-! ## BGWBroadcastEnc -/

section BGWBroadcastEncSection

namespace CslibFrontierTests.Crypto.BGWBroadcastEnc

open Cslib Cslib.Crypto.BGWBroadcastEnc Cslib.Probability
open scoped ENNReal

/-- Multiplication pairing on `ZMod q`. -/
def mulPairing (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q where
  toFun a := a • LinearMap.id
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Executable BGW tests over `ZMod 7` (`n = 3`, `α = 3`, `γ = 5`, `S = {0, 2}`): recipient
completeness for `{0, 2}`, excluded-user collapse & separation for `1 ∉ S`, empty broadcast `S = ∅`,
and punctured-table `decKeyWith` equivalence against a zeroed-out `n + 1` entry. -/
theorem bgw_exec_zmod7 :
    (∀ t : ZMod 7,
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (0 : Fin 3))
          ({0, 2} : Finset (Fin 3)) (0 : Fin 3)
          (encHeader (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) t) =
        sessionKey (mulPairing 7) 1 1 3 3 t ∧
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (2 : Fin 3))
          ({0, 2} : Finset (Fin 3)) (2 : Fin 3)
          (encHeader (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) t) =
        sessionKey (mulPairing 7) 1 1 3 3 t) ∧
    (∀ t : ZMod 7,
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (1 : Fin 3))
          ({0, 2} : Finset (Fin 3)) (1 : Fin 3)
          (encHeader (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) t) = 0) ∧
    decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (1 : Fin 3))
        ({0, 2} : Finset (Fin 3)) (1 : Fin 3)
        (encHeader (q := 7) (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) 4) ≠
      sessionKey (mulPairing 7) 1 1 3 3 4 ∧
    (∀ i : Fin 3, ∀ t : ZMod 7,
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 i)
          (∅ : Finset (Fin 3)) i
          (encHeader (q := 7) (n := 3) (1 : ZMod 7) 3 5 (∅ : Finset (Fin 3)) t) = 0) ∧
    decKeyWith (n := 3) (mulPairing 7)
        (fun k _ => if k = 4 then 0 else pkPow (q := 7) (1 : ZMod 7) 3 k)
        (userKey (q := 7) 1 3 5 (2 : Fin 3)) ({0, 2} : Finset (Fin 3)) (2 : Fin 3)
        (encHeader (q := 7) (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) 5) =
      sessionKey (mulPairing 7) 1 1 3 3 5 := by
  decide +kernel

/-- Negative boundary and degeneracy tests over `ZMod 11` (`n = 4`, `α = 2`, `γ = 6`,
`S = {1, 3}`): completeness on `S`, excluded users `{0, 2}`, wrong-user-key failure (`k = 3`
supplied to `i = 1`), `t = 0` boundary, `α = 0` trapdoor degeneracy, and zero-pairing collapse. -/
theorem bgw_exec_boundaries_zmod11 :
    (∀ i ∈ ({1, 3} : Finset (Fin 4)), ∀ t : ZMod 11,
      decKey (n := 4) (mulPairing 11) (1 : ZMod 11) 2 (userKey (q := 11) 1 2 6 i)
          ({1, 3} : Finset (Fin 4)) i
          (encHeader (n := 4) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4)) t) =
        sessionKey (mulPairing 11) 1 1 4 2 t) ∧
    (∀ i ∉ ({1, 3} : Finset (Fin 4)), ∀ t : ZMod 11,
      decKey (n := 4) (mulPairing 11) (1 : ZMod 11) 2 (userKey (q := 11) 1 2 6 i)
          ({1, 3} : Finset (Fin 4)) i
          (encHeader (n := 4) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4)) t) = 0) ∧
    sessionKey (mulPairing 11) (1 : ZMod 11) 1 4 2 0 = 0 ∧
    (∀ t : ZMod 11, sessionKey (mulPairing 11) (1 : ZMod 11) 1 4 0 t = 0) ∧
    decKey (n := 4) (mulPairing 11) (1 : ZMod 11) 2 (userKey (q := 11) 1 2 6 (3 : Fin 4))
        ({1, 3} : Finset (Fin 4)) (1 : Fin 4)
        (encHeader (q := 11) (n := 4) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4)) 5) ≠
      sessionKey (mulPairing 11) 1 1 4 2 5 ∧
    (∀ t : ZMod 11,
      sessionKey (0 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11) 1 1 4 2 t = 0) := by
  decide +kernel

/-- Local primality witness for `11`. -/
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Distributional `PMF` uniformity instantiations over `ZMod 11` (`n = 4`, `α = 2`, `γ = 6`,
`S = {1, 3}`): exact `(11 : ℝ≥0∞)⁻¹` session-key and `hdr.c₀` probabilities, uniform recipient
decapsulation for `i = 1 ∈ S`, and Dirac `PMF.pure 0` collapse for `i = 0 ∉ S`. -/
theorem bgw_pmf_zmod11 :
    ProbComp.eval (sampleSessionKey (q := 11) (mulPairing 11) 1 1 4 2) 7 = (11 : ℝ≥0∞)⁻¹ ∧
    ProbComp.eval (do
        let hdr ← sampleEncHeader (q := 11) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4))
        return hdr.c₀) 4 = (11 : ℝ≥0∞)⁻¹ ∧
    ProbComp.eval (do
        let hdr ← sampleEncHeader (q := 11) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4))
        return decKey (n := 4) (mulPairing 11) 1 2 (userKey (q := 11) 1 2 6 (1 : Fin 4))
          ({1, 3} : Finset (Fin 4)) (1 : Fin 4) hdr) =
      PMF.uniformOfFintype (ZMod 11) ∧
    ProbComp.eval (do
        let hdr ← sampleEncHeader (q := 11) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4))
        return decKey (n := 4) (mulPairing 11) 1 2 (userKey (q := 11) 1 2 6 (0 : Fin 4))
          ({1, 3} : Finset (Fin 4)) (0 : Fin 4) hdr) =
      PMF.pure 0 := by
  have hpair : mulPairing 11 (1 : ZMod 11) 1 ≠ 0 := by decide
  have hsess : ProbComp.eval (sampleSessionKey (q := 11) (mulPairing 11) 1 1 4 2) =
      PMF.uniformOfFintype (ZMod 11) :=
    eval_sampleSessionKey_uniform (mulPairing 11) 1 1 4 (by decide) hpair (ZMod.card 11)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hsess]
  · rw [eval_sampleHeaderC0_uniform (q := 11) (1 : ZMod 11) 2 6 {1, 3} (by decide) (ZMod.card 11)]
    simp
  · rw [eval_decKey_sampleEncHeader (mulPairing 11) 1 1 2 6 {1, 3} 1]
    simp only [show (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) by decide, ↓reduceIte, hsess]
  · rw [eval_decKey_sampleEncHeader (mulPairing 11) 1 1 2 6 {1, 3} 0]
    simp only [show (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide, ↓reduceIte]

end CslibFrontierTests.Crypto.BGWBroadcastEnc

end BGWBroadcastEncSection

/-! ## CocksIBE -/

section CocksIBESection

namespace CslibFrontierTests.Crypto.CocksIBE

open Cslib.Crypto.CocksIBE

/-- Construct a unit in `(ZMod 21)ˣ` from inverse residues. -/
def unit21 (k inv : ℕ) (hk : (k : ZMod 21) * (inv : ZMod 21) = 1) : (ZMod 21)ˣ :=
  ⟨k, inv, hk, by rw [mul_comm]; exact hk⟩

/-- Unit `1` in `(ZMod 21)ˣ` (`jacobiSym = 1`). -/
def u1 : (ZMod 21)ˣ := unit21 1 1 (by decide)

/-- Unit `2` in `(ZMod 21)ˣ` (`2 ^ 2 = 4`). -/
def u2 : (ZMod 21)ˣ := unit21 2 11 (by decide)

/-- Unit `4` in `(ZMod 21)ˣ` (`jacobiSym = 1`, yet `4 ≡ -2 (mod 3)`). -/
def u4 : (ZMod 21)ˣ := unit21 4 16 (by decide)

/-- Unit `8` in `(ZMod 21)ˣ` (`jacobiSym = -1`). -/
def u8 : (ZMod 21)ˣ := unit21 8 8 (by decide)

/-- Unit `13` in `(ZMod 21)ˣ` (`jacobiSym = -1`). -/
def u13 : (ZMod 21)ˣ := unit21 13 13 (by decide)

/-- Unit `17` in `(ZMod 21)ˣ` (`jacobiSym = 1`). -/
def u17 : (ZMod 21)ˣ := unit21 17 5 (by decide)

/-- Blum modulus `21 = 3 * 7`: mask Jacobi symbols (`u17 ↦ 1`, `u8 ↦ -1`, `u1 ↦ 1`, `u13 ↦ -1`),
positive-square (`a = 4 = 2 ^ 2`, with `u4` in the unused branch) and negative-square (`a = 5`,
`-5 = 4 ^ 2`) decryption, plus exhaustive verification that `5` is a QNR mod `21`. -/
theorem blum21_encrypt_decrypt_decide :
    jacobiSym u17.val.val 21 = 1 ∧
      jacobiSym u8.val.val 21 = -1 ∧
      jacobiSym u1.val.val 21 = 1 ∧
      jacobiSym u13.val.val 21 = -1 ∧
      jacobiSym (5 : ℤ) 21 = 1 ∧
      (∀ x : ZMod 21, x ^ 2 ≠ 5) ∧
      (4 : ZMod 21) ^ 2 = -(5 : ZMod 21) ∧
      decryptPair 21 true 2 (encryptPair (4 : ZMod 21) u17 u4) = 1 ∧
      decryptPair 21 true 2 (encryptPair (4 : ZMod 21) u8 u4) = -1 ∧
      decryptPair 21 false 4 (encryptPair (5 : ZMod 21) u1 u1) = 1 ∧
      decryptPair 21 false 4 (encryptPair (5 : ZMod 21) u1 u13) = -1 := by
  simp only [decryptPair, encryptPair, Bool.false_eq_true, ↓reduceIte]
  rw [show (u17.val.val : ℤ) = 17 by decide,
    show (u8.val.val : ℤ) = 8 by decide,
    show (u1.val.val : ℤ) = 1 by decide,
    show (u13.val.val : ℤ) = 13 by decide,
    show (encryptBit (4 : ZMod 21) u17 + 2 * 2).val = 20 by decide,
    show (encryptBit (4 : ZMod 21) u8 + 2 * 2).val = 2 by decide,
    show (encryptBit (-5 : ZMod 21) u1 + 2 * 4).val = 4 by decide,
    show (encryptBit (-5 : ZMod 21) u13 + 2 * 4).val = 19 by decide]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Failure and partial-CRT boundaries over `ZMod 21`: (1) `t = -u2` collapses
`encryptBit 4 t + 4` and its Jacobi symbol to `0`; (2) unit `u4 ≠ -2 (mod 21)` satisfies
`4 ≡ -2 (mod 3)`, so `1 + 2 * u4⁻¹` fails to be a unit and collapses `jacobiSym` to `0` instead of
`jacobiSym 4 21 = 1`; (3) feeding `r = 4` (`r ^ 2 = -5`) to the positive branch on `a = 5` fails
decryption. -/
theorem blum21_failure_boundaries_decide :
    encryptBit (4 : ZMod 21) (-u2) + 2 * (u2 : ZMod 21) = 0 ∧
      jacobiSym (encryptBit (4 : ZMod 21) (-u2) + 2 * (u2 : ZMod 21)).val 21 = 0 ∧
      (u4 : ZMod 21) ≠ -2 ∧
      ¬ IsUnit (1 + (2 : ZMod 21) * (u4⁻¹ : (ZMod 21)ˣ)) ∧
      jacobiSym u4.val.val 21 = 1 ∧
      jacobiSym (encryptBit (4 : ZMod 21) u4 + 2 * 2).val 21 = 0 ∧
      decryptPair 21 true 4 (encryptPair (5 : ZMod 21) u1 u1) ≠ jacobiSym u1.val.val 21 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · rw [show (encryptBit (4 : ZMod 21) (-u2) + 2 * (u2 : ZMod 21)).val = 0 by decide]
    decide +kernel
  · intro ⟨u, hu⟩
    have hzero : ((1 + (2 : ZMod 21) * (u4⁻¹ : (ZMod 21)ˣ)) : ZMod 21) * (7 : ZMod 21) = 0 := by
      decide
    rw [← hu] at hzero
    have h7 : (7 : ZMod 21) = 0 := by
      calc (7 : ZMod 21) = (u⁻¹ : (ZMod 21)ˣ) * ((u : ZMod 21) * 7) := by simp
        _ = 0 := by rw [hzero, mul_zero]
    exact (by decide : (7 : ZMod 21) ≠ 0) h7
  · rw [show u4.val.val = 4 by decide]
    decide +kernel
  · rw [show (encryptBit (4 : ZMod 21) u4 + 2 * 2).val = 9 by decide]
    decide +kernel
  · simp only [decryptPair, encryptPair, ↓reduceIte]
    rw [show (encryptBit (5 : ZMod 21) u1 + 2 * 4).val = 14 by decide,
      show u1.val.val = 1 by decide]
    decide +kernel

/-- Concrete Blum-root key extraction (`extractKeyNat`) for quadratic residue `4`,
`+1`-nonresidue `5`, and quadratic residue `16` modulo `21 = 3 * 7`. -/
theorem extractKeyNat_21_witnesses :
    extractKeyNat 3 7 4 = (true, 16) ∧ 16 ^ 2 % 21 = 4 ∧
    extractKeyNat 3 7 5 = (false, 4) ∧ 4 ^ 2 % 21 = (21 - 5) % 21 ∧
    extractKeyNat 3 7 16 = (true, 4) ∧ 4 ^ 2 % 21 = 16 := by
  decide

private theorem encryptBitNat_21_4_eq (k inv res : ℕ)
    (hk : (k : ZMod 21) * (inv : ZMod 21) = 1) (hklt : k < 21)
    (hres : (encryptBit (4 : ZMod 21) (unit21 k inv hk)).val = res) :
    encryptBitNat 21 4 k = res := by
  let d21 : Cslib.Crypto.ModulusDesc :=
    ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
  have h := encryptBitNat_eq_encryptBit_val d21 4 (unit21 k inv hk)
  have hkval : ((unit21 k inv hk : (ZMod 21)ˣ) : ZMod 21).val = k :=
    ZMod.val_natCast_of_lt hklt
  have h4val : (4 : ZMod 21).val = 4 := by decide
  change encryptBitNat 21 (4 : ZMod 21).val ((unit21 k inv hk : (ZMod 21)ˣ) : ZMod 21).val =
    (encryptBit (4 : ZMod 21) (unit21 k inv hk)).val at h
  rw [h4val, hkval, hres] at h
  exact h

/-- Concrete CRT-boundary decryption witness for `extractKey`, `encryptBitNat`, and `decrypt` at
`N = 21`, `a = 4`, `r = 16`: both `t = 10` and `t = 11` satisfy `jacobiSym t 21 = -1` (`m = true`),
`t = 10` decrypts to `true`, while `t = 11` satisfies `¬ IsUnit (1 + 16 * 2 : ZMod 21)`
(`11 * 2 ≡ 1 mod 21`) and fails to `false`. -/
theorem crt_boundary_witness_21 :
    jacobiSym 10 21 = -1 ∧
    jacobiSym 11 21 = -1 ∧
    decrypt (extractKey (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        Turing.MultiTapeTM.encNat (3, 7)) 4)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
        (encryptBitNat 21 4 10, encryptBitNat 21 17 1)) = true ∧
    decrypt (extractKey (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        Turing.MultiTapeTM.encNat (3, 7)) 4)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
        (encryptBitNat 21 4 11, encryptBitNat 21 17 1)) = false ∧
    (11 : ZMod 21) * 2 = 1 ∧
    ¬ IsUnit (1 + (16 : ZMod 21) * 2) := by
  have hex : extractKey (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      Turing.MultiTapeTM.encNat (3, 7)) 4 = secretKey 21 true 16 := by
    simp only [extractKey, Turing.MultiTapeTM.undelimit_encProd,
      Turing.MultiTapeTM.dropDelimited_encProd, Turing.MultiTapeTM.ofBits_encNat]
    rfl
  have h10 : encryptBitNat 21 4 10 = 2 :=
    encryptBitNat_21_4_eq 10 19 2 (by decide) (by decide) (by decide)
  have h11 : encryptBitNat 21 4 11 = 19 :=
    encryptBitNat_21_4_eq 11 2 19 (by decide) (by decide) (by decide)
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide, ?_⟩
  · rw [hex, h10]
    simp only [decrypt, secretKey, encSecretKey, Turing.MultiTapeTM.undelimit_encProd,
      Turing.MultiTapeTM.dropDelimited_encProd, Turing.MultiTapeTM.ofBits_encNat]
    rw [decide_eq_true_eq,
      show ((if Turing.MultiTapeTM.encBool true == [true] then 2 else encryptBitNat 21 17 1) +
        2 * 16) % 21 = 13 from by decide]
    decide +kernel
  · rw [hex, h11]
    simp only [decrypt, secretKey, encSecretKey, Turing.MultiTapeTM.undelimit_encProd,
      Turing.MultiTapeTM.dropDelimited_encProd, Turing.MultiTapeTM.ofBits_encNat]
    rw [decide_eq_false_iff_not,
      show ((if Turing.MultiTapeTM.encBool true == [true] then 19 else encryptBitNat 21 17 1) +
        2 * 16) % 21 = 9 from by decide]
    decide +kernel
  · rw [show (1 + (16 : ZMod 21) * 2) = (33 : ℕ) by norm_num, ZMod.isUnit_iff_coprime]
    decide

section Concrete

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def d437 : ModulusDesc :=
  ⟨19, 23, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem d437_blum : IsBlumModulus d437.p d437.q :=
  ⟨⟨d437.prime_p, by dsimp [d437]⟩, ⟨d437.prime_q, by dsimp [d437]⟩, d437.ne_pq⟩

example : (9 : ℝ≥0) / 2 ^ 4 < 1 := by norm_num
example : (15 : ℝ≥0) / 2 ^ 4 < 1 := by norm_num
example : (dyadicSize 3 : ℝ≥0) * ((15 : ℝ≥0) / 2 ^ 6) < 1 := by
  have h : dyadicSize 3 = 4 := by decide
  rw [h]
  norm_num

example : ¬ Encryption.INDCPA (keyGen fun _ => pure d437) encrypt :=
  not_indcpa_of_factoringOracle
    (factorN := fun _ => (d437.q, d437.p))
    (ComputableInPolyTime.const (d437.q, d437.p))
    (fun _ d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; exact d437_blum)
    (fun _ d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; exact ⟨d437.prime_q.one_lt, d437.prime_p.one_lt, mul_comm _ _⟩)

example : (7 : ℝ≥0) / 16 ≤
    Encryption.advantage
      (Encryption.game (keyGen fun _ => pure d437) encrypt (fixedModulusAdversary d437)) 5 := by
  have h : (7 : ℝ≥0) / 16 = 1 - 18 / 2 ^ 5 := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  have hle := advantage_factoringAdversary_ge (gen := fun _ => pure d437)
    (factorN := fun _ => (d437.p, d437.q)) (n := 5)
    (fun d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; exact d437_blum)
    (fun d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; dsimp [d437]; decide)
    (fun d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; exact ⟨d437.prime_p.one_lt, d437.prime_q.one_lt, rfl⟩)
  simpa only [fixedModulusAdversary] using h.le.trans hle

example :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval
        (Encryption.game (keyGen fun _ => pure d437) encrypt A false k))
      (fun A k => ProbComp.eval
        (Encryption.game (keyGen fun _ => pure d437) encrypt A true k))
      (fun _ (_ : Unit) A => Encryption.AdversaryOf.IsPPT encBool A)
      (fun _ _ => (13 : ℝ≥0) / 32) := by
  have hlt : (13 : ℝ≥0) / 32 < 1 - 18 / 2 ^ 5 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  refine not_indcpaWithin_of_factoringOracle
    (gen := fun _ => pure d437) (factorN := fun _ => (d437.p, d437.q))
    (r := ()) (n := 5) (isPPT_fixedModulusAdversary d437)
    (fun d hd => ?_) (fun d hd => ?_) (fun d hd => ?_) hlt <;>
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    rw [hd]
    first | exact d437_blum | (dsimp [d437]; decide)

example :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval
        (Encryption.gameOn (fun _ _ _ _ => true)
          (keyGen fun _ => pure d437) encryptWord A false k))
      (fun A k => ProbComp.eval
        (Encryption.gameOn (fun _ _ _ _ => true)
          (keyGen fun _ => pure d437) encryptWord A true k))
      (fun _ (_ : Unit) A => Encryption.AdversaryOf.IsPPT encBits A)
      (fun _ _ => (13 : ℝ≥0) / 32) := by
  have hlt : (13 : ℝ≥0) / 32 < 1 - 18 / 2 ^ 5 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  refine not_wordIndcpaWithin_of_factoringOracle
    (gen := fun _ => pure d437) (factorN := fun _ => (d437.p, d437.q))
    (r := ()) (n := 5)
    (Encryption.isPPT_singleToWordAdversary (isPPT_fixedModulusAdversary d437))
    (fun _ _ _ _ => rfl) (fun d hd => ?_) (fun d hd => ?_) (fun d hd => ?_) hlt <;>
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    rw [hd]
    first | exact d437_blum | (dsimp [d437]; decide)

private def d2021 : ModulusDesc :=
  ⟨43, 47, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem d2021_blum : IsBlumModulus d2021.p d2021.q :=
  ⟨⟨d2021.prime_p, by dsimp [d2021]⟩, ⟨d2021.prime_q, by dsimp [d2021]⟩, d2021.ne_pq⟩

example :
    ((31 : ℝ≥0) / 128) ≤
      Game.advantage
        (qrRealGame (fun k => ProbComp.eval ((fun _ => pure d2021) k))
          (qrDistinguisher (fixedModulusAdversary d2021)) 6)
        (qrIdealGame (fun k => ProbComp.eval ((fun _ => pure d2021) k))
          (qrDistinguisher (fixedModulusAdversary d2021)) 6) := by
  have h : (31 : ℝ≥0) / 128 = (1 - 33 / 2 ^ 6) / 2 := by
    have hsub : (33 : ℝ≥0) / 2 ^ 6 ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub hsub, NNReal.coe_div]
    norm_num
  have hle := qr_advantage_ge_of_factoringOracle (gen := fun _ => pure d2021)
    (factorN := fun _ => (d2021.p, d2021.q)) (n := 6)
    (fun d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; exact d2021_blum)
    (fun d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; dsimp [d2021]; decide)
    (fun d hd => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]; exact ⟨d2021.prime_p.one_lt, d2021.prime_q.one_lt, rfl⟩)
  simpa only [fixedModulusAdversary] using h.le.trans hle

end Concrete

end CslibFrontierTests.Crypto.CocksIBE

end CocksIBESection

/-! ## CatalanoFioreVC -/

section CatalanoFioreVCSection

namespace CslibFrontierTests.Crypto.CatalanoFioreVC

open Cslib.Crypto.Protocols.CatalanoFioreVC

/-- The unit `a` of `ZMod n`, for `a` coprime to `n`. -/
def u (n a : ℕ) (h : a.Coprime n := by decide) : (ZMod n)ˣ := ZMod.unitOfCoprime a h

/-- The exponents `(3, 5, 7)`. -/
def e₀ : Fin 3 → ℕ := ![3, 5, 7]

/-- The vector `(1, 2, 4)`. -/
def m₀ : Fin 3 → ℤ := ![1, 2, 4]

/-! ### Openings in `(ZMod 23)ˣ` -/

example :
    Verify (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 0) 0 1 ∧
      Verify (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 1) 1 2 ∧
      Verify (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 2) 2 4 ∧
      ¬ Verify (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 0) 0 2 := by
  decide +kernel

/-! ### Equivocation and extraction -/

-- With the trapdoor `2 = 8 ^ (1 / 3)`, the second opening opens position `0` to `2`, and Shamir's
-- trick on the two openings recovers the cube root `2` of `a = 8`.
example :
    Verify (u 23 8) e₀ (commit (u 23 8) e₀ m₀)
        (openAt (u 23 8) e₀ m₀ 0 * u 23 2 ^ (-35 : ℤ)) 0 2 ∧
      extractRoot (u 23 8) e₀ 0 1 2 (openAt (u 23 8) e₀ m₀ 0)
        (openAt (u 23 8) e₀ m₀ 0 * u 23 2 ^ (-35 : ℤ)) = u 23 2 := by
  decide +kernel

/-! ### The message range matters -/

-- Shifting the message by `e 0 = 3` satisfies the raw equation `VerifyEq` without coprime
-- message difference, whereas `Verify` rejects it (and negative messages) via the range check.
example :
    VerifyEq (u 23 8) e₀ (commit (u 23 8) e₀ m₀)
        (openAt (u 23 8) e₀ m₀ 0 * (gen (u 23 8) e₀ 0)⁻¹) 0 (1 + 3) ∧
      ¬ Verify (u 23 8) e₀ (commit (u 23 8) e₀ m₀)
        (openAt (u 23 8) e₀ m₀ 0 * (gen (u 23 8) e₀ 0)⁻¹) 0 (1 + 3) ∧
      ¬ Verify (u 23 8) e₀ (commit (u 23 8) e₀ m₀)
        (openAt (u 23 8) e₀ m₀ 0 * gen (u 23 8) e₀ 0) 0 (1 - 3) ∧
      Int.gcd 3 (1 - (1 + 3)) ≠ 1 := by
  decide +kernel

/-! ### Binding when the base has no root -/

/-- In `(ZMod 7)ˣ` the base `3` has no cube root, so no commitment has two `Verify`-accepting
openings at position `0` to distinct messages. -/
theorem no_equivocation_zmod7 (C Λ₁ Λ₂ : (ZMod 7)ˣ) {m₁ m₂ : ℤ} (hne : m₁ ≠ m₂) :
    ¬ (Verify (u 7 3) e₀ C Λ₁ 0 m₁ ∧ Verify (u 7 3) e₀ C Λ₂ 0 m₂) := by
  rintro ⟨h₁, h₂⟩
  have hroot : ∀ x : (ZMod 7)ˣ, x ^ 3 ≠ u 7 3 := by decide
  have hcop : ∀ j k : Fin 3, j ≠ k → (e₀ j).Coprime (e₀ k) := by decide
  exact hroot _ (extractRoot_pow_of_prime (u 7 3) e₀ (fun j k => hcop j k) (by decide) h₁ h₂ hne)

/-! ### RSA-group instantiation in `(ZMod 35)ˣ` -/

/-- Concrete RSA key with `N = 5 * 7 = 35`, `φ(35) = 24`, `e = 5`, `d = 5`. -/
def desc35 : Cslib.Crypto.RSADesc where
  p := 5
  q := 7
  e := 5
  d := 5
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Three distinct primes coprime to `φ(35) = 24`. -/
def es35 : List ℕ := [5, 7, 11]

/-- Derived public parameters in `(ZMod 35)ˣ` with base `a = 2`. -/
def pp35 : PublicParams := derivePublicParams 35 2 es35

/-- Sample message vector `[1, 3, 4]` with entries in `[0, e_i)`. -/
def ms35 : List ℤ := [1, 3, 4]

-- Honest commitment, openings, verification, wrong-message rejection, and incremental updates.
example :
    verifyMod pp35 (commitMod pp35 ms35) (openAtMod pp35 ms35 0) 0 1 = true ∧
      verifyMod pp35 (commitMod pp35 ms35) (openAtMod pp35 ms35 1) 1 3 = true ∧
      verifyMod pp35 (commitMod pp35 ms35) (openAtMod pp35 ms35 2) 2 4 = true ∧
      verifyMod pp35 (commitMod pp35 ms35) (openAtMod pp35 ms35 0) 0 2 = false ∧
      updateCommitMod pp35 (commitMod pp35 ms35) 1 3 = commitMod pp35 [1, 6, 4] ∧
      updateOpenMod pp35 (openAtMod pp35 ms35 0) 0 1 3 = openAtMod pp35 [1, 6, 4] 0 ∧
      verifyMod pp35 (updateCommitMod pp35 (commitMod pp35 ms35) 1 3)
        (updateOpenMod pp35 (openAtMod pp35 ms35 0) 0 1 3) 0 1 = true := by
  decide

-- Non-unit commitments/openings, out-of-bounds indices, modulus `0`, and out-of-range messages
-- (even when satisfying the raw modular equation: `23^5 * 32^5 ≡ 1 [MOD 35]` and
-- `32^5 * 32^(-5) ≡ 1 [MOD 35]`) are rejected, while in-range `(1, 1, 0, 0)` passes.
example :
    verifyMod pp35 1 1 0 0 = true ∧
      verifyMod pp35 1 23 0 5 = false ∧
      verifyMod pp35 1 32 0 (-5) = false ∧
      verifyMod pp35 0 0 0 0 = false ∧
      verifyMod pp35 1 0 0 0 = false ∧
      verifyMod pp35 (commitMod pp35 ms35) (openAtMod pp35 ms35 0) 3 1 = false ∧
      verifyMod (derivePublicParams 0 1 es35) 1 1 0 0 = false := by
  decide

/-- Concrete trapdoor equivocation in `(ZMod 35)ˣ`: `18 ^ 5 * (2 ^ 77) ≡ 1 [MOD 35]`, since
`32 ^ 5 ≡ 2 [MOD 35]` and `18 ≡ (32⁻¹) ^ 77 [MOD 35]`. -/
def eqv35 : Equivocation := ⟨1, 0, 0, 1, 1, 18⟩

-- The trapdoor equivocation is valid, and invalid equivocations (equal messages, out-of-range
-- message, negative message, out-of-bounds index) are rejected.
example :
    eqv35.isValid pp35 = true ∧
      Equivocation.isValid pp35 { eqv35 with msg₂ := 0 } = false ∧
      Equivocation.isValid pp35 { eqv35 with msg₂ := 5 } = false ∧
      Equivocation.isValid pp35 { eqv35 with msg₁ := -1 } = false ∧
      Equivocation.isValid pp35 { eqv35 with pos := 3 } = false := by
  decide

-- Root extraction from `eqv35` recovers a 5th root of `2` modulo `35`.
example : extractRootMod 35 2 es35 0 0 1 eqv35.open₁ eqv35.open₂ ^ 5 ≡ 2 [MOD 35] :=
  extractRootMod_pow_modEq_of_prime (C := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Non-vacuity witness: `PositionBinding` fails on the fixed small RSA key `desc35`. -/
theorem not_positionBinding_desc35 :
    ¬ PositionBinding (rsaVCSetup (fun _ => PMF.pure desc35) (fun _ => es35)) := by
  refine not_positionBinding_of_knownOrder
    (u := fun _ _ => 24) (Turing.MultiTapeTM.ComputableInPolyTime.const 24) ?_
  refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)
  refine ⟨by decide, by decide, fun p hp => ?_⟩
  obtain ⟨desc, hdesc, hmod, hcop⟩ := Cslib.Crypto.exists_of_mem_support_rsaGUOSetup hp
  rw [PMF.mem_support_pure_iff] at hdesc
  subst hdesc
  rw [hmod] at hcop ⊢
  refine ⟨by decide, ?_, by decide⟩
  have htot : desc35.modulus.totient = 24 := by decide
  exact htot ▸ Nat.ModEq.pow_totient hcop

/-! ### Concrete finite-control bounds, thresholds, and refutations -/

section ConcreteBounds

open Cslib.Crypto Cslib.Probability.ControlTime
open scoped NNReal

-- Non-vacuous `< 1` operating regime at `k = 3`: `3 * (1 / 4) < 1`, whereas `ε = 1 / 3`
-- makes the standard-RSA bound `3 * (1 / 3) = 1` vacuous while Strong RSA stays `1 / 3 < 1`.
example :
    ((es35.length : ℝ≥0) * (1 / 4 : ℝ≥0) < 1) ∧
      ¬ ((es35.length : ℝ≥0) * (1 / 3 : ℝ≥0) < 1) ∧
      ((1 / 3 : ℝ≥0) < 1) := by
  have h1 : (es35.length : ℝ≥0) * (1 / 4 : ℝ≥0) < 1 := by
    rw [rsaVCConcreteError_lt_one_iff]
    right
    norm_num [es35]
  have h2 : ¬ ((es35.length : ℝ≥0) * (1 / 3 : ℝ≥0) < 1) := by
    rw [rsaVCConcreteError_lt_one_iff]
    norm_num [es35]
  exact ⟨h1, h2, by norm_num⟩

-- Finite-control `WithinPositionBindingControl` non-vacuity and hoisted lossless Strong-RSA and
-- standard-RSA (`rsaInversionGame`) transfers for a constant prime schedule `fun _ => es35`.
example :
    (∃ B : ControlProfile, Cslib.PolynomiallyBounded B.profile ∧
        ∀ n, WithinPositionBindingControl n B trivialOneEquivocator) ∧
      (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        ∀ (setup : ℕ → PMF GUOParams) {εSRSA : ℕ → ControlProfile → ℝ≥0},
          Game.SuccWithin (strongRSAGame setup) WithinStrongRSAControl εSRSA →
          Game.SuccWithin (positionBindingGame (guoVCSetup setup (fun _ => es35)))
            WithinPositionBindingControl fun n B =>
              εSRSA n (keepPrepPostControlProfile kGlue sGlue c d B)) ∧
      (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
        ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
          Game.SuccWithin (rsaInversionGame (rsaGenWithExponents gen (fun _ => es35)))
            WithinRSAInversionControl εRSA →
          (∀ n, ∀ desc ∈ (gen n).support, ∀ e ∈ es35, Nat.Coprime e desc.totient) →
          Game.SuccWithin (positionBindingGame (rsaVCSetup gen (fun _ => es35)))
            WithinPositionBindingControl fun n B =>
              (es35.length : ℝ≥0) *
                εRSA n (keepPrepPostControlProfile k₂ s₂ c₂ d₂
                  (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B))) := by
  have hpt : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => es35)
      Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    fun_prop
  have hnd : ∀ _ : ℕ, es35.Nodup := fun _ => by decide
  have hpr : ∀ (_ : ℕ), ∀ e ∈ es35, e.Prime := fun _ e he => by
    simp only [es35, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_trivialOneEquivocator
  obtain ⟨kS, sS, cS, dS, hcS, hdS, hSRSA⟩ :=
    succWithin_positionBindingGame_of_strongRSAControlWithin hpt
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hRSA⟩ :=
    succWithin_positionBindingGame_of_rsaControlWithin hpt
  exact ⟨⟨B, hB, hw⟩,
    ⟨kS, sS, cS, dS, hcS, hdS, fun setup _ h => hSRSA setup h hnd hpr⟩,
    ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
      fun gen _ h hcop => hRSA gen h hnd hpr hcop⟩⟩

-- Exact `= 1` known-order break on fixed `(35, 2)` and concrete `WithinPositionBindingControl`
-- refutation strictly below `1`.
example :
    Game.succProbability
        (positionBindingGame (guoVCSetup (fun _ => PMF.pure ⟨35, 2⟩) (fun _ => es35))
          (knownOrderEquivocator (fun _ _ => 24)) 0) = 1 ∧
      ∃ B : ControlProfile, Cslib.PolynomiallyBounded B.profile ∧
        (∀ m, WithinPositionBindingControl m B (knownOrderEquivocator (fun _ _ => 24))) ∧
        ¬ Game.SuccWithin
            (positionBindingGame (guoVCSetup (fun _ => PMF.pure ⟨35, 2⟩) (fun _ => es35)))
            WithinPositionBindingControl (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have h1 : Game.succProbability
      (positionBindingGame (guoVCSetup (fun _ => PMF.pure ⟨35, 2⟩) (fun _ => es35))
        (knownOrderEquivocator (fun _ _ => 24)) 0) = 1 := by
    refine succProbability_positionBindingGame_knownOrderEquivocator_eq_one _ _ _ 0
      (by decide) (by decide) fun p hp => ?_
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    refine ⟨by decide, ?_, by decide⟩
    decide
  obtain ⟨B, hB, hw, href⟩ := not_positionBindingControlWithin_of_knownOrder
    (u := fun _ _ => 24) (Turing.MultiTapeTM.ComputableInPolyTime.const 24)
  exact ⟨h1, B, hB, hw, href _ (fun _ => es35) 0 ⟨35, 2⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      simp only [PMF.pure_apply_self, ENNReal.toNNReal_one]
      norm_num)⟩

-- Blind `1`-guess `1 / 24` floor on `desc35` without knowing `φ(35) = 24`, refuting both
-- `Game.SuccWithin` below `1 / 24` and asymptotic `PositionBinding`.
example :
    (1 / 24 : ℝ≥0) ≤
        Game.succProbability
          (positionBindingGame (rsaVCSetup (fun _ => PMF.pure desc35) (fun _ => es35))
            trivialOneEquivocator 0) ∧
      (∃ B : ControlProfile, Cslib.PolynomiallyBounded B.profile ∧
        (∀ m, WithinPositionBindingControl m B trivialOneEquivocator) ∧
        ¬ Game.SuccWithin
            (positionBindingGame (rsaVCSetup (fun _ => PMF.pure desc35) (fun _ => es35)))
            WithinPositionBindingControl (fun _ _ => (1 / 25 : ℝ≥0))) ∧
      ¬ PositionBinding (rsaVCSetup (fun _ => PMF.pure desc35) (fun _ => es35)) := by
  have htot : ∀ desc ∈ (fun _ : ℕ => PMF.pure desc35) 0 |>.support, desc.totient ≤ 24 := by
    intro desc hdesc
    rw [PMF.mem_support_pure_iff] at hdesc
    subst hdesc
    decide
  have hfl : (1 / 24 : ℝ≥0) ≤ Game.succProbability
      (positionBindingGame (rsaVCSetup (fun _ => PMF.pure desc35) (fun _ => es35))
        trivialOneEquivocator 0) := by
    have hge := succProbability_positionBindingGame_trivialOne_ge_of_totient_le
      (fun _ => PMF.pure desc35) (fun _ => es35) 0 24 (by decide) (by decide) htot
    simpa only [one_div, Nat.cast_ofNat] using hge
  obtain ⟨B, hB, hw, href⟩ := not_positionBindingControlWithin_of_totient_le
  have hasymp : ¬ PositionBinding (rsaVCSetup (fun _ => PMF.pure desc35) (fun _ => es35)) := by
    refine not_positionBinding_of_nonnegl_totient_inv (M := fun _ => 24)
      (Filter.Eventually.of_forall fun _ => ⟨by decide, by decide, fun desc hdesc => by
        rw [PMF.mem_support_pure_iff] at hdesc
        subst hdesc
        decide⟩) fun hneg => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hneg 1) (1 / 24 : ℝ) (by norm_num)
    have hlt := hN (max N 1) (le_max_left _ _)
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
      pow_one, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv] at hlt
    norm_num at hlt
  exact ⟨hfl, ⟨B, hB, hw, href _ _ 0 24 (by decide) (by decide) htot (by norm_num)⟩, hasymp⟩

-- Degenerate `eᵢ ≤ 1` boundary: both `[1]` and `[]` force exact `0` binding probability.
example (setup : ℕ → PMF GUOParams) (A : PositionBindingAdversary) :
    Game.succProbability (positionBindingGame (guoVCSetup setup (fun _ => [1])) A 0) = 0 ∧
      Game.succProbability (positionBindingGame (guoVCSetup setup (fun _ => [])) A 0) = 0 :=
  ⟨succProbability_positionBindingGame_eq_zero_of_exponents_le_one setup _ A 0 (by simp),
    succProbability_positionBindingGame_eq_zero_of_exponents_le_one setup _ A 0 (by simp)⟩

-- Standard-RSA (unit inversion) and Strong-RSA hoisted concrete transfers and asymptotic recovery
-- for `es35`.
example (gen : RSAGen) (setup : ℕ → PMF GUOParams)
    {εRSA εSRSA : ℕ → ControlProfile → ℝ≥0}
    (hUnit : Game.SuccWithin (rsaUnitInversionGame (rsaGenWithExponents gen (fun _ => es35)))
      WithinRSAInversionControl εRSA)
    (hnegUnit : ∀ B, Cslib.PolynomiallyBounded B.profile → Negligible fun n => εRSA n B)
    (hSRSA : Game.SuccWithin (strongRSAGame setup) WithinStrongRSAControl εSRSA)
    (hnegSRSA : ∀ B, Cslib.PolynomiallyBounded B.profile → Negligible fun n => εSRSA n B)
    (hcop : ∀ n, ∀ desc ∈ (gen n).support, ∀ e ∈ es35, Nat.Coprime e desc.totient) :
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        Game.SuccWithin (positionBindingGame (rsaVCSetup gen (fun _ => es35)))
          WithinPositionBindingControl fun n B =>
            ((es35.length : ℝ≥0) * εRSA n (keepPrepPostControlProfile kGlue sGlue c d B))) ∧
      PositionBinding (rsaVCSetup gen (fun _ => es35)) ∧
      PositionBinding (guoVCSetup setup (fun _ => es35)) := by
  have hpt : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => es35)
      Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    fun_prop
  have hnd : ∀ _ : ℕ, es35.Nodup := fun _ => by decide
  have hpr : ∀ (_ : ℕ), ∀ e ∈ es35, e.Prime := fun _ e he => by
    simp only [es35, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htr⟩ :=
    succWithin_positionBindingGame_of_rsaUnitControlWithin hpt
  exact ⟨⟨kGlue, sGlue, c, d, hc, hd, htr gen hUnit hnd hpr hcop⟩,
    positionBinding_of_rsaUnitControlWithin hUnit hnegUnit hpt
      (Filter.Eventually.of_forall fun n => ⟨hnd n, hpr n, hcop n⟩),
    positionBinding_of_strongRSAControlWithin hSRSA hnegSRSA hpt
      (Filter.Eventually.of_forall fun n => ⟨hnd n, hpr n⟩)⟩

-- Standard-RSA (`rsaInversionGame`) asymptotic recovery on `es35` from finite-control bounds.
example (gen : RSAGen) {εRSA' : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaInversionGame (rsaGenWithExponents gen (fun _ => es35)))
      WithinRSAInversionControl εRSA')
    (hnegRSA : ∀ B, Cslib.PolynomiallyBounded B.profile → Negligible fun n => εRSA' n B)
    (hcop : ∀ n, ∀ desc ∈ (gen n).support, ∀ e ∈ es35, Nat.Coprime e desc.totient) :
    PositionBinding (rsaVCSetup gen (fun _ => es35)) := by
  have hpt : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => es35)
      Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    fun_prop
  have hnd : ∀ _ : ℕ, es35.Nodup := fun _ => by decide
  have hpr : ∀ (_ : ℕ), ∀ e ∈ es35, e.Prime := fun _ e he => by
    simp only [es35, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  exact positionBinding_of_rsaControlWithin hRSA hnegRSA hpt
    (Filter.Eventually.of_forall fun n => ⟨hnd n, hpr n, hcop n⟩)

-- Per-PPT-adversary hoisted existential-profile corollaries (`rsaUnitInversionGame`,
-- `rsaInversionGame`, `strongRSAGame`): each `B` is fixed ahead of `gen`/`setup` and `ε` and
-- explicitly linked to its named reduction.
example {A : PositionBindingAdversary} (hA : A.IsPPT) :
    (∃ B, Cslib.PolynomiallyBounded B.profile ∧
        (∀ n, WithinRSAInversionControl n B (positionBindingToRSA (fun _ => es35) A)) ∧
        ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
          Game.SuccWithin (rsaUnitInversionGame (rsaGenWithExponents gen (fun _ => es35)))
            WithinRSAInversionControl εRSA →
          ∀ n, (∀ desc ∈ (gen n).support, ∀ e ∈ es35, Nat.Coprime e desc.totient) →
            Game.succProbability (positionBindingGame (rsaVCSetup gen (fun _ => es35)) A n) ≤
              (es35.length : ℝ≥0) * εRSA n B) ∧
      (∃ B, Cslib.PolynomiallyBounded B.profile ∧
        (∀ n, WithinRSAInversionControl n B
          (unitRSAToRSA (positionBindingToRSA (fun _ => es35) A))) ∧
        ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
          Game.SuccWithin (rsaInversionGame (rsaGenWithExponents gen (fun _ => es35)))
            WithinRSAInversionControl εRSA →
          ∀ n, (∀ desc ∈ (gen n).support, ∀ e ∈ es35, Nat.Coprime e desc.totient) →
            Game.succProbability (positionBindingGame (rsaVCSetup gen (fun _ => es35)) A n) ≤
              (es35.length : ℝ≥0) * εRSA n B) ∧
      (∃ B, Cslib.PolynomiallyBounded B.profile ∧
        (∀ n, WithinStrongRSAControl n B (positionBindingToStrongRSA (fun _ => es35) A)) ∧
        ∀ (setup : ℕ → PMF GUOParams) {εSRSA : ℕ → ControlProfile → ℝ≥0},
          Game.SuccWithin (strongRSAGame setup) WithinStrongRSAControl εSRSA →
          ∀ n, Game.succProbability (positionBindingGame (guoVCSetup setup (fun _ => es35)) A n) ≤
            εSRSA n B) := by
  have hpt : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => es35)
      Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    fun_prop
  have hnd : es35.Nodup := by decide
  have hpr : ∀ e ∈ es35, e.Prime := fun e he => by
    simp only [es35, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  obtain ⟨B₁, hB₁, hw₁, hb₁⟩ :=
    succProbability_positionBindingGame_le_of_rsaUnitControlWithin hpt hA
  obtain ⟨B₂, hB₂, hw₂, hb₂⟩ :=
    succProbability_positionBindingGame_le_of_rsaControlWithin hpt hA
  obtain ⟨B₃, hB₃, hw₃, hb₃⟩ :=
    succProbability_positionBindingGame_le_of_strongRSAControlWithin hpt hA
  exact ⟨⟨B₁, hB₁, hw₁, fun gen _ h n hcop => hb₁ gen h n hnd hpr hcop⟩,
    ⟨B₂, hB₂, hw₂, fun gen _ h n hcop => hb₂ gen h n hnd hpr hcop⟩,
    ⟨B₃, hB₃, hw₃, fun setup _ h n => hb₃ setup h n hnd hpr⟩⟩

-- Anti-trivialization / hoisting boundary witness for the per-PPT-adversary corollaries: because
-- `B₁` and `B₂` are fixed ahead of `gen`/`setup` and `ε`, thresholded concrete error surfaces
-- `ε n B' := if B'.profile n ≤ T then ε0 else 1` cannot be dodged by picking a larger profile
-- after `ε`, and are concretely refuted on `desc35` and `⟨35, 2⟩`.
example :
    (∃ B : ControlProfile,
        let ε : ℕ → ControlProfile → ℝ≥0 :=
          fun n B' => if B'.profile n ≤ B.profile 0 then (1 / 75 : ℝ≥0) else 1
        (es35.length : ℝ≥0) * ε 0 B < (1 / 24 : ℝ≥0) ∧
          ¬ Game.SuccWithin
              (rsaInversionGame (rsaGenWithExponents (fun _ => PMF.pure desc35) (fun _ => es35)))
              WithinRSAInversionControl ε) ∧
      (∃ B : ControlProfile,
        let ε : ℕ → ControlProfile → ℝ≥0 :=
          fun n B' => if B'.profile n ≤ B.profile 0 then (1 / 2 : ℝ≥0) else 1
        ε 0 B < 1 ∧
          ¬ Game.SuccWithin (strongRSAGame (fun _ => PMF.pure ⟨35, 2⟩))
              WithinStrongRSAControl ε) := by
  have hpt : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => es35)
      Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    fun_prop
  have hnd : es35.Nodup := by decide
  have hpr : ∀ e ∈ es35, e.Prime := fun e he => by
    simp only [es35, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  have hcop : ∀ desc ∈ (fun _ : ℕ => PMF.pure desc35) 0 |>.support,
      ∀ e ∈ es35, Nat.Coprime e desc.totient := by
    intro desc hdesc e he
    rw [PMF.mem_support_pure_iff] at hdesc
    subst hdesc
    simp only [es35, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  obtain ⟨B₁, -, -, hb₁⟩ :=
    succProbability_positionBindingGame_le_of_rsaControlWithin hpt isPPT_trivialOneEquivocator
  obtain ⟨B₂, -, -, hb₂⟩ :=
    succProbability_positionBindingGame_le_of_strongRSAControlWithin hpt
      (isPPT_knownOrderEquivocator (u := fun _ _ => 24)
        (Turing.MultiTapeTM.ComputableInPolyTime.const 24))
  refine ⟨⟨B₁, by
        simp only [le_refl, ↓reduceIte, es35, List.length_cons, List.length_nil]
        norm_num,
      fun hRSA => ?_⟩,
    ⟨B₂, by
        simp only [le_refl, ↓reduceIte]
        norm_num,
      fun hSRSA => ?_⟩⟩
  · have hle := hb₁ (fun _ => PMF.pure desc35) hRSA 0 hnd hpr hcop
    have hfl := succProbability_positionBindingGame_trivialOne_ge_of_totient_le
      (fun _ => PMF.pure desc35) (fun _ => es35) 0 24 (by decide) (by decide) fun desc hd => by
        rw [PMF.mem_support_pure_iff] at hd
        subst hd
        decide
    have hcontra := hfl.trans hle
    simp only [le_refl, ↓reduceIte, es35, List.length_cons, List.length_nil] at hcontra
    exact absurd (NNReal.coe_le_coe.mpr hcontra) (by norm_num)
  · have hle := hb₂ (fun _ => PMF.pure ⟨35, 2⟩) hSRSA 0 hnd hpr
    have heq : Game.succProbability
        (positionBindingGame (guoVCSetup (fun _ => PMF.pure ⟨35, 2⟩) (fun _ => es35))
          (knownOrderEquivocator (fun _ _ => 24)) 0) = 1 := by
      refine succProbability_positionBindingGame_knownOrderEquivocator_eq_one _ _ _ 0
        (by decide) (by decide) fun p hp => ?_
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨by decide, by decide, by decide⟩
    rw [heq] at hle
    simp only [le_refl, ↓reduceIte] at hle
    exact absurd (NNReal.coe_le_coe.mpr hle) (by norm_num)

end ConcreteBounds

end CslibFrontierTests.Crypto.CatalanoFioreVC

end CatalanoFioreVCSection

/-! ## BurmesterDesmedt -/

section BurmesterDesmedtSection

namespace CslibFrontierTests.Crypto.BurmesterDesmedt

open Cslib.Crypto.Protocols.BurmesterDesmedt
open Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Nonzero generator in `ZMod 7`. -/
private def g7 : ZMod 7 := 2

/-- Nonzero generator in `ZMod 11`. -/
private def g11 : ZMod 11 := 3

/-- Two-party secret shares over `ZMod 7`. -/
private def r2Mod7 : ZMod 2 → ZMod 7 := ![3, 5]

/-- Three-party secret shares over `ZMod 7`. -/
private def r3Mod7 : ZMod 3 → ZMod 7 := ![1, 4, 6]

/-- Four-party secret shares over `ZMod 7`. -/
private def r4Mod7 : ZMod 4 → ZMod 7 := ![2, 5, 1, 3]

/-- Five-party secret shares over `ZMod 11`. -/
private def r5Mod11 : ZMod 5 → ZMod 11 := ![1, 3, 7, 2, 9]

/-- Even-ring (`n = 4`) cancellation shares over `ZMod 7` satisfying `r 1 + r 3 = 0`. -/
private def r4CancelMod7 : ZMod 4 → ZMod 7 := ![4, 2, 6, 5]

/-- Modified cancellation shares replacing `r 2` with `1`. -/
private def r4CancelAltMod7 : ZMod 4 → ZMod 7 := Function.update r4CancelMod7 2 1

/-- Corrupted round-2 broadcast table for `r4Mod7` shifting `X 1` by `1`. -/
private def badX4Mod7 : ZMod 4 → ZMod 7 :=
  Function.update (round2OfPub r4Mod7 (round1Pub g7 r4Mod7)) 1
    (round2OfPub r4Mod7 (round1Pub g7 r4Mod7) 1 + 1)

/-- Executable `decide` checks over `ZMod 7` and `ZMod 11` for `n = 2, 3, 4, 5`: exhaustive
agreement across all parties on `groupKey`, and the concrete `n = 2` and `n = 3` keys. -/
example :
    (∀ i : ZMod 2,
        deriveKey r2Mod7 (round1Pub g7 r2Mod7) (round2OfPub r2Mod7 (round1Pub g7 r2Mod7)) i =
          groupKey g7 r2Mod7) ∧
      groupKey g7 r2Mod7 = (2 * (3 * 5)) • g7 ∧
      (∀ i : ZMod 3,
        deriveKey r3Mod7 (round1Pub g7 r3Mod7) (round2OfPub r3Mod7 (round1Pub g7 r3Mod7)) i =
          groupKey g7 r3Mod7) ∧
      groupKey g7 r3Mod7 = (1 * 4 + 4 * 6 + 6 * 1) • g7 ∧
      (∀ i : ZMod 4,
        deriveKey r4Mod7 (round1Pub g7 r4Mod7) (round2OfPub r4Mod7 (round1Pub g7 r4Mod7)) i =
          groupKey g7 r4Mod7) ∧
      (∀ i : ZMod 5,
        deriveKey r5Mod11 (round1Pub g11 r5Mod11) (round2OfPub r5Mod11 (round1Pub g11 r5Mod11))
          i = groupKey g11 r5Mod11) := by
  decide

/-- The hypotheses of `map_groupKey_update_uniform` hold for `n = 2` (party `0`, where both
neighbors are party `1`) and for `n = 4` (party `2`) over `ZMod 7`. -/
example :
    groupKeyUpdateDist g7 r2Mod7 0 = PMF.uniformOfFintype (ZMod 7) ∧
      groupKeyUpdateDist g7 r4Mod7 2 = PMF.uniformOfFintype (ZMod 7) :=
  ⟨map_groupKey_update_uniform (ZMod.card 7) (by decide) (by decide) r2Mod7 0 (by decide),
    map_groupKey_update_uniform (ZMod.card 7) (by decide) (by decide) r4Mod7 2 (by decide)⟩

/-- Negative boundaries over `ZMod 7`: even-ring (`n = 4`) neighbor-sum cancellation making
`groupKey` independent of `r 2`, round-2 broadcast corruption at `X 1` breaking agreement between
parties `0` and `1`, and `g = 0` generator collapse. -/
example :
    r4CancelMod7 1 + r4CancelMod7 3 = 0 ∧
      r4CancelMod7 2 ≠ r4CancelAltMod7 2 ∧
      (∀ s : ZMod 7,
        groupKey g7 (Function.update r4CancelMod7 2 s) = groupKey g7 r4CancelMod7) ∧
      groupKey g7 r4CancelMod7 = groupKey g7 r4CancelAltMod7 ∧
      deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 0 = groupKey g7 r4Mod7 + 3 ∧
      deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 1 = groupKey g7 r4Mod7 ∧
      deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 0 ≠
        deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 1 ∧
      groupKey (0 : ZMod 7) r4Mod7 = 0 := by
  decide

end CslibFrontierTests.Crypto.BurmesterDesmedt

end BurmesterDesmedtSection

/-! ## ConcreteOkamotoUchiyama -/

section ConcreteOkamotoUchiyamaSection

namespace CslibFrontierTests.Crypto.ConcreteOkamotoUchiyama

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.OkamotoUchiyama
open BalancedModulus Encryption Turing.MultiTapeTM

private theorem size_eq_three {m : ℕ} (h₁ : 2 ^ 2 ≤ m) (h₂ : m < 2 ^ 3) : m.size = 3 :=
  le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)

private def bp35 : BalancedModulus.Desc :=
  ⟨(5, 7), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    (size_eq_three (by norm_num) (by norm_num)).trans
      (size_eq_three (by norm_num) (by norm_num)).symm⟩⟩

private def d175 : OkamotoUchiyama.Desc :=
  ⟨⟨bp35, 2⟩, ⟨by decide, by decide, ⟨by decide, by decide⟩⟩⟩

private def pk175 : List Bool :=
  encProd encNat (encProd encNat encNat) (d175.modulus, d175.gVal, d175.publicH)

private def sk175 : List Bool :=
  encProd encNat (encProd encNat encNat) (d175.p, d175.q, d175.gVal)

example : decryptNat 5 7 2 (powMod 175 2 3 * powMod 175 (d175.publicH) 4 % 175) = some 3 := by
  decide

example : validMessages 0 pk175 0 1 = true := by
  simp only [validMessages, pk175, undelimit_encProd, ofBits_encNat]
  decide

example : validMessages 0 pk175 0 5 = false := by
  simp only [validMessages, pk175, undelimit_encProd, ofBits_encNat]
  decide

example :
    decryptOpt 0 sk175 (encNat (powMod 175 2 3)) = some (encNat 3) ∧
      decryptOpt 0 sk175 (maulCiphertext pk175 (encNat (powMod 175 2 3))) = some (encNat 4) := by
  decide

example :
    encSilentOption encBits (decryptOpt 0 sk175 (encNat (powMod 175 2 8))) = true :: encNat 3 ∧
      (encSilentOption encBits (decryptOpt 0 sk175 (encNat (powMod 175 2 8)))).length ≤
        pk175.length + 1 := by
  decide

example :
    ProbComp.eval ((cca2Phase1Oracle encBits decryptOpt 0 sk175
      ((), encNat (powMod 175 2 8))).run ()) =
      PMF.pure (true :: encNat 3, ()) := by
  simp only [cca2Phase1Oracle, StateT.run, ProbComp.eval_pure]
  congr 1

example :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encBits decryptOpt 0 sk175))
      (ccaFactorAdversary 0 pk175)).run ()) =
      PMF.pure ((5, 35), ()) := by
  simp only [ccaFactorAdversary, runWith_norm, pmf_norm, pk175, undelimit_encProd,
    dropDelimited_encProd, ofBits_encNat, cca2Phase1Oracle]
  congr 1


end CslibFrontierTests.Crypto.ConcreteOkamotoUchiyama

end ConcreteOkamotoUchiyamaSection
