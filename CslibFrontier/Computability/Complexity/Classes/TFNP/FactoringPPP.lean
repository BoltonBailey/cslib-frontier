/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Multiplicative Order Witnesses and Special-Form Integer Factoring in `PPP`

This module places modular exponentiation order-multiple finding (or factoring) and its dyadic
order-halving refinement in Papadimitriou's pigeonhole search class `PPP`
([Papadimitriou1994PPAD]), and derives deterministic `PPP` factoring witnesses for odd integers `N`
where `-1` is a quadratic nonresidue modulo `N` (including all Blum semiprimes) following
Buresh-Oppenheim ([BureshOppenheim2006]) and Jeřábek ([Jerabek2016]):

* **Order multiples or factoring in `PPP`** (`OrderMultipleOrFactor`,
  `OrderMultipleOrFactor_mem_FNP`,
  `OrderMultipleOrFactor_mem_PPP`): on input `⟨N, g⟩ : FactoringInstance` with `1 < N` and
  `0 < g < N`, if `gcd(g, N) ≠ 1` then `gcd(g, N)` is a proper factor; otherwise `gcd(g, N) = 1`
  rules out hitting `zeroVertex` (`0 mod N`), so mapping `e ∈ {0, 1}^{|N|}` to `g ^ e mod N` yields
  a collision `g ^ u ≡ g ^ v [MOD N]` (`u ≠ v`), whence `g ^ |v - u| ≡ 1 [MOD N]` gives a positive
  multiple of the multiplicative order (not necessarily the least order).
* **Dyadic order halving in `PPP`** (`FactorOrOrderWitness`, `FactorOrOrderWitness_mem_FNP`,
  `FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor`, `FactorOrOrderWitness_mem_PPP`):
  writing `e = 2 ^ s * t` with `t` odd and repeatedly squaring `g ^ t mod N` reduces
  `FactorOrOrderWitness` in polynomial time to `OrderMultipleOrFactor`, returning a
  `FactorOrderWitness` encoding either a proper factor of `N` (from a nontrivial square root of
  `1 mod N`), an odd `t > 0` with `g ^ t ≡ 1 [MOD N]`, or an exponent `r > 0` with
  `g ^ r ≡ -1 [MOD N]`.
* **Factoring when `-1` is a non-square modulo `N`**
  (`FactorOrOrderWitness_factor_of_not_isSquare_neg_one`,
  `FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three`,
  `FactorOrOrderWitness_factor_of_blum_jacobi`; [BureshOppenheim2006]; [Jerabek2016]): for any odd
  `N` with `¬ IsSquare (-1 : ZMod N)` (in particular whenever some prime `q ≡ 3 [MOD 4]` divides
  `N`) and any base `0 < g < N` with `¬ IsSquare (g : ZMod N)` and
  `jacobiSym (g : ℤ) N ≠ jacobiSym (-1) N`, every solution of `FactorOrOrderWitness ⟨N, g⟩` is a
  proper factor of `N`; in particular, for any Blum modulus `N = p * q` (`p, q` prime,
  `p ≡ q ≡ 3 [MOD 4]`) and `0 < g < p * q` with `jacobiSym (g : ℤ) (p * q) = -1`, every solution
  encodes `⟨true, p⟩` or `⟨true, q⟩`.

*Scope relative to [BureshOppenheim2006] and [Jerabek2016]*: this module proves `PPP` membership of
the order-witness search problem and deterministic factor extraction given a base `g` meeting the
quadratic-character hypothesis (covering both `N ≡ 1 [MOD 4]` via `jacobiSym g N = -1` and
`N ≡ 3 [MOD 4]` via `jacobiSym g N = 1` with `g` a quadratic nonresidue); it does not formalize the
randomized base-sampling reduction or Jeřábek's `PWPP` reduction for arbitrary composite integers
([Jerabek2016]).

## Main definitions

* `Cslib.Complexity.FactoringInstance`, `Cslib.Complexity.encFactoringInstance`: structured
  `(modulus, base)` instance and its framed binary encoding.
* `Cslib.Complexity.FactorOrderWitness`, `Cslib.Complexity.encFactorOrderWitness`: structured
  tagged `(isFactor, value)` witness and its framed encoding.
* `Cslib.Complexity.OrderMultipleOrFactor`: total search problem returning either a proper divisor
  of `modulus` or `0 < x < 2 ^ modulus.bits.length` with `powMod modulus base x = 1`.
* `Cslib.Complexity.FactorOrOrderWitness`: total search problem returning either
  `encFactorOrderWitness ⟨true, d⟩` for a proper divisor `d` of `modulus` or
  `encFactorOrderWitness ⟨false, r⟩` with `0 < r < 2 ^ modulus.bits.length` and either `r` odd and
  `powMod modulus base r = 1`, or `(powMod modulus base r + 1) % modulus = 0`.

## Main statements

* `Cslib.Complexity.OrderMultipleOrFactor_mem_PPP`:
  `OrderMultipleOrFactor ∈ PPP encFactoringInstance`.
* `Cslib.Complexity.FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor`,
  `Cslib.Complexity.FactorOrOrderWitness_mem_PPP`: Levin reduction from `FactorOrOrderWitness` to
  `OrderMultipleOrFactor` and `FactorOrOrderWitness ∈ PPP encFactoringInstance`.
* `Cslib.Complexity.FactorOrOrderWitness_factor_of_not_isSquare_neg_one`,
  `Cslib.Complexity.FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three`,
  `Cslib.Complexity.FactorOrOrderWitness_factor_of_blum_jacobi`: deterministic `PPP` factor
  extraction for odd integers with `-1` a quadratic nonresidue modulo `N` and Blum semiprimes
  ([BureshOppenheim2006]; [Jerabek2016]).

## References

* [J. Buresh-Oppenheim, *On the TFNP Complexity of Factoring*][BureshOppenheim2006]
* [E. Jeřábek, *Integer Factoring and Modular Square Roots*][Jerabek2016]
* [C. H. Papadimitriou, *On the Complexity of the Parity Argument and Other Inefficient Proofs of
  Existence*][Papadimitriou1994PPAD]
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-- An instance `(modulus, base)` for modular order-multiple finding and special-form factoring
search problems (`OrderMultipleOrFactor`, `FactorOrOrderWitness`). -/
@[ext]
structure FactoringInstance where
  /-- The target modulus `N`. -/
  modulus : ℕ
  /-- The multiplicative base `g`. -/
  base : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `FactoringInstance` as `(encNat modulus, encNat base)`. -/
enc_structure encFactoringInstance : FactoringInstance where
  modulus : encNat,
  base : encNat

/-- A tagged witness for `FactorOrOrderWitness`: when `isFactor = true`, `value` is a proper
divisor of the modulus; when `isFactor = false`, `value` is a positive exponent `r` witnessing
either an odd order multiple (`g ^ r ≡ 1 [MOD N]`) or `g ^ r ≡ -1 [MOD N]`. -/
@[ext]
structure FactorOrderWitness where
  /-- Whether `value` is a proper factor (`true`) or an exponent witness (`false`). -/
  isFactor : Bool
  /-- The proper divisor (if `isFactor = true`) or positive exponent (if `isFactor = false`). -/
  value : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `FactorOrderWitness` as `(encBool isFactor, encNat value)`. -/
enc_structure encFactorOrderWitness : FactorOrderWitness where
  isFactor : encBool,
  value : encNat

private abbrev encNatPair : (ℕ × ℕ) ↪ List Bool := encProd encNat encNat

private def factorOrderWitnessDecoder : Decoder encFactorOrderWitness :=
  (Decoder.pair Decoder.bool Decoder.nat).map
    (fun p => ⟨p.1, p.2⟩) (fun w => (w.isFactor, w.value))
    (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)

section OrderFactorPPP

/-- Bit-width `inst.modulus.bits.length` of the pigeonhole map for modular exponentiation. -/
private def powModPigeonWidth (inst : FactoringInstance) : ℕ := inst.modulus.bits.length

/-- Pigeonhole map on `{0, 1} ^ (N.bits.length)` mapping `u` to `g ^ (binaryValue u) % N`. -/
private def powModPigeonMap (q : FactoringInstance × List Bool) : List Bool :=
  if 1 < q.1.modulus then
    binaryWord q.1.modulus.bits.length (powMod q.1.modulus q.1.base (binaryValue q.2))
  else
    q.2

/-- Total search problem `OrderMultipleOrFactor`: given `⟨N, g⟩ : FactoringInstance` with `1 < N`
and `0 < g < N`, find a binary natural `x` that is either a proper factor of `N` or a positive
exponent `0 < x < 2 ^ N.bits.length` with `g ^ x % N = 1`; for other instances, accept `[]`. -/
@[expose] def OrderMultipleOrFactor (inst : FactoringInstance) (w : List Bool) : Prop :=
  if 1 < inst.modulus ∧ 0 < inst.base ∧ inst.base < inst.modulus then
    ∃ x : ℕ, w = encNat x ∧
      ((1 < x ∧ x < inst.modulus ∧ x ∣ inst.modulus) ∨
        (0 < x ∧ x < 2 ^ inst.modulus.bits.length ∧ powMod inst.modulus inst.base x = 1))
  else
    w = []

/-- Recovery map extracting a proper factor or a positive order multiple from a `pigeonRel`
collision of `powModPigeonMap`. -/
private def orderMultipleRecover (q : FactoringInstance × List Bool) : List Bool :=
  let N := q.1.modulus
  let g := q.1.base
  if 1 < N ∧ 0 < g ∧ g < N then
    if Nat.gcd g N ≠ 1 then
      encNat (Nat.gcd g N)
    else
      let k := N.bits.length
      let x := binaryValue (q.2.take k)
      let y := binaryValue (q.2.drop k)
      encNat (if x < y then y - x else x - y)
  else
    []

/-- Soundness of the pigeonhole collision reduction for `OrderMultipleOrFactor`. -/
private theorem orderMultipleOrFactor_of_pigeonRel {inst : FactoringInstance} {w : List Bool}
    (hw : pigeonRel powModPigeonWidth powModPigeonMap inst w) :
    OrderMultipleOrFactor inst (orderMultipleRecover (inst, w)) := by
  obtain ⟨N, g⟩ := inst
  unfold OrderMultipleOrFactor orderMultipleRecover
  dsimp only
  by_cases hvalid : 1 < N ∧ 0 < g ∧ g < N
  · obtain ⟨hN1, hg0, hgN⟩ := hvalid
    simp only [hN1, hg0, hgN, and_self, ↓reduceIte]
    by_cases hgcd : Nat.gcd g N ≠ 1
    · rw [ite_eq_left hgcd]
      have := Nat.gcd_pos_of_pos_left N hg0
      exact ⟨Nat.gcd g N, rfl, .inl ⟨by omega, (Nat.gcd_le_left N hg0).trans_lt hgN,
        Nat.gcd_dvd_right g N⟩⟩
    · rw [ite_eq_right hgcd]
      have hcop : Nat.Coprime g N := not_not.mp hgcd
      obtain ⟨hwlen, hsol⟩ := hw
      set k := N.bits.length
      change w.length = 2 * k at hwlen
      have hu_len : (w.take k).length = k := by simp only [List.length_take, hwlen]; omega
      have hv_len : (w.drop k).length = k := by simp only [List.length_drop, hwlen]; omega
      set x := binaryValue (w.take k)
      set y := binaryValue (w.drop k)
      have hx_lt : x < 2 ^ k := hu_len ▸ binaryValue_lt_two_pow _
      have hy_lt : y < 2 ^ k := hv_len ▸ binaryValue_lt_two_pow _
      rcases hsol with hzero | ⟨huv_ne, hcoll⟩
      · exfalso
        have hval := congrArg binaryValue hzero
        simp only [powModPigeonMap, powModPigeonWidth, hN1, ↓reduceIte, binaryValue_binaryWord,
          powMod_of_ne_zero (by omega : N ≠ 0)] at hval
        rw [show zeroVertex k = binaryWord k 0 by simp [binaryWord, zeroVertex],
          binaryValue_binaryWord] at hval
        have := Nat.le_of_dvd one_pos
          ((hcop.pow_left x).gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hval) dvd_rfl)
        omega
      · have hxy_ne : x ≠ y := fun heq =>
          huv_ne (binaryValue_injective_of_length_eq (hu_len.trans hv_len.symm) heq)
        have hval := congrArg binaryValue hcoll
        simp only [powModPigeonMap, hN1, ↓reduceIte, binaryValue_binaryWord,
          powMod_of_ne_zero (by omega : N ≠ 0)] at hval
        have hpow {a b : ℕ} (hab : a ≤ b) (heq : g ^ a % N = g ^ b % N) :
            powMod N g (b - a) = 1 := by
          have hm := Nat.ModEq.cancel_left_of_coprime (hcop.pow_left a).symm.gcd_eq_one <|
            show g ^ a * g ^ (b - a) ≡ g ^ a * 1 [MOD N] by
              rw [← pow_add, Nat.add_sub_cancel' hab, mul_one]
              exact heq.symm
          rw [powMod_of_ne_zero (by omega)]
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hN1] using hm
        split_ifs with hlt
        · exact ⟨y - x, rfl, .inr ⟨by omega, by omega, hpow hlt.le hval⟩⟩
        · exact ⟨x - y, rfl, .inr ⟨by omega, by omega, hpow (by omega) hval.symm⟩⟩
  · simp [hvalid]

/-- `OrderMultipleOrFactor` belongs to `FNP encFactoringInstance`. -/
theorem OrderMultipleOrFactor_mem_FNP : OrderMultipleOrFactor ∈ FNP encFactoringInstance := by
  have hD := Decoder.nat.computableInPolyTime.comp (snd encFactoringInstance encBits)
  have hpow := computableInPolyTime_powMod
    (encFactoringInstance_modulus_polyTime (fst encFactoringInstance encBits))
    (encFactoringInstance_base_polyTime (fst encFactoringInstance encBits)) hD
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun inst w h => ?_⟩,
    fun q =>
      if 1 < q.1.modulus ∧ 0 < q.1.base ∧ q.1.base < q.1.modulus then
        let x := Decoder.nat.decode q.2
        decide (encNat x = q.2 ∧ ((1 < x ∧ x < q.1.modulus ∧ q.1.modulus % x = 0) ∨
          (0 < x ∧ x.size ≤ q.1.modulus.size ∧ powMod q.1.modulus q.1.base x = 1)))
      else
        decide (q.2 = []),
    by polytime, fun ⟨N, g⟩ w => ?_⟩
  · unfold OrderMultipleOrFactor at h
    split_ifs at h with hv
    · rcases h with ⟨x, rfl, ⟨-, hlt, -⟩ | ⟨-, hlt, -⟩⟩
      · simpa only [Polynomial.eval_X] using
          (length_encNat_mono hlt.le).trans (encFactoringInstance_modulus_length_le inst)
      · have h1 : (encNat x).length ≤ (encNat inst.modulus).length := by
          simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
            Nat.size_le.2 (Nat.size_eq_bits_len _ ▸ hlt)
        simpa only [Polynomial.eval_X] using h1.trans (encFactoringInstance_modulus_length_le inst)
    · simp [h]
  · dsimp only
    by_cases hv : 1 < N ∧ 0 < g ∧ g < N
    · rw [OrderMultipleOrFactor, ite_eq_left hv, ite_eq_left hv]
      constructor
      · rintro ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | ⟨h0, hlt, hpow1⟩⟩ <;> rw [Decoder.nat.decode_enc]
        · simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
        · simp [h0, Nat.size_le.2 (Nat.size_eq_bits_len N ▸ hlt), hpow1]
      · intro h
        obtain ⟨heq, ⟨h1, hlt, hmod⟩ | ⟨h0, hlen, hpow1⟩⟩ := of_decide_eq_true h
        · exact ⟨Decoder.nat.decode w, heq.symm, .inl ⟨h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩⟩
        · exact ⟨Decoder.nat.decode w, heq.symm,
            .inr ⟨h0, Nat.size_eq_bits_len N ▸ Nat.size_le.1 hlen, hpow1⟩⟩
    · rw [OrderMultipleOrFactor, ite_eq_right hv, ite_eq_right hv]
      simp

/-- **`OrderMultipleOrFactor ∈ PPP`**: finding either a proper factor of `N` or a positive
multiple of the multiplicative order of `g` modulo `N` is in `PPP`. -/
theorem OrderMultipleOrFactor_mem_PPP : OrderMultipleOrFactor ∈ PPP encFactoringInstance := by
  have hmap_pt :
      ComputableInPolyTime powModPigeonMap (encProd encFactoringInstance encBits) encBits := by
    have hbw := binaryWord_polyTime
      (by polytime : ComputableInPolyTime
        (fun q : FactoringInstance × List Bool => q.1.modulus.bits.length)
        (encProd encFactoringInstance encBits) encUnary)
      (computableInPolyTime_powMod
        (encFactoringInstance_modulus_polyTime (fst encFactoringInstance encBits))
        (encFactoringInstance_base_polyTime (fst encFactoringInstance encBits))
        (bitsBinaryValue.comp (snd encFactoringInstance encBits)))
    polytime [powModPigeonMap]
  have hlen : PreservesWidth powModPigeonWidth powModPigeonMap := by
    rintro ⟨N, g⟩ u hu
    unfold powModPigeonWidth at hu ⊢
    unfold powModPigeonMap
    dsimp only
    split_ifs with hN
    · rw [powMod_of_ne_zero (by omega)]
      exact length_binaryWord
        ((Nat.mod_lt _ (by omega)).trans (Nat.size_eq_bits_len N ▸ Nat.lt_size_self N))
    · exact hu
  exact mem_PPP.mpr ⟨OrderMultipleOrFactor_mem_FNP, powModPigeonWidth, powModPigeonMap,
    by polytime [powModPigeonWidth], hmap_pt, hlen,
    .of_isTotalSearch (isTotalSearch_pigeonRel hlen) id' (by polytime [orderMultipleRecover])
      fun _ _ hw => orderMultipleOrFactor_of_pigeonRel hw⟩

/-! #### Dyadic order halving and `FactorOrOrderWitness ∈ PPP` -/

/-- One halving step stripping a factor of `2` when even. -/
private def stripTwoStep (e : ℕ) : ℕ :=
  if e % 2 = 0 then e / 2 else e

/-- The odd part of `e`, computed by `e.size` iterations of `stripTwoStep`. -/
private def oddPart (e : ℕ) : ℕ :=
  stripTwoStep^[e.size] e

private theorem oddPart_spec (e : ℕ) :
    ∃ s : ℕ, 2 ^ s * oddPart e = e ∧ (0 < e → 0 < oddPart e ∧ oddPart e % 2 = 1) := by
  have hinv (i : ℕ) : ∃ s, 2 ^ s * (stripTwoStep^[i] e) = e ∧
      ((stripTwoStep^[i] e) % 2 = 1 ∨ s = i) := by
    induction i with
    | zero => exact ⟨0, by simp, .inr rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨s, hs, hpart⟩ := ih
      set x := stripTwoStep^[i] e
      unfold stripTwoStep
      split_ifs with hx
      · refine ⟨s + 1, ?_, .inr (by omega)⟩
        rw [pow_succ, mul_assoc, show 2 * (x / 2) = x by omega, hs]
      · exact ⟨s, hs, .inl (by omega)⟩
  obtain ⟨s, hs, hpart⟩ := hinv e.size
  change 2 ^ s * oddPart e = e at hs
  refine ⟨s, hs, fun he => ?_⟩
  have hpos : 0 < oddPart e := Nat.pos_of_mul_pos_left (hs.symm ▸ he)
  refine ⟨hpos, hpart.resolve_right fun hse => ?_⟩
  exact absurd (hse ▸ hs).le (not_le.mpr ((Nat.lt_size_self e).trans_le
    (Nat.le_mul_of_pos_right _ hpos)))

private theorem computableInPolyTime_oddPart {α : Type} {encIn : α ↪ List Bool} {e : α → ℕ}
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun a => oddPart (e a)) encIn encNat :=
  (iterate binary_size id' (by polytime [stripTwoStep]) .self fun n i _ =>
    length_encNat_mono <| Set.MapsTo.iterate (s := {m | m ≤ n})
      (fun m hm => by grind [stripTwoStep]) i (Nat.le_refl n)).comp he

/-- One bounded squaring step on `(y, d)` tracking `y = g ^ d % N`, freezing as soon as
`y ^ 2 % N = 1` or `2 * d > e`. -/
private def orderHalvingStep (N e : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let y2 := st.1 * st.1 % N
  if y2 = 1 ∨ e < 2 * st.2 then st else (y2, 2 * st.2)

/-- Dyadic order halving: starting at `(powMod N g (oddPart e), oddPart e)`, square repeatedly for
`e.size` rounds, stopping right before hitting `1` modulo `N`. -/
private def orderHalving (N g e : ℕ) : ℕ × ℕ :=
  (orderHalvingStep N e)^[e.size] (powMod N g (oddPart e), oddPart e)

private theorem orderHalving_spec {N g e : ℕ} (hN : 1 < N) (he : 0 < e) (hpow : powMod N g e = 1) :
    let res := orderHalving N g e
    res.1 = powMod N g res.2 ∧ 0 < res.2 ∧ res.2 ≤ e ∧
      res.1 * res.1 % N = 1 ∧ (res.1 = 1 → res.2 % 2 = 1) := by
  obtain ⟨s, hs, hodd⟩ := oddPart_spec e
  obtain ⟨hodd_pos, hodd_mod⟩ := hodd he
  have hodd_le : oddPart e ≤ e := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)).trans hs.le
  have hge1 : g ^ e % N = 1 := by rwa [powMod_of_ne_zero (by omega)] at hpow
  have hinv (i : ℕ) :
      let st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
      st.1 = powMod N g st.2 ∧ 0 < st.2 ∧ st.2 ≤ e ∧ (st.1 = 1 → st.2 = oddPart e) ∧
        (st.1 * st.1 % N = 1 ∨ (st.2 = 2 ^ i * oddPart e ∧ st.1 ≠ 1)) := by
    induction i with
    | zero =>
      refine ⟨rfl, hodd_pos, hodd_le, fun _ => rfl, ?_⟩
      by_cases h1 : powMod N g (oddPart e) * powMod N g (oddPart e) % N = 1
      · exact .inl h1
      · exact .inr ⟨by simp, fun h => h1 (by
          simpa [Nat.mod_eq_of_lt hN] using congrArg (fun a => a * a % N) h)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
      obtain ⟨hval, hpos, hle, hone, hdisj⟩ := ih
      unfold orderHalvingStep
      dsimp only
      by_cases hsq1 : st.1 * st.1 % N = 1
      · rw [ite_eq_left (.inl hsq1)]
        exact ⟨hval, hpos, hle, hone, .inl hsq1⟩
      · obtain ⟨hd_eq, hne1⟩ := hdisj.resolve_left hsq1
        have hi_lt : i < s := by
          by_contra hge
          obtain ⟨q, hq⟩ := hs ▸ Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega : s ≤ i))
            (oddPart e)
          exact hne1 (by rw [hval, powMod_of_ne_zero (by omega), hd_eq, hq, pow_mul, Nat.pow_mod,
            hge1, one_pow, Nat.mod_eq_of_lt hN])
        have h2le : 2 * st.2 ≤ e := by
          rw [hd_eq, ← mul_assoc, ← pow_succ']
          exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hi_lt)).trans hs.le
        rw [ite_eq_right (by omega : ¬ (st.1 * st.1 % N = 1 ∨ e < 2 * st.2))]
        refine ⟨?_, by omega, h2le, fun h => (hsq1 h).elim,
          .inr ⟨by rw [hd_eq, ← mul_assoc, pow_succ'], hsq1⟩⟩
        rw [hval, powMod_of_ne_zero (by omega), powMod_of_ne_zero (by omega),
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, ← Nat.two_mul]
  obtain ⟨hval, hpos, hle, hone, hdisj⟩ := hinv e.size
  refine ⟨hval, hpos, hle, hdisj.resolve_right fun ⟨heq, _⟩ => ?_, fun h1 => hone h1 ▸ hodd_mod⟩
  exact absurd (heq ▸ hle : 2 ^ e.size * oddPart e ≤ e)
    (not_le.mpr ((Nat.lt_size_self e).trans_le (Nat.le_mul_of_pos_right _ hodd_pos)))

/-- Parameters `(modulus, base, exp)` for the dyadic order-halving iteration. -/
private structure OrderHalvingPar where
  /-- Modulus `N` (binary `encNat`). -/
  modulus : ℕ
  /-- Base element `g` (binary `encNat`). -/
  base : ℕ
  /-- Order multiple `e` being halved (binary `encNat`). -/
  exp : ℕ

/-- Purely private flat right-nested encoding of `OrderHalvingPar`: framed binary `modulus`, framed
binary `base`, then binary `exp`. -/
private enc_structure encOrderHalvingPar : OrderHalvingPar where
  modulus : encNat,
  base : encNat,
  exp : encNat

private theorem computableInPolyTime_orderHalving {α : Type} {encIn : α ↪ List Bool}
    {N g e : α → ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun a => orderHalving (N a) (g a) (e a)) encIn encNatPair := by
  have htriple : ComputableInPolyTime
      (fun x : OrderHalvingPar => orderHalving x.modulus x.base x.exp)
      encOrderHalvingPar encNatPair := by
    have hodd := computableInPolyTime_oddPart (encOrderHalvingPar_exp_polyTime id')
    have hpow := computableInPolyTime_powMod (encOrderHalvingPar_modulus_polyTime id')
      (encOrderHalvingPar_base_polyTime id') hodd
    refine iterateWith (par := fun x : OrderHalvingPar => x) (count := fun x => x.exp.size)
      (init := fun x => (powMod x.modulus x.base (oddPart x.exp), oddPart x.exp))
      (step := fun x => orderHalvingStep x.modulus x.exp) id'
      (by polytime) (by polytime [encNatPair]) (by polytime [orderHalvingStep, encNatPair])
      (bound := fun x => 4 * (encOrderHalvingPar x).length + 4)
      (PolyBounded.of_forall_le 4 1 fun x => by simp only [pow_one]; omega) ?_
    rintro ⟨N, g, e⟩ i -
    have hbd : ((orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)).1 ≤ max N 1 ∧
        ((orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)).2 ≤ e := by
      refine Set.MapsTo.iterate (s := {st : ℕ × ℕ | st.1 ≤ max N 1 ∧ st.2 ≤ e})
        (fun st h => ?_) i ⟨?_, ?_⟩
      · unfold orderHalvingStep
        dsimp only
        split_ifs
        · exact h
        · rcases Nat.eq_zero_or_pos N with rfl | hpos
          · simp only [Nat.mod_zero, Nat.zero_max] at h ⊢
            exact ⟨by nlinarith [h.1], by omega⟩
          · exact ⟨(Nat.mod_lt _ hpos).le.trans (le_max_left _ _), by omega⟩
      · rcases Nat.eq_zero_or_pos N with rfl | hpos
        · simp [powMod]
        · exact (powMod_of_ne_zero hpos.ne' _ _ ▸ (Nat.mod_lt _ hpos).le).trans (le_max_left _ _)
      · obtain ⟨s, hs, -⟩ := oddPart_spec e
        exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)).trans hs.le
    have h1 : (encNat ((orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)).1).length ≤
        (encNat N).length + 1 :=
      (length_encNat_mono hbd.1).trans (by rcases N with _ | N <;> simp)
    have h2 := length_encNat_mono hbd.2
    enc_len [encNatPair, encOrderHalvingPar_apply, encOrderHalvingParFields] at h1 h2 ⊢
  exact htriple.comp (g := fun a => (⟨N a, g a, e a⟩ : OrderHalvingPar)) (by polytime)

/-- Total search problem `FactorOrOrderWitness`: given `⟨N, g⟩ : FactoringInstance` with `1 < N`
and `0 < g < N`, find a `FactorOrderWitness` `wit` (encoded by `encFactorOrderWitness`) such that:
* if `wit.isFactor = true`, then `wit.value` is a proper factor of `N`;
* if `wit.isFactor = false`, then `0 < wit.value < 2 ^ N.bits.length` and either `wit.value` is
  odd with `g ^ wit.value % N = 1` or `g ^ wit.value + 1 ≡ 0 [MOD N]`.
For all other instances, accept `[]`. -/
@[expose] def FactorOrOrderWitness (inst : FactoringInstance) (w : List Bool) : Prop :=
  if 1 < inst.modulus ∧ 0 < inst.base ∧ inst.base < inst.modulus then
    ∃ wit : FactorOrderWitness, w = encFactorOrderWitness wit ∧
      if wit.isFactor then
        1 < wit.value ∧ wit.value < inst.modulus ∧ wit.value ∣ inst.modulus
      else
        0 < wit.value ∧ wit.value < 2 ^ inst.modulus.bits.length ∧
          ((wit.value % 2 = 1 ∧ powMod inst.modulus inst.base wit.value = 1) ∨
            (powMod inst.modulus inst.base wit.value + 1) % inst.modulus = 0)
  else
    w = []

/-- `FactorOrOrderWitness` belongs to `FNP encFactoringInstance`. -/
theorem FactorOrOrderWitness_mem_FNP : FactorOrOrderWitness ∈ FNP encFactoringInstance := by
  have hD := factorOrderWitnessDecoder.computableInPolyTime.comp (snd encFactoringInstance encBits)
  have htag := encFactorOrderWitness_isFactor_polyTime hD
  have hval := encFactorOrderWitness_value_polyTime hD
  have hN := encFactoringInstance_modulus_polyTime (fst encFactoringInstance encBits)
  have hpow := computableInPolyTime_powMod hN
    (encFactoringInstance_base_polyTime (fst encFactoringInstance encBits)) hval
  refine mem_FNP.mpr ⟨⟨Polynomial.X + Polynomial.C 4, fun inst w h => ?_⟩,
    fun q =>
      if 1 < q.1.modulus ∧ 0 < q.1.base ∧ q.1.base < q.1.modulus then
        let wit := factorOrderWitnessDecoder.decode q.2
        decide (encFactorOrderWitness wit = q.2) &&
          if wit.isFactor then
            decide (1 < wit.value ∧ wit.value < q.1.modulus ∧ q.1.modulus % wit.value = 0)
          else
            decide (0 < wit.value ∧ wit.value.size ≤ q.1.modulus.size ∧
              ((wit.value % 2 = 1 ∧ powMod q.1.modulus q.1.base wit.value = 1) ∨
                (powMod q.1.modulus q.1.base wit.value + 1) % q.1.modulus = 0))
      else
        decide (q.2 = []),
    ?_, fun ⟨N, g⟩ w => ?_⟩
  · unfold FactorOrOrderWitness at h
    split_ifs at h with hv
    · rcases h with ⟨⟨tag, val⟩, rfl, hval⟩
      rw [encFactorOrderWitness_apply]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        encFactorOrderWitnessFields, length_encProd,
        show (encBool tag).length = 1 by cases tag <;> rfl]
      have hval_le : (encNat val).length ≤ (encNat inst.modulus).length := by
        cases tag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval
        · simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
            Nat.size_le.2 (Nat.size_eq_bits_len _ ▸ hval.2.1)
        · exact length_encNat_mono hval.2.1.le
      have := encFactoringInstance_modulus_length_le inst
      omega
    · simp [h]
  · exact ite_decide (by polytime)
      (bool_and' (decide_eq' hD.encoding_comp (snd _ _))
        (htag.ite (by polytime) (by polytime)))
      (by polytime)
  · dsimp only
    by_cases hv : 1 < N ∧ 0 < g ∧ g < N
    · rw [FactorOrOrderWitness, ite_eq_left hv, ite_eq_left hv]
      constructor
      · rintro ⟨⟨tag, val⟩, rfl, hval⟩
        rw [factorOrderWitnessDecoder.decode_enc]
        cases tag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
        · simp [hval.1, Nat.size_le.2 (Nat.size_eq_bits_len N ▸ hval.2.1), hval.2.2]
        · simp [hval.1, hval.2.1, Nat.dvd_iff_mod_eq_zero.1 hval.2.2]
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨factorOrderWitnessDecoder.decode w, h.1.symm, ?_⟩
        cases htag' : (factorOrderWitnessDecoder.decode w).isFactor <;>
          simp only [htag', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢
        · exact ⟨h.2.1, Nat.size_eq_bits_len N ▸ Nat.size_le.1 h.2.2.1, h.2.2.2⟩
        · exact ⟨h.2.1, h.2.2.1, Nat.dvd_of_mod_eq_zero h.2.2.2⟩
    · rw [FactorOrOrderWitness, ite_eq_right hv, ite_eq_right hv]
      simp

/-- Recovery map translating an `OrderMultipleOrFactor` solution into a `FactorOrOrderWitness`
solution via dyadic order halving and `gcd`. -/
private def factorOrOrderRecover (q : FactoringInstance × List Bool) : List Bool :=
  let N := q.1.modulus
  let g := q.1.base
  if 1 < N ∧ 0 < g ∧ g < N then
    let x := Decoder.nat.decode q.2
    if 1 < x ∧ x < N ∧ N % x = 0 then
      encFactorOrderWitness ⟨true, x⟩
    else
      let res := orderHalving N g x
      if res.1 = 1 ∨ (res.1 + 1) % N = 0 then
        encFactorOrderWitness ⟨false, res.2⟩
      else
        encFactorOrderWitness ⟨true, Nat.gcd (res.1 + 1) N⟩
  else
    []

/-- `FactorOrOrderWitness` search-reduces to `OrderMultipleOrFactor` via dyadic order halving. -/
theorem FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor :
    SearchReducible encFactoringInstance encFactoringInstance
      FactorOrOrderWitness OrderMultipleOrFactor := by
  have hrec_pt :
      ComputableInPolyTime factorOrOrderRecover (encProd encFactoringInstance encBits) encBits := by
    have hD := Decoder.nat.computableInPolyTime.comp (snd encFactoringInstance encBits)
    have hN := encFactoringInstance_modulus_polyTime (fst encFactoringInstance encBits)
    have hhalv := computableInPolyTime_orderHalving hN
      (encFactoringInstance_base_polyTime (fst encFactoringInstance encBits)) hD
    have hy := hhalv.fst'
    have hd := hhalv.snd'
    unfold factorOrOrderRecover
    exact ite_decide (by polytime)
      (ite_decide (by polytime)
        (encFactorOrderWitness_mk_polyTime (const true) hD).encoding_comp
        (ite_decide (by polytime)
          (encFactorOrderWitness_mk_polyTime (const false) hd).encoding_comp
          (encFactorOrderWitness_mk_polyTime (const true) (by polytime)).encoding_comp))
      (const [])
  refine .of_isTotalSearch (PPP_subset_TFNP OrderMultipleOrFactor_mem_PPP).2 id' hrec_pt ?_
  rintro ⟨N, g⟩ w hw
  unfold OrderMultipleOrFactor at hw
  unfold FactorOrOrderWitness factorOrOrderRecover
  dsimp only at hw ⊢
  by_cases hvalid : 1 < N ∧ 0 < g ∧ g < N
  · obtain ⟨hN1, hg0, hgN⟩ := hvalid
    simp only [hN1, hg0, hgN, and_self, ↓reduceIte] at hw ⊢
    obtain ⟨x, rfl, hsol⟩ := hw
    rw [Decoder.nat.decode_enc]
    by_cases hfac : 1 < x ∧ x < N ∧ N % x = 0
    · simp only [hfac]
      exact ⟨⟨true, x⟩, rfl, hfac.1, hfac.2.1, Nat.dvd_of_mod_eq_zero hfac.2.2⟩
    · simp only [hfac, ↓reduceIte]
      obtain ⟨hx0, hx_lt, hpow⟩ :=
        hsol.resolve_left fun ⟨h1, hlt, hdvd⟩ => hfac ⟨h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd⟩
      obtain ⟨hy_val, hd0, hd_le, hysq, hy1_odd⟩ := orderHalving_spec hN1 hx0 hpow
      set res := orderHalving N g x
      by_cases htriv : res.1 = 1 ∨ (res.1 + 1) % N = 0
      · simp only [htriv, ↓reduceIte]
        refine ⟨⟨false, res.2⟩, rfl, hd0, hd_le.trans_lt hx_lt, ?_⟩
        rcases htriv with hy1 | hyneg
        · exact .inl ⟨hy1_odd hy1, hy_val.symm.trans hy1⟩
        · exact .inr (hy_val ▸ hyneg)
      · simp only [htriv, ↓reduceIte]
        push Not at htriv
        have hy_lt : res.1 < N :=
          hy_val ▸ powMod_of_ne_zero (by omega : N ≠ 0) _ _ ▸ Nat.mod_lt _ (by omega)
        obtain ⟨h1, hlt⟩ := Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one
          (by rw [sq, Nat.ModEq, hysq, Nat.mod_eq_of_lt hN1])
          (by rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hN1]; exact htriv.1)
          (by rw [Nat.ModEq, Nat.zero_mod]; exact htriv.2)
        exact ⟨⟨true, Nat.gcd (res.1 + 1) N⟩, rfl, h1, hlt, Nat.gcd_dvd_right (res.1 + 1) N⟩
  · simp [hvalid]

/-- **`FactorOrOrderWitness ∈ PPP`**: finding either a proper factor of `N`, an odd positive
exponent `t` with `g ^ t ≡ 1 [MOD N]`, or a positive exponent `e` with `g ^ e ≡ -1 [MOD N]`
belongs to `PPP`. -/
theorem FactorOrOrderWitness_mem_PPP : FactorOrOrderWitness ∈ PPP encFactoringInstance :=
  FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor.mem_PPP
    FactorOrOrderWitness_mem_FNP OrderMultipleOrFactor_mem_PPP


/-- **Deterministic `PPP` factor extraction when `-1` is a quadratic nonresidue modulo `N`**
([BureshOppenheim2006]; [Jerabek2016]): for any `N` such that `-1` is not a square in `ZMod N`
and any `0 < g < N` such that `g` is not a square in `ZMod N` and
`jacobiSym (g : ℤ) N ≠ jacobiSym (-1) N` (covering both `N ≡ 1 [MOD 4]` with `jacobiSym g N = -1`
and `N ≡ 3 [MOD 4]` with `jacobiSym g N = 1`), every solution of `FactorOrOrderWitness ⟨N, g⟩`
encodes `⟨true, d⟩` for a proper divisor `1 < d < N` of `N`. -/
theorem FactorOrOrderWitness_factor_of_not_isSquare_neg_one {N g : ℕ} {w : List Bool}
    (hg0 : 0 < g) (hgN : g < N)
    (hnsq_neg : ¬ IsSquare (-1 : ZMod N)) (hnsq_g : ¬ IsSquare (g : ZMod N))
    (hJ : jacobiSym (g : ℤ) N ≠ jacobiSym (-1) N)
    (hw : FactorOrOrderWitness ⟨N, g⟩ w) :
    ∃ d : ℕ, w = encFactorOrderWitness ⟨true, d⟩ ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  have hvalid : 1 < N ∧ 0 < g ∧ g < N := ⟨by omega, hg0, hgN⟩
  simp only [FactorOrOrderWitness, hvalid, and_self, ↓reduceIte] at hw
  obtain ⟨⟨tag, val⟩, rfl, hval⟩ := hw
  cases tag with
  | true => exact ⟨val, rfl, hval⟩
  | false =>
    exfalso
    simp only [Bool.false_eq_true, ↓reduceIte] at hval
    rcases hval with ⟨-, -, ⟨hodd, hpow1⟩ | hneg1⟩
    · have hgZ : (g : ZMod N) ^ val = 1 := by
        simpa [natCast_powMod (by omega : N ≠ 0)] using congrArg (Nat.cast (R := ZMod N)) hpow1
      refine hnsq_g ⟨(g : ZMod N) ^ (val / 2 + 1), ?_⟩
      rw [← pow_add, show val / 2 + 1 + (val / 2 + 1) = val + 1 by omega, pow_succ, hgZ, one_mul]
    · have hgZ : (g : ZMod N) ^ val = -1 := eq_neg_of_add_eq_zero_left <| by
        simpa [natCast_powMod (by omega : N ≠ 0)] using
          (ZMod.natCast_eq_zero_iff (powMod N g val + 1) N).2 (Nat.dvd_of_mod_eq_zero hneg1)
      rcases Nat.even_or_odd val with ⟨k, rfl⟩ | hodd
      · exact hnsq_neg ⟨(g : ZMod N) ^ k, by rw [← pow_add, hgZ]⟩
      · have hJeq : (jacobiSym (g : ℤ) N) ^ val = jacobiSym (-1) N := by
          rw [← jacobiSym.pow_left]
          exact jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hgZ))
        rcases jacobiSym.trichotomy (g : ℤ) N with h | h | h <;>
          simp_all [hodd.pos.ne', hodd.neg_one_pow]

/-- Specialization of `FactorOrOrderWitness_factor_of_not_isSquare_neg_one` to integers
`N ≡ 1 [MOD 4]` divisible by a prime `q ≡ 3 [MOD 4]` and bases `0 < g < N` with
`jacobiSym (g : ℤ) N = -1` ([BureshOppenheim2006]; [Jerabek2016]). -/
theorem FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three {N q g : ℕ} {w : List Bool}
    (hN4 : N % 4 = 1) (hq : q.Prime) (hq3 : q % 4 = 3) (hqN : q ∣ N)
    (hg0 : 0 < g) (hgN : g < N) (hJ : jacobiSym (g : ℤ) N = -1)
    (hw : FactorOrOrderWitness ⟨N, g⟩ w) :
    ∃ d : ℕ, w = encFactorOrderWitness ⟨true, d⟩ ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  have hnsq_neg : ¬ IsSquare (-1 : ZMod N) := fun ⟨r, hr⟩ => by
    have : Fact q.Prime := ⟨hq⟩
    exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).1
      ⟨ZMod.castHom hqN (ZMod q) r,
        by simpa [map_neg, map_one, map_mul] using congrArg (ZMod.castHom hqN (ZMod q)) hr⟩ hq3
  have hnsq_g : ¬ IsSquare (g : ZMod N) := fun ⟨r, hr⟩ => by
    let _ : NeZero N := ⟨by omega⟩
    have hmod : (g : ℤ) ≡ (r.val : ℤ) ^ 2 [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, sq]
      push_cast
      simpa [ZMod.natCast_zmod_val] using hr
    have hge : 0 ≤ jacobiSym ((r.val : ℤ) ^ 2) N := jacobiSym.pow_left _ _ _ ▸ sq_nonneg _
    have := (jacobiSym.mod_left' (b := N) hmod).symm.trans hJ
    omega
  have hJneg1 : jacobiSym (-1) N = 1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_mod_four, hN4]
    decide
  exact FactorOrOrderWitness_factor_of_not_isSquare_neg_one hg0 hgN hnsq_neg hnsq_g (by omega) hw

/-- **Deterministic `PPP` witness for Blum integer factoring with a Jacobi-`-1` base**
([BureshOppenheim2006]; [Jerabek2016]): for any Blum modulus `N = p * q` (`p, q` primes with
`p ≡ q ≡ 3 [MOD 4]`) and any base `0 < g < p * q` with `jacobiSym (g : ℤ) (p * q) = -1`, every
solution of `FactorOrOrderWitness ⟨p * q, g⟩` encodes `⟨true, p⟩` or `⟨true, q⟩`. -/
theorem FactorOrOrderWitness_factor_of_blum_jacobi {p q g : ℕ} {w : List Bool}
    (hp : p.Prime) (hq : q.Prime) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hg0 : 0 < g) (hgN : g < p * q) (hJ : jacobiSym (g : ℤ) (p * q) = -1)
    (hw : FactorOrOrderWitness ⟨p * q, g⟩ w) :
    w = encFactorOrderWitness ⟨true, p⟩ ∨ w = encFactorOrderWitness ⟨true, q⟩ := by
  obtain ⟨d, rfl, hd1, hdN, k, hk⟩ :=
    FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three
      (by rw [Nat.mul_mod, hp3, hq3]) hp hp3 (dvd_mul_right p q) hg0 hgN hJ hw
  have hk1 : 1 < k := by nlinarith
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq hd1 hk1 hk.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact .inl rfl
  · exact .inr rfl

end OrderFactorPPP

end Cslib.Complexity
