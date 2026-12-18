/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.GameShape
public import CslibFrontier.Computability.Interactive.GKR.MatrixPowerIP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Interactive.GKR.MatrixPowerProver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native public-coin (`GameShape`) repeated-squaring GKR protocol

This module packages the repeated-squaring GKR matrix-power protocol
(`Cslib.Interactive.GKR.MatrixPower` in `MatrixPower`, `WordRounds`, `MatrixPowerIP`, and
`MatrixPowerProver`) directly as an explicit two-player public-coin extensive-form game
(`Cslib.Complexity.GameShape`) without Goldwasser–Sipser compilation:
every verifier challenge is a raw block of `cw = coinBits p (t * (m + 1))` fair public coins
reduced modulo `p = bertrandPrime (16 * m * t + 4)`.

* `publicCoinShape m t K` lists `2 * K + 1` alternating moves (verifier first): `(.verifier, 0)`,
  `t` levels of `m` degree-`2` sumcheck rounds and one degree-`2 * m` line round, padded with
  zero-bit alternating moves past `t * (m + 1)` round pairs (and truncating if `K < t * (m + 1)`).
* `publicCoinVerify` deterministically verifies the raw transcript left to right in polynomial time
  when `F.IsPolyTime encI`.
* `publicCoinProver` extracts the reduced public coins from a transcript prefix into a synthetic
  `Interaction.History` and delegates directly to `MatrixPower.honestReply`, inheriting its
  `2 ^ O(F.dim a.index) * poly(|enc (a, j, pref)|)` per-move native runtime
  (`exists_computableInO_honestReply`) and exact polynomial specifications
  (`honestReply_sumcheck_spec`, `honestReply_line_spec`).
* `exists_publicCoin_of_family` certifies exact completeness `1` (`evalNatWithProver =
  2 ^ verifierBits`) with move-length-bounded replies and soundness at most `1 / 4` against all
  unbounded provers for families whose matrices have row sums at most `1`.

## Main definitions

* `Cslib.Interactive.GKR.MatrixPower.publicCoinShape`: explicit `2 * K + 1`-move alternating
  `GameShape` for repeated squaring.
* `Cslib.Interactive.GKR.MatrixPower.publicCoinVerify`: deterministic public-coin transcript
  verifier.
* `Cslib.Interactive.GKR.MatrixPower.publicCoinProver`: deterministic `GameShape` honest prover
  wrapping `MatrixPower.honestReply`.

## Main results

* `Cslib.Interactive.GKR.MatrixPower.publicCoinShape_map_fst`,
  `Cslib.Interactive.GKR.MatrixPower.publicCoinShape_pt`: alternating player pattern and unary
  polynomial-time computability of `publicCoinShape`.
* `Cslib.Interactive.GKR.MatrixPower.publicCoinVerify_pt`,
  `Cslib.Interactive.GKR.MatrixPower.exists_computableInO_publicCoinProver`: verifier polynomial
  time and `2 ^ O(m) * poly(|enc (a, j, pref)|)` per-move honest-prover bounds.
* `Cslib.Interactive.GKR.MatrixPower.length_publicCoinProver_le`,
  `Cslib.Interactive.GKR.MatrixPower.evalNatWithProver_publicCoin`,
  `Cslib.Interactive.GKR.MatrixPower.publicCoinVerify_sound`: move-length bound, completeness `1`,
  and soundness `≤ 1 / 4` against all unbounded provers.
* `Cslib.Interactive.GKR.MatrixPower.exists_publicCoin_of_family`: combined certificate packaging
  verifier runtime, honest-prover runtime, move lengths, completeness, and soundness.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Section 4.1–4.2
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], Section 4.6
-/

public section

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Complexity.GameShape
open Turing Turing.MultiTapeTM
open Cslib.Complexity.Interaction (History encReplyInput)
open Cslib.Interactive.Sumcheck (WordState encWordState)
open Polynomial (evalCoeffListMod)
open scoped Fin.NatCast

namespace Cslib.Interactive.GKR.MatrixPower

/-! ### Public-coin game shape, deterministic verifier, and honest prover -/

section PublicCoinDefs

/-- Explicit `2 * K + 1`-move alternating `GameShape` (Arthur first) for `t` levels of `m`-bit
repeated matrix squaring over `ZMod (bertrandPrime (16 * m * t + 4))`, padded with zero-bit
alternating moves past `t * (m + 1)` round pairs (or truncated when `K < t * (m + 1)`). -/
@[expose] def publicCoinShape (m t K : ℕ) : GameShape :=
  let p := bertrandPrime (16 * m * t + 4)
  let ew := elemWidth p
  let cw := coinBits p (t * (m + 1))
  (List.range (2 * K + 1)).map fun j =>
    if j % 2 = 0 then
      if j = 0 then (.verifier, 0)
      else if (j - 1) / 2 < t * (m + 1) then (.verifier, cw)
      else (.verifier, 0)
    else
      let q := j / 2
      if q < t * (m + 1) then
        (.prover, (if q % (m + 1) < m then 3 else m + m + 1) * ew)
      else (.prover, 0)

private def scShape (p cw : ℕ) : ℕ → GameShape
  | 0 => []
  | k + 1 => (.prover, 3 * elemWidth p) :: (.verifier, cw) :: scShape p cw k

private def levelShape (p m cw : ℕ) : GameShape :=
  scShape p cw m ++ [(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)]

private def protocolShape (p m cw : ℕ) : ℕ → GameShape
  | 0 => []
  | t + 1 => levelShape p m cw ++ protocolShape p m cw t

private def padShape : ℕ → GameShape
  | 0 => []
  | r + 1 => (.prover, 0) :: (.verifier, 0) :: padShape r

private def levelBits (p m cw : ℕ) : ℕ :=
  m * (3 * elemWidth p + cw) + ((m + m + 1) * elemWidth p + cw)

private def roundOffset (p m cw ℓ k : ℕ) : ℕ :=
  ℓ * levelBits p m cw + k * (3 * elemWidth p + cw)

private def coinOffset (p m cw ℓ k : ℕ) : ℕ :=
  roundOffset p m cw ℓ k + (if k < m then 3 else m + m + 1) * elemWidth p

private def pairAt (p m t cw q : ℕ) : GameShape :=
  if q < t * (m + 1) then
    [(.prover, (if q % (m + 1) < m then 3 else m + m + 1) * elemWidth p), (.verifier, cw)]
  else [(.prover, 0), (.verifier, 0)]

private def pairsFrom (p m t cw a : ℕ) : ℕ → GameShape
  | 0 => []
  | n + 1 => pairAt p m t cw a ++ pairsFrom p m t cw (a + 1) n

private theorem publicCoinShape_eq_pairsFrom (m t K : ℕ) :
    let p := bertrandPrime (16 * m * t + 4)
    let cw := coinBits p (t * (m + 1))
    publicCoinShape m t K = (.verifier, 0) :: pairsFrom p m t cw 0 K := by
  intro p cw
  let f (j : ℕ) : GamePlayer × ℕ :=
    if j % 2 = 0 then
      if j = 0 then (.verifier, 0)
      else if (j - 1) / 2 < t * (m + 1) then (.verifier, cw)
      else (.verifier, 0)
    else
      let q := j / 2
      if q < t * (m + 1) then
        (.prover, (if q % (m + 1) < m then 3 else m + m + 1) * elemWidth p)
      else (.prover, 0)
  have haux : ∀ a n, (List.range (2 * n)).map (fun i => f (2 * a + 1 + i)) =
      pairsFrom p m t cw a n := by
    intro a n
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
      have h1 : f (2 * a + 1 + 0) =
          if a < t * (m + 1) then
            (.prover, (if a % (m + 1) < m then 3 else m + m + 1) * elemWidth p)
          else (.prover, 0) := by
        simp only [f, add_zero, show (2 * a + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
          show (2 * a + 1) / 2 = a by omega]
      have h2 : f (2 * a + 1 + (0 + 1)) =
          if a < t * (m + 1) then (.verifier, cw) else (.verifier, 0) := by
        simp only [f, show (2 * a + 1 + (0 + 1)) % 2 = 0 by omega, ↓reduceIte,
          show 2 * a + 1 + (0 + 1) ≠ 0 by omega,
          show (2 * a + 1 + (0 + 1) - 1) / 2 = a by omega]
      have htail : (List.range (2 * n)).map (((fun i => f (2 * a + 1 + i)) ∘ Nat.succ) ∘ Nat.succ) =
          (List.range (2 * n)).map (fun i => f (2 * (a + 1) + 1 + i)) :=
        List.map_congr_left fun i _ => congrArg f (by omega)
      simp only [pairsFrom, pairAt]
      change f (2 * a + 1 + 0) :: f (2 * a + 1 + (0 + 1)) ::
          (List.range (2 * n)).map (((fun i => f (2 * a + 1 + i)) ∘ Nat.succ) ∘ Nat.succ) = _
      rw [h1, h2, htail, ih (a + 1)]
      split_ifs <;> rfl
  change (List.range (2 * K + 1)).map f = _
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  have h0 : (List.range (2 * K)).map (f ∘ Nat.succ) =
      (List.range (2 * K)).map (fun i => f (2 * 0 + 1 + i)) :=
    List.map_congr_left fun i _ => congrArg f (by omega)
  exact h0.trans (haux 0 K)

private theorem pairsFrom_add (p m t cw a n₁ n₂ : ℕ) :
    pairsFrom p m t cw a (n₁ + n₂) =
      pairsFrom p m t cw a n₁ ++ pairsFrom p m t cw (a + n₁) n₂ := by
  induction n₁ generalizing a with
  | zero => simp [pairsFrom]
  | succ n₁ ih =>
    rw [show n₁ + 1 + n₂ = (n₁ + n₂) + 1 by omega, pairsFrom, pairsFrom, ih (a + 1),
      List.append_assoc, Nat.add_right_comm, Nat.add_assoc]

private theorem pairsFrom_sc (p m t cw ℓ k : ℕ) (hℓ : ℓ < t) :
    ∀ r, k + r ≤ m → pairsFrom p m t cw ((m + 1) * ℓ + k) r = scShape p cw r
  | 0, _ => rfl
  | r + 1, hr => by
    have hlt : (m + 1) * ℓ + k < t * (m + 1) := by nlinarith
    have hmod : ((m + 1) * ℓ + k) % (m + 1) = k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [pairsFrom, pairAt, ite_eq_left hlt, hmod, ite_eq_left (by omega : k < m),
      show (m + 1) * ℓ + k + 1 = (m + 1) * ℓ + (k + 1) by omega,
      pairsFrom_sc p m t cw ℓ (k + 1) hℓ r (by omega)]
    rfl

private theorem pairsFrom_protocol (p m t cw ℓ : ℕ) :
    ∀ r, ℓ + r ≤ t → pairsFrom p m t cw ((m + 1) * ℓ) ((m + 1) * r) = protocolShape p m cw r
  | 0, _ => by simp [pairsFrom, protocolShape]
  | r + 1, hr => by
    rw [show (m + 1) * (r + 1) = (m + 1) + (m + 1) * r by ring, pairsFrom_add, pairsFrom_add,
      show (m + 1) * ℓ + (m + 1) = (m + 1) * (ℓ + 1) by ring,
      pairsFrom_protocol p m t cw (ℓ + 1) r (by omega),
      show (m + 1) * ℓ = (m + 1) * ℓ + 0 by omega,
      pairsFrom_sc p m t cw ℓ 0 (by omega) m (by omega)]
    have hlt : (m + 1) * ℓ + m < t * (m + 1) := by nlinarith
    have hmod : ((m + 1) * ℓ + m) % (m + 1) = m := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.add_zero, pairsFrom, pairAt, ite_eq_left hlt, hmod, lt_self_iff_false,
      ↓reduceIte, List.append_nil, protocolShape, levelShape]

private theorem pairsFrom_pad (p m t cw a : ℕ) (ha : t * (m + 1) ≤ a) :
    ∀ r, pairsFrom p m t cw a r = padShape r
  | 0 => rfl
  | r + 1 => by
    rw [pairsFrom, pairAt, ite_eq_right (by omega), pairsFrom_pad p m t cw (a + 1) (by omega) r]
    rfl

private theorem publicCoinShape_eq (m t K : ℕ) (hK : t * (m + 1) ≤ K) :
    let p := bertrandPrime (16 * m * t + 4)
    let cw := coinBits p (t * (m + 1))
    publicCoinShape m t K =
      (.verifier, 0) :: (protocolShape p m cw t ++ padShape (K - t * (m + 1))) := by
  intro p cw
  rw [publicCoinShape_eq_pairsFrom]
  congr 1
  have hK' : K = (m + 1) * t + (K - t * (m + 1)) := by
    rw [Nat.mul_comm]
    omega
  conv_lhs => rw [hK', pairsFrom_add]
  rw [zero_add, pairsFrom_pad p m t cw ((m + 1) * t) (by rw [Nat.mul_comm]) (K - t * (m + 1))]
  simpa only [Nat.mul_zero] using
    congrArg (· ++ padShape (K - t * (m + 1))) (pairsFrom_protocol p m t cw 0 t (by omega))

/-- `publicCoinShape m t K` always alternates players starting with the verifier, of length
`2 * K + 1`. -/
theorem publicCoinShape_map_fst (m t K : ℕ) :
    (publicCoinShape m t K).map Prod.fst = GamePlayer.alternating .verifier (2 * K + 1) := by
  have hlen : ((publicCoinShape m t K).map Prod.fst).length = 2 * K + 1 := by
    simp only [publicCoinShape, List.length_map, List.length_range]
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ => ?_
  have halt : ∀ (pl : GamePlayer) (n i : ℕ) (hi : i < n),
      (GamePlayer.alternating pl n)[i]'(by simpa only [GamePlayer.length_alternating] using hi) =
        if i % 2 = 0 then pl else pl.other := by
    intro pl n
    induction n generalizing pl with
    | zero =>
      intro _ h
      omega
    | succ n ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [GamePlayer.alternating, List.getElem_cons_succ, ih pl.other i (by omega)]
        cases pl <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
          simp [GamePlayer.other, h, Nat.add_mod]
  rw [halt .verifier (2 * K + 1) i (by omega)]
  simp only [publicCoinShape, List.getElem_map, List.getElem_range]
  split_ifs <;> rfl

/-- `publicCoinShape` is computable in polynomial time from unary `(m, t, K)`. -/
theorem publicCoinShape_pt :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => publicCoinShape q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encGameShape := by
  open ComputableInPolyTime in
  let E := encProd (encProd encUnary encUnary) encUnary
  let E' := encProd E encUnary
  have hm : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) E encUnary := by polytime
  have ht : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) E encUnary := by polytime
  have hK : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) E encUnary := by polytime
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => bertrandPrime (16 * q.1.1 * q.1.2 + 4))
      E encNat := unary_to_binary.comp (unary_bertrandPrime (by polytime))
  have hew := elemWidth_pt hp
  have hcw := coinBits_pt hp (unary_to_binary.comp (ht.unary_mul' (hm.unary_add' (const 1))))
  refine mapWithInput (encA := encUnary) (encB := encProd encGamePlayer encUnary)
    (range.comp (by polytime)) ?_
  have _hm' := hm.comp (fst E encUnary)
  have _ht' := ht.comp (fst E encUnary)
  have _hew' := hew.comp (fst E encUnary)
  have _hcw' := hcw.comp (fst E encUnary)
  have hj : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.2) E' encUnary := snd _ _
  have hc0 : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 % 2 = 0)) E' encBool :=
    decide_eq' (by polytime) (const (encOut := encUnary) 0)
  have hc1 : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 = 0)) E' encBool :=
    decide_eq' hj (const (encOut := encUnary) 0)
  have hc2 : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide ((u.2 - 1) / 2 < u.1.1.2 * (u.1.1.1 + 1))) E' encBool :=
    unary_lt' (by polytime) (by polytime)
  have hc3 : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 / 2 < u.1.1.2 * (u.1.1.1 + 1))) E' encBool :=
    unary_lt' (by polytime) (by polytime)
  have hc4 : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 / 2 % (u.1.1.1 + 1) < u.1.1.1)) E' encBool :=
    unary_lt' (by polytime) (by polytime)
  have hv0 : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => (GamePlayer.verifier, (0 : ℕ))) E'
      (encProd encGamePlayer encUnary) := const (GamePlayer.verifier, (0 : ℕ))
  have hvc : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ =>
        (GamePlayer.verifier, coinBits (bertrandPrime (16 * u.1.1.1 * u.1.1.2 + 4))
          (u.1.1.2 * (u.1.1.1 + 1)))) E' (encProd encGamePlayer encUnary) :=
    (const GamePlayer.verifier).prod _hcw'
  have hp0 : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => (GamePlayer.prover, (0 : ℕ))) E'
      (encProd encGamePlayer encUnary) := const (GamePlayer.prover, (0 : ℕ))
  have hdeg : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ =>
        if u.2 / 2 % (u.1.1.1 + 1) < u.1.1.1 then 3 else u.1.1.1 + u.1.1.1 + 1) E' encUnary :=
    ite_decide hc4 (const 3) (by polytime)
  have hpc : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ =>
        (GamePlayer.prover,
          (if u.2 / 2 % (u.1.1.1 + 1) < u.1.1.1 then 3 else u.1.1.1 + u.1.1.1 + 1) *
            elemWidth (bertrandPrime (16 * u.1.1.1 * u.1.1.2 + 4)))) E'
      (encProd encGamePlayer encUnary) :=
    (const GamePlayer.prover).prod (hdeg.unary_mul' _hew')
  exact ite_decide hc0 (ite_decide hc1 hv0 (ite_decide hc2 hvc hv0)) (ite_decide hc3 hpc hp0)

/-- Sumcheck-stage state pairing `Sumcheck.WordState` with the remaining transcript suffix. -/
private structure SCState where
  ws : WordState
  rem : List Bool

private enc_structure encSCState : SCState where
  ws : encWordState,
  rem : encBits

/-- Level-loop verifier state pairing `(point, value, ok)` with the remaining transcript suffix. -/
private structure PCState where
  point : List ℕ
  value : ℕ
  ok : Bool
  rem : List Bool

private enc_structure encPCState : PCState where
  point : encNatList,
  value : encNat,
  ok : encBool,
  rem : encBits

private def scRound (p cw : ℕ) (st : SCState) : SCState :=
  let pw := 3 * elemWidth p
  let raw := st.rem.take pw
  let rest := st.rem.drop pw
  let r := binaryValue (rest.take cw) % max p 1
  ⟨st.ws.advance p (decodeResidues p 2 raw) r, rest.drop cw⟩

private def runSC (p cw : ℕ) : ℕ → SCState → SCState
  | 0, st => st
  | k + 1, st => runSC p cw k (scRound p cw st)

private theorem foldl_scRound_eq_runSC (p cw k : ℕ) (st : SCState) :
    (List.range k).foldl (fun s _ => scRound p cw s) st = runSC p cw k st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, ih, runSC]

private def lineRound (p m cw : ℕ) (pt : List ℕ) (st : SCState) : PCState :=
  let pw := (m + m + 1) * elemWidth p
  let raw := st.rem.take pw
  let rest := st.rem.drop pw
  let r := binaryValue (rest.take cw) % max p 1
  let rs := decodeResidues p (m + m) raw
  let ok := st.ws.ok && decide (evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p =
    st.ws.claim % p)
  ⟨lineMod p (m + m) (pt.take m ++ st.ws.challenges)
      (st.ws.challenges ++ (pt.drop m).take m) r,
    evalCoeffListMod p r rs, ok, rest.drop cw⟩

private def levelRound (p m cw : ℕ) (st : PCState) : PCState :=
  lineRound p m cw st.point ((List.range m).foldl (fun s _ => scRound p cw s)
    ⟨⟨[], st.value, st.ok⟩, st.rem⟩)

private def runLevels (p m cw : ℕ) : ℕ → PCState → PCState
  | 0, st => st
  | t + 1, st => runLevels p m cw t (levelRound p m cw st)

private theorem foldl_levelRound_eq_runLevels (p m cw t : ℕ) (st : PCState) :
    (List.range t).foldl (fun s _ => levelRound p m cw s) st = runLevels p m cw t st := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, ih, runLevels]

/-- Extract the `q`-th reduced public-coin challenge from a transcript prefix. -/
private def coinAt (p m cw : ℕ) (pref : List Bool) (q : ℕ) : ℕ :=
  let off := coinOffset p m cw (q / (m + 1)) (q % (m + 1))
  binaryValue ((pref.drop off).take cw) % max p 1

/-- Reconstruct the synthetic `Interaction.History` of `Q` completed `(prover, verifier)` rounds
from a public-coin transcript prefix so `MatrixPower.honestReply` can be invoked directly. -/
private def prefixHistory (p m cw Q : ℕ) (pref : List Bool) : History :=
  (List.range Q).flatMap fun q => [([], []), (encNat (coinAt p m cw pref q), [])]

variable {I : Type}

/-- **Deterministic public-coin transcript verifier** for `MatrixPower.Family`: verifies the
address lengths, executes `F.steps a.index` repeated-squaring levels directly on the raw transcript
`tr` over `ZMod (modulus F a.index)`, and checks `F.evalBase` at the final point. -/
def publicCoinVerify (F : Family I) (a : Instance I) (tr : List Bool) : Bool :=
  let p := modulus F a.index
  let m := F.dim a.index
  let t := F.steps a.index
  let cw := coinBits p (t * (m + 1))
  if decide (a.row.length = m ∧ a.col.length = m) then
    let init : PCState := ⟨(a.row ++ a.col).map Bool.toNat, 1, true, tr⟩
    let final := (List.range t).foldl (fun s _ => levelRound p m cw s) init
    final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)
  else false

/-- **Deterministic public-coin `GameShape` honest prover** for `MatrixPower.Family`: translates the
completed public-coin challenges in `pref` into a synthetic `Interaction.History` and delegates
directly to `MatrixPower.honestReply`. -/
def publicCoinProver (F : Family I) (a : Instance I) (j : ℕ) (pref : List Bool) : List Bool :=
  let p := modulus F a.index
  let m := F.dim a.index
  let t := F.steps a.index
  let total := t * (m + 1)
  let cw := coinBits p total
  let q := j / 2
  if decide (j % 2 = 1) && decide (q < total) then
    honestReply F a (prefixHistory p m cw (min q total) pref) []
  else []

end PublicCoinDefs

/-! ### Polynomial-time verifier and `2 ^ O(m)` honest prover -/

section PublicCoinRuntime

open ComputableInPolyTime

variable {I : Type}

attribute [local fun_prop]
  elemWidth_pt coinBits_pt lineMod_pt decodeResidues_pt ComputableInPolyTime.evalCoeffListMod
  Sumcheck.WordState.computableInPolyTime_advance
  Sumcheck.encWordState_mk_polyTime Sumcheck.encWordState_challenges_polyTime
  Sumcheck.encWordState_claim_polyTime Sumcheck.encWordState_ok_polyTime
  encSCState_mk_polyTime encSCState_ws_polyTime encSCState_rem_polyTime
  encPCState_mk_polyTime encPCState_point_polyTime encPCState_value_polyTime
  encPCState_ok_polyTime encPCState_rem_polyTime

private lemma scRound_pt :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => scRound u.1.1.1 u.1.1.2 u.1.2)
      (encProd (encProd (encProd encNat encUnary) encSCState) encUnary) encSCState := by
  let E := encProd (encProd (encProd encNat encUnary) encSCState) encUnary
  have hp : ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => u.1.1.1) E encNat := by
    polytime
  have hcw : ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => u.1.1.2) E encUnary := by
    polytime
  have hrem : ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => u.1.2.rem) E encBits := by
    polytime
  have hpw := (const 3).unary_mul' (elemWidth_pt hp)
  have hraw := bitsTakeWithInput hrem hpw
  have hrest := bitsDropWithInput hrem hpw
  have hr := binary_mod' (bitsBinaryValue.comp (bitsTakeWithInput hrest hcw))
    (binary_max' hp (const 1))
  exact encSCState_mk_polyTime
    (WordState.computableInPolyTime_advance (by polytime) hp
      (decodeResidues_pt hp (const 2) hraw) hr)
    (bitsDropWithInput hrest hcw)

private lemma scLoop_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p m cw : γ → ℕ} {init : γ → SCState}
    (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcw : ComputableInPolyTime cw encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encSCState)
    (hnil : ∀ x, (init x).ws.challenges = []) :
    ComputableInPolyTime
      (fun x => (List.range (m x)).foldl (fun s _ => scRound (p x) (cw x) s) (init x))
      encIn encSCState := by
  have _hP := hp.polyBounded_length
  have _hQ := (binary_max' hp (const 1)).polyBounded_length
  have _hM := hm.polyBounded_length
  have _hI := hinit.polyBounded_length
  have hspec := foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : ℕ × ℕ) (s : SCState) (_ : ℕ) => scRound par.1 par.2 s)
    (hp.prod hcw) (range.comp hm) hinit scRound_pt
    (fun x pre s => s.ws.challenges.length = pre.length ∧
      (∀ v ∈ s.ws.challenges, (encNat v).length ≤ (encNat (max (p x) 1)).length) ∧
      (encNat s.ws.claim).length ≤ (encNat (p x)).length + (encSCState (init x)).length + 1 ∧
      s.rem.length ≤ (init x).rem.length)
    (fun x => ⟨by simp [hnil x], fun _ hv => by simp [hnil x] at hv, by
      have h1 : (encNat (init x).ws.claim).length ≤ (encSCState (init x)).length := by
        have := Sumcheck.encWordState_claim_length_le (init x).ws
        enc_len [encSCState_apply, encSCStateFields] at this ⊢
      omega, le_rfl⟩)
    (fun x _ s _ _ ⟨hl, hch, _, hrm⟩ => ⟨by simp [scRound, WordState.advance, hl],
      fun v hv => by
        simp only [scRound, WordState.advance, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hch v hv
        · exact length_encNat_mono (Nat.mod_lt _ (by omega)).le,
      by
        simp only [scRound, WordState.advance]
        exact evalCoeffListMod_size_le.trans (by omega),
      by
        simp only [scRound, List.length_drop]
        omega⟩)
    (size := fun x =>
      8 * (m x * (2 * (encNat (max (p x) 1)).length + 1)) +
      8 * ((encNat (p x)).length + (encSCState (init x)).length + 1) + 64)
    (by growth_poly)
    (fun x _ s hpre ⟨_, hch, hcl, hrm⟩ => by
      have hpl : s.ws.challenges.length ≤ m x := by
        have := hpre.length_le
        simp only [Function.comp_apply, List.length_range] at this
        omega
      have hB1 := length_encList_le_mul encNat hpl hch
      have hremB : s.rem.length ≤ (encSCState (init x)).length := by
        enc_len [encSCState_apply, encSCStateFields] at hrm ⊢
      change (encSCState s).length ≤ _
      generalize (encSCState (init x)).length = L at hcl hremB ⊢
      simp only [encSCState_apply, encSCStateFields, Sumcheck.encWordState_apply,
        Sumcheck.encWordStateFields, length_encProd, encBits_apply, encBool_apply,
        List.length_singleton]
      omega)
  exact hspec.1

private lemma levelRound_pt :
    ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => levelRound u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2)
      (encProd (encProd (encProd (encProd encNat encUnary) encUnary) encPCState) encUnary)
      encPCState := by
  let E := encProd (encProd (encProd (encProd encNat encUnary) encUnary) encPCState) encUnary
  have hp : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.1.1) E encNat :=
    by polytime
  have hm : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.1.2) E encUnary :=
    by polytime
  have hcw : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.2) E encUnary :=
    by polytime
  have hsc := scLoop_pt hp hm hcw
    (init := fun u => ⟨⟨[], u.1.2.value, u.1.2.ok⟩, u.1.2.rem⟩) (by polytime) (fun _ => rfl)
  have hpw := (show ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.1.2 + u.1.1.1.2 + 1) E encUnary by
    polytime).unary_mul' (elemWidth_pt hp)
  have hraw := bitsTakeWithInput (encSCState_rem_polyTime hsc) hpw
  have hrest := bitsDropWithInput (encSCState_rem_polyTime hsc) hpw
  have hr := binary_mod' (bitsBinaryValue.comp (bitsTakeWithInput hrest hcw))
    (binary_max' hp (const 1))
  have hrs := decodeResidues_pt hp (hm.unary_add' hm) hraw
  have hws := encSCState_ws_polyTime hsc
  have hch := Sumcheck.encWordState_challenges_polyTime hws
  have hpt : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.2.point)
      E encNatList := by polytime
  have hleft := (listAppend encNat).comp ((listTakeWithInput hpt hm).prod hch)
  have hright := (listAppend encNat).comp
    (hch.prod (listTakeWithInput (listDropWithInput hpt hm) hm))
  have hev0 := ComputableInPolyTime.evalCoeffListMod hp (const 0) hrs
  have hev1 := ComputableInPolyTime.evalCoeffListMod hp (const 1) hrs
  have hchk := decide_eq' (binary_mod' (binary_mul' hev0 hev1) hp)
    (binary_mod' (Sumcheck.encWordState_claim_polyTime hws) hp)
  exact encPCState_mk_polyTime (lineMod_pt hp (hm.unary_add' hm) hleft hright hr)
    (ComputableInPolyTime.evalCoeffListMod hp hr hrs)
    (bool_and' (Sumcheck.encWordState_ok_polyTime hws) hchk) (bitsDropWithInput hrest hcw)

private theorem scLoop_rem_le (p cw : ℕ) :
    ∀ k (s : SCState), ((List.range k).foldl (fun u _ => scRound p cw u) s).rem.length ≤
      s.rem.length
  | 0, _ => le_rfl
  | k + 1, s => by
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    refine (scLoop_rem_le p cw k _).trans ?_
    simp only [scRound, List.length_drop]
    omega

/-- `publicCoinVerify F` runs in deterministic polynomial time whenever `F.IsPolyTime encI`. -/
theorem publicCoinVerify_pt (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ComputableInPolyTime (fun x : Instance I × List Bool => publicCoinVerify F x.1 x.2)
      (encProd (encInstance I encI) encBits) encBool := by
  let E := encProd (encInstance I encI) encBits
  have ha := fst (encInstance I encI) encBits
  have htr := snd (encInstance I encI) encBits
  have hι := encInstance_index_polyTime I encI ha
  have hp := (modulus_polyTime F hF).comp ha
  have hm := hF.dim.comp hι
  have hcw := coinBits_pt hp
    (unary_to_binary.comp ((hF.steps.comp hι).unary_mul' (hm.unary_add' (const 1))))
  have hpt0 : ComputableInPolyTime
      (fun x : Instance I × List Bool => (x.1.row ++ x.1.col).map Bool.toNat) E encNatList :=
    (map (unary_to_binary.comp bool_toUnary)).comp (bitsToList.comp (by polytime))
  have _hP := hp.polyBounded_length
  have _hM := hm.polyBounded_length
  have _hP0 := hpt0.polyBounded_length
  have _hTr := htr.polyBounded_length
  have hfinal := foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × ℕ) × ℕ) (s : PCState) (_ : ℕ) =>
      levelRound par.1.1 par.1.2 par.2 s)
    ((hp.prod hm).prod hcw) (range.comp (hF.steps.comp hι))
    (encPCState_mk_polyTime hpt0 (const 1) (const true) htr) levelRound_pt
    (fun x s => s.point.length ≤ ((x.1.row ++ x.1.col).map Bool.toNat).length +
        (F.dim x.1.index + F.dim x.1.index) ∧
      (∀ v ∈ s.point, (encNat v).length ≤ (encNat (modulus F x.1.index)).length) ∧
      (encNat s.value).length ≤ (encNat (modulus F x.1.index)).length + 2 ∧
      s.rem.length ≤ x.2.length)
    (fun x => ⟨Nat.le_add_right _ _, fun v hv => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      exact length_encNat_mono (Bool.rec (Nat.zero_le _) (modulus_spec F x.1.index).1.pos b),
      by simp [encNat_apply], le_rfl⟩)
    (fun x s _ _ ⟨_, _, _, hrm⟩ => ⟨by
      simp only [levelRound, lineRound, length_lineMod]
      exact Nat.le_add_left _ _, fun v hv => length_encNat_mono
      (mem_lineMod_lt (modulus_spec F x.1.index).1.pos _ _ _ v hv).le, by
      simp only [levelRound, lineRound]
      exact (@evalCoeffListMod_size_le (modulus F x.1.index)).trans
        (Nat.add_le_add_left (by decide) _), by
      simp only [levelRound, lineRound, List.length_drop]
      exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans ((scLoop_rem_le ..).trans hrm))⟩)
    (size := fun x => 16 * (((encNatList ((x.1.row ++ x.1.col).map Bool.toNat)).length +
        (F.dim x.1.index + F.dim x.1.index)) * (2 * (encNat (modulus F x.1.index)).length + 1)) +
      16 * ((encNat (modulus F x.1.index)).length + 2) + 16 * x.2.length + 64)
    (by growth_poly)
    (fun x s ⟨hpl, hpv, hvl, hrm⟩ => by
      have hB1 := length_encList_le_mul encNat (hpl.trans (Nat.add_le_add_right
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _) _)) hpv
      change (encPCState s).length ≤ _
      simp only [encPCState_apply, encPCStateFields, length_encProd, encBits_apply, encBool_apply,
        List.length_singleton, encNatList] at hB1 ⊢
      omega)
  have hbody := bool_and' (encPCState_ok_polyTime hfinal) (decide_eq'
    (binary_mod' (hF.evalBase.comp (hι.prod (hp.prod (encPCState_point_polyTime hfinal)))) hp)
    (binary_mod' (encPCState_value_polyTime hfinal) hp))
  have hlen : ComputableInPolyTime (fun x : Instance I × List Bool =>
      decide (x.1.row.length = F.dim x.1.index ∧ x.1.col.length = F.dim x.1.index)) E encBool :=
    (bool_and' (decide_eq' (length_bits.comp (encInstance_row_polyTime I encI ha)) hm)
      (decide_eq' (length_bits.comp (encInstance_col_polyTime I encI ha)) hm)).of_enc_eq
      fun _ => congrArg encBool (by simp only [Function.comp_apply, Bool.decide_and])
  exact (hlen.ite hbody (const false)).of_enc_eq fun _ => congrArg encBool (by
    simp only [publicCoinVerify, Function.comp_apply])

private lemma coinAt_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p m cw q : γ → ℕ} {pref : γ → List Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcw : ComputableInPolyTime cw encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hpref : ComputableInPolyTime pref encIn encBits) :
    ComputableInPolyTime (fun x => coinAt (p x) (m x) (cw x) (pref x) (q x)) encIn encNat := by
  have hew := elemWidth_pt hp
  have hm1 := hm.unary_add' (const 1)
  have hℓ := hq.unary_div' hm1
  have hk := hq.unary_mod' hm1
  have hsw := ((const 3).unary_mul' hew).unary_add' hcw
  have hlb := (hm.unary_mul' hsw).unary_add'
    (((hm.unary_add' hm).unary_add' (const 1)).unary_mul' hew |>.unary_add' hcw)
  have hd := ite_decide (unary_lt' hk hm) (const 3) ((hm.unary_add' hm).unary_add' (const 1))
  have hoff := ((hℓ.unary_mul' hlb).unary_add' (hk.unary_mul' hsw)).unary_add' (hd.unary_mul' hew)
  exact binary_mod' (bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput hpref hoff) hcw))
    (binary_max' hp (const 1))

private lemma prefixHistory_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p m cw Q : γ → ℕ} {pref : γ → List Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcw : ComputableInPolyTime cw encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn encUnary)
    (hpref : ComputableInPolyTime pref encIn encBits) :
    ComputableInPolyTime (fun x => prefixHistory (p x) (m x) (cw x) (Q x) (pref x))
      encIn (encList (encProd encBits encBits)) := by
  have hcoin := coinAt_pt (hp.comp (fst encIn encUnary)) (hm.comp (fst encIn encUnary))
    (hcw.comp (fst encIn encUnary)) (snd encIn encUnary) (hpref.comp (fst encIn encUnary))
  have he2 : ComputableInPolyTime
      (fun u : γ × ℕ => (encNat (coinAt (p u.1) (m u.1) (cw u.1) (pref u.1) u.2), ([] : List Bool)))
      (encProd encIn encUnary) (encProd encBits encBits) :=
    (hcoin.of_enc_eq (encD := encBits) fun _ => rfl).prod (const [])
  exact flatMapWithInput (range.comp hQ) ((const ([], [])).cons' (he2.cons' (const [])))

private theorem publicCoinProver_bigO_aux {cL Cf Df dp D dim ex ry : ℕ}
    (hDf : Df * (dp + 1) ≤ D) (hRy : ry ≤ cL * ((ex + 1) ^ dp + 1)) :
    Cf * 2 ^ (Df * dim) * (ry + 1) ^ Df ≤
      Cf * (cL + cL + 1) ^ Df * (2 ^ (D * dim) * (ex + 1) ^ D) := by
  have h1 := Nat.one_le_pow dp (ex + 1) (Nat.succ_pos _)
  have hcL := (Nat.mul_one cL) ▸ Nat.mul_le_mul_left cL h1
  have hRx : ry + 1 ≤ (cL + cL + 1) * (ex + 1) ^ dp := by
    rw [mul_add, mul_one] at hRy
    rw [add_mul, add_mul, one_mul]
    linarith [h1, hcL]
  calc Cf * 2 ^ (Df * dim) * (ry + 1) ^ Df
      ≤ Cf * 2 ^ (Df * dim) * ((cL + cL + 1) * (ex + 1) ^ dp) ^ Df :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRx Df)
    _ = Cf * (cL + cL + 1) ^ Df * (2 ^ (Df * dim) * (ex + 1) ^ (dp * Df)) := by
        rw [Nat.mul_pow, ← pow_mul]
        ring
    _ ≤ Cf * (cL + cL + 1) ^ Df * (2 ^ (D * dim) * (ex + 1) ^ D) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
            ((Nat.le_mul_of_pos_right Df (Nat.succ_pos dp)).trans hDf)))
          (Nat.pow_le_pow_right (Nat.succ_pos _)
            (Nat.mul_comm dp Df ▸ (Nat.mul_le_mul_left Df (Nat.le_succ dp)).trans hDf)))

/-- `publicCoinProver F` runs in `2 ^ O(F.dim a.index) * poly(|enc (a, j, pref)|)` per-move
native time and space (with binary-encoded move index `j`). -/
theorem exists_computableInO_publicCoinProver (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun x : (Instance I × ℕ) × List Bool => publicCoinProver F x.1.1 x.1.2 x.2)
      (encProd (encProd (encInstance I encI) encNat) encBits) encBits
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D)
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D) := by
  let X := (Instance I × ℕ) × List Bool
  let E := encProd (encProd (encInstance I encI) encNat) encBits
  let R := encReplyInput (encInstance I encI)
  have ha : ComputableInPolyTime (fun x : X => x.1.1) E (encInstance I encI) := by polytime
  have hj : ComputableInPolyTime (fun x : X => x.1.2) E encNat := by polytime
  have hpr : ComputableInPolyTime (fun x : X => x.2) E encBits := by polytime
  have hp := (modulus_polyTime F hF).comp ha
  have hι := encInstance_index_polyTime I encI ha
  have htot := (hF.steps.comp hι).unary_mul' ((hF.dim.comp hι).unary_add' (const 1))
  have hcw := coinBits_pt hp (unary_to_binary.comp htot)
  have hq := binary_div' hj (const 2)
  have hQ := binary_min_unary' htot hq |>.of_enc_eq fun x => congrArg encUnary (Nat.min_comm _ _)
  let prep : X → Instance I × (History × List Bool) := fun x =>
    (x.1.1, prefixHistory (modulus F x.1.1.index) (F.dim x.1.1.index)
      (coinBits (modulus F x.1.1.index) (F.steps x.1.1.index * (F.dim x.1.1.index + 1)))
      (min (x.1.2 / 2) (F.steps x.1.1.index * (F.dim x.1.1.index + 1))) x.2, [])
  obtain ⟨dp, hprepO⟩ := (ha.prod ((prefixHistory_pt hp (hF.dim.comp hι) hcw hQ hpr).prod
    (const [] : ComputableInPolyTime _ E encBits))).exists_computableInO_pow
  obtain ⟨cL, hL⟩ := hprepO.length_le
  obtain ⟨Cf, Df, hfO⟩ := exists_computableInO_honestReply F hF
  obtain ⟨dc, hcondO⟩ := (bool_and' (decide_eq' (binary_mod' hj (const 2)) (const 1))
    (binary_lt' hq (unary_to_binary.comp htot))).exists_computableInO_pow
  let D := max (max dp dc) (Df * (dp + 1) + 1)
  let G (x : X) := 2 ^ (D * F.dim x.1.1.index) * ((E x).length + 1) ^ D
  have hpoly {e} (he : e ≤ D) (x : X) : ((E x).length + 1) ^ e ≤ G x :=
    ((Nat.pow_le_pow_right (Nat.succ_pos _) he).trans_eq (one_mul _).symm).trans
      (Nat.mul_le_mul_right _ Nat.one_le_two_pow)
  have hDf : Df * (dp + 1) ≤ D := (Nat.le_succ _).trans (le_max_right _ _)
  have hcallB := (BigOLe.of_le fun x => (Nat.add_le_add ((one_mul (G x)).symm ▸
      hpoly (e := dp) (by omega) x) (publicCoinProver_bigO_aux hDf (hL x))).trans_eq
    (add_mul 1 (Cf * (cL + cL + 1) ^ Df) (G x)).symm).trans
    ((BigOLe.refl G).const_mul (1 + Cf * (cL + cL + 1) ^ Df))
  have hite := ComputableInOWithOutput.ite hcondO ((hfO.comp hprepO).weaken hcallB hcallB)
    (ComputableInOWithOutput.const (encIn := E) (encMid := encBits) [])
  have hite_le (b : Bool) (x : X) :
      ((E x).length + 1) ^ dc + (if b = true then G x else (E x).length) ≤ 2 * G x := by
    cases b
    · exact (Nat.add_le_add (hpoly (e := dc) (by omega) x) ((Nat.le_succ _).trans
        ((pow_one _).symm.trans_le (hpoly (e := 1) (by omega) x)))).trans_eq (two_mul (G x)).symm
    · exact (Nat.add_le_add (hpoly (e := dc) (by omega) x) le_rfl).trans_eq (two_mul (G x)).symm
  have hdom (b : X → Bool) := (BigOLe.of_le fun x => hite_le (b x) x).trans
    ((BigOLe.refl G).const_mul 2)
  exact ⟨D, (hite.weaken (hdom _) (hdom _)).of_enc_eq fun x => congrArg encBits
    (by simp only [publicCoinProver, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq])⟩

end PublicCoinRuntime

/-! ### Exact soundness (`≤ 1 / 4`) and perfect completeness (`1`) -/

section PublicCoinSoundComplete

variable {I : Type}

private theorem scRound_ofFn {p cw : ℕ} (hp : 0 < p) (ws : WordState)
    (y : Fin (3 * elemWidth p) → Bool) (r : Fin cw → Bool) (tail : List Bool) :
    scRound p cw ⟨ws, List.ofFn y ++ (List.ofFn r ++ tail)⟩ =
      ⟨ws.advance p (decodeResidues p 2 (List.ofFn y)) (binaryValue (List.ofFn r) % p),
        tail⟩ := by
  simp only [scRound, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    max_eq_left (Nat.succ_le_of_lt hp)]

private theorem lineRound_ofFn {p m cw : ℕ} (hp : 0 < p) (pt : List ℕ) (ws : WordState)
    (y : Fin ((m + m + 1) * elemWidth p) → Bool) (r : Fin cw → Bool) (tail : List Bool) :
    lineRound p m cw pt ⟨ws, List.ofFn y ++ (List.ofFn r ++ tail)⟩ =
      ⟨lineMod p (m + m) (pt.take m ++ ws.challenges)
          (ws.challenges ++ (pt.drop m).take m) (binaryValue (List.ofFn r) % p),
        evalCoeffListMod p (binaryValue (List.ofFn r) % p) (decodeResidues p (m + m) (List.ofFn y)),
        ws.ok && decide (evalCoeffListMod p 0 (decodeResidues p (m + m) (List.ofFn y)) *
          evalCoeffListMod p 1 (decodeResidues p (m + m) (List.ofFn y)) % p = ws.claim % p),
        tail⟩ := by
  simp only [lineRound, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    max_eq_left (Nat.succ_le_of_lt hp)]

private theorem card_mod_mem_div_le {p cw : ℕ} (hp : 0 < p) (S : Finset (ZMod p)) :
    ((Finset.univ.filter fun r : Fin cw → Bool =>
        ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S).card : ℚ) / (2 : ℚ) ^ cw ≤
      (S.card : ℚ) / p + (p : ℚ) / 2 ^ cw := by
  have : NeZero p := ⟨hp.ne'⟩
  let e : (Fin cw → Bool) ≃ Fin (2 ^ cw) :=
    (Equiv.arrowCongr ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ (Equiv.refl Bool)).trans
      (BitString.equivFin cw)
  have he (r : Fin cw → Bool) : (e r : ℕ) = binaryValue (List.ofFn r) := by
    have hlist : (List.ofFn fun i : Fin cw => r (Fin.rev i)).reverse = List.ofFn r :=
      List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.length_reverse, List.length_ofFn] at hi
        simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
        refine congrArg r (Fin.ext ?_)
        simp only [Fin.val_rev]
        omega
    have hrev : (e r : ℕ) = binaryValue (List.ofFn fun i : Fin cw => r (Fin.rev i)).reverse :=
      (binaryValue_reverse_ofFn (fun i => r (Fin.rev i))).symm
    rwa [hlist] at hrev
  have hpt (z : ZMod p) :
      ((Finset.univ.filter fun r : Fin cw → Bool =>
          ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) = z).card : ℚ) ≤
        (2 : ℚ) ^ cw / p + 1 := by
    have hc : (Finset.univ.filter fun r : Fin cw → Bool =>
          ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) = z).card =
        Nat.count (· ≡ z.val [MOD p]) (2 ^ cw) := by
      rw [Nat.count_eq_card_filter_range]
      refine Finset.card_bij (fun r _ => (e r : ℕ)) (fun r hr => ?_)
        (fun _ _ _ _ h => e.injective (Fin.ext h)) fun k hk => ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
        exact ⟨(e r).isLt, (Nat.mod_modEq _ p).symm.trans
          (by rwa [he r, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val])⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨e.symm ⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [← he, Equiv.apply_symm_apply, Fin.val_mk, ← ZMod.natCast_zmod_val z,
          ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_modEq k p).trans hk.2
    have hle : Nat.count (· ≡ z.val [MOD p]) (2 ^ cw) ≤ 2 ^ cw / p + 1 := by
      rw [Nat.count_modEq_card (b := 2 ^ cw) hp z.val]
      split_ifs <;> omega
    have hdiv : ((2 ^ cw / p : ℕ) : ℚ) ≤ (2 : ℚ) ^ cw / p :=
      (le_div_iff₀ (by exact_mod_cast hp)).mpr (by exact_mod_cast Nat.div_mul_le_self (2 ^ cw) p)
    linarith [hc ▸ (by exact_mod_cast hle :
      ((Nat.count (· ≡ z.val [MOD p]) (2 ^ cw) : ℕ) : ℚ) ≤ ((2 ^ cw / p : ℕ) : ℚ) + 1)]
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ cw := by positivity
  rw [div_le_iff₀ hpos2]
  calc ((Finset.univ.filter fun r : Fin cw → Bool =>
          ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S).card : ℚ)
      ≤ ((S.biUnion fun z => Finset.univ.filter fun r : Fin cw → Bool =>
          ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) = z).card : ℚ) :=
        Nat.cast_le.mpr (Finset.card_le_card fun r hr => Finset.mem_biUnion.mpr
          ⟨_, (Finset.mem_filter.mp hr).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    _ ≤ ∑ z ∈ S, ((Finset.univ.filter fun r : Fin cw → Bool =>
          ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) = z).card : ℚ) :=
        (Nat.cast_le.mpr Finset.card_biUnion_le).trans_eq (Nat.cast_sum _ _)
    _ ≤ ∑ _ ∈ S, ((2 : ℚ) ^ cw / p + 1) := Finset.sum_le_sum fun z _ => hpt z
    _ = (S.card : ℚ) / p * (2 : ℚ) ^ cw + S.card := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_add, mul_one, mul_div_assoc',
          div_mul_eq_mul_div]
    _ ≤ ((S.card : ℚ) / p + (p : ℚ) / (2 : ℚ) ^ cw) * (2 : ℚ) ^ cw := by
        rw [add_mul, div_mul_cancel₀ _ hpos2.ne']
        exact add_le_add le_rfl
          (by exact_mod_cast (S.card_le_univ).trans_eq (ZMod.card p) : (S.card : ℚ) ≤ p)

private theorem fairCoin_round_bad_le {p cw d : ℕ} [hp : Fact p.Prime] (rest : GameShape)
    (hHon : Polynomial (ZMod p)) (hHon_deg : hHon.natDegree ≤ d)
    (F : List Bool → ℚ)
    (step : (Fin ((d + 1) * elemWidth p) → Bool) → (Fin cw → Bool) → List Bool → ℚ)
    (hF : ∀ y r s, F (List.ofFn y ++ (List.ofFn r ++ s)) = step y r s)
    {B : ℚ} (hB : 0 ≤ B) (h1 : ∀ y r s, step y r s ≤ 1)
    (hcase : ∀ y : Fin ((d + 1) * elemWidth p) → Bool,
      (decodePoly p d (List.ofFn y) ≠ hHon ∧
        ∀ r : Fin cw → Bool,
          ((decodePoly p d (List.ofFn y)).eval ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ≠
            hHon.eval ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) →
            evalRat true rest (step y r) ≤ B)) ∨
      (∀ r : Fin cw → Bool, evalRat true rest (step y r) ≤ 0)) :
    evalRat true ([(.prover, (d + 1) * elemWidth p), (.verifier, cw)] ++ rest) F ≤
      B + ((d : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
  simp only [List.cons_append, List.nil_append, evalRat_prover_true]
  refine Finset.sup'_le _ _ fun y _ => ?_
  rw [evalRat_verifier]
  have hrew : (∑ r : Fin cw → Bool,
      evalRat true rest fun s => F (List.ofFn y ++ (List.ofFn r ++ s))) =
      ∑ r : Fin cw → Bool, evalRat true rest (step y r) :=
    Finset.sum_congr rfl fun r _ => congrArg (evalRat true rest) (funext fun s => hF y r s)
  rw [hrew]
  rcases hcase y with ⟨hne, hgood⟩ | hzero
  · let g := decodePoly p d (List.ofFn y)
    let S := (g - hHon).roots.toFinset
    let bad := Finset.univ.filter fun r : Fin cw → Bool =>
      ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S
    have hS : (S.card : ℚ) ≤ d := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (g - hHon)).trans
        ((Polynomial.natDegree_sub_le g hHon).trans
          (max_le (natDegree_decodePoly_le d _) hHon_deg)))
    have hbad_s : (∑ r ∈ bad, evalRat true rest (step y r)) ≤ (bad.card : ℚ) :=
      (Finset.sum_le_sum fun r _ => evalRat_le_one _ _ (h1 y r)).trans (by simp [bad])
    have hgood_s : (∑ r ∈ Finset.univ.filter (fun r : Fin cw → Bool =>
        ¬ ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S),
        evalRat true rest (step y r)) ≤ (2 : ℚ) ^ cw * B := by
      refine (Finset.sum_le_sum fun r hr => hgood r fun hev => ?_).trans ?_
      · exact (Finset.mem_filter.mp hr).2 (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr (by
            rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
            exact hev)))
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)) hB
    have hsum_le : ∑ r : Fin cw → Bool, evalRat true rest (step y r) ≤
        (bad.card : ℚ) + (2 : ℚ) ^ cw * B := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin cw → Bool => ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S)
        (fun r => evalRat true rest (step y r))]
      exact add_le_add hbad_s hgood_s
    calc (∑ r : Fin cw → Bool, evalRat true rest (step y r)) / (2 : ℚ) ^ cw
        ≤ ((bad.card : ℚ) + (2 : ℚ) ^ cw * B) / (2 : ℚ) ^ cw :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ ≤ B + ((S.card : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
          rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
          linarith [card_mod_mem_div_le (cw := cw) hp.out.pos S]
      _ ≤ B + ((d : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
          gcongr
  · exact (div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun r _ => hzero r)
      (by positivity)).trans (by positivity)

private theorem runSC_ok_false (p cw k : ℕ) (ws : WordState) (rem : List Bool)
    (hok : ws.ok = false) : (runSC p cw k ⟨ws, rem⟩).ws.ok = false := by
  induction k generalizing ws rem with
  | zero => exact hok
  | succ k ih => exact ih _ _ (by simp [WordState.advance, hok])

private theorem evalRat_padShape (r : ℕ) (f : List Bool → ℚ) :
    evalRat true (padShape r) f = f [] := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simpa only [padShape, List.nil_append] using
      (evalRat_insert_zero true [] ((.verifier, 0) :: padShape r) .prover f).trans
        ((evalRat_insert_zero true [] (padShape r) .verifier f).trans (ih f))

private theorem evalRat_runSC_bad {p m cw : ℕ} [hp : Fact p.Prime]
    (P : MvPolynomial (Fin m) (ZMod p)) (hP : ∀ j, P.degreeOf j ≤ 2)
    (k i : ℕ) (hik : i + k = m) (ws : WordState) (hlen : ws.challenges.length = i)
    (hbad : ws.ok = false ∨
      Sumcheck.partialSum P (vecOfList p i ws.challenges) ≠ (ws.claim : ZMod p))
    (cont : SCState → ℚ) {B : ℚ} (hB : 0 ≤ B)
    (h0 : ∀ s, s.ws.ok = false → cont s = 0) (h1 : ∀ s, cont s ≤ 1)
    (hcont : ∀ s, s.ws.challenges.length = m →
      (s.ws.ok = false ∨ Sumcheck.partialSum P (vecOfList p m s.ws.challenges) ≠
        (s.ws.claim : ZMod p)) → cont s ≤ B) :
    evalRat true (scShape p cw k) (fun s => cont (runSC p cw k ⟨ws, s⟩)) ≤
      B + (k : ℚ) * ((2 : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
  induction k generalizing i ws with
  | zero =>
    subst hik
    simpa only [scShape, evalRat_nil, Nat.cast_zero, zero_mul, add_zero, runSC] using
      hcont ⟨ws, []⟩ hlen hbad
  | succ k ih =>
    let h := Sumcheck.roundPoly P (vecOfList p i ws.challenges)
    have hh : h.natDegree ≤ 2 := Sumcheck.natDegree_roundPoly_le 2 P hP (by omega) _
    have hstep := fairCoin_round_bad_le (p := p) (cw := cw) (d := 2) (scShape p cw k) h hh
      (fun s => cont (runSC p cw (k + 1) ⟨ws, s⟩))
      (fun y r s => cont (runSC p cw k ⟨ws.advance p (decodeResidues p 2 (List.ofFn y))
        (binaryValue (List.ofFn r) % p), s⟩))
      (fun y r s => by rw [runSC, scRound_ofFn hp.out.pos])
      (by positivity : 0 ≤ B + (k : ℚ) * ((2 : ℚ) / p + (p : ℚ) / 2 ^ cw))
      (fun _ _ _ => h1 _) fun y => by
        let g := decodePoly p 2 (List.ofFn y)
        by_cases hok : ws.ok = true ∧ g.eval 0 + g.eval 1 = (ws.claim : ZMod p)
        · left
          have hps := hbad.resolve_left (by simp [hok.1])
          refine ⟨fun heq => hps ((Sumcheck.roundPoly_eval_zero_add_one P (by omega) _).symm.trans
            (by
              change h.eval 0 + h.eval 1 = _
              rw [← heq]
              exact hok.2)), fun r hne_r => ?_⟩
          refine ih (i + 1) (by omega) _ (by simp [WordState.advance, hlen]) (Or.inr fun heq => ?_)
          simp only [WordState.advance, vecOfList_append_singleton hlen] at heq
          rw [Sumcheck.eval_roundPoly_eq P (vecOfList p i ws.challenges),
            eval_decodePoly (p := p) 2 (List.ofFn y)] at hne_r
          exact hne_r heq.symm
        · right
          intro r
          have hall : (ws.advance p (decodeResidues p 2 (List.ofFn y))
              (binaryValue (List.ofFn r) % p)).ok = false := Bool.eq_false_iff.mpr fun ht => by
            simp only [WordState.advance, Bool.and_eq_true, decide_eq_true_eq] at ht
            have hcast := (ZMod.natCast_eq_natCast_iff' ..).mpr ht.2
            rw [Nat.cast_add, ← eval_decodePoly (p := p) 2 _ 0,
              ← eval_decodePoly (p := p) 2 _ 1, Nat.cast_zero, Nat.cast_one] at hcast
            exact hok ⟨ht.1, hcast⟩
          exact (evalRat_mono true _ (f' := fun _ => 0) fun s =>
            (h0 _ (runSC_ok_false _ _ _ _ _ hall)).le).trans (evalRat_const _ _ 0).le
    rw [show scShape p cw (k + 1) =
        [(.prover, 3 * elemWidth p), (.verifier, cw)] ++ scShape p cw k from rfl]
    refine hstep.trans_eq ?_
    push_cast
    ring

private theorem runSC_append (p cw : ℕ) :
    ∀ k (ws : WordState) (s rest : List Bool), s.length = k * (3 * elemWidth p + cw) →
      runSC p cw k ⟨ws, s ++ rest⟩ = ⟨(runSC p cw k ⟨ws, s⟩).ws, rest⟩
  | 0, ws, s, rest, hs => by
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by simpa using hs)
    subst hnil
    rfl
  | k + 1, ws, s, rest, hs => by
    set w := 3 * elemWidth p + cw
    have hsw : w ≤ s.length := by
      rw [hs, Nat.succ_mul]
      exact Nat.le_add_left w (k * w)
    have hle1 : 3 * elemWidth p ≤ s.length := (Nat.le_add_right _ cw).trans hsw
    have hle2 : cw ≤ (s.drop (3 * elemWidth p)).length := by
      rw [List.length_drop]
      omega
    have hstep : scRound p cw ⟨ws, s ++ rest⟩ =
        ⟨(scRound p cw ⟨ws, s⟩).ws, (s.drop w) ++ rest⟩ := by
      simp only [scRound, w, List.take_append_of_le_length hle1,
        List.drop_append_of_le_length hle1, List.take_append_of_le_length hle2,
        List.drop_append_of_le_length hle2, List.drop_drop]
    have hlen' : (s.drop w).length = k * w := by
      rw [List.length_drop, hs, Nat.succ_mul]
      omega
    have hstep0 : scRound p cw ⟨ws, s⟩ = ⟨(scRound p cw ⟨ws, s⟩).ws, s.drop w⟩ := by
      simp only [scRound, w, List.drop_drop]
    rw [runSC, hstep, runSC_append p cw k _ _ rest hlen', runSC, ← hstep0]

private theorem transcriptLength_scShape (p cw : ℕ) :
    ∀ k, transcriptLength (scShape p cw k) = k * (3 * elemWidth p + cw)
  | 0 => by simp [scShape, transcriptLength]
  | k + 1 => by
    have ih := transcriptLength_scShape p cw k
    simp only [scShape, transcriptLength, List.map_cons, List.sum_cons, Nat.succ_mul]
    simp only [transcriptLength] at ih
    linarith

private theorem runLevels_ok_false (p m cw : ℕ) :
    ∀ k (st : PCState), st.ok = false → (runLevels p m cw k st).ok = false
  | 0, _, h => h
  | k + 1, st, h => runLevels_ok_false p m cw k _ (by
      simp only [levelRound, foldl_scRound_eq_runSC, lineRound,
        runSC_ok_false p cw m ⟨[], st.value, st.ok⟩ st.rem h, Bool.false_and])

private theorem evalRat_lineRound_bad {p m cw : ℕ} [hp : Fact p.Prime]
    (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (pt : List ℕ) (hpt : pt.length = m + m) (ws : WordState) (hws : ws.challenges.length = m)
    (hbad : ws.ok = false ∨ Sumcheck.partialSum (summandAt N (vecOfList p (m + m) pt))
      (vecOfList p m ws.challenges) ≠ (ws.claim : ZMod p))
    (rest : GameShape) (f : PCState → ℚ) {B : ℚ} (hB : 0 ≤ B)
    (h0 : ∀ st, st.ok = false → f st = 0) (h1 : ∀ st, f st ≤ 1)
    (hcont : ∀ (pt' : List ℕ) (val' : ℕ) (ok' : Bool), pt'.length = m + m →
      (ok' = false ∨ MvPolynomial.eval (vecOfList p (m + m) pt')
        (multilinearExtension (table N)) ≠ (val' : ZMod p)) →
      evalRat true rest (fun s => f ⟨pt', val', ok', s⟩) ≤ B) :
    evalRat true ([(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)] ++ rest)
        (fun s => f (lineRound p m cw pt ⟨ws, s⟩)) ≤
      B + ((m + m : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
  let xEnd : LevelEnd (ZMod p) m :=
    ⟨vecOfList p (m + m) pt, ⟨vecOfList p m ws.challenges, (ws.claim : ZMod p)⟩⟩
  let qHon := restrictLine xEnd.left xEnd.right (table N)
  have hl : xEnd.left = vecOfList p (m + m) (pt.take m ++ ws.challenges) := by
    rw [vecOfList_append (by simp [hpt]), vecOfList_take_castAdd]
  have hr : xEnd.right = vecOfList p (m + m) (ws.challenges ++ (pt.drop m).take m) := by
    rw [vecOfList_append hws, vecOfList_drop_natAdd]
  have hstep := fairCoin_round_bad_le (p := p) (cw := cw) (d := m + m) rest qHon
    (natDegree_restrictLine_le _ _ _) (fun s => f (lineRound p m cw pt ⟨ws, s⟩))
    (fun y r s => f ⟨lineMod p (m + m) (pt.take m ++ ws.challenges)
        (ws.challenges ++ (pt.drop m).take m) (binaryValue (List.ofFn r) % p),
      evalCoeffListMod p (binaryValue (List.ofFn r) % p) (decodeResidues p (m + m) (List.ofFn y)),
      ws.ok && decide (evalCoeffListMod p 0 (decodeResidues p (m + m) (List.ofFn y)) *
        evalCoeffListMod p 1 (decodeResidues p (m + m) (List.ofFn y)) % p = ws.claim % p), s⟩)
    (fun y r s => by rw [lineRound_ofFn hp.out.pos]) hB (fun _ _ _ => h1 _) fun y => by
      let q := decodePoly p (m + m) (List.ofFn y)
      by_cases hok : ws.ok = true ∧ q.eval 0 * q.eval 1 = (ws.claim : ZMod p)
      · left
        have hne : q ≠ qHon := fun heq => hbad.resolve_left (by simp [hok.1])
          ((mem_endLang N xEnd).mpr ((eval_restrictLine_mul N xEnd).symm.trans (by
            change qHon.eval 0 * qHon.eval 1 = _
            rw [← heq]
            exact hok.2))).choose_spec
        refine ⟨hne, fun r hne_r => hcont _ _ _ (length_lineMod ..) (Or.inr fun heq => hne_r ?_)⟩
        rw [vecOfList_lineMod, ← hl, ← hr, ← eval_restrictLine] at heq
        exact (eval_decodePoly (p := p) (m + m) _ _).trans heq.symm
      · right
        intro r
        have hall : (ws.ok && decide (evalCoeffListMod p 0
            (decodeResidues p (m + m) (List.ofFn y)) *
            evalCoeffListMod p 1 (decodeResidues p (m + m) (List.ofFn y)) % p = ws.claim % p)) =
            false := Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          refine hok ⟨h.1, ?_⟩
          have hcast := (ZMod.natCast_eq_natCast_iff' ..).mpr h.2
          rwa [Nat.cast_mul, ← eval_decodePoly (p := p) (m + m) _ 0,
            ← eval_decodePoly (p := p) (m + m) _ 1, Nat.cast_zero, Nat.cast_one] at hcast
        rw [hall]
        exact (evalRat_mono true _ (f' := fun _ => 0) fun s => (h0 _ rfl).le).trans
          (evalRat_const _ _ 0).le
  simpa only [Nat.cast_add] using hstep

private theorem partialSum_zero_summandAt {p m : ℕ} [Fact p.Prime]
    (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (pt : List ℕ) :
    Sumcheck.partialSum (summandAt N (vecOfList p (m + m) pt)) (vecOfList p 0 []) =
      eval (vecOfList p (m + m) pt) (multilinearExtension (table (N * N))) := by
  simp only [Subsingleton.elim (vecOfList p 0 []) Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
    summandAt, sum_eval_summand, Fin.append_castAdd_natAdd, Function.comp_def]

private theorem evalRat_runLevels_bad_step {p m cw : ℕ} [hp : Fact p.Prime]
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (evalFinal : List ℕ → ℕ)
    (t : ℕ)
    (ih : ∀ (pt : List ℕ), pt.length = m + m → ∀ (val : ℕ) (ok : Bool),
      (ok = false ∨ eval (vecOfList p (m + m) pt)
        (multilinearExtension (table (M ^ 2 ^ t))) ≠ (val : ZMod p)) →
      evalRat true (protocolShape p m cw t) (fun s =>
          let final := runLevels p m cw t ⟨pt, val, ok, s⟩
          ((final.ok && decide (evalFinal final.point % p = final.value % p)).toNat : ℚ)) ≤
        (t : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw)))
    (pt : List ℕ) (hpt : pt.length = m + m) (val : ℕ) (ok : Bool)
    (hbad : ok = false ∨ eval (vecOfList p (m + m) pt)
      (multilinearExtension (table (M ^ 2 ^ (t + 1)))) ≠ (val : ZMod p)) :
    evalRat true (protocolShape p m cw (t + 1)) (fun s =>
        let final := runLevels p m cw (t + 1) ⟨pt, val, ok, s⟩
        ((final.ok && decide (evalFinal final.point % p = final.value % p)).toNat : ℚ)) ≤
      ((t + 1 : ℕ) : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw)) := by
  let N := M ^ 2 ^ t
  have hsq : M ^ 2 ^ (t + 1) = N * N := by rw [pow_succ, pow_mul, sq]
  let Bline : ℚ := (t : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw))
  let f (st : PCState) : ℚ :=
    let final := runLevels p m cw t st
    ((final.ok && decide (evalFinal final.point % p = final.value % p)).toNat : ℚ)
  let fsc (sc : SCState) : ℚ :=
    evalRat true ([(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)] ++
      protocolShape p m cw t) fun r => f (lineRound p m cw pt ⟨sc.ws, r⟩)
  have hsc_bad : ok = false ∨ Sumcheck.partialSum (summandAt N (vecOfList p (m + m) pt))
      (vecOfList p 0 []) ≠ (val : ZMod p) := hbad.imp_right fun hne heq =>
    hne (by simpa only [hsq, partialSum_zero_summandAt] using heq)
  have hto (b : Bool) : (b.toNat : ℚ) ≤ 1 := Bool.rec (by norm_num) (by norm_num) b
  have hzero (st : PCState) (hst : st.ok = false) : f st = 0 := by
    dsimp only [f]
    rw [runLevels_ok_false p m cw t st hst]
    simp
  have hsc_bnd : evalRat true (scShape p cw m)
        (fun s => fsc (runSC p cw m ⟨⟨[], val, ok⟩, s⟩)) ≤
      Bline + ((m + m : ℚ) / p + (p : ℚ) / 2 ^ cw) +
        (m : ℚ) * ((2 : ℚ) / p + (p : ℚ) / 2 ^ cw) :=
    evalRat_runSC_bad (summandAt N (vecOfList p (m + m) pt)) (degreeOf_summand_le _ _ _)
      m 0 (zero_add m) ⟨[], val, ok⟩ rfl hsc_bad fsc
      (B := Bline + ((m + m : ℚ) / p + (p : ℚ) / 2 ^ cw)) (by
        dsimp only [Bline]
        positivity)
      (fun sc hokf => le_antisymm
        ((evalRat_mono true _ (f' := fun _ => 0) fun _ =>
          (hzero _ (by simp only [lineRound, hokf, Bool.false_and])).le).trans
            (evalRat_const _ _ 0).le)
        (evalRat_nonneg true _ fun _ => by
          dsimp only [f]
          exact Nat.cast_nonneg _))
      (fun _ => evalRat_le_one _ _ fun _ => hto _)
      (fun sc hsclen hscb => evalRat_lineRound_bad N pt hpt sc.ws hsclen hscb
        (protocolShape p m cw t) f (B := Bline) (by
          dsimp only [Bline]
          positivity) hzero (fun _ => hto _) fun pt' val' ok' hpt' => ih pt' hpt' val' ok')
  rw [protocolShape, levelShape, List.append_assoc, evalRat_append]
  refine ((evalRat_mono_of_length true _ fun s hs => ?_).trans hsc_bnd).trans_eq (by
    dsimp only [Bline]
    push_cast
    ring)
  rw [transcriptLength_scShape] at hs
  refine le_of_eq (congrArg (evalRat true _) (funext fun rest => ?_))
  dsimp only [f]
  rw [runLevels.eq_2, levelRound, foldl_scRound_eq_runSC, runSC_append p cw m _ s rest hs]

private theorem evalRat_runLevels_bad {p m cw : ℕ} [hp : Fact p.Prime]
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (evalFinal : List ℕ → ℕ)
    (hfin : ∀ u, (evalFinal u : ZMod p) =
      eval (vecOfList p (m + m) u) (multilinearExtension (table M))) :
    ∀ (t : ℕ) (pt : List ℕ), pt.length = m + m → ∀ (val : ℕ) (ok : Bool),
      (ok = false ∨ eval (vecOfList p (m + m) pt)
        (multilinearExtension (table (M ^ 2 ^ t))) ≠ (val : ZMod p)) →
      evalRat true (protocolShape p m cw t) (fun s =>
          let final := runLevels p m cw t ⟨pt, val, ok, s⟩
          ((final.ok && decide (evalFinal final.point % p = final.value % p)).toNat : ℚ)) ≤
        (t : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw))
  | 0, pt, _, val, ok, hbad => by
    rw [protocolShape, evalRat_nil, Nat.cast_zero, zero_mul]
    change ((ok && decide (evalFinal pt % p = val % p)).toNat : ℚ) ≤ 0
    rcases hbad with rfl | hne
    · simp
    · simp only [pow_zero, pow_one] at hne
      have hf : decide (evalFinal pt % p = val % p) = false := decide_eq_false fun h =>
        hne ((hfin pt).symm.trans ((ZMod.natCast_eq_natCast_iff' ..).mpr h))
      simp only [hf, Bool.and_false, Bool.toNat_false, Nat.cast_zero, le_rfl]
  | t + 1, pt, hpt, val, ok, hbad =>
    evalRat_runLevels_bad_step M evalFinal t
      (evalRat_runLevels_bad (cw := cw) M evalFinal hfin t) pt hpt val ok hbad

/-- `publicCoinVerify F` has soundness error at most `1 / 4` on false claims against every
unbounded prover strategy (`evalNat ≤ 2 ^ verifierBits / 4`). -/
theorem publicCoinVerify_sound (F : Family I) (a : Instance I) {K : ℕ}
    (hK : F.steps a.index * (F.dim a.index + 1) ≤ K)
    (hrow : ∀ u, ∑ v, F.matrix a.index u v ≤ 1) (ha : ¬ a.Holds F) :
    4 * evalNat (publicCoinShape (F.dim a.index) (F.steps a.index) K)
        (fun tr => (publicCoinVerify F a tr).toNat) ≤
      2 ^ verifierBits (publicCoinShape (F.dim a.index) (F.steps a.index) K) := by
  set m := F.dim a.index
  set t := F.steps a.index
  set p := modulus F a.index
  set cw := coinBits p (t * (m + 1))
  have hrat : evalRat true (publicCoinShape m t K)
      (fun tr => ((publicCoinVerify F a tr).toNat : ℚ)) ≤ 1 / 4 := by
    by_cases hlen : a.row.length = m ∧ a.col.length = m
    · obtain ⟨hprime, hgt⟩ := modulus_spec F a.index
      have : Fact p.Prime := ⟨hprime⟩
      have hbad : eval (vecOfList p (m + m) ((a.row ++ a.col).map Bool.toNat))
          (multilinearExtension (table (baseMod F a.index p ^ 2 ^ t))) ≠ ((1 : ℕ) : ZMod p) := by
        rw [vecOfList_startState p a hlen.1 hlen.2, eval_multilinearExtension, table_append,
          baseMod_pow_apply, Nat.cast_one,
          Instance.pow_entry_eq_zero_of_not_holds hrow ha hlen.1 hlen.2, Nat.cast_zero]
        exact zero_ne_one
      have hev : evalRat true (publicCoinShape m t K)
            (fun tr => ((publicCoinVerify F a tr).toNat : ℚ)) =
          evalRat true (protocolShape p m cw t) (fun s =>
            let final := runLevels p m cw t ⟨(a.row ++ a.col).map Bool.toNat, 1, true, s⟩
            ((final.ok && decide (F.evalBase a.index p final.point % p =
              final.value % p)).toNat : ℚ)) := by
        rw [publicCoinShape_eq m t K hK]
        refine (evalRat_insert_zero true [] (protocolShape p m cw t ++ padShape (K - t * (m + 1)))
          .verifier _).trans ?_
        simp only [List.nil_append, evalRat_append, evalRat_padShape, List.append_nil]
        exact congrArg (evalRat true _) (funext fun s => by
          simp [publicCoinVerify, m, t, p, cw, hlen.1, hlen.2, foldl_levelRound_eq_runLevels])
      rw [hev]
      refine (evalRat_runLevels_bad (baseMod F a.index p) (F.evalBase a.index p)
        (fun u => F.evalBase_spec a.index p hprime u) t _
        (by simp only [List.length_map, List.length_append, hlen.1, hlen.2, m]) 1 true
        (Or.inr hbad)).trans ?_
      have hpQ : (0 : ℚ) < p := by exact_mod_cast hprime.pos
      have hgtQ : (16 * (m : ℚ) * (t : ℚ) + 4) < p := by exact_mod_cast hgt
      have hcw_le : (t * (m + 1) : ℚ) * ((p : ℚ) / 2 ^ cw) ≤ 1 / p := by
        have hN : (t * (m + 1) : ℚ) * (p : ℚ) ^ 2 ≤ (2 : ℚ) ^ cw := by
          exact_mod_cast coinBits_spec p (t * (m + 1))
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hpQ]
        nlinarith
      calc (t : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw))
          = (4 * m * t : ℚ) / p + (t * (m + 1) : ℚ) * ((p : ℚ) / 2 ^ cw) := by
            push_cast
            ring
        _ ≤ (4 * m * t + 1 : ℚ) / p := by linarith [add_div (4 * m * t : ℚ) 1 p]
        _ ≤ 1 / 4 := (div_le_div_iff₀ hpQ (by norm_num)).mpr (by nlinarith)
    · dsimp only [m] at hlen
      rw [show (fun tr => ((publicCoinVerify F a tr).toNat : ℚ)) = fun _ => 0 from
        funext fun tr => by simp [publicCoinVerify, hlen], evalRat_const]
      norm_num
  rw [← @Nat.cast_le ℚ]
  push_cast
  rw [evalNat_eq_two_pow_mul_evalRat]
  nlinarith [(by positivity : (0 : ℚ) < (2 : ℚ) ^ verifierBits (publicCoinShape m t K))]

private theorem evalNatWithProver_append (P : ℕ → List Bool → List Bool)
    (g h : GameShape) (j : ℕ) (pref : List Bool) (f : List Bool → ℕ) :
    evalNatWithProver P (g ++ h) j pref f =
      evalNatWithProver P g j pref fun s =>
        evalNatWithProver P h (j + g.length) (pref ++ s) fun t => f (s ++ t) := by
  induction g generalizing j pref f with
  | nil => simp [evalNatWithProver, evalWithProver]
  | cons x g ih =>
    obtain ⟨_ | _, n⟩ := x
    · simp only [List.cons_append, evalNatWithProver, evalWithProver, List.length_cons]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h' := ih (j + 1) (pref ++ List.ofFn r) fun t => f (List.ofFn r ++ t)
      rw [show j + 1 + g.length = j + (g.length + 1) by omega] at h'
      simpa only [evalNatWithProver, List.append_assoc] using h'
    · simp only [List.cons_append, evalNatWithProver, evalWithProver, List.length_cons]
      have h' := ih (j + 1) (pref ++ List.ofFn (ofList n (P j pref)))
        fun t => f (List.ofFn (ofList n (P j pref)) ++ t)
      rw [show j + 1 + g.length = j + (g.length + 1) by omega] at h'
      simpa only [evalNatWithProver, List.append_assoc] using h'

private theorem verifierBits_padShape : ∀ r, verifierBits (padShape r) = 0
  | 0 => rfl
  | r + 1 => by simp [padShape, verifierBits_padShape r]

private theorem evalNatWithProver_padShape (P : ℕ → List Bool → List Bool) :
    ∀ (r j : ℕ) (pref : List Bool) (f : List Bool → ℕ),
      evalNatWithProver P (padShape r) j pref f = f []
  | 0, _, _, _ => rfl
  | r + 1, j, pref, f => by
    simp only [padShape, evalNatWithProver, evalWithProver, List.ofFn_zero, List.append_nil,
      List.nil_append, Finset.univ_unique, Finset.sum_singleton]
    exact evalNatWithProver_padShape P r (j + 2) pref f

private theorem prefixHistory_spec (p m cw : ℕ) (pref : List Bool) :
    ∀ Q, (prefixHistory p m cw Q pref).length = 2 * Q ∧
      historyChallenges (prefixHistory p m cw Q pref) =
        (List.range Q).map (coinAt p m cw pref)
  | 0 => ⟨rfl, rfl⟩
  | Q + 1 => by
    obtain ⟨hl, hc⟩ := prefixHistory_spec p m cw pref Q
    have hstep : prefixHistory p m cw (Q + 1) pref =
        prefixHistory p m cw Q pref ++ [([], []), (encNat (coinAt p m cw pref Q), [])] := by
      simp only [prefixHistory, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep]
    refine ⟨by
      simp only [List.length_append, List.length_cons, List.length_nil, hl]
      omega, ?_⟩
    rw [historyChallenges_append_pair _ ⟨Q, by omega⟩, hc, Decoder.nat.decode_enc,
      List.range_succ, List.map_append, List.map_singleton]

private theorem length_scShape (p cw : ℕ) : ∀ k, (scShape p cw k).length = 2 * k
  | 0 => rfl
  | k + 1 => by
    simp only [scShape, List.length_cons, length_scShape p cw k]
    omega

private theorem coinOffset_step_le {p m cw ℓ k q : ℕ} (hk : k ≤ m) (hq : q < (m + 1) * ℓ + k) :
    coinOffset p m cw (q / (m + 1)) (q % (m + 1)) + cw ≤ roundOffset p m cw ℓ k := by
  set a := q / (m + 1)
  set b := q % (m + 1)
  have hdiv : (m + 1) * a + b = q := Nat.div_add_mod q (m + 1)
  have hb : b ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos m))
  simp only [coinOffset, roundOffset, levelBits]
  by_cases ha : a < ℓ
  · have hmul : (a + 1) * (m * (3 * elemWidth p + cw) + ((m + m + 1) * elemWidth p + cw)) ≤
        ℓ * (m * (3 * elemWidth p + cw) + ((m + m + 1) * elemWidth p + cw)) :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, one_mul] at hmul
    split_ifs with hbm
    · have hb1 : (b + 1) * (3 * elemWidth p + cw) ≤ m * (3 * elemWidth p + cw) :=
        Nat.mul_le_mul_right _ hbm
      rw [Nat.add_mul, one_mul] at hb1
      omega
    · have hb0 : b * (3 * elemWidth p + cw) ≤ m * (3 * elemWidth p + cw) :=
        Nat.mul_le_mul_right _ hb
      omega
  · have haeq : a = ℓ := by nlinarith
    subst haeq
    have hbk : b < k := by omega
    rw [ite_eq_left (by omega : b < m)]
    have hb1' : (b + 1) * (3 * elemWidth p + cw) ≤ k * (3 * elemWidth p + cw) :=
      Nat.mul_le_mul_right _ hbk
    rw [Nat.add_mul, one_mul] at hb1'
    omega

private theorem map_coinAt_append_round {p m cw ℓ k : ℕ} (hp : 0 < p) (hk : k ≤ m)
    (pref y rBits : List Bool) (hpref : pref.length = roundOffset p m cw ℓ k)
    (hy : y.length = (if k < m then 3 else m + m + 1) * elemWidth p) (hr : rBits.length = cw) :
    (List.range ((m + 1) * ℓ + k + 1)).map (coinAt p m cw (pref ++ (y ++ rBits))) =
      (List.range ((m + 1) * ℓ + k)).map (coinAt p m cw pref) ++ [binaryValue rBits % p] := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun q hq => ?_
    have hle := coinOffset_step_le (p := p) (m := m) (cw := cw) hk (List.mem_range.mp hq)
    simp only [coinAt]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
      rw [List.length_drop]
      omega)]
  · have hqdiv : ((m + 1) * ℓ + k) / (m + 1) = ℓ := by
      rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), add_zero]
    have hqmod : ((m + 1) * ℓ + k) % (m + 1) = k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hpy : (pref ++ y).length = roundOffset p m cw ℓ k +
        (if k < m then 3 else m + m + 1) * elemWidth p := by rw [List.length_append, hpref, hy]
    simp only [List.cons.injEq, and_true, coinAt, hqdiv, hqmod, coinOffset, ← List.append_assoc,
      max_eq_left (Nat.succ_le_of_lt hp)]
    rw [← hpy, List.drop_left, List.take_of_length_le hr.le]

private theorem publicCoinProver_round_spec (F : Family I) (a : Instance I)
    {ℓ k : ℕ} (hℓ : ℓ < F.steps a.index) (hk : k ≤ F.dim a.index) (pref : List Bool) :
    let p := modulus F a.index
    let m := F.dim a.index
    let cw := coinBits p (F.steps a.index * (m + 1))
    let q := (m + 1) * ℓ + k
    q < F.steps a.index * (m + 1) ∧
    (prefixHistory p m cw q pref).length = 2 * ((m + 1) * ℓ + k) ∧
    historyChallenges (prefixHistory p m cw q pref) = (List.range q).map (coinAt p m cw pref) ∧
    publicCoinProver F a (2 * q + 1) pref =
      honestReply F a (prefixHistory p m cw q pref) [] := by
  intro p m cw q
  have h1 : (ℓ + 1) * (m + 1) ≤ F.steps a.index * (m + 1) := Nat.mul_le_mul_right _ hℓ
  rw [Nat.add_mul, one_mul, Nat.mul_comm ℓ] at h1
  have hq : q < F.steps a.index * (m + 1) := by omega
  obtain ⟨hhlen, hhcs⟩ := prefixHistory_spec p m cw pref q
  refine ⟨hq, hhlen, hhcs, ?_⟩
  simp only [publicCoinProver, p, m, cw, show (2 * q + 1) % 2 = 1 by omega,
    show (2 * q + 1) / 2 = q by omega, hq, Nat.min_eq_left hq.le, decide_true, Bool.and_self,
    ↓reduceIte]

private theorem publicCoinProver_scStep (F : Family I) (a : Instance I)
    [Fact (modulus F a.index).Prime] {ℓ k : ℕ} (hℓ : ℓ < F.steps a.index)
    (hk : k < F.dim a.index) (pref : List Bool) :
    let p := modulus F a.index
    let m := F.dim a.index
    let cw := coinBits p (F.steps a.index * (m + 1))
    let q := (m + 1) * ℓ + k
    let csList := (List.range q).map (coinAt p m cw pref)
    let pt := levelPoint p m ((a.row ++ a.col).map Bool.toNat) csList ℓ
    ∃ cs : List ℕ, cs.length = 3 ∧ (∀ c ∈ cs, c < p) ∧
      publicCoinProver F a (2 * q + 1) pref = encodeResidues p cs ∧
      (encodeResidues p cs).length = 3 * elemWidth p ∧
      Polynomial.ofNatCoeffList p cs =
        Sumcheck.roundPoly (summandAt (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))
          (vecOfList p (m + m) pt)) (vecOfList p k (csList.drop ((m + 1) * ℓ))) := by
  intro p m cw q csList pt
  obtain ⟨_, hhlen, hhcs, hprov⟩ := publicCoinProver_round_spec F a hℓ hk.le pref
  obtain ⟨cs, hclen, hclt, hrep, hpoly⟩ :=
    honestReply_sumcheck_spec F a (h := prefixHistory p m cw q pref) hℓ hk hhlen
  have hylen : (encodeResidues p cs).length = 3 * elemWidth p := by
    rw [length_encodeResidues fun c hc => (hclt c hc).trans_le (le_max_left _ _), hclen]
  rw [hhcs] at hpoly
  exact ⟨cs, hclen, hclt, hprov.trans hrep, hylen, hpoly⟩

private theorem publicCoinProver_lineStep (F : Family I) (a : Instance I)
    [Fact (modulus F a.index).Prime] {ℓ : ℕ} (hℓ : ℓ < F.steps a.index) (pref : List Bool) :
    let p := modulus F a.index
    let m := F.dim a.index
    let cw := coinBits p (F.steps a.index * (m + 1))
    let q := (m + 1) * ℓ + m
    let csList := (List.range q).map (coinAt p m cw pref)
    let pt := levelPoint p m ((a.row ++ a.col).map Bool.toNat) csList ℓ
    let ch := csList.drop ((m + 1) * ℓ)
    ∃ cs : List ℕ, cs.length = m + m + 1 ∧ (∀ c ∈ cs, c < p) ∧
      publicCoinProver F a (2 * q + 1) pref = encodeResidues p cs ∧
      (encodeResidues p cs).length = (m + m + 1) * elemWidth p ∧
      Polynomial.ofNatCoeffList p cs =
        restrictLine (vecOfList p (m + m) (pt.take m ++ ch))
          (vecOfList p (m + m) (ch ++ (pt.drop m).take m))
          (table (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))) := by
  intro p m cw q csList pt ch
  obtain ⟨_, hhlen, hhcs, hprov⟩ := publicCoinProver_round_spec F a hℓ le_rfl pref
  obtain ⟨cs, hclen, hclt, hrep, hpoly⟩ :=
    honestReply_line_spec F a (h := prefixHistory p m cw q pref) hℓ hhlen
  have hylen : (encodeResidues p cs).length = (m + m + 1) * elemWidth p := by
    rw [length_encodeResidues fun c hc => (hclt c hc).trans_le (le_max_left _ _), hclen]
  rw [hhcs] at hpoly
  exact ⟨cs, hclen, hclt, hprov.trans hrep, hylen, hpoly⟩

private theorem round_step_coin_spec {p m cw ℓ k : ℕ} (hp : 0 < p) (hk : k ≤ m)
    {pref y : List Bool} (hpref : pref.length = roundOffset p m cw ℓ k)
    (hy : y.length = (if k < m then 3 else m + m + 1) * elemWidth p) (r : Fin cw → Bool) :
    (List.range ((m + 1) * ℓ + k + 1)).map (coinAt p m cw (pref ++ y ++ List.ofFn r)) =
      (List.range ((m + 1) * ℓ + k)).map (coinAt p m cw pref) ++
        [binaryValue (List.ofFn r) % p] ∧
      (pref ++ y ++ List.ofFn r).length =
        if k < m then roundOffset p m cw ℓ (k + 1) else roundOffset p m cw (ℓ + 1) 0 := by
  refine ⟨by
    simpa only [List.append_assoc] using
      map_coinAt_append_round hp hk pref y (List.ofFn r) hpref hy List.length_ofFn, ?_⟩
  simp only [List.length_append, hpref, hy, List.length_ofFn, roundOffset, levelBits]
  split_ifs with hkm
  · simp only [Nat.add_mul, one_mul]
    omega
  · obtain rfl : k = m := by omega
    simp only [Nat.add_mul, one_mul]
    omega

private theorem evalNatWithProver_pv_pow {P : ℕ → List Bool → List Bool}
    {d cw j B : ℕ} {sh : GameShape} {pref y : List Bool} {f : List Bool → ℕ}
    (hP : P j pref = y) (hy : y.length = d)
    (hsub : ∀ r : Fin cw → Bool,
      evalNatWithProver P sh (j + 2) (pref ++ y ++ List.ofFn r)
        (fun s => f (y ++ (List.ofFn r ++ s))) = 2 ^ B) :
    evalNatWithProver P ((.prover, d) :: (.verifier, cw) :: sh) j pref f = 2 ^ (cw + B) := by
  rw [evalNatWithProver, evalWithProver, hP, ofFn_ofList hy, evalWithProver]
  change ∑ r : Fin cw → Bool, evalNatWithProver P sh (j + 2) (pref ++ y ++ List.ofFn r)
      (fun s => f (y ++ (List.ofFn r ++ s))) = 2 ^ (cw + B)
  rw [Finset.sum_congr rfl fun r _ => hsub r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, pow_add]

private theorem levelPoint_line_step {p m cw ℓ : ℕ} {pt0 pt ch : List ℕ}
    {pref y : List Bool} (r : Fin cw → Bool)
    (hpt : levelPoint p m pt0 ((List.range ((m + 1) * ℓ + m)).map (coinAt p m cw pref)) ℓ = pt)
    (hdrop : ((List.range ((m + 1) * ℓ + m)).map (coinAt p m cw pref)).drop ((m + 1) * ℓ) = ch)
    (hcs : (List.range ((m + 1) * (ℓ + 1))).map (coinAt p m cw (pref ++ y ++ List.ofFn r)) =
      (List.range ((m + 1) * ℓ + m)).map (coinAt p m cw pref) ++
        [binaryValue (List.ofFn r) % p])
    (hclen : ch.length = m) :
    levelPoint p m pt0 ((List.range ((m + 1) * (ℓ + 1))).map
      (coinAt p m cw (pref ++ y ++ List.ofFn r))) (ℓ + 1) =
        lineMod p (m + m) (pt.take m ++ ch) (ch ++ (pt.drop m).take m)
          (binaryValue (List.ofFn r) % p) := by
  rw [hcs, levelPoint, levelPoint_append _ _ _ _ _ _ (by simp), hpt,
    List.drop_append_of_le_length (by simp), hdrop, List.take_of_length_le (by simp [hclen]),
    nextPoint, List.take_append_of_le_length hclen.ge, List.take_of_length_le hclen.le,
    List.getD_eq_getElem?_getD, List.getElem?_append_right hclen.le, hclen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem evalNatWithProver_scRounds (F : Family I) (a : Instance I)
    [hp : Fact (modulus F a.index).Prime] (ℓ : ℕ) (hℓ : ℓ < F.steps a.index) :
    let p := modulus F a.index
    let m := F.dim a.index
    let cw := coinBits p (F.steps a.index * (m + 1))
    ∀ (rem k : ℕ), k + rem = m → ∀ (pt : List ℕ) (ws : WordState) (pref : List Bool),
      pref.length = roundOffset p m cw ℓ k →
      levelPoint p m ((a.row ++ a.col).map Bool.toNat)
        ((List.range ((m + 1) * ℓ + k)).map (coinAt p m cw pref)) ℓ = pt →
      ((List.range ((m + 1) * ℓ + k)).map (coinAt p m cw pref)).drop ((m + 1) * ℓ) =
        ws.challenges →
      ws.ok = true →
      Sumcheck.partialSum (summandAt (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))
          (vecOfList p (m + m) pt))
        (vecOfList p k ws.challenges) = (ws.claim : ZMod p) →
      ∀ (cont : List Bool → List Bool → ℕ) (B : ℕ),
        (∀ s : List Bool,
          s.length = rem * (3 * elemWidth p + cw) →
          (pref ++ s).length = roundOffset p m cw ℓ m →
          levelPoint p m ((a.row ++ a.col).map Bool.toNat)
            ((List.range ((m + 1) * ℓ + m)).map (coinAt p m cw (pref ++ s))) ℓ = pt →
          ((List.range ((m + 1) * ℓ + m)).map (coinAt p m cw (pref ++ s))).drop ((m + 1) * ℓ) =
            (runSC p cw rem ⟨ws, s⟩).ws.challenges →
          (runSC p cw rem ⟨ws, s⟩).ws.ok = true →
          Sumcheck.partialSum (summandAt (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))
              (vecOfList p (m + m) pt))
            (vecOfList p m (runSC p cw rem ⟨ws, s⟩).ws.challenges) =
            ((runSC p cw rem ⟨ws, s⟩).ws.claim : ZMod p) →
          cont (pref ++ s) s = 2 ^ B) →
        evalNatWithProver (publicCoinProver F a) (scShape p cw rem)
          (2 * ((m + 1) * ℓ + k) + 1) pref (fun s => cont (pref ++ s) s) =
          2 ^ (verifierBits (scShape p cw rem) + B) := by
  intro p m cw rem
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  induction rem with
  | zero =>
    intro k hk pt ws pref hpref hpt hdrop hok hval cont B hcont
    obtain rfl : k = m := by omega
    have hnil := hcont [] (by simp) (by simpa only [List.append_nil] using hpref)
      (by simpa only [List.append_nil] using hpt)
      (by simpa only [runSC, List.append_nil] using hdrop) (by simpa only [runSC] using hok)
      (by simpa only [runSC] using hval)
    simpa only [scShape, evalNatWithProver, evalWithProver, verifierBits_nil, zero_add,
      List.append_nil] using hnil
  | succ rem ih =>
    intro k hk pt ws pref hpref hpt hdrop hok hval cont B hcont
    set q := (m + 1) * ℓ + k
    obtain ⟨cs, hclen, hclt, hpv, hylen, hpoly⟩ :=
      publicCoinProver_scStep F a hℓ (by omega : k < m) pref
    set y := encodeResidues p cs
    rw [hpt, hdrop] at hpoly
    have hev (z : ℕ) := (Polynomial.natCast_evalCoeffListMod z cs).trans
      (congrArg (Polynomial.eval (z : ZMod p)) hpoly)
    have hws_len : ws.challenges.length = k := by
      rw [← hdrop, List.length_drop, List.length_map, List.length_range]
      omega
    rw [scShape, verifierBits_prover, verifierBits_verifier, add_assoc]
    refine evalNatWithProver_pv_pow hpv hylen fun r => ?_
    set rv := binaryValue (List.ofFn r) % p
    obtain ⟨hcs1, hpref1⟩ := round_step_coin_spec hp.out.pos (by omega : k ≤ m) hpref
      (by simpa only [ite_eq_left (by omega : k < m)] using hylen) r
    rw [ite_eq_left (by omega : k < m)] at hpref1
    have hok1 : (ws.advance p cs rv).ok = true := by
      simp only [WordState.advance, hok, Bool.true_and, decide_eq_true_eq]
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, hev 0, hev 1, Nat.cast_zero,
        Nat.cast_one, Sumcheck.roundPoly_eval_zero_add_one _ (by omega), hval]
    have hval1 : Sumcheck.partialSum
        (summandAt (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ)) (vecOfList p (m + m) pt))
        (vecOfList p (k + 1) (ws.advance p cs rv).challenges) =
        ((ws.advance p cs rv).claim : ZMod p) := by
      simp only [WordState.advance, vecOfList_append_singleton hws_len rv, hev rv,
        Sumcheck.eval_roundPoly_eq, p, m]
    rw [show 2 * q + 1 + 2 = 2 * ((m + 1) * ℓ + (k + 1)) + 1 by omega]
    simpa only [List.append_assoc] using ih (k + 1) (by omega) pt _ _ hpref1
      (by rw [show (m + 1) * ℓ + (k + 1) = q + 1 by omega, hcs1,
        levelPoint_append _ _ _ _ _ _ (by simp), hpt])
      (by rw [show (m + 1) * ℓ + (k + 1) = q + 1 by omega, hcs1,
        List.drop_append_of_le_length (by simp), hdrop, WordState.advance])
      hok1 hval1 (fun pr' s => cont pr' (y ++ (List.ofFn r ++ s))) B
      fun s hslen hpr' hpt' hd' ho' hv' => by
        have hstep : runSC p cw (rem + 1) ⟨ws, y ++ (List.ofFn r ++ s)⟩ =
            runSC p cw rem ⟨ws.advance p cs rv, s⟩ := by
          rw [runSC.eq_2]
          simp only [scRound, List.take_left' hylen, List.drop_left' hylen, hmax,
            List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
            decodeResidues_encodeResidues_eq 2 hclen hclt, rv, p, y]
        rw [← hstep] at hd' ho' hv'
        simp only [List.append_assoc] at hpr' hpt' hd' ⊢
        exact hcont _ (by
          simp only [List.length_append, hylen, List.length_ofFn, hslen, Nat.add_mul, one_mul, p]
          omega) hpr' hpt' hd' ho' hv'

private theorem runLevels_step_of_line {p m cw rem : ℕ} (hp : 0 < p) {pt : List ℕ} {val : ℕ}
    {s : List Bool} {r : Fin cw → Bool} {cs : List ℕ}
    (hslen : s.length = m * (3 * elemWidth p + cw))
    (hws_ok : (runSC p cw m ⟨⟨[], val, true⟩, s⟩).ws.ok = true)
    (hylen : (encodeResidues p cs).length = (m + m + 1) * elemWidth p)
    (hclen : cs.length = m + m + 1) (hclt : ∀ c ∈ cs, c < p)
    (hok_line : evalCoeffListMod p 0 cs * evalCoeffListMod p 1 cs % p =
      (runSC p cw m ⟨⟨[], val, true⟩, s⟩).ws.claim % p)
    (rest : List Bool) :
    runLevels p m cw (rem + 1)
        ⟨pt, val, true, s ++ (encodeResidues p cs ++ (List.ofFn r ++ rest))⟩ =
      runLevels p m cw rem ⟨lineMod p (m + m)
          (pt.take m ++ (runSC p cw m ⟨⟨[], val, true⟩, s⟩).ws.challenges)
          ((runSC p cw m ⟨⟨[], val, true⟩, s⟩).ws.challenges ++ (pt.drop m).take m)
          (binaryValue (List.ofFn r) % p),
        evalCoeffListMod p (binaryValue (List.ofFn r) % p) cs, true, rest⟩ := by
  rw [runLevels.eq_2, levelRound, foldl_scRound_eq_runSC, runSC_append p cw m _ s _ hslen,
    ← ofFn_ofList hylen, lineRound_ofFn hp, ofFn_ofList hylen]
  simp only [decodeResidues_encodeResidues_eq (m + m) hclen hclt, hws_ok, hok_line, decide_true,
    Bool.true_and]

private theorem lineStep_eval (F : Family I) (a : Instance I) [hp : Fact (modulus F a.index).Prime]
    {rem ℓ : ℕ} (hrem : F.steps a.index - 1 - ℓ = rem)
    {pt ch : List ℕ} {claim : ℕ} {cs : List ℕ}
    (hptlen : pt.length = F.dim a.index + F.dim a.index) (hclen : ch.length = F.dim a.index)
    (hpoly : Polynomial.ofNatCoeffList (modulus F a.index) cs =
      restrictLine (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
          (pt.take (F.dim a.index) ++ ch))
        (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
          (ch ++ (pt.drop (F.dim a.index)).take (F.dim a.index)))
        (table (baseMod F a.index (modulus F a.index) ^ 2 ^ (F.steps a.index - 1 - ℓ))))
    (hval : Sumcheck.partialSum (summandAt (baseMod F a.index (modulus F a.index) ^ 2 ^
          (F.steps a.index - 1 - ℓ))
        (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index) pt))
        (vecOfList (modulus F a.index) (F.dim a.index) ch) = (claim : ZMod (modulus F a.index))) :
    evalCoeffListMod (modulus F a.index) 0 cs *
        evalCoeffListMod (modulus F a.index) 1 cs % modulus F a.index =
        claim % modulus F a.index ∧
      ∀ rv : ℕ, MvPolynomial.eval (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
          (lineMod (modulus F a.index) (F.dim a.index + F.dim a.index)
            (pt.take (F.dim a.index) ++ ch)
            (ch ++ (pt.drop (F.dim a.index)).take (F.dim a.index)) rv))
          (multilinearExtension (table (baseMod F a.index (modulus F a.index) ^ 2 ^ rem))) =
        (evalCoeffListMod (modulus F a.index) rv cs : ZMod (modulus F a.index)) := by
  let p := modulus F a.index
  let m := F.dim a.index
  let xEnd : LevelEnd (ZMod p) m :=
    ⟨vecOfList p (m + m) pt, ⟨vecOfList p m ch, (claim : ZMod p)⟩⟩
  have hl : xEnd.left = vecOfList p (m + m) (pt.take m ++ ch) := by
    rw [vecOfList_append (List.length_take_of_le ((Nat.le_add_right m m).trans_eq hptlen.symm)),
      vecOfList_take_castAdd]
  have hr : xEnd.right = vecOfList p (m + m) (ch ++ (pt.drop m).take m) := by
    rw [vecOfList_append hclen, vecOfList_drop_natAdd]
  rw [hrem, ← hl, ← hr] at hpoly
  have hev (z : ℕ) := (Polynomial.natCast_evalCoeffListMod z cs).trans
    (congrArg (Polynomial.eval (z : ZMod p)) hpoly)
  refine ⟨?_, fun rv => by rw [vecOfList_lineMod, ← hl, ← hr, ← eval_restrictLine, ← hev rv]⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hev 0, hev 1, Nat.cast_zero, Nat.cast_one,
    eval_restrictLine_mul _ xEnd]
  rw [hrem, Sumcheck.partialSum_self, summandAt, eval_summand] at hval
  exact hval

private theorem evalNatWithProver_levels (F : Family I) (a : Instance I)
    [hp : Fact (modulus F a.index).Prime] :
    let p := modulus F a.index
    let m := F.dim a.index
    let t := F.steps a.index
    let cw := coinBits p (t * (m + 1))
    let pt0 := (a.row ++ a.col).map Bool.toNat
    ∀ (rem ℓ : ℕ), ℓ + rem = t → ∀ (pt : List ℕ) (val : ℕ) (pref : List Bool),
      pref.length = roundOffset p m cw ℓ 0 →
      pt.length = m + m →
      levelPoint p m pt0 ((List.range ((m + 1) * ℓ)).map (coinAt p m cw pref)) ℓ = pt →
      MvPolynomial.eval (vecOfList p (m + m) pt)
        (multilinearExtension (table (baseMod F a.index p ^ 2 ^ rem))) = (val : ZMod p) →
      evalNatWithProver (publicCoinProver F a) (protocolShape p m cw rem)
        (2 * ((m + 1) * ℓ) + 1) pref (fun s =>
          let final := runLevels p m cw rem ⟨pt, val, true, s⟩
          (final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)).toNat) =
        2 ^ verifierBits (protocolShape p m cw rem) := by
  intro p m t cw pt0 rem
  induction rem with
  | zero =>
    intro ℓ _ pt val pref _ _ _ hval
    have heq : F.evalBase a.index p pt % p = val % p := (ZMod.natCast_eq_natCast_iff' ..).mp
      (by simpa only [F.evalBase_spec a.index p hp.out, pow_zero, pow_one] using hval)
    simp [protocolShape, evalNatWithProver, evalWithProver, runLevels, heq]
  | succ rem ih =>
    intro ℓ hℓt pt val pref hpref hptlen hpt hval
    have hℓ : ℓ < t := by omega
    have hsc_val : Sumcheck.partialSum (summandAt (baseMod F a.index p ^ 2 ^ rem)
        (vecOfList p (m + m) pt)) (vecOfList p 0 []) = (val : ZMod p) := by
      rw [pow_succ, pow_mul, sq] at hval
      simpa only [Subsingleton.elim (vecOfList p 0 []) Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
        summandAt, sum_eval_summand, Fin.append_castAdd_natAdd, Function.comp_def] using hval
    let post (s rest : List Bool) : ℕ :=
      let final := runLevels p m cw (rem + 1) ⟨pt, val, true, s ++ rest⟩
      (final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)).toNat
    rw [protocolShape, levelShape, List.append_assoc, evalNatWithProver_append, length_scShape]
    simp only [verifierBits_append, verifierBits_prover, verifierBits_verifier, verifierBits_nil,
      add_zero]
    refine evalNatWithProver_scRounds F a ℓ hℓ m 0 (zero_add m) pt ⟨[], val, true⟩ pref
      hpref (by simpa only [Nat.add_zero] using hpt) (by simp) rfl (by rwa [show t - 1 - ℓ = rem
        by omega]) (fun pr' s => evalNatWithProver (publicCoinProver F a)
        ([(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)] ++ protocolShape p m cw rem)
        (2 * ((m + 1) * ℓ) + 1 + 2 * m) pr' (post s))
      (cw + verifierBits (protocolShape p m cw rem))
      fun s hslen hpref1 hpt1 hdrop1 hok1 hval1 => ?_
    set q := (m + 1) * ℓ + m
    set sc' := runSC p cw m ⟨⟨[], val, true⟩, s⟩
    obtain ⟨cs, hclen, hclt, hpv, hylen, hpoly⟩ := publicCoinProver_lineStep F a hℓ (pref ++ s)
    set y := encodeResidues p cs
    have hsclen' : sc'.ws.challenges.length = m := by simp [← hdrop1, q, m]
    rw [hpt1, hdrop1] at hpoly
    obtain ⟨hok_line, hval2⟩ := lineStep_eval F a (by omega : t - 1 - ℓ = rem) hptlen hsclen'
      hpoly hval1
    rw [show 2 * ((m + 1) * ℓ) + 1 + 2 * m = 2 * q + 1 by omega]
    refine evalNatWithProver_pv_pow (f := post s) (B := verifierBits (protocolShape p m cw rem))
      hpv hylen fun r => ?_
    set rv := binaryValue (List.ofFn r) % p
    obtain ⟨hcs2, hpref2⟩ := round_step_coin_spec hp.out.pos le_rfl hpref1
      (y := y) (by simp [hylen]) r
    rw [ite_eq_right (lt_irrefl m)] at hpref2
    rw [show (m + 1) * ℓ + m + 1 = (m + 1) * (ℓ + 1) by ring] at hcs2
    have hcall := ih (ℓ + 1) (by omega) (lineMod p (m + m) (pt.take m ++ sc'.ws.challenges)
        (sc'.ws.challenges ++ (pt.drop m).take m) rv)
      (evalCoeffListMod p rv cs) ((pref ++ s) ++ y ++ List.ofFn r) hpref2 (length_lineMod ..)
      (levelPoint_line_step r hpt1 hdrop1 hcs2 hsclen') (hval2 rv)
    have hfn : (fun rest => post s (y ++ (List.ofFn r ++ rest))) = fun rest =>
        let final := runLevels p m cw rem ⟨lineMod p (m + m) (pt.take m ++ sc'.ws.challenges)
          (sc'.ws.challenges ++ (pt.drop m).take m) rv, evalCoeffListMod p rv cs, true, rest⟩
        (final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)).toNat := by
      funext rest
      dsimp only [post, y, sc', rv]
      rw [runLevels_step_of_line hp.out.pos hslen hok1 hylen hclen hclt hok_line]
    dsimp only [q]
    rw [hfn, show 2 * ((m + 1) * ℓ + m) + 1 + 2 = 2 * ((m + 1) * (ℓ + 1)) + 1 by ring]
    exact hcall

/-- `publicCoinProver F a j pref` always fits within `moveLength` of `publicCoinShape`. -/
theorem length_publicCoinProver_le (F : Family I) (a : Instance I) {K : ℕ}
    (hK : F.steps a.index * (F.dim a.index + 1) ≤ K) (j : ℕ) (pref : List Bool) :
    (publicCoinProver F a j pref).length ≤
      moveLength (publicCoinShape (F.dim a.index) (F.steps a.index) K) j := by
  set m := F.dim a.index
  set t := F.steps a.index
  set p := modulus F a.index
  set q := j / 2
  have : Fact p.Prime := ⟨(modulus_spec F a.index).1⟩
  by_cases hc : j % 2 = 1 ∧ q < t * (m + 1)
  · set ℓ := q / (m + 1)
    set k := q % (m + 1)
    have hqeq : q = (m + 1) * ℓ + k := (Nat.div_add_mod q (m + 1)).symm
    have hk : k ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos m))
    have hℓ : ℓ < t := Nat.lt_of_mul_lt_mul_left (by
      rw [Nat.mul_comm (m + 1) t]
      omega)
    have hml : moveLength (publicCoinShape m t K) j =
        (if k < m then 3 else m + m + 1) * elemWidth p := by
      have hjlt : j < 2 * K + 1 := by omega
      dsimp only [p, modulus]
      simp only [moveLength, publicCoinShape, List.map_map, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hjlt, Option.map_some, Option.getD_some,
        Function.comp_apply, show j % 2 ≠ 0 by omega, ↓reduceIte]
      rw [ite_eq_left hc.2]
    rw [hml]
    by_cases hkm : k < m
    · obtain ⟨cs, _, _, hpv, hylen, -⟩ := publicCoinProver_scStep F a hℓ hkm pref
      rw [show j = 2 * ((m + 1) * ℓ + k) + 1 by omega, hpv, hylen, ite_eq_left hkm]
    · have hkeq : k = m := by omega
      obtain ⟨cs, _, _, hpv, hylen, -⟩ := publicCoinProver_lineStep F a hℓ pref
      rw [show j = 2 * ((m + 1) * ℓ + m) + 1 by omega, hpv, hylen, hkeq,
        ite_eq_right (Nat.lt_irrefl m)]
  · simp only [publicCoinProver]
    split_ifs with h
    · exact absurd (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h) hc
    · exact Nat.zero_le _

/-- `publicCoinProver F a` achieves exact completeness `1` (`evalNatWithProver = 2 ^ verifierBits`)
on every true claim `a.Holds F`. -/
theorem evalNatWithProver_publicCoin (F : Family I) (a : Instance I) {K : ℕ}
    (hK : F.steps a.index * (F.dim a.index + 1) ≤ K) (ha : a.Holds F) :
    evalNatWithProver (publicCoinProver F a) (publicCoinShape (F.dim a.index) (F.steps a.index) K)
        0 [] (fun tr => (publicCoinVerify F a tr).toNat) =
      2 ^ verifierBits (publicCoinShape (F.dim a.index) (F.steps a.index) K) := by
  obtain ⟨hrl, hcl, hentry⟩ := ha
  set m := F.dim a.index
  set t := F.steps a.index
  set p := modulus F a.index
  set cw := coinBits p (t * (m + 1))
  have : Fact p.Prime := ⟨(modulus_spec F a.index).1⟩
  have hval0 : MvPolynomial.eval (vecOfList p (m + m) ((a.row ++ a.col).map Bool.toNat))
      (multilinearExtension (table (baseMod F a.index p ^ 2 ^ t))) = ((1 : ℕ) : ZMod p) := by
    rw [vecOfList_startState p a hrl hcl, eval_multilinearExtension, table_append,
      baseMod_pow_apply, hentry, Nat.cast_one]
  rw [publicCoinShape_eq m t K hK, verifierBits_verifier, zero_add, verifierBits_append,
    verifierBits_padShape, add_zero]
  simp only [evalNatWithProver, evalWithProver, List.ofFn_zero, List.nil_append, Finset.univ_unique,
    Finset.sum_singleton]
  change evalNatWithProver (publicCoinProver F a)
      (protocolShape p m cw t ++ padShape (K - t * (m + 1))) 1 []
      (fun tr => (publicCoinVerify F a tr).toNat) =
    2 ^ verifierBits (protocolShape p m cw t)
  rw [evalNatWithProver_append]
  simpa only [evalNatWithProver_padShape, List.append_nil, publicCoinVerify, m, t, p, cw, hrl, hcl,
    and_self, decide_true, ↓reduceIte, Bool.true_and, foldl_levelRound_eq_runLevels, Nat.mul_zero,
    zero_add] using
    evalNatWithProver_levels F a t 0 (zero_add t) ((a.row ++ a.col).map Bool.toNat) 1 []
      (by simp [roundOffset]) (by simp [hrl, hcl, m]) rfl hval0

/-- **Native public-coin repeated-squaring certificate**: for any polynomial-time matrix family `F`
with row sums at most `1`, `publicCoinVerify F` is deterministic polynomial-time,
`publicCoinProver F` runs in `2 ^ O(F.dim a.index) * poly(|enc (a, j, pref)|)` per-move native
time and space with replies bounded by `moveLength`, achieves exact completeness `1` on true
claims, and achieves soundness at most `1 / 4` on false claims against all unbounded provers. -/
theorem exists_publicCoin_of_family (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) (hrow : ∀ ι u, ∑ v, F.matrix ι u v ≤ 1) :
    ComputableInPolyTime (fun x : Instance I × List Bool => publicCoinVerify F x.1 x.2)
      (encProd (encInstance I encI) encBits) encBool ∧
    (∃ D : ℕ, ComputableInOWithOutput
      (fun x : (Instance I × ℕ) × List Bool => publicCoinProver F x.1.1 x.1.2 x.2)
      (encProd (encProd (encInstance I encI) encNat) encBits) encBits
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D)
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D)) ∧
    ∀ (a : Instance I) (K : ℕ), F.steps a.index * (F.dim a.index + 1) ≤ K →
      let g := publicCoinShape (F.dim a.index) (F.steps a.index) K
      (∀ j pref, (publicCoinProver F a j pref).length ≤ moveLength g j) ∧
      (a.Holds F → evalNatWithProver (publicCoinProver F a) g 0 []
        (fun tr => (publicCoinVerify F a tr).toNat) = 2 ^ verifierBits g) ∧
      (¬ a.Holds F → 4 * evalNat g (fun tr => (publicCoinVerify F a tr).toNat) ≤
        2 ^ verifierBits g) :=
  ⟨publicCoinVerify_pt F hF, exists_computableInO_publicCoinProver F hF, fun a _ hK =>
    ⟨length_publicCoinProver_le F a hK, evalNatWithProver_publicCoin F a hK,
      publicCoinVerify_sound F a hK (hrow a.index)⟩⟩

end PublicCoinSoundComplete

end Cslib.Interactive.GKR.MatrixPower
