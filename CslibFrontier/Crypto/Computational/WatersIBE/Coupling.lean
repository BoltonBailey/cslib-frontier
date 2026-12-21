/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.WatersIBE.Partition
public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
public import CslibFrontier.Crypto.Computational.WatersIBE.Simulator
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Uniform-Exponent Coupling and Identical-Until-Bad Trace Equivalence for Waters IBE

This module bridges the approximate-exponent real Waters IBE and Decision BDH experiments to their
exact-uniform counterparts and couples the adaptive Decision BDH simulator trace to the real
uniform-exponent IBE game until an aborting key query occurs. It is an internal component of the
unregistered adaptive-ID security development step in `WatersIBE.Security` (primary-source locator
verification and registration tracked in `#5293`).

## Main definitions

* `Cslib.Crypto.WatersIBE.watersMPKLenOf`, `Cslib.Crypto.WatersIBE.watersCTLenOf`: explicit
  master-public-key and ciphertext bit-length formulas given a group-element encoding cap.
* `Cslib.Crypto.WatersIBE.WatersAdvBounds`, `Cslib.Crypto.WatersIBE.WatersAdvBoundsAt`,
  `Cslib.Crypto.WatersIBE.IsCanonicalWatersMPK`: polynomial family-wide and fixed-`n` query and
  bit-length bounds, plus canonical MPK predicate, for adaptive encoded-message IBE adversaries.
* `Cslib.Crypto.WatersIBE.watersIBEUnifGame`,
  `Cslib.Crypto.WatersIBE.watersDBDHDistinguisherUnifGame`: exact-uniform-exponent versions of the
  real IND-ID-CPA game and the real Decision BDH distinguisher game.
* `Cslib.Crypto.WatersIBE.WatersOutcome`, `Cslib.Crypto.WatersIBE.watersOutcomePMF`: joint
  distribution of the real uniform-exponent IBE game outcome, challenge identity, and queried log.

## Main results

* `Cslib.Crypto.WatersIBE.watersAdvBounds_exists`: uniform strict-PPT adversaries satisfy
  `WatersAdvBounds`.
* `Cslib.Crypto.WatersIBE.advantage_privateIBEGameOn_watersIBEUnifGame_le_at`,
  `Cslib.Crypto.WatersIBE.advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at`: replacing
  `sampleExp` draws with exact uniform `ZMod q` draws shifts game advantage by `O((ℓ + Q) / 2^n)`.
* `Cslib.Crypto.WatersIBE.watersIBEUnifGame_eq_watersOutcome`,
  `Cslib.Crypto.WatersIBE.watersDBDHDistinguisherUnifGame_eq_watersOutcome`: decoupled
  characterization of the real and simulated uniform games over `watersOutcomePMF` and an
  independent partition seed.
* `Cslib.Crypto.WatersIBE.waters_decouple_window_at`,
  `Cslib.Crypto.WatersIBE.waters_dbdh_adv_sum_hi_at`: Bellare–Ristenpart fixed-`n` concrete
  advantage decoupling and triangle-inequality aggregation into the two Decision BDH worlds.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; tracked in `#5293`).
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009 (unregistered step;
  tracked in `#5293`).
-/

public section

namespace Cslib.Crypto.WatersIBE

open Cslib Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal PairingGroupFamily

/-! ### Adversary Query and Encoding-Length Bounds -/

/-- Explicit packed master public key length cap for group-element encoding bound `cap` and
identity length `len`. -/
@[expose] def watersMPKLenOf (cap len : ℕ) : ℕ :=
  4 * cap + 3 * (len + 1) * (2 * cap + 3) + 12

/-- Explicit packed encoded ciphertext length cap for group-element encoding bound `cap`. -/
@[expose] def watersCTLenOf (cap : ℕ) : ℕ :=
  6 * cap + 8

/-- Packing-length upper bound for `packMPK` given per-element cap `B` and vector length cap `L`. -/
theorem length_packMPK_le_of_caps {g1 g2 : List Bool} {u0 u1 : List (List Bool)}
    {B L : ℕ} (hg1 : g1.length ≤ B) (hg2 : g2.length ≤ B)
    (hu0len : u0.length ≤ L) (hu1len : u1.length ≤ L)
    (hu0 : ∀ x ∈ u0, x.length ≤ B) (hu1 : ∀ x ∈ u1, x.length ≤ B) :
    (packMPK g1 g2 u0 u1).length ≤ 4 * B + 3 * L * (2 * B + 3) + 12 := by
  have hl {u : List (List Bool)} (hlen : u.length ≤ L) (hb : ∀ x ∈ u, x.length ≤ B) :
      (encList encBits u).length ≤ L * (2 * B + 3) :=
    (Turing.MultiTapeTM.length_encList_le encBits u
      (by simpa only [encBits_apply] using hb)).trans (Nat.mul_le_mul hlen (by omega))
  have hl0 := hl hu0len hu0
  have hl1 := hl hu1len hu1
  simp only [packMPK, length_encProd, encBits_apply]
  rw [Nat.mul_assoc]
  omega

/-- Any `packCT` built from `cap`-bounded words fits within `watersCTLenOf cap`. -/
theorem length_packCT_le_of_caps {c0 c1 c2 : List Bool} {cap : ℕ}
    (hc0 : c0.length ≤ cap) (hc1 : c1.length ≤ cap) (hc2 : c2.length ≤ cap) :
    (packCT c0 c1 c2).length ≤ watersCTLenOf cap := by
  simp only [packCT, watersCTLenOf, length_encProd, encBits_apply]
  omega

/-- Polynomial encoding-length and oracle query-count bounds for an adaptive Waters IBE
adversary. -/
structure WatersAdvBounds (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (adv : IBEAdversaryOf (List Bool)) where
  /-- Common group-element encoding bound across `G₀`, `G₁`, and `G_T`. -/
  capLen : ℕ → ℕ
  /-- Upper bound on packed master public key length. -/
  mpkLen : ℕ → ℕ
  /-- Upper bound on packed ciphertext length. -/
  ctLen : ℕ → ℕ
  /-- Upper bound on carried stage-1 adversary state length. -/
  stateLen : ℕ → ℕ
  /-- Stage-1 key-extraction query bound. -/
  qChoose : ℕ → ℕ
  /-- Stage-2 key-extraction query bound. -/
  qGuess : ℕ → ℕ
  /-- Unary polynomial-time certificate for `qChoose`. -/
  hQ_choose_cpt : ComputableInPolyTime qChoose encUnary encUnary
  /-- Unary polynomial-time certificate for `qGuess`. -/
  hQ_guess_cpt : ComputableInPolyTime qGuess encUnary encUnary
  /-- `capLen` dominates every encoded `G₀` element. -/
  cap_g0 : ∀ n (x : P.G₀.Carrier (d n)), (P.G₀.encode (d n) x).length ≤ capLen n
  /-- `capLen` dominates every encoded `G₁` element. -/
  cap_g1 : ∀ n (x : P.G₁.Carrier (d n)), (P.G₁.encode (d n) x).length ≤ capLen n
  /-- `capLen` dominates every encoded `G_T` element. -/
  cap_gt : ∀ n (x : P.GT.Carrier (d n)), (P.GT.encode (d n) x).length ≤ capLen n
  /-- `mpkLen` dominates any canonically bounded `packMPK`. -/
  mpk_bound : ∀ n {g1 g2 u0 u1},
    g1.length ≤ capLen n → g2.length ≤ capLen n →
    u0.length ≤ ℓ n + 1 → u1.length ≤ ℓ n + 1 →
    (∀ x ∈ u0, x.length ≤ capLen n) → (∀ x ∈ u1, x.length ≤ capLen n) →
    (packMPK g1 g2 u0 u1).length ≤ mpkLen n
  /-- `ctLen` dominates any canonically bounded `packCT`. -/
  ct_bound : ∀ n {c0 c1 c2},
    c0.length ≤ capLen n → c1.length ≤ capLen n → c2.length ≤ capLen n →
    (packCT c0 c1 c2).length ≤ ctLen n
  /-- Stage-1 query bound on length-bounded `mpk`. -/
  choose_q : ∀ n mpk, mpk.length ≤ mpkLen n →
    ProbOracleComp.IsQueryBounded (adv.choose n mpk) (qChoose n)
  /-- Stage-1 carried-state length bound on length-bounded `mpk`. -/
  choose_state : ∀ n mpk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : (List Bool × List Bool × List Bool) × List Bool),
    mpk.length ≤ mpkLen n →
    (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
    res.2.length ≤ stateLen n
  /-- Stage-2 query bound on length-bounded `(state, ct)`. -/
  guess_q : ∀ n state ct, state.length ≤ stateLen n → ct.length ≤ ctLen n →
    ProbOracleComp.IsQueryBounded (adv.guess n state ct) (qGuess n)

/-- A packed master public key has canonical Waters format when all embedded group elements are
valid encodings over `P` at description `dn` and both hash vectors have length `len + 1`. -/
@[expose] def IsCanonicalWatersMPK (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk : List Bool) : Prop :=
  ∃ (g1 : P.G₁.Carrier dn) (g2 : P.G₀.Carrier dn)
    (u0 : List (P.G₀.Carrier dn)) (u1 : List (P.G₁.Carrier dn)),
    mpk = packMPK (P.G₁.encode dn g1) (P.G₀.encode dn g2)
      (u0.map (P.G₀.encode dn)) (u1.map (P.G₁.encode dn)) ∧
    u0.length = len + 1 ∧ u1.length = len + 1

/-- Fixed-`n` encoding-length and oracle query-count bounds for an adaptive Waters IBE
adversary. -/
structure WatersAdvBoundsAt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (adv : IBEAdversaryOf (List Bool)) (n : ℕ) where
  /-- Common group-element encoding bound across `G₀`, `G₁`, and `G_T` at `n`. -/
  capLen : ℕ
  /-- Upper bound on packed master public key length at `n`. -/
  mpkLen : ℕ
  /-- Upper bound on packed ciphertext length at `n`. -/
  ctLen : ℕ
  /-- Upper bound on carried stage-1 adversary state length at `n`. -/
  stateLen : ℕ
  /-- Stage-1 key-extraction query bound at `n`. -/
  qChoose : ℕ
  /-- Stage-2 key-extraction query bound at `n`. -/
  qGuess : ℕ
  /-- `capLen` dominates every encoded `G₀` element at `n`. -/
  cap_g0 : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ capLen
  /-- `capLen` dominates every encoded `G₁` element at `n`. -/
  cap_g1 : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ capLen
  /-- `capLen` dominates every encoded `G_T` element at `n`. -/
  cap_gt : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ capLen
  /-- `mpkLen` dominates any canonically bounded `packMPK` at `n`. -/
  mpk_bound : ∀ {g1 g2 u0 u1},
    g1.length ≤ capLen → g2.length ≤ capLen →
    u0.length ≤ ℓ n + 1 → u1.length ≤ ℓ n + 1 →
    (∀ x ∈ u0, x.length ≤ capLen) → (∀ x ∈ u1, x.length ≤ capLen) →
    (packMPK g1 g2 u0 u1).length ≤ mpkLen
  /-- `ctLen` dominates any canonically bounded `packCT` at `n`. -/
  ct_bound : ∀ {c0 c1 c2},
    c0.length ≤ capLen → c1.length ≤ capLen → c2.length ≤ capLen →
    (packCT c0 c1 c2).length ≤ ctLen
  /-- Stage-1 query bound on canonical length-bounded `mpk` at `n`. -/
  choose_q : ∀ mpk, IsCanonicalWatersMPK P (d n) (ℓ n) mpk → mpk.length ≤ mpkLen →
    ProbOracleComp.IsQueryBounded (adv.choose n mpk) qChoose
  /-- Stage-1 carried-state length bound on canonical length-bounded `mpk` at `n`. -/
  choose_state : ∀ mpk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : (List Bool × List Bool × List Bool) × List Bool),
    IsCanonicalWatersMPK P (d n) (ℓ n) mpk → mpk.length ≤ mpkLen →
    (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
    res.2.length ≤ stateLen
  /-- Stage-2 query bound on length-bounded `(state, ct)` at `n`. -/
  guess_q : ∀ state ct, state.length ≤ stateLen → ct.length ≤ ctLen →
    ProbOracleComp.IsQueryBounded (adv.guess n state ct) qGuess

/-- Project a family-wide `WatersAdvBounds` certificate to a fixed security parameter `n`. -/
@[expose] def WatersAdvBounds.at {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ) :
    WatersAdvBoundsAt P d ℓ adv n where
  capLen := B.capLen n
  mpkLen := B.mpkLen n
  ctLen := B.ctLen n
  stateLen := B.stateLen n
  qChoose := B.qChoose n
  qGuess := B.qGuess n
  cap_g0 := B.cap_g0 n
  cap_g1 := B.cap_g1 n
  cap_gt := B.cap_gt n
  mpk_bound := B.mpk_bound n
  ct_bound := B.ct_bound n
  choose_q mpk _ hmpk := B.choose_q n mpk hmpk
  choose_state mpk State oracle s s' res _ hmpk hmem :=
    B.choose_state n mpk State oracle s s' res hmpk hmem
  guess_q := B.guess_q n

/-- Every uniform strict-PPT adaptive encoded-message IBE adversary satisfies `WatersAdvBounds`. -/
theorem watersAdvBounds_exists (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {adv : IBEAdversaryOf (List Bool)} (hadv : adv.IsPPT encBits) :
    Nonempty (WatersAdvBounds P d ℓ adv) := by
  obtain ⟨cq1, dq1, hq1⟩ := hadv.choose.query_bounds
  obtain ⟨cs1, ds1, hs1⟩ := hadv.choose.length_le
  obtain ⟨cq2, dq2, hq2⟩ := hadv.guess.query_bounds
  let capLen (n : ℕ) : ℕ :=
    P.G₀.elemLenBound (d n) + P.G₁.toFamily.elemLenBound (d n) + P.GT.toFamily.elemLenBound (d n)
  let mpkLen (n : ℕ) : ℕ := watersMPKLenOf (capLen n) (ℓ n)
  let ctLen (n : ℕ) : ℕ := watersCTLenOf (capLen n)
  let stateLen (n : ℕ) : ℕ := cs1 * (2 * n + mpkLen n + 4) ^ ds1
  let qChoose (n : ℕ) : ℕ := cq1 * (2 * n + mpkLen n + 4) ^ dq1
  let qGuess (n : ℕ) : ℕ := cq2 * (2 * n + 2 * stateLen n + ctLen n + 8) ^ dq2
  have _ := P.G₀.computableInPolyTime_elemLenBound hd
  have _ := P.G₁.toFamily.computableInPolyTime_elemLenBound hd
  have _ := P.GT.toFamily.computableInPolyTime_elemLenBound hd
  have hcap : ComputableInPolyTime capLen encUnary encUnary := by fun_prop
  have hmpk : ComputableInPolyTime mpkLen encUnary encUnary := by
    dsimp only [mpkLen, watersMPKLenOf]
    fun_prop
  have hct : ComputableInPolyTime ctLen encUnary encUnary := by
    dsimp only [ctLen, watersCTLenOf]
    fun_prop
  have hst : ComputableInPolyTime stateLen encUnary encUnary := by fun_prop
  refine ⟨⟨capLen, mpkLen, ctLen, stateLen, qChoose, qGuess, by fun_prop, by fun_prop,
    fun n x => (P.G₀.length_encode_le_elemLenBound (d n) x).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    fun n x => (P.G₁.toFamily.length_encode_le_elemLenBound (d n) x).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    fun n x => (P.GT.toFamily.length_encode_le_elemLenBound (d n) x).trans (Nat.le_add_left _ _),
    fun _ => length_packMPK_le_of_caps, fun _ => length_packCT_le_of_caps,
    fun n mpk hm => (hq1 n mpk).1.mono
      (Nat.mul_le_mul_left cq1 (Nat.pow_le_pow_left (by omega) dq1)),
    fun n mpk State oracle s s' res hm hmem =>
      (by
        rw [encIBEChoice, length_encProd, encBits_apply]
        exact Nat.le_add_left _ _ :
        res.2.length ≤ (encIBEChoice encBits res).length).trans <|
        (hs1 (n, mpk) State oracle s s' res hmem).trans <|
          Nat.mul_le_mul_left cs1 (Nat.pow_le_pow_left (by
            simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
            omega) ds1),
    fun n state ct hs hct => (hq2 (n, state, ct)).1.mono
      (Nat.mul_le_mul_left cq2 (Nat.pow_le_pow_left (by
        simp only [encGuessInput, length_encProd, encUnary_apply, List.length_replicate,
          encBits_apply]
        omega) dq2))⟩⟩

/-! ### Shared Group-Family Hash and Zip Algebra -/

/-- Evaluating `watersHashWord` on `zH • g :: List.ofFn (zT · • g)` yields the encoded group
element with exponent `zH + watersSumXT (List.ofFn (fun i => (zT i).val)) ident`. -/
private theorem watersHashWord_ofFn_smul (F : PrimeOrderGroupFamily) (dn : F.Desc) {len : ℕ}
    (zH : ZMod (F.order dn)) (zT : Fin len → ZMod (F.order dn)) (ident : List Bool) :
    watersHashWord F dn
      (F.encode dn (zH • F.generator dn) ::
        List.ofFn fun i => F.encode dn (zT i • F.generator dn)) ident =
      F.encode dn ((zH + (watersSumXT (List.ofFn fun i => (zT i).val) ident :
        ZMod (F.order dn))) • F.generator dn) := by
  have _ : NeZero (F.order dn) := ⟨(F.prime_order dn).ne_zero⟩
  have htl : (List.ofFn fun i => F.encode dn (zT i • F.generator dn)) =
      (List.map (fun z : ℕ => (z : ZMod (F.order dn)) • F.generator dn)
        (List.ofFn fun i => (zT i).val)).map (F.encode dn) :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← ZMod.natCast_zmod_val zH, htl, ← List.map_cons, watersHashWord_encode,
    watersTypedHash_smul, watersScalarHash_eq_nat, Nat.cast_add, ZMod.natCast_zmod_val]

private theorem watersHashWord_ofFn_affine (F : PrimeOrderGroupFamily) (dn : F.Desc) {len : ℕ}
    (kIdx m xH : ℕ) (xT : Fin len → ℕ) (a yH : ZMod (F.order dn))
    (yT : Fin len → ZMod (F.order dn)) (ident : List Bool) :
    let q := F.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i => (xT i : ZMod q) * a + yT i
    watersHashWord F dn
      (F.encode dn (zH • F.generator dn) ::
        List.ofFn fun i => F.encode dn (zT i • F.generator dn)) ident =
      F.encode dn (((watersSimFMod q kIdx m xH (List.ofFn xT) ident : ZMod q) * a +
        (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) • F.generator dn) := by
  have _ : NeZero (F.order dn) := ⟨(F.prime_order dn).ne_zero⟩
  intro q fH zH zT
  rw [watersHashWord_ofFn_smul, watersScalarHash_linear q len a xT yT zT (fun _ => rfl)]
  congr 2
  rw [zmod_watersSimFMod]
  dsimp only [zH, fH]
  rw [add_mul, add_add_add_comm]

private theorem map_zip_smul_zmod_val (F : PrimeOrderGroupFamily) (dn : F.Desc) {len : ℕ}
    (a : ZMod (F.order dn)) (xT : List ℕ) (yT : Fin len → ℕ) :
    ((xT.zip (List.ofFn yT)).map fun p => F.add (dn,
        F.smul (dn, p.1, F.encode dn (a • F.generator dn)),
        F.smul (dn, p.2, F.encode dn (F.generator dn)))) =
      (xT.zip (List.ofFn fun i : Fin len => (yT i : ZMod (F.order dn)).val)).map fun p =>
        F.add (dn, F.smul (dn, p.1, F.encode dn (a • F.generator dn)),
          F.smul (dn, p.2, F.encode dn (F.generator dn))) := by
  have _ : NeZero (F.order dn) := ⟨(F.prime_order dn).ne_zero⟩
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode,
    ZMod.natCast_zmod_val]

private theorem smul_add_encode_affine (F : PrimeOrderGroupFamily) (dn : F.Desc)
    (a y : ZMod (F.order dn)) (x : ℕ) :
    F.add (dn, F.smul (dn, x, F.encode dn (a • F.generator dn)),
        F.smul (dn, y.val, F.encode dn (F.generator dn))) =
      F.encode dn (((x : ZMod (F.order dn)) * a + y) • F.generator dn) := by
  have _ : NeZero (F.order dn) := ⟨(F.prime_order dn).ne_zero⟩
  rw [F.smul_encode, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, ← mul_smul, ← add_smul]

private theorem map_zip_affine_encode (F : PrimeOrderGroupFamily) (dn : F.Desc) {len : ℕ}
    (a : ZMod (F.order dn)) (xT : Fin len → ℕ) (yT : Fin len → ZMod (F.order dn)) :
    ((List.ofFn xT).zip (List.ofFn fun i => (yT i).val)).map (fun p =>
        F.add (dn, F.smul (dn, p.1, F.encode dn (a • F.generator dn)),
          F.smul (dn, p.2, F.encode dn (F.generator dn)))) =
      List.ofFn fun i : Fin len =>
        F.encode dn (((xT i : ZMod (F.order dn)) * a + yT i) • F.generator dn) :=
  List.ext_getElem (by simp) fun i _ _ => by
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, smul_add_encode_affine]

/-! ### Uniform-Exponent Real IBE Game and Closeness Bound -/

private def watersSetupDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (a b zH : ZMod (P.G₀.order dn)) (zT : Fin len → ZMod (P.G₀.order dn)) :
    List Bool × List Bool :=
  let g1Pub := P.G₁.encode dn (a • P.G₁.generator dn)
  let g2Pub := P.G₀.encode dn (b • P.G₀.generator dn)
  let mskElem := P.G₀.encode dn ((a * b) • P.G₀.generator dn)
  let uZero := P.G₀.encode dn (zH • P.G₀.generator dn) ::
    List.ofFn fun i => P.G₀.encode dn (zT i • P.G₀.generator dn)
  let uOne := P.G₁.encode dn (zH • P.G₁.generator dn) ::
    List.ofFn fun i => P.G₁.encode dn (zT i • P.G₁.generator dn)
  (packMPK g1Pub g2Pub uZero uOne, packMSK mskElem uZero)

private noncomputable def watersSetupUnif (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len : ℕ) : PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun b =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun zH =>
        (PMF.uniformOfFintype (Fin len → ZMod (P.G₀.order dn))).map fun zT =>
          watersSetupDet P dn len a b zH zT

private noncomputable def watersKeyGenDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk ident : List Bool) (r : ZMod (P.G₀.order dn)) : List Bool :=
  if ident.length == len then
    let hZero := watersHashWord P.G₀ dn (mskUZero msk) ident
    let d1 := P.G₀.add (dn, mskSecretWord msk, P.G₀.smul (dn, r.val, hZero))
    let d2 := P.G₀.smul (dn, r.val, P.G₀.encode dn (P.G₀.generator dn))
    packSK d1 d2
  else []

private noncomputable def watersKeyGenUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk ident : List Bool) : PMF (List Bool) :=
  if ident.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).map (watersKeyGenDet P dn len msk ident)
  else PMF.pure []

private noncomputable def watersEncryptDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk ident mWord : List Bool) (t : ZMod (P.G₀.order dn)) : List Bool :=
  if ident.length == len then
    let hOne := watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident
    let pairGT := P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk)
    let c0 := P.GT.add (dn, mWord, P.GT.smul (dn, t.val, pairGT))
    let c1 := P.G₁.smul (dn, t.val, P.G₁.encode dn (P.G₁.generator dn))
    let c2 := P.G₁.smul (dn, t.val, hOne)
    packCT c0 c1 c2
  else []

private noncomputable def watersEncryptUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk ident mWord : List Bool) : PMF (List Bool) :=
  if ident.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).map (watersEncryptDet P dn len mpk ident mWord)
  else PMF.pure []

private noncomputable def ibeKeyOracleUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk : List Bool) (request : Unit × List Bool) (queried : List (List Bool)) :
    PMF (List Bool × List (List Bool)) :=
  (watersKeyGenUnif P dn len msk request.2).map fun sk => (sk, request.2 :: queried)

/-- Real Waters encoded-message IBE game with exact uniform `ZMod q` exponents. -/
noncomputable def watersIBEUnifGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool) (adv : IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) : Game :=
  (watersSetupUnif P (d n) (ℓ n)).bind fun keys =>
    (ProbOracleComp.runWith (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
      (adv.choose n keys.1) []).bind fun out1 =>
    if watersValidEncoded P d ℓ isElemT n keys.1
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true then
      (watersEncryptUnif P (d n) (ℓ n) keys.1 (choiceId out1)
        (if bit then choiceMsg₁ out1 else choiceMsg₀ out1)).bind fun ct =>
      (ProbOracleComp.runWith (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
        (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
        out2.1 && !(out2.2.contains (choiceId out1))
    else PMF.pure false

private theorem isCanonicalWatersMPK_watersSetupDet (P : PairingGroupFamily)
    (dn : P.G₀.Desc) (len : ℕ) (a b zH : ZMod (P.G₀.order dn))
    (zT : Fin len → ZMod (P.G₀.order dn)) :
    IsCanonicalWatersMPK P dn len (watersSetupDet P dn len a b zH zT).1 :=
  ⟨a • P.G₁.generator dn, b • P.G₀.generator dn,
    zH • P.G₀.generator dn :: List.ofFn fun i => zT i • P.G₀.generator dn,
    zH • P.G₁.generator dn :: List.ofFn fun i => zT i • P.G₁.generator dn, by
      simp only [watersSetupDet, List.map_cons, List.map_ofFn, Function.comp_def],
    by simp, by simp⟩

private theorem IsCanonicalWatersMPK.length_le_with {P : PairingGroupFamily} {dn : P.G₀.Desc}
    {len cap mpkLen : ℕ} {mpk : List Bool} (hcanon : IsCanonicalWatersMPK P dn len mpk)
    (hG₀ : ∀ x : P.G₀.Carrier dn, (P.G₀.encode dn x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier dn, (P.G₁.encode dn x).length ≤ cap)
    (hbound : ∀ {g1 g2 u0 u1}, g1.length ≤ cap → g2.length ≤ cap →
      u0.length ≤ len + 1 → u1.length ≤ len + 1 →
      (∀ x ∈ u0, x.length ≤ cap) → (∀ x ∈ u1, x.length ≤ cap) →
      (packMPK g1 g2 u0 u1).length ≤ mpkLen) :
    mpk.length ≤ mpkLen := by
  rcases hcanon with ⟨g1, g2, u0, u1, rfl, hu0, hu1⟩
  exact hbound (hG₁ g1) (hG₀ g2) (by simp [hu0]) (by simp [hu1])
    (fun _ hx => by rcases List.mem_map.mp hx with ⟨x, _, rfl⟩; exact hG₀ x)
    (fun _ hx => by rcases List.mem_map.mp hx with ⟨x, _, rfl⟩; exact hG₁ x)

/-- Any canonical Waters MPK over `P` at `(dn, len)` with group encodings bounded by `cap` has
bit length at most `watersMPKLenOf cap len`. -/
theorem IsCanonicalWatersMPK.length_le_of_caps {P : PairingGroupFamily} {dn : P.G₀.Desc}
    {len cap : ℕ} {mpk : List Bool} (hcanon : IsCanonicalWatersMPK P dn len mpk)
    (hG₀ : ∀ x : P.G₀.Carrier dn, (P.G₀.encode dn x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier dn, (P.G₁.encode dn x).length ≤ cap) :
    mpk.length ≤ watersMPKLenOf cap len :=
  hcanon.length_le_with hG₀ hG₁ length_packMPK_le_of_caps

private theorem IsCanonicalWatersMPK.length_le {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {adv : IBEAdversaryOf (List Bool)} {n : ℕ}
    (B : WatersAdvBoundsAt P d ℓ adv n) {mpk : List Bool}
    (hcanon : IsCanonicalWatersMPK P (d n) (ℓ n) mpk) :
    mpk.length ≤ B.mpkLen :=
  hcanon.length_le_with B.cap_g0 B.cap_g1 B.mpk_bound

private theorem watersEncryptDet_ct_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n)
    (a b zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n)))
    (ident : List Bool) {mWord : List Bool} (mLog : P.GT.Carrier (d n))
    (hm : mWord = P.GT.encode (d n) mLog) (t : ZMod (P.G₀.order (d n))) :
    (watersEncryptDet P (d n) (ℓ n) (watersSetupDet P (d n) (ℓ n) a b zH zT).1
      ident mWord t).length ≤ B.ctLen := by
  dsimp only [watersEncryptDet, watersSetupDet]
  split_ifs with hc
  · simp only [mpkG2Zero_packMPK, mpkG1One_packMPK, mpkUOne_packMPK, P.pairEncoded_encode, hm,
      watersHashWord_ofFn_smul P.G₁.toFamily (d n) zH zT ident,
      P.GT.smul_encode, P.GT.add_encode, P.G₁.smul_encode]
    exact B.ct_bound (B.cap_gt _) (B.cap_g1 _) (B.cap_g1 _)
  · simp

private theorem valid_challenge_msg_encode {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {n : ℕ} {mpk ident m0 m1 : List Bool}
    (hv : watersValidEncoded P d ℓ isElemT n mpk (ident, m0) (ident, m1) = true) (bit : Bool) :
    ident.length = ℓ n ∧ ∃ mLog : P.GT.Carrier (d n),
      (if bit then m1 else m0) = P.GT.encode (d n) mLog := by
  simp only [watersValidEncoded, Bool.and_eq_true, beq_iff_eq] at hv
  exact ⟨hv.1.1.1, by
    cases bit
    · exact hisElem_sound _ m0 hv.1.2
    · exact hisElem_sound _ m1 hv.2⟩

private theorem closeTo_sampleExp_head_tail {α : Type*} (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (n len : ℕ) (f : ZMod (P.G₀.order dn) → (Fin len → ZMod (P.G₀.order dn)) → PMF α) :
    CloseTo ((P.G₀.sampleExp n dn).eval.bind fun zH =>
        (PMF.iid (P.G₀.sampleExp n dn).eval len).bind fun zT => f zH (fun i => zT i))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun zH =>
        (PMF.uniformOfFintype (Fin len → ZMod (P.G₀.order dn))).bind fun zT => f zH zT)
      (((1 + len : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hmap : ((P.G₀.sampleExp n dn).eval.bind fun zH =>
        (PMF.iid (P.G₀.sampleExp n dn).eval len).bind fun zT => f zH (fun i => zT i)) =
      ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod (P.G₀.order dn))).bind fun zH =>
        (PMF.iid ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod (P.G₀.order dn))) len).bind
          fun zT => f zH zT := by
    simp only [PMF.iid_map, PMF.bind_map, Function.comp_def]
  rw [hmap]
  have h := (P.G₀.closeTo_uniform_sampleExp n dn).symm.bind fun zH _ =>
    ((P.G₀.closeTo_uniform_sampleExp n dn).symm.iid len).bind fun zT _ => CloseTo.refl (f zH zT)
  simpa only [PMF.iid_uniformOfFintype] using h.mono (le_of_eq (by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_zero]))

private theorem closeTo_sampleExp_map {α : Type*} (F : PrimeOrderGroupFamily) (n : ℕ) (dn : F.Desc)
    {f : ℕ → α} {g : ZMod (F.order dn) → α} (hfg : ∀ r : ℕ, f r = g r) :
    CloseTo ((F.sampleExp n dn).eval.bind fun r => PMF.pure (f r))
      ((PMF.uniformOfFintype (ZMod (F.order dn))).map g)
      (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [show ((F.sampleExp n dn).eval.bind fun r => PMF.pure (f r)) =
      ((F.sampleExp n dn).eval.map (↑· : ℕ → ZMod (F.order dn))).map g from by
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hfg]]
  exact (F.closeTo_uniform_sampleExp n dn).symm.map g

private theorem closeTo_of_nat_mul_unit {α : Type*} {μ ν : PMF α} {k₁ k₂ k n : ℕ}
    (h : CloseTo μ ν (((k₁ : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
      ((k₂ : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))) (hk : k₁ + k₂ = k) :
    CloseTo μ ν (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  refine h.mono (le_of_eq ?_)
  rw [← add_mul, ← Nat.cast_add, hk, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]

private theorem closeTo_twoStage_ibe {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool)
    {S : Type} {o₁ o₂ : Unit × List Bool → StateT S PMF (List Bool)} {s₀ : S} {mpk : List Bool}
    (hcanon : IsCanonicalWatersMPK P (d n) (ℓ n) mpk)
    {ε : ℝ≥0∞} (kct : ℕ) (hstep : ∀ req st, CloseTo (o₁ req st) (o₂ req st) ε)
    {k₁ k₂ : (((List Bool × List Bool × List Bool) × List Bool) × S) → Game}
    (ct₁ ct₂ : List Bool → List Bool → PMF (List Bool))
    (post : (((List Bool × List Bool × List Bool) × List Bool) × S) → Bool × S → Bool)
    (hk₁ : ∀ out1, watersValidEncoded P d ℓ isElemT n mpk
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true →
      k₁ out1 = (ct₁ (choiceId out1) (if bit then choiceMsg₁ out1 else choiceMsg₀ out1)).bind
        fun ct => (ProbOracleComp.runWith o₁ (adv.guess n (choiceState out1) ct) out1.2).map
          (post out1))
    (hk₂ : ∀ out1, watersValidEncoded P d ℓ isElemT n mpk
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true →
      k₂ out1 = (ct₂ (choiceId out1) (if bit then choiceMsg₁ out1 else choiceMsg₀ out1)).bind
        fun ct => (ProbOracleComp.runWith o₂ (adv.guess n (choiceState out1) ct) out1.2).map
          (post out1))
    (hinvalid : ∀ out1, watersValidEncoded P d ℓ isElemT n mpk
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = false →
      k₁ out1 = k₂ out1)
    (hct : ∀ ident mWord, ident.length = ℓ n →
      (∃ m : P.GT.Carrier (d n), mWord = P.GT.encode (d n) m) →
      CloseTo (ct₁ ident mWord) (ct₂ ident mWord) ((kct : ℝ≥0∞) * ε) ∧
        ∀ ct ∈ (ct₂ ident mWord).support, ct.length ≤ B.ctLen) :
    CloseTo ((ProbOracleComp.runWith o₁ (adv.choose n mpk) s₀).bind k₁)
      ((ProbOracleComp.runWith o₂ (adv.choose n mpk) s₀).bind k₂)
      (((B.qChoose + kct + B.qGuess : ℕ) : ℝ≥0∞) * ε) := by
  have hmpk : mpk.length ≤ B.mpkLen := hcanon.length_le B
  refine ((ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
    (B.choose_q mpk hcanon hmpk) s₀).bind (δ := (kct : ℝ≥0∞) * ε + (B.qGuess : ℝ≥0∞) * ε)
    fun out1 hout1 => ?_).mono (le_of_eq ?_)
  · by_cases hv : watersValidEncoded P d ℓ isElemT n mpk
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true
    · rw [hk₁ out1 hv, hk₂ out1 hv]
      obtain ⟨hident, hm⟩ := valid_challenge_msg_encode hisElem_sound hv bit
      have hstate : (choiceState out1).length ≤ B.stateLen :=
        B.choose_state mpk _ o₂ s₀ out1.2 out1.1 hcanon hmpk hout1
      obtain ⟨hctClose, hctLen⟩ := hct (choiceId out1) _ hident hm
      exact hctClose.bind fun ct hctMem =>
        (ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
          (B.guess_q (choiceState out1) ct hstate (hctLen ct hctMem)) out1.2).map (post out1)
    · rw [hinvalid out1 (Bool.eq_false_iff.mpr hv)]
      exact (CloseTo.refl _).mono zero_le
  · rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul, add_assoc]

/-- Replacing approximate `sampleExp` exponents by exact uniform `ZMod q` exponents in the real
Waters IND-ID-CPA game changes distinguishing advantage by at most `(4 + ℓ + Q₁ + Q₂) / 2^n`. -/
theorem advantage_privateIBEGameOn_watersIBEUnifGame_le_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool) :
    Game.advantage (privateIBEGameOn (watersValidEncoded P d ℓ isElemT) (watersEncodedIBE P d ℓ)
        adv.toPrivate bit n).eval
      (watersIBEUnifGame P d ℓ isElemT adv bit n) ≤
      ((4 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  have _ : NeZero (P.G₀.order (d n)) := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
  rw [privateIBEGameOn_toPrivate]
  simp only [watersIBEUnifGame, ProbComp.eval_bind, watersEncodedIBE,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  have hsetup : CloseTo (ProbComp.eval (watersSetup P d ℓ n)) (watersSetupUnif P (d n) (ℓ n))
      (((3 + ℓ n : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    let sE := (P.G₀.sampleExp n (d n)).eval.map (↑· : ℕ → ZMod (P.G₀.order (d n)))
    have ha := (P.G₀.closeTo_uniform_sampleExp n (d n)).symm
    rw [show ProbComp.eval (watersSetup P d ℓ n) =
        sE.bind fun a => sE.bind fun b => (P.G₀.sampleExp n (d n)).eval.bind fun zH =>
          (PMF.iid (P.G₀.sampleExp n (d n)).eval (ℓ n)).bind fun zT =>
            PMF.pure (watersSetupDet P (d n) (ℓ n) a b zH (fun i => zT i)) by
      simp only [sE, watersSetup, watersSetupDet, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_replicate_iid, PMF.bind_map, Function.comp_def,
        List.map_cons, List.map_ofFn, P.G₀.smul_encode, P.G₁.smul_encode, Nat.cast_mul]]
    refine (ha.bind fun a _ => ha.bind fun b _ =>
      closeTo_sampleExp_head_tail P (d n) n (ℓ n)
        (fun zH zT => PMF.pure (watersSetupDet P (d n) (ℓ n) a b zH zT))).mono (le_of_eq ?_)
    rw [show 3 + ℓ n = 1 + (1 + (1 + ℓ n)) by omega]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  refine closeTo_of_nat_mul_unit (k₂ := B.qChoose + 1 + B.qGuess)
    (hsetup.bind fun keys hk => ?_) (by omega)
  simp only [watersSetupUnif, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
  rcases hk with ⟨a, _, b, _, zH, _, zT, _, rfl⟩
  let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
  refine closeTo_twoStage_ibe hisElem_sound B bit
    (isCanonicalWatersMPK_watersSetupDet P (d n) (ℓ n) a b zH zT) 1 (fun req q => by
      change CloseTo ((ibeKeyOracle (watersEncodedIBE P d ℓ) n keys.2 req).run q).eval _ _
      simp only [run_ibeKeyOracle, watersEncodedIBE, watersKeyGen,
        ibeKeyOracleUnif, watersKeyGenUnif]
      split_ifs with hc
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
          PMF.map_comp]
        refine closeTo_sampleExp_map P.G₀ n (d n) fun r => ?_
        simp only [Function.comp_def, watersKeyGenDet, hc, ↓reduceIte, keys, watersSetupDet,
          mskUZero_packMSK, watersHashWord_ofFn_smul, P.G₀.smul_encode, ZMod.natCast_zmod_val]
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
        exact (CloseTo.refl _).mono bot_le)
    (fun ident mW => ProbComp.eval (watersEncryptEncoded P d ℓ n keys.1 ident mW))
    (watersEncryptUnif P (d n) (ℓ n) keys.1)
    (fun out1 out2 => out2.1 && !(out2.2.contains (choiceId out1)))
    (fun out1 hv => by
      simp only [choiceId, choiceMsg₀, choiceMsg₁, choiceState] at hv ⊢
      simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def, keys])
    (fun out1 hv => by simp only [hv, ↓reduceIte, keys])
    (fun out1 hv => by
      simp only [choiceId, choiceMsg₀, choiceMsg₁] at hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]) ?_
  rintro ident mWord hident ⟨mLog, hmW⟩
  refine ⟨?_, fun ct hct => ?_⟩
  · simp only [watersEncryptEncoded, watersEncryptUnif, hident, beq_self_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, Nat.cast_one, one_mul]
    refine closeTo_sampleExp_map P.G₀ n (d n) fun t => ?_
    simp only [watersEncryptDet, hident, beq_self_eq_true, ↓reduceIte, keys, watersSetupDet,
      mpkUOne_packMPK, mpkG2Zero_packMPK, mpkG1One_packMPK, P.pairEncoded_encode,
      watersHashWord_ofFn_smul P.G₁.toFamily (d n) zH zT ident,
      P.GT.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  · simp only [watersEncryptUnif, hident, beq_self_eq_true, ↓reduceIte,
      PMF.mem_support_map_iff] at hct
    rcases hct with ⟨t, _, rfl⟩
    exact watersEncryptDet_ct_len P B a b zH zT ident mLog hmW t

/-! ### Uniform-Exponent DBDH Distinguisher Game and Closeness Bound -/

private noncomputable def watersSimCallerUnifM (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n mMod : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ZMod (P.G₀.order dn)) (yT : Fin len → ZMod (P.G₀.order dn)) : WatersSimCaller P :=
  let q := P.G₀.order dn
  let g0Word := P.G₀.encode dn (P.G₀.generator dn)
  let g1Word := P.G₁.encode dn (P.G₁.generator dn)
  let u0Word := P.G₀.encode dn (a • P.G₀.generator dn)
  let u1Word := P.G₁.encode dn (a • P.G₁.generator dn)
  let v0Word := P.G₀.encode dn (b • P.G₀.generator dn)
  let fH := (xH + (q - (kIdx * mMod) % q)) % q
  let yTList := List.ofFn fun i => (yT i).val
  let u0Head := P.G₀.add (dn, P.G₀.smul (dn, fH, u0Word), P.G₀.smul (dn, yH.val, g0Word))
  let u1Head := P.G₁.add (dn, P.G₁.smul (dn, fH, u1Word), P.G₁.smul (dn, yH.val, g1Word))
  let u0Tail := (xT.zip yTList).map fun p =>
    P.G₀.add (dn, P.G₀.smul (dn, p.1, u0Word), P.G₀.smul (dn, p.2, g0Word))
  let u1Tail := (xT.zip yTList).map fun p =>
    P.G₁.add (dn, P.G₁.smul (dn, p.1, u1Word), P.G₁.smul (dn, p.2, g1Word))
  ⟨n, dn, v0Word, packMPK u1Word v0Word (u0Head :: u0Tail) (u1Head :: u1Tail),
    kIdx, mMod, xH, xT, yH.val, yTList, u0Head :: u0Tail⟩

private noncomputable def watersSimKeyHandlerUnif (P : PairingGroupFamily) (len : ℕ)
    (c : WatersSimCaller P) (request : Unit × List Bool) (state : WatersSimState) :
    PMF (List Bool × WatersSimState) :=
  if request.2.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r : ZMod (P.G₀.order c.desc) =>
      let res := watersSimKeyWord P c request.2 r.val
      (res.1, ⟨state.aborted || res.2, request.2 :: state.queried⟩)
  else
    PMF.pure ([], ⟨state.aborted, request.2 :: state.queried⟩)

private noncomputable def watersSimBody (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) : Game :=
  let dn := d n
  let q := P.G₀.order dn
  let caller := watersSimCallerUnifM P dn (ℓ n) n (Cslib.Probability.dyadicSize (M_bound n))
    a b kIdx.val xH.val (List.ofFn fun i => (xT i).val) yH yT
  (ProbOracleComp.runWith (watersSimKeyHandlerUnif P (ℓ n) caller)
    (adv.choose n caller.mpk) ⟨false, []⟩).bind fun out1 =>
  let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
    (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
    (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) caller.yH caller.yT (choiceId out1)
  (ProbOracleComp.runWith (watersSimKeyHandlerUnif P (ℓ n) caller)
    (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
    !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n caller.mpk
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) &&
      !(out2.2.queried.contains (choiceId out1)) &&
      (watersSimFMod q caller.kIdx caller.mMod caller.xH caller.xT (choiceId out1) == 0) &&
      out2.1

/-- Real Decision BDH distinguisher game with exact uniform `ZMod q` exponents. -/
noncomputable def watersDBDHDistinguisherUnifGame (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  let q := P.G₀.order (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
          (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind fun xH =>
            (PMF.uniformOfFintype (Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind
              fun xT =>
              (PMF.uniformOfFintype (ZMod q)).bind fun yH =>
                (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT =>
                  watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT

private theorem watersSimCallerUnifM_eq_watersSetupDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let keys := watersSetupDet P dn len a b zH zT
    c.mpk = keys.1 ∧ c.u0Words = mskUZero keys.2 := by
  dsimp only [watersSimCallerUnifM, watersSetupDet]
  rw [smul_add_encode_affine P.G₀,
    show P.G₁.add (dn, _, _) = _ from smul_add_encode_affine P.G₁.toFamily dn a yH _,
    map_zip_affine_encode P.G₀,
    show ((List.ofFn xT).zip _).map _ = _ from map_zip_affine_encode P.G₁.toFamily dn a xT yT,
    mskUZero_packMSK]
  exact ⟨rfl, rfl⟩

private theorem watersSimCallerNat_equiv (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (ℓ M_bound : ℕ → ℕ) (n : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : Fin (ℓ n) → ℕ)
    (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let cNat := watersSimBuild P M_bound n dn (P.G₀.encode dn (a • P.G₀.generator dn))
      (P.G₁.encode dn (a • P.G₁.generator dn)) (P.G₀.encode dn (b • P.G₀.generator dn))
      kIdx xH (List.ofFn xT) yH (List.ofFn yT)
    let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH (List.ofFn xT) yH (fun i => yT i)
    cNat.mpk = cUnif.mpk ∧
    (∀ ident r, watersSimKeyWord P cNat ident r =
      watersSimKeyWord P cUnif ident (r : ZMod (P.G₀.order dn)).val) ∧
    (∀ ident, (cNat.yH + watersSumXT cNat.yT ident) % P.G₀.order dn =
      (cUnif.yH + watersSumXT cUnif.yT ident) % P.G₀.order dn) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro m cNat cUnif
  have heqv := watersSimCallerUnifM_eq_watersSetupDet P dn (ℓ n) n m kIdx xH xT a b yH
    (fun i => yT i)
  have hu0 : cNat.u0Words = cUnif.u0Words := by
    dsimp only [cNat, cUnif, m, watersSimBuild, watersSimCallerUnifM]
    rw [map_zip_smul_zmod_val P.G₀ dn a (List.ofFn xT) yT]
    simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val]
  have hmpk : cNat.mpk = cUnif.mpk := by
    dsimp only [cNat, cUnif, m, watersSimBuild, watersSimCallerUnifM]
    rw [map_zip_smul_zmod_val P.G₀ dn a (List.ofFn xT) yT,
      map_zip_smul_zmod_val P.G₁.toFamily dn a (List.ofFn xT) yT]
    simp only [P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  have hjMod (ident : List Bool) :
      (cNat.yH + watersSumXT cNat.yT ident) % P.G₀.order dn =
        (cUnif.yH + watersSumXT cUnif.yT ident) % P.G₀.order dn := by
    have hz : ((yH + watersSumXT (List.ofFn yT) ident : ℕ) : ZMod (P.G₀.order dn)) =
        (((yH : ZMod (P.G₀.order dn)).val +
          watersSumXT (List.ofFn fun i => (yT i : ZMod (P.G₀.order dn)).val) ident : ℕ) :
            ZMod (P.G₀.order dn)) := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val, watersSumXT_mod_zmod]
    simpa only [cNat, cUnif, watersSimBuild, watersSimCallerUnifM, ZMod.val_natCast] using
      congrArg ZMod.val hz
  refine ⟨hmpk, fun ident r => ?_, hjMod⟩
  dsimp only [watersSimKeyWord]
  rw [show cNat.desc = dn from rfl, show cUnif.desc = dn from rfl, hu0, hjMod ident, heqv.2]
  dsimp only [cNat, cUnif, m, watersSimBuild, watersSimCallerUnifM, watersSetupDet]
  rw [mskUZero_packMSK, watersHashWord_ofFn_smul]
  simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val]

/-- Replacing approximate `sampleExp` exponents by exact uniform `ZMod q` exponents in the real
DBDH distinguisher game shifts distinguishing advantage by at most `(1 + ℓ + Q₁ + Q₂) / 2^n`. -/
theorem advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool) :
    Game.advantage (P.dbdhRealGame (fun k => PMF.pure (d k))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv bit) n)
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) ≤
      ((1 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  let dn := d n
  let q := P.G₀.order dn
  let m := Cslib.Probability.dyadicSize (M_bound n)
  dsimp only [PairingGroupFamily.dbdhRealGame, Game.withSetup, watersDBDHDistinguisherUnifGame]
  rw [PMF.pure_bind, eval_dbdhRealExperiment]
  refine CloseTo.bind_right _ fun a _ => CloseTo.bind_right _ fun b _ =>
    CloseTo.bind_right _ fun c _ => ?_
  simp only [watersDBDHDistinguisher, watersSimSetup, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_replicate_iid, ProbComp.eval_sampleDyadicIndex, PMF.iid_uniformOfFintype,
    PMF.iid_map, ProbOracleComp.eval_run_interpret_eq_runWith, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_map, Function.comp_def]
  refine CloseTo.bind_right _ fun kIdx _ => CloseTo.bind_right _ fun xH _ =>
    CloseTo.bind_right _ fun xT _ => ?_
  refine closeTo_of_nat_mul_unit (k₁ := B.qChoose + 0 + B.qGuess) (CloseTo.trans ?_
    (closeTo_sampleExp_head_tail P dn n (ℓ n)
      (watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT))) (by omega)
  refine CloseTo.bind_right _ fun yH _ => CloseTo.bind_right _ fun yT _ => ?_
  let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx.val xH.val
    (List.ofFn fun i => (xT i).val) yH (fun i => yT i)
  have heq := watersSimCallerNat_equiv P (d n) ℓ M_bound n a b kIdx.val xH.val
    (fun i => (xT i).val) yH yT
  dsimp only [watersSimBody]
  rw [heq.1]
  let mkCT (ident mW : List Bool) := watersSimChallengeCT P dn
    (P.G₁.encode dn (c • P.G₁.generator dn)) (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
    mW cUnif.yH cUnif.yT ident
  refine closeTo_twoStage_ibe hisElem_sound B bit
    ((watersSimCallerUnifM_eq_watersSetupDet P dn (ℓ n) n m kIdx.val xH.val
      (fun i => (xT i).val) a b yH (fun i => yT i)).1.symm ▸
      isCanonicalWatersMPK_watersSetupDet P dn (ℓ n) a b _ _) 0
    (fun req st => by
      dsimp only [watersSimKeyHandler, watersSimKeyHandlerUnif, watersSimBuild]
      split_ifs with hc
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure]
        exact closeTo_sampleExp_map P.G₀ n dn fun r =>
          congrArg (fun res : List Bool × Bool =>
            (res.1, WatersSimState.mk (st.aborted || res.2) (req.2 :: st.queried)))
            (heq.2.1 req.2 r)
      · simp only [ProbComp.eval_pure]
        exact (CloseTo.refl _).mono bot_le)
    (fun ident mW => PMF.pure (mkCT ident mW)) (fun ident mW => PMF.pure (mkCT ident mW))
    (fun out1 out2 => !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n cUnif.mpk
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) &&
      !(out2.2.queried.contains (choiceId out1)) &&
      (watersSimFMod q cUnif.kIdx cUnif.mMod cUnif.xH cUnif.xT (choiceId out1) == 0) && out2.1)
    (fun out1 _ => by
      dsimp only [mkCT, watersSimChallengeCT, PMF.map, Function.comp_def]
      rw [PMF.pure_bind, heq.2.2]
      rfl)
    (fun out1 _ => by rw [PMF.pure_bind])
    (fun out1 hv => by
      dsimp only [cUnif, m, dn] at hv ⊢
      simp only [hv, Bool.and_false, Bool.false_and, PMF.map, Function.comp_def, PMF.bind_const]) ?_
  rintro ident mWord _ ⟨mLog, hmW⟩
  refine ⟨by simpa only [Nat.cast_zero, zero_mul] using CloseTo.refl _, fun ct hct => ?_⟩
  rcases (PMF.mem_support_pure_iff _ _).mp hct with rfl
  simp only [mkCT, watersSimChallengeCT, dn, hmW, P.GT.add_encode, P.G₁.smul_encode]
  exact B.ct_bound (B.cap_gt _) (B.cap_g1 _) (B.cap_g1 _)

/-! ### Exact Algebraic Coupling and Identical-Until-Bad Trace Equivalence -/

private theorem watersSimKeyWord_eq_keyGenDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) (ident : List Bool) (hlen : ident.length = len)
    (r : ZMod (P.G₀.order dn))
    (hf : watersSimFMod (P.G₀.order dn) kIdx m xH (List.ofFn xT) ident ≠ 0) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let msk := (watersSetupDet P dn len a b zH zT).2
    let fZ : ZMod q := (watersSimFMod q kIdx m xH (List.ofFn xT) ident : ZMod q)
    watersSimKeyWord P c ident r.val =
      (watersKeyGenDet P dn len msk ident (r - b * fZ⁻¹), false) := by
  have _ : Fact (P.G₀.order dn).Prime := ⟨P.G₀.prime_order dn⟩
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT c msk fZ
  have hlt : watersSimFMod q kIdx m xH (List.ofFn xT) ident < q :=
    Nat.mod_lt _ (P.G₀.prime_order dn).pos
  have hfZ_ne : fZ ≠ 0 := fun h0 =>
    hf (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ q).mp h0) hlt)
  have hinvF : (BinaryGcd.modInv (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q : ZMod q) =
      fZ⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (P.G₀.prime_order dn).pos
      ((P.G₀.prime_order dn).coprime_iff_not_dvd.mpr fun hd =>
        hf (Nat.eq_zero_of_dvd_of_lt hd hlt)).symm, ZMod.natCast_zmod_val]
  dsimp only [watersSimKeyWord, watersKeyGenDet]
  rw [show c.desc = dn from rfl, show watersSimFMod q c.kIdx c.mMod c.xH c.xT ident =
      watersSimFMod q kIdx m xH (List.ofFn xT) ident from rfl, beq_false_of_ne hf,
    (watersSimCallerUnifM_eq_watersSetupDet P dn len n m kIdx xH xT a b yH yT).2]
  dsimp only [c, msk, watersSimCallerUnifM, watersSetupDet]
  rw [mskUZero_packMSK, mskSecretWord_packMSK,
    watersHashWord_ofFn_affine P.G₀ dn kIdx m xH xT a yH yT ident]
  dsimp only [q] at hinvF ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, hlen, beq_self_eq_true, Prod.mk.injEq, and_true,
    P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
    Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, hinvF, ← mul_smul, ← add_smul]
  refine congrArg₂ packSK (congrArg (P.G₀.encode dn) (congrArg (· • _) ?_))
    (congrArg (P.G₀.encode dn) (congrArg (· • _) (by rw [sub_eq_add_neg, neg_mul, mul_comm b])))
  dsimp only [fZ, q]
  linear_combination (a * b) * inv_mul_cancel₀ hfZ_ne

private noncomputable def realLoggingKeyHandler (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len kIdx mMod xH : ℕ) (xT : List ℕ) (msk : List Bool)
    (request : Unit × List Bool) (state : WatersSimState) : PMF (List Bool × WatersSimState) :=
  let q := P.G₀.order dn
  if request.2.length == len then
    let fZero := watersSimFMod q kIdx mMod xH xT request.2 == 0
    (watersKeyGenUnif P dn len msk request.2).map fun sk =>
      (sk, ⟨state.aborted || fZero, request.2 :: state.queried⟩)
  else
    PMF.pure ([], ⟨state.aborted, request.2 :: state.queried⟩)

private theorem identicalUntilBad_watersSim_realLogging (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let msk := (watersSetupDet P dn len a b zH zT).2
    ProbOracleComp.IdenticalUntilBad
      (watersSimKeyHandlerUnif P len c)
      (realLoggingKeyHandler P dn len kIdx m xH (List.ofFn xT) msk)
      (fun st => st.aborted = true) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT c msk
  refine OracleComp.IdenticalUntilBad.probOracleComp ⟨?_, ?_, ?_⟩
  · intro qry st _ res st' hst'
    dsimp only [watersSimKeyHandlerUnif, realLoggingKeyHandler]
    by_cases hlen : qry.2.length = len
    · simp only [hlen, beq_self_eq_true, ↓reduceIte, watersKeyGenUnif]
      by_cases hf : watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 = 0
      · refine ((PMF.apply_eq_zero_iff _ _).mpr fun hm => ?_).trans
          ((PMF.apply_eq_zero_iff _ _).mpr fun hm => ?_).symm
        · rcases (PMF.mem_support_map_iff _ _ _).mp hm with ⟨_, _, hprod⟩
          exact hst' (by simpa only [watersSimKeyWord, c, watersSimCallerUnifM,
            show P.G₀.order dn = q from rfl, hf, beq_self_eq_true, ↓reduceIte, Bool.or_true] using
            (congrArg (fun p : List Bool × WatersSimState => p.2.aborted) hprod).symm)
        · rcases (PMF.mem_support_map_iff _ _ _).mp hm with ⟨_, _, hprod⟩
          exact hst' (by simpa only [q, hf, beq_self_eq_true, Bool.or_true] using
            (congrArg (fun p : List Bool × WatersSimState => p.2.aborted) hprod).symm)
      · refine congrArg (fun p : PMF (List Bool × WatersSimState) => p (res, st')) ?_
        dsimp only [q] at hf
        simp only [beq_false_of_ne hf, PMF.map_comp, Function.comp_def]
        rw [← PMF.uniformOfFintype_map_equiv
          (Equiv.subRight (b * (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 : ZMod q)⁻¹)),
          PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun r =>
          congrArg (fun res : List Bool × Bool =>
            (res.1, WatersSimState.mk (st.aborted || res.2) (qry.2 :: st.queried)))
            (watersSimKeyWord_eq_keyGenDet P dn len n m kIdx xH xT a b yH yT qry.2 hlen r hf))
    · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte]
  · intro req s hs x hx
    dsimp only [watersSimKeyHandlerUnif] at hx
    split_ifs at hx
    · exact ((PMF.mem_support_map_iff _ _ _).mp hx).elim fun _ ⟨_, he⟩ => by simp [← he, hs]
    · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ hs
  · intro req s hs x hx
    dsimp only [realLoggingKeyHandler] at hx
    split_ifs at hx
    · exact ((PMF.mem_support_map_iff _ _ _).mp hx).elim fun _ ⟨_, he⟩ => by simp [← he, hs]
    · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ hs

/-- Joint outcome of the exact-uniform Waters IBE game: whether the adversary won, its chosen
challenge identity, and the full list of queried identities. -/
structure WatersOutcome where
  /-- Whether the adversary won (valid challenge, unqueried challenge identity, output `true`). -/
  win : Bool
  /-- Challenge identity produced by the adversary's first stage. -/
  challengeId : List Bool
  /-- All identities queried to the key-extraction oracle across both stages. -/
  queried : List (List Bool)

private noncomputable def watersOutcomeStep (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    PMF WatersOutcome :=
  let dn := d n
  let keys := watersSetupDet P dn (ℓ n) a b zH zT
  (ProbOracleComp.runWith (ibeKeyOracleUnif P dn (ℓ n) keys.2)
    (adv.choose n keys.1) []).bind fun out1 =>
  if watersValidEncoded P d ℓ isElemT n keys.1
      (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true then
    let ct := watersEncryptDet P dn (ℓ n) keys.1 (choiceId out1)
      (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) c
    (ProbOracleComp.runWith (ibeKeyOracleUnif P dn (ℓ n) keys.2)
      (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
      ⟨out2.1 && !(out2.2.contains (choiceId out1)), choiceId out1, out2.2⟩
  else PMF.pure ⟨false, choiceId out1, out1.2⟩

/-- Joint outcome `WatersOutcome` of the exact-uniform real Waters IBE game. -/
noncomputable def watersOutcomePMF (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    PMF WatersOutcome :=
  let q := P.G₀.order (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (ZMod q)).bind fun zH =>
          (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
            watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT

/-- The real uniform-exponent IBE game is the `WatersOutcome.win` marginal of `watersOutcomePMF`. -/
theorem watersIBEUnifGame_eq_watersOutcome (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    watersIBEUnifGame P d ℓ isElemT adv bit n =
      (watersOutcomePMF P d ℓ isElemT adv bit n).map WatersOutcome.win := by
  dsimp only [watersIBEUnifGame, watersSetupUnif, watersOutcomePMF, watersOutcomeStep]
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_))
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun zH => ?_)
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun zT => ?_)
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun out1 => ?_)
  by_cases hv : watersValidEncoded P d ℓ isElemT n (watersSetupDet P (d n) (ℓ n) a b zH zT).1
      (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true
  · simp only [watersValidEncoded, Bool.and_eq_true] at hv
    simp only [watersEncryptUnif, watersValidEncoded, hv, Bool.and_self, ↓reduceIte,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.bind_const]

private noncomputable def watersRealLogBody (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) : PMF Bool :=
  let dn := d n
  let q := P.G₀.order dn
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let xTList := List.ofFn fun i => (xT i).val
  let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
  let keys := watersSetupDet P dn (ℓ n) a b ((fH : ZMod q) * a + yH)
    (fun i => (xT i : ZMod q) * a + yT i)
  let oLog := realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2
  (ProbOracleComp.runWith oLog (adv.choose n keys.1) ⟨false, []⟩).bind fun out1 =>
    let ct := watersEncryptDet P dn (ℓ n) keys.1 (choiceId out1)
      (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) c
    (ProbOracleComp.runWith oLog (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
      !out2.2.aborted &&
        watersValidEncoded P d ℓ isElemT n keys.1
          (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) &&
        !(out2.2.queried.contains (choiceId out1)) &&
        (watersSimFMod q kIdx.val m xH.val xTList (choiceId out1) == 0) && out2.1

private theorem watersSimBody_eq_realLogBody_true (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    (watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) true =
      (watersRealLogBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) true := by
  have _ : NeZero (P.G₀.order (d n)) := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let keys := watersSetupDet P (d n) (ℓ n) a b
    ((((xH.val + (P.G₀.order (d n) - (kIdx.val * m) % P.G₀.order (d n))) % P.G₀.order (d n) : ℕ) :
      ZMod (P.G₀.order (d n))) * a + yH) (fun i => (xT i : ZMod (P.G₀.order (d n))) * a + yT i)
  have hib := identicalUntilBad_watersSim_realLogging P (d n) (ℓ n) n m kIdx.val xH.val
    (fun i => (xT i).val) a b yH yT
  dsimp only [watersSimBody, watersRealLogBody, PMF.map]
  simp only [PMF.bind_apply, PMF.pure_apply, Function.comp_def, mul_ite, mul_one, mul_zero,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun out1 => tsum_congr fun out2 => ?_
  have hmpkEq := (watersSimCallerUnifM_eq_watersSetupDet P (d n) (ℓ n) n m kIdx.val xH.val
    (fun i => (xT i).val) a b yH yT).1
  dsimp only [m] at hmpkEq
  simp only [hmpkEq]
  refine ite_congr rfl (fun hcond => ?_) (fun _ => rfl)
  simp only [eq_comm (a := true), Bool.and_eq_true, Bool.not_eq_true', watersValidEncoded,
    beq_iff_eq] at hcond
  have hna2 : ¬out2.2.aborted = true := Bool.eq_false_iff.mp hcond.1.1.1.1
  by_cases hna1 : out1.2.aborted = true
  · have hzero {h : Unit × List Bool → StateT WatersSimState PMF (List Bool)}
        (hab : ∀ q s, s.aborted = true → ∀ x ∈ (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m)) h q s).support, x.2.aborted = true)
        (prog : FunctionOracleComp Unit Bool) : ProbOracleComp.runWith h prog out1.2 out2 = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hm => by
        rw [ProbOracleComp.runWith_eq_run_interpret] at hm
        exact hna2 (OracleComp.bad_of_mem_support_run hab _ hna1 out2 hm)
    rw [hzero hib.absorb_first, hzero hib.absorb_second, mul_zero, mul_zero]
  · let cU := watersSimCallerUnifM P (d n) (ℓ n) n (Cslib.Probability.dyadicSize (M_bound n)) a b
      kIdx.val xH.val (List.ofFn fun i => (xT i).val) yH yT
    have hct : watersSimChallengeCT P (d n) (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
        (P.GT.encode (d n) ((a * b * c) • P.GT.generator (d n)))
        (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) cU.yH cU.yT (choiceId out1) =
        watersEncryptDet P (d n) (ℓ n) keys.1 (choiceId out1)
          (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) c := by
      dsimp only [cU, watersSimChallengeCT, watersSimCallerUnifM, watersEncryptDet, keys,
        watersSetupDet, m]
      simp only [hcond.1.1.1.2.1.1.1, beq_self_eq_true, ↓reduceIte, mpkG2Zero_packMPK,
        mpkG1One_packMPK, mpkUOne_packMPK, P.pairEncoded_encode,
        P.pair_smul_generator_smul_generator]
      rw [watersHashWord_ofFn_affine P.G₁.toFamily (d n) kIdx.val
        (Cslib.Probability.dyadicSize (M_bound n)) xH.val (fun i => (xT i).val) a yH yT]
      simp only [hcond.1.2, Nat.cast_zero, zero_mul, zero_add, P.GT.smul_encode, P.G₁.smul_encode,
        ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ← mul_smul, mul_comm c, mul_comm b a]
    dsimp only [cU] at hct
    rw [hct, hib.run_apply (adv.choose n keys.1) ⟨false, []⟩ out1.1 out1.2 hna1,
      hib.run_apply (adv.guess n (choiceState out1) _) out1.2 out2.1 out2.2 hna2]

private theorem watersRealLogBody_eq_outcomeStep (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    let q := P.G₀.order (d n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i => (xT i : ZMod q) * a + yT i
    let xTList := List.ofFn fun i => (xT i).val
    watersRealLogBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT =
      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map fun r =>
        r.win && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val xTList r.challengeId r.queried := by
  intro q m fH zH zT xTList
  let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
  let oLog := realLoggingKeyHandler P (d n) (ℓ n) kIdx.val m xH.val xTList keys.2
  let inv (st : WatersSimState) : Prop :=
    st.aborted = st.queried.any fun qry =>
      qry.length == ℓ n && watersSimFMod q kIdx.val m xH.val xTList qry == 0
  have hinvStep {α : Type} :=
    ProbOracleComp.runWith_invariant (α := α) oLog inv fun req s hs a s' hstep => by
    dsimp only [oLog, realLoggingKeyHandler] at hstep
    split_ifs at hstep with hl
    · rcases (PMF.mem_support_map_iff _ _ _).mp hstep with ⟨_, _, ⟨rfl, rfl⟩⟩
      simpa only [inv, List.any_cons, hl, Bool.true_and, ← hs] using Bool.or_comm _ _
    · rcases (PMF.mem_support_pure_iff _ _).mp hstep with ⟨rfl, rfl⟩
      simp only [inv, List.any_cons, Bool.eq_false_iff.mpr hl, Bool.false_and, Bool.false_or, hs]
  have hmapQ {α : Type} := ProbOracleComp.runWith_map_state (α := α) oLog
    (ibeKeyOracleUnif P (d n) (ℓ n) keys.2) WatersSimState.queried fun req s => by
      dsimp only [oLog, realLoggingKeyHandler, ibeKeyOracleUnif, watersKeyGenUnif]
      split_ifs <;> simp only [PMF.map_comp, PMF.pure_map, Function.comp_def]
  dsimp only [watersRealLogBody, watersOutcomeStep]
  rw [PMF.map_bind, ← hmapQ (adv.choose n keys.1) ⟨false, []⟩, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out1 ho1 => ?_
  have hab1 := hinvStep (adv.choose n keys.1) ⟨false, []⟩ rfl out1.1 out1.2 ho1
  dsimp only [Function.comp_def, choiceId, choiceMsg₀, choiceMsg₁, choiceState]
  by_cases hv : watersValidEncoded P d ℓ isElemT n keys.1
      (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) = true
  · dsimp only [keys, q, m, fH, zH, zT] at hv ⊢
    simp only [hv, ↓reduceIte, Bool.and_true]
    rw [← hmapQ (adv.guess n out1.1.2 _) out1.2, PMF.map_comp, PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun out2 ho2 => ?_
    dsimp only [Function.comp_def, goodWatersSeedPred, q, m, xTList]
    rw [hinvStep (adv.guess n out1.1.2 _) out1.2 hab1 out2.1 out2.2 ho2, List.any_eq_not_all_not,
      Bool.not_not]
    simp only [q, m, xTList, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]
  · dsimp only [keys, q, m, fH, zH, zT] at hv ⊢
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, PMF.pure_map]
    exact PMF.map_const _ false

/-- **Decoupling theorem**: the uniform-exponent real Decision BDH distinguisher acceptance
probability equals the expectation over `watersOutcomePMF` of winning and drawing a good partition
seed. -/
theorem watersDBDHDistinguisherUnifGame_eq_watersOutcome (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) true =
      ((watersOutcomePMF P d ℓ isElemT adv bit n).bind fun r =>
        if r.win then
          ((PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
            (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind fun xH =>
              (PMF.uniformOfFintype
                  (Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))).map
                fun xT => goodWatersSeedPred (P.G₀.order (d n)) (ℓ n) kIdx.val
                  (Cslib.Probability.dyadicSize (M_bound n)) xH.val (List.ofFn fun i => (xT i).val)
                  r.challengeId r.queried)
        else PMF.pure false) true := by
  refine congrArg (fun p : PMF Bool => p true) ?_
  let q := P.G₀.order (d n)
  let m := Cslib.Probability.dyadicSize (M_bound n)
  dsimp only [watersDBDHDistinguisherUnifGame, watersOutcomePMF]
  simp only [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
    congrArg (PMF.bind _) (funext fun c => ?_)))
  have hbody kIdx xH xT yH yT := PMF.ext_bool
    (watersSimBody_eq_realLogBody_true P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT)
  simp_rw [hbody, watersRealLogBody_eq_outcomeStep]
  let F (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n))) (xH : Fin m) (xT : Fin (ℓ n) → Fin m)
      zH zT :=
    (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map fun r =>
      r.win && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val (List.ofFn fun i => (xT i).val)
        r.challengeId r.queried
  have hrelabel kIdx (xH : Fin m) (xT : Fin (ℓ n) → Fin m) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun yH =>
        (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT =>
          F kIdx xH xT ((((xH.val + (q - (kIdx.val * m) % q)) % q : ℕ) : ZMod q) * a + yH)
            (fun i => (xT i : ZMod q) * a + yT i)) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun zH =>
        (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT => F kIdx xH xT zH zT) :=
    (PMF.uniformOfFintype_bind_equiv (Equiv.addLeft _) _).trans <|
      congrArg (PMF.bind _) (funext fun zH =>
        PMF.uniformOfFintype_bind_equiv
          (Equiv.addLeft fun i : Fin (ℓ n) => (xT i : ZMod q) * a) (F kIdx xH xT zH))
  dsimp only [F, q, m] at hrelabel
  simp_rw [hrelabel]
  simp only [PMF.map, Function.comp_def]
  have swap3 {α β γ δ ε : Type} (p1 : PMF α) (p2 : PMF β) (p3 : PMF γ) (p4 : PMF δ)
      (f : α → β → γ → δ → PMF ε) :
      (p1.bind fun x1 => p2.bind fun x2 => p3.bind fun x3 => p4.bind fun x4 => f x1 x2 x3 x4) =
        p4.bind fun x4 => p1.bind fun x1 => p2.bind fun x2 => p3.bind fun x3 => f x1 x2 x3 x4 :=
    (congrArg (PMF.bind p1) (funext fun x1 =>
      (congrArg (PMF.bind p2) (funext fun x2 => PMF.bind_comm p3 p4 (f x1 x2))).trans
        (PMF.bind_comm p2 p4 fun x2 x4 => p3.bind fun x3 => f x1 x2 x3 x4))).trans
      (PMF.bind_comm p1 p4 fun x1 x4 => p2.bind fun x2 => p3.bind fun x3 => f x1 x2 x3 x4)
  rw [swap3]
  refine congrArg (PMF.bind _) (funext fun zH => ?_)
  rw [swap3]
  refine congrArg (PMF.bind _) (funext fun zT => ?_)
  rw [swap3]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  cases r.win <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    PMF.bind_const]

private theorem watersOutcomePMF_support_spec_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool)
    {r : WatersOutcome}
    (hr : r ∈ (watersOutcomePMF P d ℓ isElemT adv bit n).support) (hr1 : r.win = true) :
    r.challengeId.length = ℓ n ∧ ¬r.queried.contains r.challengeId ∧
      r.queried.length ≤ B.qChoose + B.qGuess := by
  simp only [watersOutcomePMF, watersOutcomeStep, PMF.mem_support_bind_iff] at hr
  rcases hr with ⟨a, _, b, _, c, _, zH, _, zT, _, ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩, ho1, hr'⟩
  dsimp only [choiceId, choiceMsg₀, choiceMsg₁, choiceState] at hr'
  let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
  have hqLen {α : Type} {prog : FunctionOracleComp Unit α} {Q : ℕ} (hq : prog.IsQueryBounded Q)
      {s s' : List (List Bool)} {res : α}
      (hmem : (res, s') ∈
        (ProbOracleComp.runWith (ibeKeyOracleUnif P (d n) (ℓ n) keys.2) prog s).support) :
      s'.length ≤ s.length + Q :=
    ProbOracleComp.IsCostBounded.measure_runWith_le hq _ List.length (fun _ _ _ _ hx => by
      rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨_, _, ⟨rfl, rfl⟩⟩
      exact le_rfl) hmem
  by_cases hv : watersValidEncoded P d ℓ isElemT n (watersSetupDet P (d n) (ℓ n) a b zH zT).1
      (ident, m0) (ident, m1) = true
  · simp only [hv, ↓reduceIte, PMF.mem_support_map_iff] at hr'
    rcases hr' with ⟨out2, ho2, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr1
    obtain ⟨hident, mLog, hm⟩ := valid_challenge_msg_encode hisElem_sound hv bit
    have hcanon := isCanonicalWatersMPK_watersSetupDet P (d n) (ℓ n) a b zH zT
    have hq1 := hqLen (B.choose_q keys.1 hcanon (hcanon.length_le B)) ho1
    have hq2 := hqLen (B.guess_q state1 _
      (B.choose_state keys.1 _ _ [] st1 _ hcanon (hcanon.length_le B) ho1)
      (watersEncryptDet_ct_len P B a b zH zT ident mLog hm c)) ho2
    exact ⟨hident, Bool.eq_false_iff.mp hr1.2, by
      simp only [List.length_nil, zero_add] at hq1
      dsimp only
      omega⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hr'
    exact absurd ((congrArg WatersOutcome.win hr').symm.trans hr1) Bool.false_ne_true

/-! ### Bellare–Ristenpart Advantage Decoupling and DBDH Sum Bounds -/

private theorem waters_decouple_bit_bound (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (b : Bool)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hqm : B.qChoose + B.qGuess ≤ Cslib.Probability.dyadicSize (M_bound n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.qChoose + B.qGuess : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    ((γ : ℝ) - (δ : ℝ)) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ∧
    ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ≤
      (γ : ℝ) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal := by
  intro L m γ δ
  have hm : 0 < m := Cslib.Probability.dyadicSize_pos _
  have hL : ℓ n < L := Cslib.Probability.lt_dyadicSize _
  have hδγ : δ ≤ γ := waters_delta_le_gamma (lt_of_le_of_lt (Nat.zero_le _) hL) hm hqm
  have hbit :
      ((γ - δ : ℝ≥0) : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true ≤
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ∧
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ≤
        (γ : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true := by
    rw [watersIBEUnifGame_eq_watersOutcome, watersDBDHDistinguisherUnifGame_eq_watersOutcome]
    simp only [PMF.map, PMF.bind_apply, PMF.pure_apply, Function.comp_def, ← ENNReal.tsum_mul_left]
    refine (fun h : ∀ r, _ ∧ _ =>
      ⟨tsum_le_tsum fun r => (h r).1, tsum_le_tsum fun r => (h r).2⟩) fun r => ?_
    by_cases hsupp : r ∈ (watersOutcomePMF P d ℓ isElemT adv b n).support
    · by_cases hr1 : r.win = true
      · obtain ⟨hident, hnq, hqlen⟩ :=
          watersOutcomePMF_support_spec_at P hisElem_sound B b hsupp hr1
        have : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) hL).ne'⟩
        have : NeZero m := ⟨hm.ne'⟩
        have hw := goodWatersSeed_prob_window hq hL hqm hident hnq hqlen
        simp only [hr1, ↓reduceIte, mul_one, mul_comm ((γ - δ : ℝ≥0) : ℝ≥0∞), mul_comm (γ : ℝ≥0∞)]
        exact ⟨mul_le_mul_of_nonneg_left hw.1 bot_le, mul_le_mul_of_nonneg_left hw.2 bot_le⟩
      · simp only [Bool.eq_false_iff.mpr hr1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          PMF.pure_apply, mul_zero, le_refl, and_self]
    · simp only [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul, mul_zero, le_refl, and_self]
  refine ⟨?_, ?_⟩
  · simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub hδγ] using
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) hbit.1
  · simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)) hbit.2

/-- Bellare–Ristenpart concrete advantage decoupling between the uniform-exponent real Waters
IBE game and the uniform-exponent DBDH distinguisher game at fixed security parameter `n`. -/
theorem waters_decouple_window_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.qChoose + B.qGuess : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    (γ : ℝ) * (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) ≤
      (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) + (δ : ℝ) := by
  intro L m γ δ
  by_cases hqm : B.qChoose + B.qGuess ≤ m
  · let u (b : Bool) : ℝ := ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal
    let v (b : Bool) : ℝ :=
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal
    have hreal (b : Bool) : ((γ : ℝ) - δ) * u b ≤ v b ∧ v b ≤ (γ : ℝ) * u b :=
      waters_decouple_bit_bound P hisElem_sound (M_bound := M_bound) B b hq hqm
    have hu (b : Bool) : u b ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
    rw [Game.coe_advantage, Game.coe_advantage]
    change (γ : ℝ) * |u false - u true| ≤ |v false - v true| + δ
    have hb (b₁ b₂ : Bool) : (γ : ℝ) * (u b₁ - u b₂) ≤ v b₁ - v b₂ + δ := by
      have h1 := (hreal b₁).1
      rw [sub_mul] at h1
      have hδu : (δ : ℝ) * u b₁ ≤ δ := mul_le_of_le_one_right (NNReal.coe_nonneg δ) (hu b₁)
      linarith [h1, (hreal b₂).2, hδu]
    rcases le_total (u false) (u true) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      linarith [hb true false, neg_le_abs (v false - v true)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hb false true, le_abs_self (v false - v true)]
  · have hγδ : (γ : ℝ) ≤ δ := by
      have hmpos : 0 < m := Cslib.Probability.dyadicSize_pos _
      have hLm : (0 : ℝ≥0) < ((L * m : ℕ) : ℝ≥0) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Cslib.Probability.dyadicSize_pos _) hmpos)
      refine NNReal.coe_le_coe.mpr ?_
      dsimp only [γ, δ]
      rw [inv_le_iff_one_le_mul₀ hLm, Nat.cast_mul (L * m) m, mul_comm, mul_div_assoc',
        mul_div_mul_left _ _ hLm.ne', one_le_div (Nat.cast_pos.mpr hmpos)]
      exact Nat.cast_le.mpr (Nat.lt_of_not_ge hqm).le
    exact ((mul_le_of_le_one_right (NNReal.coe_nonneg γ)
      (by exact_mod_cast Game.advantage_le_one _ _)).trans hγδ).trans
      (le_add_of_nonneg_left (NNReal.coe_nonneg _))

/-- Triangle inequality bounding the uniform-exponent DBDH distinguisher advantage by the two real
Decision BDH distinguisher advantages plus `2 * (1 + ℓ n + Q) / 2 ^ n` exponent slack. -/
theorem waters_dbdh_adv_sum_hi_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) :
    (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) ≤
      ((Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) : ℝ) +
      (Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) : ℝ)) +
      2 * (((1 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ) / 2 ^ n) := by
  let dReal (b : Bool) := P.dbdhRealGame (fun j => PMF.pure (d j))
    (watersDBDHDistinguisher P d ℓ M_bound isElemT adv b) n
  let dRand (b : Bool) := P.dbdhRandomGame (fun j => PMF.pure (d j))
    (watersDBDHDistinguisher P d ℓ M_bound isElemT adv b) n
  let u0 := watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n
  let u1 := watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n
  let e1 : ℝ≥0 := ((1 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n
  have htri : Game.advantage u0 u1 ≤
      e1 + Game.advantage (dReal false) (dRand false) +
        Game.advantage (dReal true) (dRand true) + e1 :=
    (Game.advantage_triangle u0 (dReal true) u1).trans <| add_le_add
      ((Game.advantage_triangle u0 (dRand false) (dReal true)).trans <| add_le_add
        ((Game.advantage_triangle u0 (dReal false) (dRand false)).trans <| add_le_add
          ((Game.advantage_comm u0 (dReal false)).trans_le
            (advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at P M_bound hisElem_sound
              B false)) le_rfl)
        (by
          dsimp only [dRand]
          rw [dbdhRandomGame_watersDBDHDistinguisher_eq P d ℓ M_bound isElemT hisElem_sound adv n,
            Game.advantage_comm]))
      (advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at P M_bound hisElem_sound B true)
  have htriR := NNReal.coe_le_coe.mpr (htri.trans_eq (by
    rw [add_assoc e1, add_comm e1, add_assoc, ← two_mul]))
  simpa only [u0, u1, dReal, dRand, e1, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using htriR

end Cslib.Crypto.WatersIBE
