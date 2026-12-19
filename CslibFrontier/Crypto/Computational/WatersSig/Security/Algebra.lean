/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Crypto.Computational.WatersSig.Counting
public import CslibFrontier.Crypto.Computational.WatersSig.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Waters (2005) Signatures: Programmable-Hash Embedding and Word-Level Simulator Primitives

Internal algebraic and word-level simulator layer for the Waters (2005) adaptive EUF-CMA security
reduction (`CslibFrontier/Crypto/Computational/WatersSig/Security.lean`):

* Polynomial-time modular Waters hash evaluation (`watersFMod` via `watersJMod`) bridged to `ZMod p`
  and `watersF_intCast_eq_zero_iff`.
* Wire structures (`WatersSimParams`, `WatersSimCaller`) and word-level simulator primitives
  (`watersSimPKWord`, `watersSimReplyWord`, `watersSimWordStep`, `watersSimReplay`,
  `watersCDHWordFinish`, `watersCDHWordTail`, `watersCDHWordTailGame`) with strict-PPT certificates.
* The bundled mathematical embedding `WatersEmbed` with Layer-A identities for public-key equality
  (`WatersEmbed.watersSimPKWord_eq`), shifted signing simulation
  (`WatersEmbed.watersSimReplyWord_eq_realSig`), and CDH extraction
  (`WatersEmbed.watersCDHWordFinish_eq_cdh`).

## Main definitions

* `Cslib.Crypto.Waters.WatersSimParams`, `Cslib.Crypto.Waters.encWatersSimParams`,
  `Cslib.Crypto.Waters.WatersSimCaller`, `Cslib.Crypto.Waters.encWatersSimCaller`: simulator wire
  structures and bit-string encodings.
* `Cslib.Crypto.Waters.watersPKOf`, `Cslib.Crypto.Waters.watersCoinsLen`,
  `Cslib.Crypto.Waters.watersRunCoins`, `Cslib.Crypto.Waters.watersRealSigWord`,
  `Cslib.Crypto.Waters.watersPKLenBound`: shared key, replay, signature, and length helpers.
* `Cslib.Crypto.Waters.watersSimPKWord`, `Cslib.Crypto.Waters.watersSimReplyWord`,
  `Cslib.Crypto.Waters.watersSimWordStep`, `Cslib.Crypto.Waters.watersSimReplay`,
  `Cslib.Crypto.Waters.watersCDHWordFinish`, `Cslib.Crypto.Waters.watersCDHWordTail`,
  `Cslib.Crypto.Waters.watersCDHWordTailGame`: word-level simulator algorithms and CDH win game.
* `Cslib.Crypto.Waters.WatersEmbed`: bundled Waters programmable-hash embedding context.

## Main results

* `Cslib.Crypto.Waters.isPPTOn_watersSimReplay`,
  `Cslib.Crypto.Waters.computableInPolyTime_watersCDHWordFinish`: efficiency certificates.
* `Cslib.Crypto.Waters.watersKeyPairOfExps_pk_eq`,
  `Cslib.Crypto.Waters.eval_watersSign_eq_realSig`,
  `Cslib.Crypto.Waters.length_watersPK_le_of_bound`: real key/signature and length bridges.
* `Cslib.Crypto.Waters.WatersEmbed.watersSimPKWord_eq`,
  `Cslib.Crypto.Waters.WatersEmbed.watersSimReplyWord_eq_realSig`,
  `Cslib.Crypto.Waters.WatersEmbed.watersCDHWordFinish_eq_cdh`: Layer-A simulator and CDH
  extraction identities.
-/

public section

namespace Cslib.Crypto.Waters

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-! ### Polytime modular Waters sums -/

private theorem foldl_waters_add_init {α : Type} (f : α → ℕ) (cond : α → Bool) (l : List α)
    (init : ℕ) :
    l.foldl (fun acc p => if cond p then acc + f p else acc) init =
      init + l.foldl (fun acc p => if cond p then acc + f p else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    cases cond a
    · exact ih init
    · simp only [↓reduceIte, zero_add]
      rw [ih (init + f a), ih (f a)]
      omega

private theorem foldl_waters_natCast {p : ℕ} (init : ℕ) (xs : List ℕ) (msg : List Bool) :
    (((msg.zip xs).foldl (fun acc t => if t.1 then acc + t.2 else acc) init : ℕ) : ZMod p) =
      (msg.zip (xs.map (Nat.cast : ℕ → ZMod p))).foldl
        (fun acc t => if t.1 then acc + t.2 else acc) (init : ZMod p) := by
  induction msg generalizing init xs with
  | nil => rfl
  | cons b msg ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      cases b with
      | false => exact ih init xs
      | true => simpa only [↓reduceIte, Nat.cast_add] using ih (init + x) xs

@[local fun_prop] private theorem computableInPolyTime_watersJMod_order
    (P : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → P.Desc} {y' : α → ℕ} {ys : α → List ℕ} {msg : α → List Bool}
    (hd : ComputableInPolyTime d enc P.encDesc)
    (hy' : ComputableInPolyTime y' enc encNat)
    (hys : ComputableInPolyTime ys enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersJMod (y' a) (ys a) (P.order (d a)) (msg a))
      enc encNat := by
  let p (a : α) : ℕ := P.order (d a)
  let stepFn (pVal acc : ℕ) (t : Bool × ℕ) : ℕ := if t.1 then (acc + t.2) % pVal else acc
  have hp : ComputableInPolyTime p enc encNat := P.computableInPolyTime_order.comp hd
  refine @ComputableInPolyTime.foldlWith_nat_le α (Bool × ℕ) ℕ enc (encProd encBool encNat)
    (encList (encProd encBool encNat)) encNat _ _ p (fun a => (msg a).zip (ys a))
    (fun a => y' a % p a) p stepFn hp (by realize_ppt) (by realize_ppt) hp
    (by realize_ppt [stepFn])
    (fun a => (Nat.mod_lt _ (P.prime_order (d a)).pos).le) (fun a acc t _ hacc => ?_)
  dsimp only [stepFn]
  split_ifs
  · exact (Nat.mod_lt _ (P.prime_order (d a)).pos).le
  · exact hacc

private def watersFMod (m k x' : ℕ) (xs : List ℕ) (p : ℕ) (msg : List Bool) : ℕ :=
  (watersJMod x' xs p msg + (p - (k * m) % p)) % p

@[local fun_prop] private theorem computableInPolyTime_watersFMod_order
    (P : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → P.Desc} {m k x' : α → ℕ} {xs : α → List ℕ} {msg : α → List Bool}
    (hd : ComputableInPolyTime d enc P.encDesc)
    (hm : ComputableInPolyTime m enc encNat) (hk : ComputableInPolyTime k enc encNat)
    (hx' : ComputableInPolyTime x' enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersFMod (m a) (k a) (x' a) (xs a) (P.order (d a)) (msg a))
      enc encNat := by
  realize_ppt [watersFMod]

private theorem watersFMod_lt {p m k x' : ℕ} (hp : 0 < p) (xs : List ℕ) (msg : List Bool) :
    watersFMod m k x' xs p msg < p :=
  Nat.mod_lt _ hp

private theorem watersFMod_cast_eq {p m k x' : ℕ} (hp : 0 < p)
    (xs : List ℕ) (msg : List Bool) :
    (watersFMod m k x' xs p msg : ZMod p) = (watersF m k x' xs msg : ZMod p) := by
  have : NeZero p := ⟨hp.ne'⟩
  unfold watersFMod watersF watersFNatSum
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, watersJMod_cast_eq,
    watersJ, ← foldl_waters_natCast, foldl_waters_add_init]
  push_cast
  ring

private theorem watersFMod_eq_zero_iff {p n K m k x' : ℕ} (hp : K * m ≤ p)
    (hk : k < K) (hnK : n < K) (hx' : x' < m) (xs : List ℕ) (hlen : xs.length = n)
    (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    watersFMod m k x' xs p msg = 0 ↔ watersF m k x' xs msg = 0 := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hx'
  have hpPos : 0 < p :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hk) hm) hp
  have : NeZero p := ⟨hpPos.ne'⟩
  rw [← watersF_intCast_eq_zero_iff hp hk hnK hx' xs hlen hxs msg,
    ← watersFMod_cast_eq hpPos xs msg]
  constructor
  · intro h
    simp [h]
  · intro hz
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      (watersFMod_lt hpPos xs msg)

private theorem watersJMod_val_cast_eq {p : ℕ} [NeZero p]
    (y' : ZMod p) (ys : List (ZMod p)) (msg : List Bool) :
    (watersJMod y'.val (ys.map ZMod.val) p msg : ZMod p) = watersJ y' ys msg := by
  rw [watersJMod_cast_eq, ZMod.natCast_zmod_val, List.map_map]
  simp [Function.comp_def]

/-! ### Shared real-world and budget helpers -/

/-- Canonical encoded Waters public key from group elements `(α • g, β • g, u', us)`. -/
@[expose] def watersPKOf (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (α β : ZMod (P.G₀.order d)) (u' : P.G₀.Carrier d) (us : List (P.G₀.Carrier d)) : List Bool :=
  let g := P.G₀.generator d
  encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
    P.G₀.encode d u', us.map (P.G₀.encode d)⟩

/-- Saved-coin tape length required by `(cCoins, degCoins)` on `(n, pkWord)`. -/
@[expose] def watersCoinsLen (cCoins degCoins n : ℕ) (pkWord : List Bool) : ℕ :=
  cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins

/-- Saved-coin replay of `machine` on `(n, pkWord)`. -/
@[expose] def watersRunCoins {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (n : ℕ) (pkWord coins : List Bool) : FunctionOracleComp Unit (List Bool) :=
  machine.runCoins (fun op word => ProbOracleComp.query (op, word))
    coins (encProd encUnary encBits (n, pkWord))

/-- Real Waters signature word on `(α, β, u', us, msg)` with randomness exponent `r`. -/
def watersRealSigWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) (u' : P.G₀.Carrier d) (us : List (P.G₀.Carrier d))
    (msg : List Bool) (r : ZMod (P.G₀.order d)) : List Bool :=
  let g := P.G₀.generator d
  encWatersSig ⟨P.G₀.encode d ((α * β) • g + r • watersHashElem P d u' us msg),
    P.G₀.encode d (r • g)⟩

/-- Bit-length upper bound on an encoded Waters public key with `n` bit-bases of length `≤ e`. -/
@[expose] def watersPKLenBound (e n : ℕ) : ℕ :=
  2 * n + 6 * e + n * (2 * e + 1) + 16

/-- Bound the bit-length of an encoded Waters public key from per-element encoding bounds. -/
theorem length_watersPK_le_of_bound {n e : ℕ} {g1 g2 u' : List Bool} {us : List (List Bool)}
    (hg1 : g1.length ≤ e) (hg2 : g2.length ≤ e) (hu' : u'.length ≤ e)
    (husLen : us.length = n) (hus : ∀ u ∈ us, u.length ≤ e) :
    (encWatersPK ⟨n, g1, g2, u', us⟩).length ≤ watersPKLenBound e n := by
  have hlist : (encList encBits us).length ≤ n * (2 * e + 1) :=
    length_encList_le_mul encBits husLen.le fun u hu => by
      simpa only [encBits_apply] using hus u hu
  dsimp only [watersPKLenBound]
  enc_len [encWatersPK_apply]

/-- Public key produced by `watersKeyPairOfExps` matches `watersPKOf` on the cast exponents. -/
theorem watersKeyPairOfExps_pk_eq (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (a b α' : ℕ) (αs : List ℕ) :
    let g := P.G₀.generator d
    let p := P.G₀.order d
    (watersKeyPairOfExps P n d a b α' αs).1 =
      watersPKOf P d n (a : ZMod p) (b : ZMod p) ((α' : ZMod p) • g)
        (αs.map fun αi : ℕ => (αi : ZMod p) • g) := by
  dsimp only [watersKeyPairOfExps, watersPKOf]
  rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode, list_smul_encode_gen]

/-- Evaluating `watersSign` on a `watersKeyPairOfExps` secret key produces `watersRealSigWord`. -/
theorem eval_watersSign_eq_realSig (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n a b α' : ℕ) (αs : List ℕ) (msg : List Bool) :
    let d := description n
    let g := P.G₀.generator d
    let sk := (watersKeyPairOfExps P n d a b α' αs).2
    ProbComp.eval (watersSign P description sk msg) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
        PMF.pure (watersRealSigWord P d (a : ZMod (P.G₀.order d)) (b : ZMod (P.G₀.order d))
          ((α' : ZMod (P.G₀.order d)) • g)
          (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • g) msg (r : ZMod (P.G₀.order d))) := by
  intro d g sk
  dsimp only [sk, watersSign, watersKeyPairOfExps]
  rw [watersSKDecoder.decode_enc]
  simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [watersRealSigWord, d, g]
  rw [P.G₀.smul_encode, P.G₀.smul_encode, list_smul_encode_gen, watersHashWord_encode_eq,
    DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.add_encode,
    P.G₀.smul_encode, Nat.cast_mul]

/-! ### Wire structures and deterministic word-level simulator primitives -/

/-- Wire-encoded Waters programmable-hash parameters `(k, m, x', xs, y', ys)`. -/
structure WatersSimParams where
  /-- Partition shift index `k`. -/
  k : ℕ
  /-- Partition modulus `m`. -/
  modM : ℕ
  /-- Constant partition coefficient `x'`. -/
  xPrime : ℕ
  /-- Bit-indexed partition coefficients `xs`. -/
  xs : List ℕ
  /-- Constant masking exponent `y'`. -/
  yPrime : ℕ
  /-- Bit-indexed masking exponents `ys`. -/
  ys : List ℕ

/-- Bit-string encoding for `WatersSimParams`. -/
enc_structure encWatersSimParams : WatersSimParams where
  k : encNat,
  modM : encNat,
  xPrime : encNat,
  xs : (encList encNat),
  yPrime : encNat,
  ys : (encList encNat)

/-- Wire caller state for replaying a saved-coin forger against the simulated signing oracle. -/
structure WatersSimCaller (P : PairingGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : P.G₀.Desc
  /-- Encoded challenge element `u = α • g`. -/
  leftWord : List Bool
  /-- Encoded embedded Waters public key. -/
  pkWord : List Bool
  /-- Forger's saved random coins. -/
  forgerCoins : List Bool
  /-- Programmable-hash parameters. -/
  params : WatersSimParams
  /-- Pre-sampled signing randomness bank. -/
  bank : List ℕ

/-- Bit-string encoding for `WatersSimCaller`. -/
enc_structure encWatersSimCaller (P : PairingGroupFamily) : WatersSimCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftWord : encBits,
  pkWord : encBits,
  forgerCoins : encBits,
  params : encWatersSimParams,
  bank : (encList encNat)

/-- Construct the embedded Waters public-key word from a DH challenge `(u, v)` and parameters. -/
@[expose] def watersSimPKWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (uWord vWord : List Bool) (params : WatersSimParams) : List Bool :=
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let uSafe := P.elem₀OrZero d uWord
  let vSafe := P.elem₀OrZero d vWord
  let p := P.G₀.order d
  let kmMod := (params.k * params.modM) % p
  let x'NegKm := (params.xPrime % p + (p - kmMod)) % p
  let u'Word := P.G₀.add (d, P.G₀.smul (d, params.yPrime, gWord),
    P.G₀.smul (d, x'NegKm, vSafe))
  let uWords := (params.ys.zip params.xs).map fun pPair =>
    P.G₀.add (d, P.G₀.smul (d, pPair.1, gWord), P.G₀.smul (d, pPair.2, vSafe))
  encWatersPK ⟨n, uSafe, vSafe, u'Word, uWords⟩

/-- Simulated signing reply word on message `msg` with randomness exponent `r`, returning `[]`
whenever `watersFMod = 0`. -/
def watersSimReplyWord (P : DecodablePairingGroupFamily)
    (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) (r : ℕ) : List Bool :=
  let d := caller.groupParameters
  let p := P.G₀.order d
  let fMod := watersFMod caller.params.modM caller.params.k caller.params.xPrime
    caller.params.xs p msg
  if fMod == 0 then []
  else
    let rMod := r % p
    let jMod := watersJMod caller.params.yPrime caller.params.ys (P.G₀.order d) msg
    let fInv := BinaryGcd.modInv fMod p
    let uSafe := P.elem₀OrZero d caller.leftWord
    let pk := watersPKDecoder.decode caller.pkWord
    let hWord := watersHashWord P d pk.uPrimeWord pk.uWords msg
    let negJFInv := (p - (jMod * fInv) % p) % p
    let negFInv := (p - fInv % p) % p
    let σ₁Word := P.G₀.add (d, P.G₀.smul (d, negJFInv, uSafe), P.G₀.smul (d, rMod, hWord))
    let σ₂Word := P.G₀.add (d, P.G₀.smul (d, negFInv, uSafe),
      P.G₀.smul (d, rMod, P.G₀.encode d (P.G₀.generator d)))
    encWatersSig ⟨σ₁Word, σ₂Word⟩

/-- `watersSimReplyWord` does not depend on the caller's `bank` field. -/
theorem watersSimReplyWord_bank_irrel (P : DecodablePairingGroupFamily)
    (caller : WatersSimCaller P.toPairingGroupFamily) (b : List ℕ) (msg : List Bool) (r : ℕ) :
    watersSimReplyWord P { caller with bank := b } msg r =
      watersSimReplyWord P caller msg r := by
  rfl

private theorem computableInPolyTime_watersSimReplyWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun (caller, msg, r) => watersSimReplyWord P caller msg r)
      (encProd (encWatersSimCaller P.toPairingGroupFamily) (encProd encBits encNat)) encBits := by
  realize_ppt [watersSimReplyWord]

/-- One stateful signing-oracle step consuming the head of the pre-sampled randomness bank on every
query and returning a simulated signature on `caller.secParam`-bit messages. -/
@[expose] def watersSimWordStep (P : DecodablePairingGroupFamily)
    (caller : WatersSimCaller P.toPairingGroupFamily) (request : Unit × List Bool)
    (remaining : List ℕ) : List Bool × List ℕ :=
  (if request.2.length == caller.secParam then
     watersSimReplyWord P caller request.2
       (remaining.headD 0 % P.G₀.order caller.groupParameters)
   else [], remaining.tail)

private theorem computableInPolyTime_watersSimWordStep (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun (caller, req, rem) => watersSimWordStep P caller req rem)
      (encHandlerCall (encWatersSimCaller P.toPairingGroupFamily) (encFinEnum Unit)
        (encList encNat))
      (encProd encBits (encList encNat)) := by
  have _ := computableInPolyTime_watersSimReplyWord P
  realize_ppt [encHandlerCall, watersSimWordStep]

/-- Replay a saved-coin forger `machine` against `watersSimWordStep` using `caller.bank`. -/
@[expose] noncomputable def watersSimReplay (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (caller : WatersSimCaller P.toPairingGroupFamily) : ProbComp (List Bool × List ℕ) :=
  (ProbOracleComp.runState
    (watersRunCoins machine caller.secParam caller.pkWord caller.forgerCoins)
    (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank

/-- `watersSimReplay` is uniformly strict PPT on `encWatersSimCaller`. -/
theorem isPPTOn_watersSimReplay (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    IsPPTOn (encWatersSimCaller P.toPairingGroupFamily) (encProd encBits (encList encNat))
      (watersSimReplay P machine) := by
  unfold watersSimReplay watersRunCoins
  obtain ⟨cR, dR, hlenR⟩ := (computableInPolyTime_watersSimReplyWord P).polyBounded_length.exists_le
  let argLen (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) : ℕ :=
    2 * ((encWatersSimCaller P.toPairingGroupFamily caller).length + 2 * msg.length +
      (encNat (P.G₀.order caller.groupParameters)).length + 8)
  let resources (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) : ℕ :=
    cR * (argLen caller msg + 1) ^ dR
  refine IsOraclePPTOn.isPPTOn_runState machine.isOraclePPTOn_runCoins
    (prepare := fun c : WatersSimCaller P.toPairingGroupFamily =>
      (c.forgerCoins, encProd encUnary encBits (c.secParam, c.pkWord)))
    (by realize_ppt) (computableInPolyTime_watersSimWordStep P).isPPTOn
    (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (resources := resources)
    (by realize_ppt [resources, argLen]) ?_
  intro caller request state _ result hres
  obtain rfl : result = watersSimWordStep P caller request state := by
    simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hres
  refine ⟨trivial, ?_, (length_encList_sublist encNat state.tail_sublist).trans
    (Nat.le_add_right _ _)⟩
  dsimp only [watersSimWordStep]
  split_ifs
  · let rMod := state.headD 0 % P.G₀.order caller.groupParameters
    have hrLe : (encNat rMod).length ≤ (encNat (P.G₀.order caller.groupParameters)).length :=
      length_encNat_mono (Nat.mod_lt _ (P.G₀.prime_order _).pos).le
    refine (hlenR (caller, request.2, rMod)).trans
      (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left ?_ dR))
    dsimp only [argLen]
    enc_len
  · exact Nat.zero_le _

/-- Word-level CDH extraction postprocessor `σ₁ - J(msg) • σ₂`. -/
def watersCDHWordFinish (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (params : WatersSimParams) (outWord : List Bool) : List Bool :=
  let p := P.G₀.order d
  let outPair := (Decoder.bits.pair Decoder.bits).decode outWord
  let sig := watersSigDecoder.decode outPair.2
  let σ₁Safe := P.elem₀OrZero d sig.sig1Word
  let σ₂Safe := P.elem₀OrZero d sig.sig2Word
  let jMod := watersJMod params.yPrime params.ys (P.G₀.order d) outPair.1
  let negJ := (p - jMod % p) % p
  P.G₀.add (d, σ₁Safe, P.G₀.smul (d, negJ, σ₂Safe))

/-- `watersCDHWordFinish` is polynomial-time computable. -/
theorem computableInPolyTime_watersCDHWordFinish (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun (d, params, outWord) => watersCDHWordFinish P d params outWord)
      (encProd P.G₀.encDesc (encProd encWatersSimParams encBits)) encBits := by
  realize_ppt [watersCDHWordFinish]

/-- Post-sampling tail of `watersCDHWordAdversary`: draws forger coins, replays `machine`, and
runs `watersCDHWordFinish`. -/
@[expose] noncomputable def watersCDHWordTail (P : DecodablePairingGroupFamily)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) (d : P.G₀.Desc) (uWord vWord : List Bool)
    (params : WatersSimParams) (bank : List ℕ) : ProbComp (List Bool) :=
  let pkWord := watersSimPKWord P n d uWord vWord params
  do
    let forgerCoins ← BitString.sampleList (watersCoinsLen cCoins degCoins n pkWord)
    let caller : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, uWord, pkWord, forgerCoins, params, bank⟩
    let simRes ← watersSimReplay P machine caller
    return watersCDHWordFinish P d params simRes.1

/-- Boolean CDH-extraction game for a single fixed `(α, β, params, bank)` tuple. -/
@[expose] noncomputable def watersCDHWordTailGame (P : DecodablePairingGroupFamily)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) (d : P.G₀.Desc) (α β : ZMod (P.G₀.order d))
    (params : WatersSimParams) (bank : List ℕ) : Game :=
  let g := P.G₀.generator d
  (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
    (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g)) params bank)).map fun guess =>
    decide (guess = P.G₀.encode d ((α * β) • g))

/-! ### Bundled Waters programmable-hash embedding and Layer-A identities -/

/-- Bundled Waters programmable-hash embedding context for a fixed group description `d`,
message length `n`, dyadic parameters `(K, m)`, DH exponents `(α, β)`, partition tuple
`(k, x', xs)`, and masking exponents `(y', ys)`. -/
structure WatersEmbed (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (n K m : ℕ) where
  /-- First DH challenge exponent `α`. -/
  α : ZMod (P.G₀.order d)
  /-- Second DH challenge exponent `β`. -/
  β : ZMod (P.G₀.order d)
  /-- Partition shift index `k < K`. -/
  k : Fin K
  /-- Constant partition coefficient `x' < m`. -/
  x' : Fin m
  /-- Bit-indexed partition coefficients `xs : Fin n → Fin m`. -/
  xs : Fin n → Fin m
  /-- Constant masking exponent `y'`. -/
  y' : ZMod (P.G₀.order d)
  /-- Bit-indexed masking exponents `ys : Fin n → ZMod (P.G₀.order d)`. -/
  ys : Fin n → ZMod (P.G₀.order d)

namespace WatersEmbed

variable {P : DecodablePairingGroupFamily} {d : P.G₀.Desc} {n K m : ℕ}

/-- Natural partition coefficient list `[xs 0, …, xs (n - 1)]`. -/
@[expose] def xsL (E : WatersEmbed P d n K m) : List ℕ :=
  List.ofFn fun i => (E.xs i).val

private def ysL (E : WatersEmbed P d n K m) : List (ZMod (P.G₀.order d)) :=
  List.ofFn E.ys

/-- Canonical natural masking exponent list `[(ys 0).val, …, (ys (n - 1)).val]`. -/
@[expose] def ysValL (E : WatersEmbed P d n K m) : List ℕ :=
  List.ofFn fun i => (E.ys i).val

/-- Embedded constant exponent `y' + β * (x' - k * m)`. -/
@[expose] def uPrimeExp (E : WatersEmbed P d n K m) : ZMod (P.G₀.order d) :=
  E.y' + E.β * ((E.x' : ZMod (P.G₀.order d)) - (E.k : ZMod (P.G₀.order d)) * m)

/-- Embedded `i`-th bit-base exponent `ys i + β * xs i`. -/
@[expose] def usExp (E : WatersEmbed P d n K m) (i : Fin n) : ZMod (P.G₀.order d) :=
  E.ys i + E.β * ((E.xs i).val : ZMod (P.G₀.order d))

/-- Embedded constant Waters hash base `u' = uPrimeExp • g`. -/
@[expose] def uPrime (E : WatersEmbed P d n K m) : P.G₀.Carrier d :=
  E.uPrimeExp • P.G₀.generator d

/-- Embedded bit-indexed Waters hash bases `us = [usExp i • g]`. -/
@[expose] def us (E : WatersEmbed P d n K m) : List (P.G₀.Carrier d) :=
  List.ofFn fun i => E.usExp i • P.G₀.generator d

/-- Encoded embedded Waters public key. -/
@[expose] def pkWord (E : WatersEmbed P d n K m) : List Bool :=
  watersPKOf P d n E.α E.β E.uPrime E.us

/-- Wire-encoded programmable-hash parameters of `E`. -/
@[expose] def params (E : WatersEmbed P d n K m) : WatersSimParams :=
  ⟨E.k.val, m, E.x'.val, E.xsL, E.y'.val, E.ysValL⟩

/-- Wire caller constructed from `E`, forger coins `coins`, and randomness bank `bank`. -/
@[expose] def caller (E : WatersEmbed P d n K m) (coins : List Bool) (bank : List ℕ) :
    WatersSimCaller P.toPairingGroupFamily :=
  ⟨n, d, P.G₀.encode d (E.α • P.G₀.generator d), E.pkWord, coins, E.params, bank⟩

private theorem length_xsL (E : WatersEmbed P d n K m) : E.xsL.length = n := by
  simp [xsL]

/-- Length of `E.us`. -/
theorem length_us (E : WatersEmbed P d n K m) : E.us.length = n := by
  simp [us]

private theorem ysL_map_val (E : WatersEmbed P d n K m) : E.ysL.map ZMod.val = E.ysValL :=
  List.map_ofFn

private theorem mem_xsL_lt (E : WatersEmbed P d n K m) {x : ℕ} (hx : x ∈ E.xsL) : x < m := by
  obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx
  exact (E.xs i).isLt

private theorem us_eq_zip (E : WatersEmbed P d n K m) :
    E.us = (E.ysL.zip E.xsL).map
      fun q => (q.1 + E.β * (q.2 : ZMod (P.G₀.order d))) • P.G₀.generator d :=
  List.ext_getElem (by simp [us, xsL, ysL]) fun i _ _ => by
    simp [us, usExp, xsL, ysL, List.getElem_zip]

private theorem watersHashElem_watersSim_zip (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (k m x' : ℕ) (β y' : ZMod (P.G₀.order d)) :
    ∀ (ys : List (ZMod (P.G₀.order d))) (xs : List ℕ) (msg : List Bool),
      ys.length = xs.length →
      watersHashElem P d
        ((y' + β * (((x' : ℕ) : ZMod (P.G₀.order d)) - (k : ZMod (P.G₀.order d)) * m)) •
          P.G₀.generator d)
        ((ys.zip xs).map fun p => (p.1 + β * (p.2 : ZMod (P.G₀.order d))) • P.G₀.generator d)
        msg =
      (watersJ y' ys msg + β * (watersF m k x' xs msg : ZMod (P.G₀.order d))) •
        P.G₀.generator d := by
  intro ys xs msg hlen
  induction msg generalizing x' y' ys xs with
  | nil => simp [watersHashElem, watersJ, watersF, watersFNatSum]
  | cons b msg ih =>
    cases ys with
    | nil =>
      have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hx
      simp [watersHashElem, watersJ, watersF, watersFNatSum]
    | cons y0 ys =>
      cases xs with
      | nil => simp at hlen
      | cons x0 xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.map_cons, watersHashElem, List.foldl_cons, watersJ]
        cases b with
        | false =>
          simpa only [watersHashElem, watersJ, watersF, watersFNatSum, List.zip_cons_cons,
            List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using ih x' y' ys xs hlen
        | true =>
          have hsmul : ((y' + β * ((x' : ZMod (P.G₀.order d)) - k * m)) • P.G₀.generator d +
              (y0 + β * (x0 : ZMod (P.G₀.order d))) • P.G₀.generator d) =
              ((y' + y0 + β * (((x' + x0 : ℕ) : ZMod (P.G₀.order d)) - k * m)) •
                P.G₀.generator d) := by
            rw [← add_smul]
            congr 1
            push_cast
            ring
          have hfEq : watersF m k (x' + x0) xs msg = watersF m k x' (x0 :: xs) (true :: msg) := by
            simp only [watersF, watersFNatSum, List.zip_cons_cons, List.foldl_cons, ↓reduceIte,
              zero_add]
            rw [foldl_waters_add_init Prod.snd Prod.fst (msg.zip xs) x0]
            push_cast
            ring
          simpa only [watersHashElem, watersJ, ↓reduceIte, hsmul, hfEq] using
            ih (x' + x0) (y' + y0) ys xs hlen

private theorem watersHashElem_eq (E : WatersEmbed P d n K m) (msg : List Bool) :
    watersHashElem P d E.uPrime E.us msg =
      (watersJ E.y' E.ysL msg +
        E.β * (watersF m E.k.val E.x'.val E.xsL msg : ZMod (P.G₀.order d))) • P.G₀.generator d := by
  rw [E.us_eq_zip]
  exact watersHashElem_watersSim_zip P d E.k.val m E.x'.val E.β E.y' E.ysL E.xsL msg
    (by simp [xsL, ysL])

/-- The word-level simulator public key on `E.params` equals `E.pkWord`. -/
theorem watersSimPKWord_eq (E : WatersEmbed P d n K m) :
    watersSimPKWord P n d (P.G₀.encode d (E.α • P.G₀.generator d))
      (P.G₀.encode d (E.β • P.G₀.generator d)) E.params = E.pkWord := by
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have hkm : (((E.x'.val % p + (p - (E.k.val * m) % p)) % p : ℕ) : ZMod p) =
      (E.x'.val : ZMod p) - (E.k.val : ZMod p) * m := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_mod]
    push_cast
    ring
  have hu' : P.G₀.add (d, P.G₀.smul (d, E.y'.val, P.G₀.encode d g),
      P.G₀.smul (d, (E.x'.val % p + (p - (E.k.val * m) % p)) % p,
        P.elem₀OrZero d (P.G₀.encode d (E.β • g)))) = P.G₀.encode d E.uPrime := by
    dsimp only [uPrime, uPrimeExp]
    rw [DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.smul_encode,
      P.G₀.add_encode, ZMod.natCast_zmod_val, smul_smul, hkm, ← add_smul, mul_comm _ E.β]
  have hus : (E.ysValL.zip E.xsL).map (fun pPair =>
      P.G₀.add (d, P.G₀.smul (d, pPair.1, P.G₀.encode d g),
        P.G₀.smul (d, pPair.2, P.elem₀OrZero d (P.G₀.encode d (E.β • g))))) =
      E.us.map (P.G₀.encode d) := by
    rw [E.us_eq_zip, ← E.ysL_map_val, List.zip_map_left, List.map_map, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_def, Prod.map, id_eq, DecodablePairingGroupFamily.elem₀OrZero_encode,
      P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_zmod_val, smul_smul]
    rw [← add_smul, mul_comm _ E.β]
  dsimp only [watersSimPKWord, params, pkWord, watersPKOf]
  rw [hu', hus, DecodablePairingGroupFamily.elem₀OrZero_encode,
    DecodablePairingGroupFamily.elem₀OrZero_encode]

/-- On non-aborting messages (`watersF ≠ 0`), shifting the signing exponent by `α * F(msg)⁻¹`
matches `watersSimReplyWord` to `watersRealSigWord`. -/
theorem watersSimReplyWord_eq_realSig (E : WatersEmbed P d n K m)
    (hOrd : K * m ≤ P.G₀.order d) (hnK : n < K)
    (coins : List Bool) (bank : List ℕ) (msg : List Bool)
    (hf : watersF m E.k.val E.x'.val E.xsL msg ≠ 0) (ρ : ZMod (P.G₀.order d)) :
    watersSimReplyWord P (E.caller coins bank) msg
      (ρ + E.α * (watersF m E.k.val E.x'.val E.xsL msg : ZMod (P.G₀.order d))⁻¹).val =
      watersRealSigWord P d E.α E.β E.uPrime E.us msg ρ := by
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  let fMod := watersFMod m E.k.val E.x'.val E.xsL p msg
  have hfMod : fMod ≠ 0 :=
    mt (watersFMod_eq_zero_iff hOrd E.k.isLt hnK E.x'.isLt E.xsL E.length_xsL
      (fun _ => E.mem_xsL_lt) msg).mp hf
  have hflt : fMod < p := watersFMod_lt hpPos E.xsL msg
  have hcop : Nat.Coprime fMod p := ((P.G₀.prime_order d).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hfMod) hflt)).symm
  have hfCast : (fMod : ZMod p) = (watersF m E.k.val E.x'.val E.xsL msg : ZMod p) :=
    watersFMod_cast_eq hpPos E.xsL msg
  have hfZ : (watersF m E.k.val E.x'.val E.xsL msg : ZMod p) ≠ 0 := by
    rw [← hfCast]
    intro hz
    exact hfMod (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff fMod p).mp hz) hflt)
  have hfInv : (BinaryGcd.modInv fMod p : ZMod p) =
      (watersF m E.k.val E.x'.val E.xsL msg : ZMod p)⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpPos hcop, ZMod.natCast_zmod_val, hfCast]
  have hhash : watersHashWord P d (P.G₀.encode d E.uPrime) (E.us.map (P.G₀.encode d)) msg =
      P.G₀.encode d ((watersJ E.y' E.ysL msg +
        E.β * (watersF m E.k.val E.x'.val E.xsL msg : ZMod p)) • g) := by
    rw [watersHashWord_encode_eq, E.watersHashElem_eq]
  dsimp only [watersSimReplyWord, watersRealSigWord, caller, params, pkWord, watersPKOf]
  rw [show (fMod == 0) = false from beq_false_of_ne hfMod]
  simp only [Bool.false_eq_true, ↓reduceIte, watersPKDecoder.decode_enc,
    DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.add_encode,
    hhash, E.watersHashElem_eq, ← E.ysL_map_val]
  congr 2
  · rw [smul_smul, smul_smul, ← add_smul]
    conv_rhs => rw [smul_smul, ← add_smul]
    refine congrArg (P.G₀.encode d) (congrArg (fun s : ZMod p => s • g) ?_)
    simp only [p, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val,
      Nat.cast_mul, watersJMod_val_cast_eq]
    rw [hfInv]
    field_simp [hfZ]
    ring
  · rw [smul_smul, ← add_smul]
    refine congrArg (P.G₀.encode d) (congrArg (fun s : ZMod p => s • g) ?_)
    simp only [p, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val]
    rw [hfInv]
    ring

/-- Any valid Waters forgery on a message with `watersF = 0` lets `watersCDHWordFinish` extract
the encoded CDH target `(α * β) • g`. -/
theorem watersCDHWordFinish_eq_cdh (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {n K m : ℕ} (E : WatersEmbed P (description n) n K m)
    (msg sigWord outWord : List Bool)
    (hpair : (Decoder.bits.pair Decoder.bits).decode outWord = (msg, sigWord))
    (hf : watersF m E.k.val E.x'.val E.xsL msg = 0)
    (hver : watersVerify P description E.pkWord msg sigWord = true) :
    watersCDHWordFinish P (description n) E.params outWord =
      P.G₀.encode (description n) ((E.α * E.β) • P.G₀.generator (description n)) := by
  have : NeZero (P.G₀.order (description n)) := ⟨(P.G₀.prime_order _).pos.ne'⟩
  have hhash : watersHashElem P (description n) E.uPrime E.us msg =
      watersJ E.y' E.ysL msg • P.G₀.generator (description n) := by
    rw [E.watersHashElem_eq, hf]
    simp
  obtain ⟨σ₁, σ₂, hsigDec, hextract⟩ :=
    cdhExtract_of_watersVerify P hSym description n E.α E.β (watersJ E.y' E.ysL msg)
      E.uPrime E.us msg sigWord hhash hver
  dsimp only [watersCDHWordFinish, params]
  rw [hpair, hsigDec, ← E.ysL_map_val, DecodablePairingGroupFamily.elem₀OrZero_encode,
    DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.add_encode,
    ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, watersJMod_val_cast_eq, neg_smul,
    ← sub_eq_add_neg, hextract]

end WatersEmbed

end Cslib.Crypto.Waters
