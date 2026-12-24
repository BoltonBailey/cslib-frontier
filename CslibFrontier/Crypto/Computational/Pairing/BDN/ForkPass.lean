/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BDN.Forking
public import CslibFrontier.Crypto.Computational.Pairing.BDN.Security
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level plain-PK BDN game and strict-PPT two-pass forking co-CDH adversary

This module defines the native word-level plain-public-key BDN multi-signature verifier
(`plainWordAggKey`, `plainWordVerify`), EUF-CMA game (`plainWordEufCmaGame`, `PlainWordEUFCMA`)
against uniform strict oracle-PPT forgers receiving `(1ⁿ, d, pk)` (`PlainWordForger`,
`PlainWordForger.IsOraclePPT`, reusing `KoskWordInput` / `encKoskWordInput`), and the explicit
uniform strict-PPT two-pass Coron + forking co-CDH reduction (`bdnForkCoCDHAdversary`,
`isPPT_bdnForkCoCDHAdversary`) certifying `Cslib.Crypto.BDN.forkCoCDHReduction`. The exact `PMF`
law equality connecting `bdnForkCoCDHAdversary` to `BDN.forkCoCDHReduction` and the asymptotic
`CoCDH` security theorem live in
`CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity`.

## Model scope and deviations

This is an unregistered intermediate model step after [BonehDrijversNeven2018], Section 3.1:

* **Duplicate-free key lists**: `plainWordVerify` (like `plainMultiVerify` in `BDN.Wins`) requires
  `forged.pks` to be non-empty and duplicate-free (`!forged.pks.isEmpty` and `forged.pks.Nodup`)
  and to consist of canonical `G₁` encodings, in addition to canonical `G₀` membership of
  `forged.sig` and the pairing equation (whereas the raw algebraic equation `BDN.multiVerify` does
  not check `L ≠ []` or `L.Nodup`).
* **Ordered-list `H₁` with full `ZMod q` weights**: `plainWordHandler` keys `H₁` by the ordered
  list of decoded `G₁` elements and draws weights uniformly from `ZMod (P.G₀.order d)` (including
  `0`), rather than [BonehDrijversNeven2018]'s short `l₁`-bit weights or set-keyed hash.
* **Deterministic group schedule**: `PlainWordEUFCMA` fixes a deterministic per-parameter group
  description schedule `description : ℕ → P.G₀.Desc` (`PMF.pure (description n)`) rather than a
  randomized group-generation setup algorithm.

## Main definitions

* `Cslib.Crypto.BDN.WordPlainForgery`, `Cslib.Crypto.BDN.encWordPlainForgery`,
  `Cslib.Crypto.BDN.decWordPlainForgery`: word-level candidate plain-PK BDN forgery.
* `Cslib.Crypto.BDN.PlainWordForger`, `Cslib.Crypto.BDN.PlainWordForger.IsOraclePPT`: uniform
  strict oracle-PPT word-level plain-PK BDN forger interface receiving `(1ⁿ, d, pk)` via
  `encKoskWordInput`.
* `Cslib.Crypto.BDN.plainWordAggKey`, `Cslib.Crypto.BDN.plainWordVerify`: standalone word-level
  plain-PK BDN multi-signature key aggregation and verification.
* `Cslib.Crypto.BDN.plainWordQuery`, `Cslib.Crypto.BDN.plainWordHandler`,
  `Cslib.Crypto.BDN.plainWordEufCmaGame`, `Cslib.Crypto.BDN.PlainWordEUFCMA`: word-level
  plain-public-key BDN EUF-CMA game and asymptotic security notion.
* `Cslib.Crypto.BDN.bdnForkPass`, `Cslib.Crypto.BDN.forkExtractWord`,
  `Cslib.Crypto.BDN.bdnForkCoCDHAdversary`: word-level lazy-weight forking pass, Fermat-inversion
  extractor, and two-pass strict-PPT co-CDH adversary.

## Main results

* `Cslib.Crypto.BDN.plainWordVerify_eq_true_iff`, `Cslib.Crypto.BDN.plainWordVerify_honest`:
  exact characterization and honest correctness of `plainWordVerify`.
* `Cslib.Crypto.BDN.isPPT_bdnForkCoCDHAdversary`: uniform strict-PPT certificate for
  `bdnForkCoCDHAdversary`.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018], Section 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 13.4.1 and 15.5.1.
-/

public section

namespace Cslib.Crypto.BDN

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.DecodablePairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Word-level plain public-key BDN game -/

/-- Word-level candidate plain-public-key BDN multi-signature forgery `(pks, msg, sig)`. -/
structure WordPlainForgery where
  /-- Encoded co-signer public-key list (`G₁` words). -/
  pks : List (List Bool)
  /-- Forged message word. -/
  msg : List Bool
  /-- Candidate multi-signature word (`G₀` word). -/
  sig : List Bool
  deriving DecidableEq

/-- Canonical framed encoding of `WordPlainForgery` and its total decoder. -/
dec_structure encWordPlainForgery decWordPlainForgery : WordPlainForgery where
  pks : Decoder.bits.list,
  msg : Decoder.bits,
  sig : Decoder.bits

/-- A word-level plain-public-key BDN multi-signature forger receiving `(n, d, pk)`, querying the
native plain-PK BDN channels (`false` = `Sign`, `(true, false :: m)` = `H₀`,
`(true, true :: req)` = `H₁`), and outputting a `WordPlainForgery`. -/
abbrev PlainWordForger (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → List Bool → FunctionOracleComp Bool WordPlainForgery

/-- A word-level plain-PK BDN forger is uniform strict oracle-PPT when one oracle-PPT program
handles `encKoskWordInput P` (framing `(1ⁿ, d, pk)`) and outputs `encWordPlainForgery`. -/
@[expose] def PlainWordForger.IsOraclePPT {P : PairingGroupFamily} (A : PlainWordForger P) :
    Prop :=
  IsOraclePPTOn (encKoskWordInput P) encWordPlainForgery
    (fun x => A x.secParam x.groupParameters x.signerPK)

/-- Encoded weighted aggregate key `∑ᵢ w(pkᵢ) • pkᵢ` in `G₁` computed from encoded `G₁` words via
`P.G₁.smul` and `P.G₁.add`, using the weight map `w : P.G₁.Carrier d → ZMod (P.G₀.order d)` on
decoded keys. -/
@[expose] def plainWordAggKey (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : P.G₁.Carrier d → ZMod (P.G₀.order d)) : List (List Bool) → List Bool
  | [] => P.G₁.encode d 0
  | pkW :: rest =>
      let weight := (w ((P.decode₁ d pkW).getD 0)).val
      P.G₁.add (d, P.G₁.smul (d, weight, pkW), plainWordAggKey P d w rest)

private theorem plainWordAggKey_map_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : P.G₁.Carrier d → ZMod (P.G₀.order d)) (L : List (P.G₁.Carrier d)) :
    plainWordAggKey P d w (L.map (P.G₁.encode d)) =
      P.G₁.encode d (keyAgg (fun pk' _ => w pk') L) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  induction L with
  | nil => simp [plainWordAggKey, keyAgg]
  | cons u rest ih =>
      simp only [List.map_cons, plainWordAggKey, P.decode₁_encode, Option.getD_some,
        P.G₁.smul_encode, ZMod.natCast_zmod_val, ih, P.G₁.add_encode, keyAgg, List.sum_cons]

/-- Standalone word-level plain-public-key BDN multi-signature verifier for a candidate forgery
`forged`, given group parameters `d`, key-aggregation weight map `w` (representing `H₁(L)`), and
encoded digest `hWord = P.G₀.encode d h`: checks that `forged.pks` is non-empty, duplicate-free,
and consists of canonical `G₁` encodings, that `forged.sig` is a canonical `G₀` encoding, and that
the encoded pairing equation `e(σ, g₁) = e(h, plainWordAggKey P d w forged.pks)` holds. -/
@[expose] def plainWordVerify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : P.G₁.Carrier d → ZMod (P.G₀.order d)) (hWord : List Bool)
    (forged : WordPlainForgery) : Bool :=
  !forged.pks.isEmpty && decide forged.pks.Nodup &&
    forged.pks.all (fun u => P.isElem₁ (d, u)) &&
    P.isElem₀ (d, forged.sig) &&
    decide (P.pairEncoded (d, forged.sig, P.G₁.encode d (P.G₁.generator d)) =
      P.pairEncoded (d, hWord, plainWordAggKey P d w forged.pks))

/-- Exact characterization of `plainWordVerify` on a canonical digest encoding: it accepts if and
only if `forged.pks` is the canonical encoding of some `L : List (P.G₁.Carrier d)`, `forged.sig`
decodes canonically to some `σ ∈ G₀`, and `plainMultiVerify` holds for `(L, h, σ)` under `w`. -/
theorem plainWordVerify_eq_true_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : P.G₁.Carrier d → ZMod (P.G₀.order d)) (h : P.G₀.Carrier d)
    (forged : WordPlainForgery) :
    plainWordVerify P d w (P.G₀.encode d h) forged = true ↔
      ∃ (L : List (P.G₁.Carrier d)) (σ : P.G₀.Carrier d),
        forged.pks = L.map (P.G₁.encode d) ∧ P.decode₀ d forged.sig = some σ ∧
          plainMultiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => w pk') L h σ := by
  simp only [plainWordVerify, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hne, hnd⟩, hall⟩, helem₀⟩, hpair⟩
    set L := forged.pks.map fun u => (P.decode₁ d u).getD 0
    have hmapEnc : L.map (P.G₁.encode d) = forged.pks := by
      rw [List.map_map]
      exact (List.map_congr_left fun u hu =>
        (P.G₁Dec.encode_decode_getD d u (0 : P.G₁.Carrier d)).trans
          (ite_eq_left (List.all_eq_true.mp hall u hu))).trans (List.map_id forged.pks)
    obtain ⟨σ, hdec, henc⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem helem₀
    change P.G₀.Carrier d at σ
    change P.decode₀ d forged.sig = some σ at hdec
    change P.G₀.encode d σ = forged.sig at henc
    rw [← henc, ← hmapEnc, plainWordAggKey_map_encode, P.pairEncoded_encode, P.pairEncoded_encode,
      (P.GT.encode_injective d).eq_iff] at hpair
    exact ⟨L, σ, hmapEnc.symm, hdec, by simpa [L] using hne,
      List.Nodup.of_map (P.G₁.encode d) (hmapEnc.symm ▸ hnd), hpair⟩
  · rintro ⟨L, σ, hpks, hdec, hne, hnd, hver⟩
    have henc : forged.sig = P.G₀.encode d σ := P.encode_eq_of_decode₀_eq_some hdec
    refine ⟨⟨⟨⟨by simp [hpks, hne], hpks ▸ hnd.map (P.G₁.encode_injective d)⟩,
      List.all_eq_true.mpr fun u hu => ?_⟩, ?_⟩, ?_⟩
    · rcases List.mem_map.mp (hpks ▸ hu) with ⟨x, _, rfl⟩
      exact P.G₁Dec.isElem_encode d x
    · rw [henc]
      exact P.toDecodableG₀.isElem_encode d σ
    · rw [henc, hpks, plainWordAggKey_map_encode, P.pairEncoded_encode, P.pairEncoded_encode]
      exact congrArg (P.GT.encode d) hver

/-- **Correctness of `plainWordVerify`**: an honest weighted BDN multi-signature for a non-empty
list `sks` with duplicate-free public keys `L = sks.map (· • P.G₁.generator d)` is accepted by
`plainWordVerify`. -/
theorem plainWordVerify_honest (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : P.G₁.Carrier d → ZMod (P.G₀.order d)) (sks : List (ZMod (P.G₀.order d)))
    (msg : List Bool) (h : P.G₀.Carrier d)
    (hne : sks ≠ []) (hnd : (sks.map (· • P.G₁.generator d)).Nodup) :
    let L := sks.map (· • P.G₁.generator d)
    plainWordVerify P d w (P.G₀.encode d h)
      ⟨L.map (P.G₁.encode d), msg,
        P.G₀.encode d
          (sks.map fun sk => sign (fun pk' _ => w pk') sk (sk • P.G₁.generator d) L h).sum⟩ =
      true := by
  rw [plainWordVerify_eq_true_iff]
  exact ⟨_, _, rfl, P.decode₀_encode d _,
    plainMultiVerify_honest (P.pair d) (P.G₁.generator d) (fun pk' _ => w pk') sks h hne hnd⟩

/-- Route a native two-channel word query `(op, word)` into the typed plain-PK BDN oracle
`BDN.Spec`: channel `false` calls `Sign(word)`, `(true, false :: m)` calls `H₀(m)`,
`(true, true :: req)` decodes `(pkW, L_ws)` and returns `encNat (H₁(L)(pk')).val`, and
`(true, [])` returns `[]` without querying. -/
@[expose] def plainWordQuery (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) :
    Bool → List Bool → OracleComp (Spec P.toPairingGroupFamily d) (List Bool)
  | false, m =>
      P.G₀.encode d <$> OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inl m)
  | true, [] => pure []
  | true, false :: m =>
      P.G₀.encode d <$> OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inr (.inl m))
  | true, true :: req =>
      let p := (Decoder.bits.pair Decoder.bits.list).decode req
      let pk' := (P.decode₁ d p.1).getD 0
      let L := p.2.map fun w => (P.decode₁ d w).getD 0
      (fun w => encNat (w pk').val) <$>
        OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inr (.inr L))

/-- Stateful word-level oracle handler for the plain-public-key BDN EUF-CMA game using native
signing key word `sk` and shared lazy uniform random oracles `H₀` and `H₁`. -/
@[expose] noncomputable def plainWordHandler (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] (sk : List Bool) :
    Bool × List Bool → StateT (GameState P.toPairingGroupFamily d) PMF (List Bool)
  | (false, m), st => do
      let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run st.tab₀
      return (P.G₀.smul (d, ofBits sk, P.G₀.encode d h.1), ⟨h.2, st.tab₁, m :: st.signed⟩)
  | (true, []), st => return ([], st)
  | (true, false :: m), st => do
      let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run st.tab₀
      return (P.G₀.encode d h.1, ⟨h.2, st.tab₁, st.signed⟩)
  | (true, true :: req), st => do
      let p := (Decoder.bits.pair Decoder.bits.list).decode req
      let pk' := (P.decode₁ d p.1).getD 0
      let L := p.2.map fun w => (P.decode₁ d w).getD 0
      let w ← (ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d)) L).run st.tab₁
      return (encNat (w.1 pk').val, ⟨st.tab₀, w.2, st.signed⟩)

/-- Word-level plain-public-key BDN multi-signature EUF-CMA game in the random-oracle model:
samples `(pk, sk)` via `P.G₁.toFamily.schnorrSigKeyGen n d`, runs `forger d pk` against
`plainWordHandler`, evaluates `H₀(forged.msg)` and `H₁(forged.pks)` on the same caches, and
accepts iff `pk ∈ forged.pks`, `forged.msg` was never signed, and `plainWordVerify` accepts
`forged` (enforcing non-empty duplicate-free canonical `G₁` keys, canonical `G₀` signature, and
the pairing equation). -/
@[expose] noncomputable def plainWordEufCmaGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]
    (forger : P.G₀.Desc → List Bool → FunctionOracleComp Bool WordPlainForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let (forged, st) ← ProbOracleComp.runWith (plainWordHandler P d sk) (forger d pk) ⟨[], [], []⟩
  let (hStar, _) ← (ROMSignature.oracle (P.G₀.Carrier d) forged.msg).run st.tab₀
  let typedPks := forged.pks.map fun w => (P.decode₁ d w).getD 0
  let (wStar, _) ←
    (ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d)) typedPks).run st.tab₁
  return decide (pk ∈ forged.pks) && decide (forged.msg ∉ st.signed) &&
    plainWordVerify P d wStar (P.G₀.encode d hStar) forged

/-- **Asymptotic plain-public-key unforgeability of word-level BDN multi-signatures** in the
random-oracle model against uniform strict oracle-PPT forgers receiving `(1ⁿ, d, pk)`
(`PlainWordForger.IsOraclePPT`, framed via `encKoskWordInput`), over a deterministic per-parameter
group schedule `description`. Unregistered intermediate step after [BonehDrijversNeven2018],
Section 3.1: `plainWordVerify` enforces `forged.pks ≠ []` and `forged.pks.Nodup`, `H₁` is keyed by
the ordered list of decoded `G₁` elements with full `ZMod (P.G₀.order d)` weights (including `0`),
and `description` is deterministic rather than sampled by a randomized setup algorithm. -/
@[expose] def PlainWordEUFCMA (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))] [∀ n, Fintype (P.G₁.Carrier (description n))] :
    Prop :=
  Game.Indistinguishable
    (fun (forger : PlainWordForger P.toPairingGroupFamily) n =>
      plainWordEufCmaGame P n (description n) (forger n))
    (fun _ _ => PMF.pure false)
    PlainWordForger.IsOraclePPT

/-! ### Bridging word-level plain-PK BDN to typed `BDN.eufCmaGame` -/

/-- Decode a `WordPlainForgery` into a typed `BDN.Forgery` via `P.decode₁` and `P.decode₀`. -/
@[expose] def decodePlainForgery (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (forged : WordPlainForgery) : Forgery P.toPairingGroupFamily d where
  pks := forged.pks.map fun w => (P.decode₁ d w).getD 0
  msg := forged.msg
  sig := (P.decode₀ d forged.sig).getD 0

/-- Typed explicit-coin plain-PK BDN forger wrapping a compiled saved-coin native machine whose
public input is `encProd P.G₀.encDesc encBits (d, P.G₁.encode d u)` (matching `encKoskWordInput`).
-/
@[expose] noncomputable def savedCoinPlainForger (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) :
    Forger P.toPairingGroupFamily d where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  forge u s :=
    (decodePlainForgery P d ∘ decWordPlainForgery.decode) <$>
      OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2)
        (savedRawWordReplay machine
          (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c e keyC keyD (n, encProd P.G₀.encDesc encBits (d, P.G₁.encode d u), s))

private theorem isQueryBounded_plainWordQuery (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (op : Bool) (word : List Bool) :
    IsQueryBounded (plainWordQuery P d op word) 1 := by
  cases op with
  | false =>
      exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  | true =>
      cases word with
      | nil => exact (IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      | cons b rest =>
          cases b <;> exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)

/-- Every saved-coin plain-PK BDN forger makes at most `savedCoinBudget` queries on each oracle
channel (`Sign`, `H₀`, `H₁`). -/
theorem callBounded_savedCoinPlainForger (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) :
    (savedCoinPlainForger P d machine c e keyC keyD n).CallBounded
      (savedCoinBudget c e keyC keyD n)
      (savedCoinBudget c e keyC keyD n)
      (savedCoinBudget c e keyC keyD n) := by
  intro u s
  have hraw := isQueryBounded_savedRawWordReplay machine (plainWordQuery P d)
    (isQueryBounded_plainWordQuery P d) c e keyC keyD n
    (encProd P.G₀.encDesc encBits (d, P.G₁.encode d u)) s
  rw [savedRawWordReplay_eq_interpret] at hraw
  refine ⟨(isCostBounded_map_iff _ _ _).mpr (hraw.of_le fun q => by
      rcases q with _ | _ | _ <;> simp [signCost]),
    (isCostBounded_map_iff _ _ _).mpr (hraw.of_le fun q => by
      rcases q with _ | _ | _ <;> simp [hash₀Cost]),
    (isCostBounded_map_iff _ _ _).mpr (hraw.of_le fun q => by
      rcases q with _ | _ | _ <;> simp [hash₁Cost])⟩

private theorem plainWordHandler_encScalar_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] (α : ZMod (P.G₀.order d))
    (req : Bool × List Bool) :
    plainWordHandler P d (P.G₁.toFamily.encScalar d α) req =
      OracleComp.interpret (gameHandler (P := P.toPairingGroupFamily) (d := d) α)
        (plainWordQuery P d req.1 req.2) := by
  have hof : (ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α :=
    (congrArg (Nat.cast : ℕ → ZMod _) (Decoder.nat.decode_enc α.val)).trans
      (ZMod.natCast_zmod_val α)
  funext st
  rcases req with ⟨op, word⟩
  cases op
  · dsimp only [plainWordQuery]
    simp only [interp_norm]
    simp only [plainWordHandler, gameHandler, Functor.map, StateT.map, Pure.pure, pmf_norm,
      PMF.monad_bind_eq_bind, P.G₀.smul_encode, hof]
  · rcases word with _ | ⟨_ | _, _⟩
    · dsimp only [plainWordHandler, plainWordQuery]
      rw [OracleComp.interpret_pure]
      rfl
    all_goals
      dsimp only [plainWordQuery]
      simp only [interp_norm]
      simp only [plainWordHandler, gameHandler, Functor.map, StateT.map, Pure.pure, pmf_norm,
        PMF.monad_bind_eq_bind]

/-- Winning `plainWordEufCmaGame` is bounded by winning typed `BDN.eufCmaGame` on
`savedCoinPlainForger` plus `1 / 2 ^ n` key-generation slack. -/
theorem succProbability_plainWordEufCmaGame_le_eufCmaGame
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]
    (A : PlainWordForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (hkey : ∀ u : P.G₁.Carrier d,
      (encProd P.G₀.encDesc encBits (d, P.G₁.encode d u)).length ≤ keyC * (n + 1) ^ keyD)
    (hrun : ∀ pk, (encProd P.G₀.encDesc encBits (d, pk)).length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (handler : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith handler (encWordPlainForgery <$> A n d pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith handler
              (savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
                c e keyC keyD (n, encProd P.G₀.encDesc encBits (d, pk), coins)) s) :
    (Game.succProbability (plainWordEufCmaGame P n d (A n)) : ℝ) ≤
      (Game.succProbability (eufCmaGame P.toPairingGroupFamily d
        (savedCoinPlainForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n := by
  let body (pkSk : List Bool × List Bool) : Game := do
    let (forged, st) ←
      ProbOracleComp.runWith (plainWordHandler P d pkSk.2) (A n d pkSk.1) ⟨[], [], []⟩
    let (hStar, _) ← (ROMSignature.oracle (P.G₀.Carrier d) forged.msg).run st.tab₀
    let typedPks := forged.pks.map fun w => (P.decode₁ d w).getD 0
    let (wStar, _) ←
      (ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d)) typedPks).run st.tab₁
    return decide (pkSk.1 ∈ forged.pks) && decide (forged.msg ∉ st.signed) &&
      plainWordVerify P d wStar (P.G₀.encode d hStar) forged
  have hclose : CloseTo (plainWordEufCmaGame P n d (A n))
      ((P.G₁.toFamily.schnorrIdealKeyGen d).bind body) ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) :=
    (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm.bind_left body
  have hideal : Game.succProbability ((P.G₁.toFamily.schnorrIdealKeyGen d).bind body) ≤
      Game.succProbability (eufCmaGame P.toPairingGroupFamily d
        (savedCoinPlainForger P d machine c e keyC keyD n)) := by
    apply Game.succProbability_mono
    rw [eufCmaGame_eq]
    dsimp only [body, PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PrimeOrderGroupFamily.Companion.toFamily, savedCoinPlainForger]
    simp only [pmf_norm, Function.comp_def]
    refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
    set pk := α • P.G₁.generator d
    have h0 := congrArg (PMF.map (Prod.map decWordPlainForgery.decode id))
      (hrun (P.G₁.encode d pk) (hkey pk) (GameState P.toPairingGroupFamily d)
        (plainWordHandler P d (P.G₁.toFamily.encScalar d α)) ⟨[], [], []⟩)
    simp only [← ProbOracleComp.runWith_map, Functor.map_map, decWordPlainForgery.decode_enc,
      id_map', PMF.map_bind] at h0
    rw [h0, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ true fun coins _ => ?_
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_map,
      interpret_sumHandler_savedRawWordReplay, show plainWordHandler P d
        (P.G₁.toFamily.encScalar d α) = fun req =>
          OracleComp.interpret (gameHandler (P := P.toPairingGroupFamily) (d := d) α)
            (plainWordQuery P d req.1 req.2) from funext (plainWordHandler_encScalar_eq P d α)]
    simp only [bdnRun, interp_norm, OracleComp.interpret_interpret, StateT.run_bind,
      StateT.run_map, pmf_norm, Function.comp_def, decodePlainForgery, StateT.run_pure, gameHandler]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨rawOut, st⟩ _ => ?_
    dsimp only [StateT.run]
    simp only [pmf_norm]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨hStar, tab₀'⟩ _ =>
      PMF.bind_apply_mono_on_support _ true fun ⟨wStar, tab₁'⟩ _ => ?_
    set forged := decWordPlainForgery.decode rawOut
    simp only [PMF.pure_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      have hwin := h1.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hmem, hfresh⟩, hver⟩ := hwin
      obtain ⟨L, σ, hpks, hdec, hplain⟩ :=
        (plainWordVerify_eq_true_iff P d wStar hStar forged).mp hver
      have htyped : (forged.pks.map fun w => (P.decode₁ d w).getD 0) = L := by
        simp [hpks, Function.comp_def, P.decode₁_encode]
      have hmemT : pk ∈ L := by
        rcases List.mem_map.mp (hpks ▸ hmem) with ⟨u, hu, heq⟩
        exact P.G₁.encode_injective d heq ▸ hu
      exact (decide_eq_true (⟨by simpa [decodePlainForgery, htyped] using hmemT, hfresh,
        by simpa [decodePlainForgery, htyped, hdec] using hplain⟩ :
        Wins (P := P.toPairingGroupFamily) (d := d) pk
          ⟨decodePlainForgery P d forged, hStar, wStar⟩ st.signed)).symm
    all_goals exact zero_le
  refine (Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))).trans ?_
  push_cast
  exact add_le_add (mod_cast hideal) le_rfl

/-! ### Word-level structures and lazy-weight Coron + forking adversary -/

/-- Cached word-level `H₀` / `Sign` entry in a BDN forking pass. -/
structure BDNTab₀Entry where
  /-- Queried message word. -/
  msg : List Bool
  /-- Encoded `H₀` digest in `G₀`. -/
  hashWord : List Bool
  /-- Encoded programmed signature in `G₀` (`encode 0` when `marked = true`). -/
  sigWord : List Bool
  /-- Coron coin bit. -/
  marked : Bool
  /-- Coron masking exponent. -/
  exp : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BDNTab₀Entry`. -/
private enc_structure encBDNTab₀Entry : BDNTab₀Entry where
  msg : encBits,
  hashWord : encBits,
  sigWord : encBits,
  marked : encBool,
  exp : encNat

/-- Cached word-level `H₁` list entry recording the step index and optional fork slot. -/
structure BDNTab₁Entry where
  /-- Canonicalized list of encoded `G₁` public keys. -/
  pks : List (List Bool)
  /-- Clamped step index `min count bankLen` identifying this list's lazy weight table. -/
  stepIdx : ℕ
  /-- Assigned fork-oracle position `some j` when `u₁ ∈ pks` and `j < ansLen`, else `none`. -/
  forkIdx : Option ℕ
  /-- Reduced fork-oracle answer `ans[j] % q` when `forkIdx = some j`, else `0`. -/
  forkVal : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BDNTab₁Entry`. -/
private enc_structure encBDNTab₁Entry : BDNTab₁Entry where
  pks : (encList encBits),
  stepIdx : encNat,
  forkIdx : (encSilentOption encNat),
  forkVal : encNat

/-- One cached lazy weight entry mapping `(stepIdx, pkWord)` to a sampled scalar `< q`. -/
structure BDNWtEntry where
  /-- Step index of the `H₁` weight function. -/
  stepIdx : ℕ
  /-- Canonical encoded `G₁` public key. -/
  pkWord : List Bool
  /-- Sampled weight value modulo `q`. -/
  val : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BDNWtEntry`. -/
private enc_structure encBDNWtEntry : BDNWtEntry where
  stepIdx : encNat,
  pkWord : encBits,
  val : encNat

/-- Mutable state threaded through one word-level BDN forking pass. -/
structure BDNForkPassState where
  /-- Cached `H₀` / `Sign` entries. -/
  tab₀ : List BDNTab₀Entry
  /-- Cached `H₁` list entries. -/
  tab₁ : List BDNTab₁Entry
  /-- Messages queried to `Sign`. -/
  signed : List (List Bool)
  /-- Whether a `Sign` query hit a `marked = true` entry. -/
  aborted : Bool
  /-- Number of `Spec` queries processed so far. -/
  count : ℕ
  /-- Number of forking `H₁` queries processed so far. -/
  nq : ℕ
  /-- Unconsumed tail of the presampled Coron `(coin, exp)` bank. -/
  remBank : List BLSBankSample
  /-- Unconsumed tail of the forking answer list. -/
  remAns : List ℕ
  /-- Shared lazy weight cache across Pass 1 and Pass 2. -/
  wtCache : List BDNWtEntry
  deriving DecidableEq

/-- Canonical framed encoding of `BDNForkPassState`. -/
private enc_structure encBDNForkPassState : BDNForkPassState where
  tab₀ : (encList encBDNTab₀Entry),
  tab₁ : (encList encBDNTab₁Entry),
  signed : (encList encBits),
  aborted : encBool,
  count : encNat,
  nq : encNat,
  remBank : (encList encBLSBankSample),
  remAns : (encList encNat),
  wtCache : (encList encBDNWtEntry)

/-- Caller bundle passed into `bdnForkPass`. -/
structure BDNForkCaller (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Encoded `u₀ = α • g₀`. -/
  leftZeroWord : List Bool
  /-- Encoded `u₁ = α • g₁`. -/
  leftOneWord : List Bool
  /-- Encoded `v₀ = β • g₀`. -/
  rightZeroWord : List Bool
  /-- Forger's presampled coin tape. -/
  forgerCoins : List Bool
  /-- Presampled Coron `(coin, exp)` bank. -/
  bank : List BLSBankSample
  /-- Forking answer list for this pass. -/
  ans : List ℕ
  /-- Initial lazy weight cache (empty on Pass 1, Pass 1's final cache on Pass 2). -/
  initWtCache : List BDNWtEntry

/-- Canonical framed encoding of `BDNForkCaller`. -/
private enc_structure encBDNForkCaller (P : PairingGroupFamily) : BDNForkCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftZeroWord : encBits,
  leftOneWord : encBits,
  rightZeroWord : encBits,
  forgerCoins : encBits,
  bank : (encList encBLSBankSample),
  ans : (encList encNat),
  initWtCache : (encList encBDNWtEntry)

/-- Word-level output of one BDN forking pass, carrying the updated lazy weight cache. -/
structure BDNForkOutWord where
  /-- Validly named fork index, or `none` if the pass did not produce a usable forgery. -/
  forkIdx : Option ℕ
  /-- Challenge public-key weight `w(pk*) % q`. -/
  pkWeight : ℕ
  /-- Coron exponent `r` for `H₀(m*) = r • v₀`. -/
  exp : ℕ
  /-- Canonicalized forged signature word in `G₀`. -/
  sigWord : List Bool
  /-- Final lazy weight cache after the pass. -/
  wtCache : List BDNWtEntry
  deriving DecidableEq

/-- Canonical framed encoding of `BDNForkOutWord`. -/
private enc_structure encBDNForkOutWord : BDNForkOutWord where
  forkIdx : (encSilentOption encNat),
  pkWeight : encNat,
  exp : encNat,
  sigWord : encBits,
  wtCache : (encList encBDNWtEntry)

/-- Input to the word-level aggregate-key loop `bdnAggLoop`. -/
structure BDNAggLoopInput (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Encoded challenge key `u₁`. -/
  leftOneWord : List Bool
  /-- Length of the presampled Coron bank. -/
  bankLen : ℕ
  /-- `H₁` entry for `pksCanon`. -/
  pksEntry : BDNTab₁Entry
  /-- Canonicalized list of public keys to aggregate. -/
  pksCanon : List (List Bool)
  /-- Initial lazy weight cache. -/
  initWtCache : List BDNWtEntry

/-- Canonical framed encoding of `BDNAggLoopInput`. -/
private enc_structure encBDNAggLoopInput (P : PairingGroupFamily) : BDNAggLoopInput P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftOneWord : encBits,
  bankLen : encNat,
  pksEntry : encBDNTab₁Entry,
  pksCanon : (encList encBits),
  initWtCache : (encList encBDNWtEntry)

/-- Mutable state of the aggregate-key loop `bdnAggLoop`. -/
structure BDNAggState where
  /-- Remaining public keys to fold. -/
  remPks : List (List Bool)
  /-- Running encoded aggregate key in `G₁`. -/
  aggKeyWord : List Bool
  /-- Updated lazy weight cache. -/
  wtCache : List BDNWtEntry
  deriving DecidableEq

/-- Canonical framed encoding of `BDNAggState`. -/
private enc_structure encBDNAggState : BDNAggState where
  remPks : (encList encBits),
  aggKeyWord : encBits,
  wtCache : (encList encBDNWtEntry)

/-- Validated post-replay aggregate-key plan produced by `bdnForkPrepareAgg`. -/
structure BDNForkAggPlan (P : PairingGroupFamily) where
  /-- Input to the weighted aggregate-key loop `bdnAggLoop`. -/
  aggInput : BDNAggLoopInput P
  /-- Candidate fork index named by the forgery's key list. -/
  forkIdx : ℕ
  /-- Challenge public-key weight `w(pk*) % q`. -/
  pkWeight : ℕ
  /-- Coron exponent `r` for `H₀(m*) = r • v₀`. -/
  exp : ℕ
  /-- Encoded `H₀(m*)` group element. -/
  hashWord : List Bool
  /-- Canonicalized forged signature word in `G₀`. -/
  sigWord : List Bool

private enc_structure encBDNForkAggPlan (P : PairingGroupFamily) : BDNForkAggPlan P where
  aggInput : (encBDNAggLoopInput P),
  forkIdx : encNat,
  pkWeight : encNat,
  exp : encNat,
  hashWord : encBits,
  sigWord : encBits

/-- Presampled coins, Coron bank, and two forking answer vectors for `bdnForkCoCDHAdversary`. -/
structure BDNForkSampleBundle where
  /-- Forger's presampled coin tape. -/
  forgerCoins : List Bool
  /-- Presampled Coron `(coin, exp)` bank. -/
  bank : List BLSBankSample
  /-- Pass 1 forking answer vector. -/
  ans₁ : List ℕ
  /-- Pass 2 forking answer vector. -/
  ans₂ : List ℕ

private enc_structure encBDNForkSampleBundle : BDNForkSampleBundle where
  forgerCoins : encBits,
  bank : (encList encBLSBankSample),
  ans₁ : (encList encNat),
  ans₂ : (encList encNat)

/-- Canonicalize a `G₁` word, mapping non-canonical words to `P.G₁.encode d 0`. -/
@[expose] def cleanG₁ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    List Bool :=
  if P.isElem₁ (d, w) then w else P.G₁.encode d 0

/-- `cleanG₁` equals `P.G₁.encode d ((P.decode₁ d w).getD 0)`. -/
theorem cleanG₁_eq_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    cleanG₁ P d w = P.G₁.encode d ((P.decode₁ d w).getD 0) :=
  (P.G₁Dec.encode_decode_getD d w (0 : P.G₁.Carrier d)).symm

/-- Look up message `m` in `tab₀`. -/
@[expose] def lookupTab₀ (tab : List BDNTab₀Entry) (m : List Bool) : Option BDNTab₀Entry :=
  tab.find? fun e => m == e.msg

/-- Look up canonical public-key list `pks` in `tab₁`. -/
@[expose] def lookupTab₁ (tab : List BDNTab₁Entry) (pks : List (List Bool)) :
    Option BDNTab₁Entry :=
  tab.find? fun e => pks == e.pks

/-- Look up `(stepIdx, pkWord)` in the lazy weight cache `wtCache`. -/
@[expose] def lookupWt (cache : List BDNWtEntry) (stepIdx : ℕ) (pkWord : List Bool) :
    Option BDNWtEntry :=
  cache.find? fun e => stepIdx == e.stepIdx && pkWord == e.pkWord

/-- Build a programmed `BDNTab₀Entry` from a Coron sample `s`. -/
@[expose] def makeTab₀Entry (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀Word v₀Word : List Bool) (m : List Bool) (s : BLSBankSample) : BDNTab₀Entry :=
  let hashWord :=
    if s.coin then P.G₀.smul (d, s.exponent, v₀Word)
    else P.G₀.smul (d, s.exponent, P.G₀.encode d (P.G₀.generator d))
  let sigWord :=
    if s.coin then P.G₀.encode d 0
    else P.G₀.smul (d, s.exponent, u₀Word)
  ⟨m, hashWord, sigWord, s.coin, s.exponent⟩

/-- Look up or program `m` in `tab₀`, returning its entry and the updated table. -/
@[expose] def bdnStepTab₀ (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀Word v₀Word m : List Bool) (tab₀ : List BDNTab₀Entry) (s : BLSBankSample) :
    BDNTab₀Entry × List BDNTab₀Entry :=
  let found := lookupTab₀ tab₀ m
  let entry := found.getD (makeTab₀Entry P d u₀Word v₀Word m s)
  (entry, if found.isSome then tab₀ else entry :: tab₀)

/-- Look up or lazily sample the key-aggregation weight for `pkCanon` under `entry`. -/
@[expose] noncomputable def lookupOrSampleWt (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁Word : List Bool) (bankLen : ℕ) (entry : BDNTab₁Entry) (pkCanon : List Bool)
    (wtCache : List BDNWtEntry) : ProbComp (ℕ × List BDNWtEntry) :=
  if entry.forkIdx.isSome && (pkCanon == u₁Word) then
    pure (entry.forkVal, wtCache)
  else if entry.stepIdx < bankLen then
    match lookupWt wtCache entry.stepIdx pkCanon with
    | some e => pure (e.val, wtCache)
    | none => do
        let r ← P.G₀.sampleExp n d
        let v := r % P.G₀.order d
        return (v, ⟨entry.stepIdx, pkCanon, v⟩ :: wtCache)
  else
    pure (0, wtCache)

/-- Update `tab₁`, `nq`, and `remAns` for a canonicalized `H₁` list query `LCanon`. -/
@[expose] def bdnStepTab₁ (u₁Word : List Bool) (q bankLen ansLen : ℕ) (LCanon : List (List Bool))
    (st : BDNForkPassState) : BDNTab₁Entry × List BDNTab₁Entry × ℕ × List ℕ :=
  match lookupTab₁ st.tab₁ LCanon with
  | some entry => (entry, st.tab₁, st.nq, st.remAns)
  | none =>
      let idx := min st.count bankLen
      if LCanon.contains u₁Word then
        let val := st.remAns.headD 0 % q
        let fIdx := if st.nq < ansLen then some st.nq else none
        let entry : BDNTab₁Entry := ⟨LCanon, idx, fIdx, val⟩
        (entry, entry :: st.tab₁, st.nq + 1, st.remAns.tail)
      else
        let entry : BDNTab₁Entry := ⟨LCanon, idx, none, 0⟩
        (entry, entry :: st.tab₁, st.nq, st.remAns)

/-- One word-level oracle step of the Coron + forking plain-PK BDN simulator. -/
@[expose] noncomputable def bdnForkWordStep (P : BiDecodablePairingGroupFamily)
    (caller : BDNForkCaller P.toPairingGroupFamily)
    (request : Bool × List Bool) (st : BDNForkPassState) :
    ProbComp (List Bool × BDNForkPassState) :=
  let d := caller.groupParameters
  let q := P.G₀.order d
  let bankSample := st.remBank.headD ⟨false, 0⟩
  if !request.1 then
    let m := request.2
    let (entry, tab₀') :=
      bdnStepTab₀ P.toPairingGroupFamily d caller.leftZeroWord caller.rightZeroWord m st.tab₀
        bankSample
    pure (entry.sigWord,
      ⟨tab₀', st.tab₁, m :: st.signed, st.aborted || entry.marked,
        st.count + 1, st.nq, st.remBank.tail, st.remAns, st.wtCache⟩)
  else if request.2.isEmpty then
    pure ([], st)
  else if !request.2.headD false then
    let m := request.2.tail
    let (entry, tab₀') :=
      bdnStepTab₀ P.toPairingGroupFamily d caller.leftZeroWord caller.rightZeroWord m st.tab₀
        bankSample
    pure (entry.hashWord,
      ⟨tab₀', st.tab₁, st.signed, st.aborted,
        st.count + 1, st.nq, st.remBank.tail, st.remAns, st.wtCache⟩)
  else do
    let dec := (Decoder.bits.pair Decoder.bits.list).decode request.2.tail
    let pkCanon := cleanG₁ P d dec.1
    let LCanon := dec.2.map (cleanG₁ P d)
    let (entry, tab₁', nq', remAns') :=
      bdnStepTab₁ caller.leftOneWord q caller.bank.length caller.ans.length LCanon st
    let (w, wtCache') ← lookupOrSampleWt P.toPairingGroupFamily caller.secParam d
      caller.leftOneWord caller.bank.length entry pkCanon st.wtCache
    return (encNat w,
      ⟨st.tab₀, tab₁', st.signed, st.aborted,
        st.count + 1, nq', st.remBank.tail, remAns', wtCache'⟩)

/-- Run the guarded saved-coin native forger (receiving `(d, pk)` via `encProd P.G₀.encDesc
encBits`) against `bdnForkWordStep`. -/
@[expose] noncomputable def bdnForkReplayPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (caller : BDNForkCaller P.toPairingGroupFamily) :
    ProbComp (List Bool × BDNForkPassState) :=
  let forgerInput := encProd P.G₀.encDesc encBits (caller.groupParameters, caller.leftOneWord)
  let replayProg : FunctionOracleComp Bool (List Bool) :=
    savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
      c e keyC keyD (caller.secParam, forgerInput, caller.forgerCoins)
  (replayProg.runState (bdnForkWordStep P caller)).run
    ⟨[], [], [], false, 0, 0, caller.bank, caller.ans, caller.initWtCache⟩

/-- One step of the word-level weighted aggregate-key computation. -/
@[expose] noncomputable def bdnAggStep (P : BiDecodablePairingGroupFamily)
    (inp : BDNAggLoopInput P.toPairingGroupFamily) (st : BDNAggState) : ProbComp BDNAggState :=
  if st.remPks.isEmpty then
    pure st
  else do
    let pkClean := cleanG₁ P inp.groupParameters (st.remPks.headD [])
    let (w, wtCache') ← lookupOrSampleWt P.toPairingGroupFamily inp.secParam inp.groupParameters
      inp.leftOneWord inp.bankLen inp.pksEntry pkClean st.wtCache
    let term := P.G₁.smul (inp.groupParameters, w, pkClean)
    return ⟨st.remPks.tail, P.G₁.add (inp.groupParameters, st.aggKeyWord, term), wtCache'⟩

/-- Compute the weighted aggregate public key of `inp.pksCanon` using the lazy weight cache. -/
@[expose] noncomputable def bdnAggLoop (P : BiDecodablePairingGroupFamily)
    (inp : BDNAggLoopInput P.toPairingGroupFamily) : ProbComp BDNAggState :=
  OracleComp.iterate inp.pksCanon.length (bdnAggStep P inp)
    ⟨inp.pksCanon, P.G₁.encode inp.groupParameters 0, inp.initWtCache⟩

/-- Validate the replay output, execute the verifier's final `H₀`/`H₁` lookups, and package the
aggregate-key loop plan when all Coron and forking preconditions hold. -/
@[expose] def bdnForkPrepareAgg (P : BiDecodablePairingGroupFamily) (c e keyC keyD : ℕ)
    (p : BDNForkCaller P.toPairingGroupFamily × List Bool × BDNForkPassState) :
    Option (BDNForkAggPlan P.toPairingGroupFamily) :=
  let (caller, rawOut, st₁) := p
  let d := caller.groupParameters
  let q := P.G₀.order d
  let forged := decWordPlainForgery.decode rawOut
  let (msgEntry, tab₀₂) :=
    bdnStepTab₀ P.toPairingGroupFamily d caller.leftZeroWord caller.rightZeroWord forged.msg
      st₁.tab₀ (st₁.remBank.headD ⟨false, 0⟩)
  let st₂ : BDNForkPassState :=
    ⟨tab₀₂, st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
      st₁.remBank.tail, st₁.remAns, st₁.wtCache⟩
  let pksCanon := forged.pks.map (cleanG₁ P d)
  let (pksEntry, _, nqFinal, _) :=
    bdnStepTab₁ caller.leftOneWord q caller.bank.length caller.ans.length pksCanon st₂
  let budget := savedCoinBudget c e keyC keyD caller.secParam
  let Q := budget + 1
  match pksEntry.forkIdx with
  | none => none
  | some j =>
      if decide (j < nqFinal) && decide (j < Q) && decide (pksCanon.length ≤ budget) &&
          decide pksCanon.Nodup && pksCanon.contains caller.leftOneWord &&
          !st₂.signed.contains forged.msg && !st₂.aborted &&
          (msgEntry.hashWord == P.G₀.smul (d, msgEntry.exp, caller.rightZeroWord)) &&
          decide (msgEntry.exp % q ≠ 0) then
        some ⟨⟨caller.secParam, d, caller.leftOneWord, caller.bank.length,
          pksEntry, pksCanon, st₂.wtCache⟩,
          j, pksEntry.forkVal, msgEntry.exp, msgEntry.hashWord, P.elem₀OrZero d forged.sig⟩
      else
        none

/-- Check the final pairing verification equation on the aggregated public key and format the
word-level pass output. -/
@[expose] def bdnForkFinalize (P : BiDecodablePairingGroupFamily)
    (plan : BDNForkAggPlan P.toPairingGroupFamily) (aggSt : BDNAggState) : BDNForkOutWord :=
  let d := plan.aggInput.groupParameters
  let verOk :=
    P.pairEncoded (d, plan.sigWord, P.G₁.encode d (P.G₁.generator d)) ==
      P.pairEncoded (d, plan.hashWord, aggSt.aggKeyWord)
  if verOk then
    ⟨some plan.forkIdx, plan.pkWeight, plan.exp, plan.sigWord, aggSt.wtCache⟩
  else
    ⟨none, 0, 0, P.G₀.encode d 0, aggSt.wtCache⟩

/-- Complete single word-level Coron + forking pass: replays `machine`, validates and prepares
the verifier's final lookups via `bdnForkPrepareAgg`, computes the lazy-weight aggregate key via
`bdnAggLoop`, and finalizes the pass output via `bdnForkFinalize`. -/
@[expose] noncomputable def bdnForkPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (caller : BDNForkCaller P.toPairingGroupFamily) :
    ProbComp BDNForkOutWord := do
  let out ← bdnForkReplayPass P machine c e keyC keyD caller
  match bdnForkPrepareAgg P c e keyC keyD (caller, out) with
  | none => return ⟨none, 0, 0, P.G₀.encode caller.groupParameters 0, out.2.wtCache⟩
  | some plan =>
      let aggSt ← bdnAggLoop P plan.aggInput
      return bdnForkFinalize P plan aggSt

/-- Word-level Fermat-inversion extractor computing
`(w₁ - w₂)⁻¹ • (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂)` on encoded `G₀` elements. -/
@[expose] def forkExtractWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (o₁ o₂ : BDNForkOutWord) : List Bool :=
  let q := P.G₀.order d
  let invMod (a : ℕ) : ℕ := if a % q = 0 then 0 else powMod q (a % q) (q - 2)
  let sig₁ := P.elem₀OrZero d o₁.sigWord
  let sig₂ := P.elem₀OrZero d o₂.sigWord
  let term₁ := P.G₀.smul (d, invMod o₁.exp, sig₁)
  let term₂ := P.G₀.smul (d, q - 1, P.G₀.smul (d, invMod o₂.exp, sig₂))
  let diffSig := P.G₀.add (d, term₁, term₂)
  let diffW := (o₁.pkWeight % q + (q - o₂.pkWeight % q)) % q
  P.G₀.smul (d, invMod diffW, diffSig)

/-- Presample the forger's coin tape, `K = 3 * budget + 2` Coron `(coin, exp)` pairs, and two
`Q = budget + 1`-length forking answer vectors. -/
@[expose] noncomputable def bdnForkSampleBundle (P : PairingGroupFamily) (c e keyC keyD : ℕ)
    (x : P.G₀.CoCDHInput P.G₁) : ProbComp BDNForkSampleBundle := do
  let budget := savedCoinBudget c e keyC keyD x.secParam
  let K := budget + budget + budget + 2
  let Q := budget + 1
  let s ← BitString.sampleList budget
  let cs ← OracleComp.replicate K (ProbComp.sampleDyadicCoin budget 1)
  let rhos ← OracleComp.replicate K (P.G₀.sampleExp x.secParam x.groupParameters)
  let ans₁ ← OracleComp.replicate Q (P.G₀.sampleExp x.secParam x.groupParameters)
  let ans₂ ← OracleComp.replicate Q (P.G₀.sampleExp x.secParam x.groupParameters)
  let bank := (cs.zip rhos).map fun p => BLSBankSample.mk p.1 p.2
  return ⟨s, bank, ans₁, ans₂⟩

/-- Run Pass 1 and (on a valid fork index) Pass 2 of the Coron + forking reduction on a
presampled `BDNForkSampleBundle`, returning the extracted `G₀` word (or `encode 0`). -/
@[expose] noncomputable def bdnForkTwoPassesWord (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (p : P.G₀.CoCDHInput P.G₁ × BDNForkSampleBundle) : ProbComp (List Bool) := do
  let x := p.1
  let smp := p.2
  let u₀Word := P.G₀.encode x.groupParameters x.leftZero
  let u₁Word := P.G₁.encode x.groupParameters x.leftOne
  let v₀Word := P.G₀.encode x.groupParameters x.rightZero
  let first ← bdnForkPass P machine c e keyC keyD
    ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, smp.forgerCoins, smp.bank, smp.ans₁, []⟩
  match first.forkIdx with
  | none => return P.G₀.encode x.groupParameters 0
  | some j =>
      let spliced := smp.ans₁.take j ++ smp.ans₂.drop j
      let second ← bdnForkPass P machine c e keyC keyD
        ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, smp.forgerCoins, smp.bank,
          spliced, first.wtCache⟩
      let q := P.G₀.order x.groupParameters
      if second.forkIdx == some j && decide (smp.ans₁.getD j 0 % q ≠ smp.ans₂.getD j 0 % q) then
        return forkExtractWord P x.groupParameters first second
      else
        return P.G₀.encode x.groupParameters 0

/-- Explicit uniform strict-PPT two-pass Coron + forking co-CDH adversary certifying
`BDN.forkCoCDHReduction`: on `(u₀, u₁, v₀)`, outputs `0` if `v₀ = 0`; otherwise samples coins,
Coron bank, and two answer vectors via `bdnForkSampleBundle`, runs both passes via
`bdnForkTwoPassesWord`, and decodes the extracted `G₀` word. -/
@[expose] noncomputable def bdnForkCoCDHAdversary (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ =>
    if P.G₀.encode d v₀ == P.G₀.encode d 0 then
      return 0
    else do
      let inp : P.G₀.CoCDHInput P.G₁ := ⟨n, d, u₀, u₁, v₀⟩
      let smp ← bdnForkSampleBundle P.toPairingGroupFamily c e keyC keyD inp
      let outWord ← bdnForkTwoPassesWord P machine c e keyC keyD (inp, smp)
      return (P.decode₀ d outWord).getD 0

/-! ### Uniform strict-PPT certificate (`isPPT_bdnForkCoCDHAdversary`) -/

private theorem length_encNat_mod_le (a q : ℕ) (hq : 0 < q) :
    (encNat (a % q)).length ≤ (encNat q).length :=
  length_encNat_mono (Nat.le_of_lt (Nat.mod_lt a hq))

private theorem length_cleanG₁_le (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : (cleanG₁ P d w).length ≤ P.G₁.toFamily.elemLenBound d := by
  rw [cleanG₁_eq_encode]
  exact P.G₁.toFamily.length_encode_le_elemLenBound d _

private theorem length_decode_list_le (w : List Bool) :
    (Decoder.bits.list.decode w).length ≤ w.length := by
  by_cases h : w = []
  · simp [Decoder.list, h]
  · change ((frames w).map Decoder.bits.decode).length ≤ w.length
    rw [frames_of_ne_nil h, List.map_cons, List.length_cons]
    have hlt := length_dropDelimited_lt h
    have ih := length_decode_list_le (dropDelimited w)
    simp only [Decoder.list, List.length_map] at ih ⊢
    omega
termination_by w.length

/-- The decoded public-key list of `decWordPlainForgery` has length at most the input word length.
-/
theorem decWordPlainForgery_pks_length_le (w : List Bool) :
    (decWordPlainForgery.decode w).pks.length ≤ w.length :=
  (length_decode_list_le (undelimit w)).trans (length_undelimit_le w)

attribute [local fun_prop] computableInPolyTime_powMod

@[local fun_prop]
private theorem lookupOrSampleWt_ppt (P : PairingGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → P.G₀.Desc} {u₁ : γ → List Bool} {bankLen : γ → ℕ}
    {entry : γ → BDNTab₁Entry} {pkCanon : γ → List Bool} {wtCache : γ → List BDNWtEntry}
    (hn : ComputableInPolyTime n encIn encUnary) (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hu₁ : ComputableInPolyTime u₁ encIn encBits) (hb : ComputableInPolyTime bankLen encIn encNat)
    (he : ComputableInPolyTime entry encIn encBDNTab₁Entry)
    (hpk : ComputableInPolyTime pkCanon encIn encBits)
    (hwt : ComputableInPolyTime wtCache encIn (encList encBDNWtEntry)) :
    IsPPTOn encIn (encProd encNat (encList encBDNWtEntry))
      (fun x => lookupOrSampleWt P (n x) (d x) (u₁ x) (bankLen x) (entry x) (pkCanon x)
        (wtCache x)) := by
  realize_ppt [lookupOrSampleWt, lookupWt]

@[local fun_prop]
private theorem mapCleanG₁_polyTime (P : BiDecodablePairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {l : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hl : ComputableInPolyTime l encIn (encList encBits)) :
    ComputableInPolyTime (fun x => (l x).map (cleanG₁ P (d x))) encIn (encList encBits) :=
  ComputableInPolyTime.mapWith (f := fun q : P.G₀.Desc × List Bool => cleanG₁ P q.1 q.2)
    (par := d) (list := l) (by realize_ppt [cleanG₁]) hd hl

@[local fun_prop]
private theorem cleanG₁_polyTime (P : BiDecodablePairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => cleanG₁ P (d x) (w x)) encIn encBits := by
  realize_ppt [cleanG₁]

@[local fun_prop]
private theorem lookupTab₀_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {tab : γ → List BDNTab₀Entry} {m : γ → List Bool}
    (ht : ComputableInPolyTime tab encIn (encList encBDNTab₀Entry))
    (hm : ComputableInPolyTime m encIn encBits) :
    ComputableInPolyTime (fun x => lookupTab₀ (tab x) (m x)) encIn
      (encSilentOption encBDNTab₀Entry) := by
  realize_ppt [lookupTab₀]

@[local fun_prop]
private theorem makeTab₀Entry_polyTime (P : PairingGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {u₀ v₀ m : γ → List Bool} {s : γ → BLSBankSample}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) (hu₀ : ComputableInPolyTime u₀ encIn encBits)
    (hv₀ : ComputableInPolyTime v₀ encIn encBits) (hm : ComputableInPolyTime m encIn encBits)
    (hs : ComputableInPolyTime s encIn encBLSBankSample) :
    ComputableInPolyTime (fun x => makeTab₀Entry P (d x) (u₀ x) (v₀ x) (m x) (s x))
      encIn encBDNTab₀Entry := by
  realize_ppt [makeTab₀Entry]

@[local fun_prop]
private theorem bdnStepTab₀_polyTime (P : PairingGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {u₀ v₀ m : γ → List Bool} {tab₀ : γ → List BDNTab₀Entry}
    {s : γ → BLSBankSample}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) (hu₀ : ComputableInPolyTime u₀ encIn encBits)
    (hv₀ : ComputableInPolyTime v₀ encIn encBits) (hm : ComputableInPolyTime m encIn encBits)
    (ht : ComputableInPolyTime tab₀ encIn (encList encBDNTab₀Entry))
    (hs : ComputableInPolyTime s encIn encBLSBankSample) :
    ComputableInPolyTime (fun x => bdnStepTab₀ P (d x) (u₀ x) (v₀ x) (m x) (tab₀ x) (s x))
      encIn (encProd encBDNTab₀Entry (encList encBDNTab₀Entry)) := by
  realize_ppt [bdnStepTab₀]

@[local fun_prop]
private theorem bdnStepTab₁_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {u₁ : γ → List Bool} {q bankLen ansLen : γ → ℕ}
    {LCanon : γ → List (List Bool)} {st : γ → BDNForkPassState}
    (hu₁ : ComputableInPolyTime u₁ encIn encBits)
    (hq : ComputableInPolyTime q encIn encNat)
    (hb : ComputableInPolyTime bankLen encIn encNat)
    (ha : ComputableInPolyTime ansLen encIn encNat)
    (hL : ComputableInPolyTime LCanon encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn encBDNForkPassState) :
    ComputableInPolyTime
      (fun x => bdnStepTab₁ (u₁ x) (q x) (bankLen x) (ansLen x) (LCanon x) (st x)) encIn
      (encProd encBDNTab₁Entry
        (encProd (encList encBDNTab₁Entry) (encProd encNat (encList encNat)))) := by
  have _ : ComputableInPolyTime (fun x => min (st x).count (bankLen x)) encIn encNat :=
    ComputableInPolyTime.binary_min' (by realize_ppt) hb
  realize_ppt [bdnStepTab₁, lookupTab₁]

private theorem isPPTOn_bdnForkWordStep (P : BiDecodablePairingGroupFamily) :
    IsPPTOn
      (encHandlerCall (encBDNForkCaller P.toPairingGroupFamily) (encFinEnum Bool)
        encBDNForkPassState)
      (encProd encBits encBDNForkPassState)
      (fun p => bdnForkWordStep P p.1 p.2.1 p.2.2) := by
  have _ : ComputableInPolyTime
      (fun p : BDNForkCaller P.toPairingGroupFamily × (Bool × List Bool) × BDNForkPassState =>
        p.2.1.1)
      (encHandlerCall (encBDNForkCaller P.toPairingGroupFamily) (encFinEnum Bool)
        encBDNForkPassState) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum Bool) (encOut := encBool) id).comp
      (by realize_ppt [encHandlerCall])
  have _ := (Decoder.bits.pair Decoder.bits.list).computableInPolyTime
  realize_ppt [bdnForkWordStep, encHandlerCall]

private theorem mem_support_lookupOrSampleWt_bounds (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u₁Word : List Bool) (bankLen : ℕ) (entry : BDNTab₁Entry)
    (pkCanon : List Bool) (wtCache : List BDNWtEntry) {w : ℕ} {wtCache' : List BDNWtEntry}
    (hwt : (w, wtCache') ∈ (ProbComp.eval
      (lookupOrSampleWt P.toPairingGroupFamily n d u₁Word bankLen entry pkCanon wtCache)).support)
    {wtMax : ℕ} (hqLe : (encNat (P.G₀.order d)).length + 1 ≤ wtMax)
    (hfork : (encNat entry.forkVal).length ≤ wtMax)
    (hinv : ∀ e ∈ wtCache, (encNat e.val).length ≤ wtMax)
    (hpkLen : pkCanon.length ≤ P.G₁.toFamily.elemLenBound d) :
    (encNat w).length ≤ wtMax ∧
    (∀ e ∈ wtCache', (encNat e.val).length ≤ wtMax) ∧
    (encList encBDNWtEntry wtCache').length ≤
      (encList encBDNWtEntry wtCache).length +
        4 * (encNat bankLen).length + 4 * P.G₁.toFamily.elemLenBound d +
        2 * (encNat (P.G₀.order d)).length + 16 := by
  unfold lookupOrSampleWt at hwt
  split_ifs at hwt with h1 h2
  · supp_cases hwt
    exact ⟨hfork, hinv, by omega⟩
  · cases hlw : lookupWt wtCache entry.stepIdx pkCanon with
    | some e =>
        rw [hlw] at hwt
        supp_cases hwt
        exact ⟨hinv e (List.mem_of_find?_eq_some hlw), hinv, by omega⟩
    | none =>
        rw [hlw] at hwt
        supp_cases hwt with ⟨r, _, rfl, rfl⟩
        have hv : (encNat (r % P.G₀.order d)).length ≤ (encNat (P.G₀.order d)).length + 1 :=
          (length_encNat_mod_le r (P.G₀.order d) (P.G₀.prime_order d).pos).trans (Nat.le_succ _)
        have hstLen := length_encNat_mono (Nat.le_of_lt h2)
        refine ⟨hv.trans hqLe, fun e he =>
          (List.mem_cons.mp he).elim (fun h => h ▸ hv.trans hqLe) (hinv e), ?_⟩
        rw [encList_cons, List.length_append, length_delimit]
        enc_len [encBDNWtEntry_apply]
  · supp_cases hwt
    have h0 : (encNat 0).length ≤ (encNat (P.G₀.order d)).length + 1 := by simp [encNat]
    exact ⟨h0.trans hqLe, hinv, by omega⟩

private theorem bdnStepTab₀_bounds (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀Word v₀Word msg : List Bool) (tab₀ : List BDNTab₀Entry) (sample : BLSBankSample)
    {cS dS bankMax : ℕ}
    (hlenS : ∀ p : P.G₀.Desc × List Bool × List Bool × BLSBankSample,
      let e := makeTab₀Entry P p.1 p.2.1 p.2.2.1 [] p.2.2.2
      (encProd encBits encBits (e.hashWord, e.sigWord)).length ≤
        cS * ((encProd P.G₀.encDesc (encProd encBits (encProd encBits encBLSBankSample)) p).length
          + 1) ^ dS)
    (hsampleLen : (encBLSBankSample sample).length ≤ bankMax) :
    let entry₀Bound := cS * (2 * (P.G₀.encDesc d).length +
      2 * u₀Word.length + 2 * v₀Word.length + bankMax + 65) ^ dS + P.G₀.elemLenBound d + 16
    (∀ e ∈ tab₀, e.hashWord.length ≤ entry₀Bound ∧ e.sigWord.length ≤ entry₀Bound ∧
      (encNat e.exp).length ≤ bankMax) →
    let res := bdnStepTab₀ P d u₀Word v₀Word msg tab₀ sample
    (res.1.hashWord.length ≤ entry₀Bound ∧ res.1.sigWord.length ≤ entry₀Bound ∧
      (encNat res.1.exp).length ≤ bankMax) ∧
    (∀ e ∈ res.2, e.hashWord.length ≤ entry₀Bound ∧ e.sigWord.length ≤ entry₀Bound ∧
      (encNat e.exp).length ≤ bankMax) ∧
    (encList encBDNTab₀Entry res.2).length ≤ (encList encBDNTab₀Entry tab₀).length +
      4 * msg.length + 8 * entry₀Bound + 4 * bankMax + 64 := by
  intro entry₀Bound hinv res
  dsimp only [res, bdnStepTab₀]
  cases hf : lookupTab₀ tab₀ msg with
  | some e =>
      refine ⟨hinv e (List.mem_of_find?_eq_some hf), hinv, ?_⟩
      simp only [Option.isSome_some, ↓reduceIte]
      omega
  | none =>
      have _ : (encBool sample.coin).length = 1 := by cases sample.coin <;> rfl
      have hexpLen : (encNat sample.exponent).length ≤ bankMax := by
        enc_len [encBLSBankSample_apply] at hsampleLen ⊢
      have harg : (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBLSBankSample))
          (d, u₀Word, v₀Word, sample)).length + 1 ≤
          2 * (P.G₀.encDesc d).length + 2 * u₀Word.length + 2 * v₀Word.length + bankMax + 65 := by
        enc_len
      have hpow := (hlenS (d, u₀Word, v₀Word, sample)).trans
        (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left harg dS))
      have hmk : let e := makeTab₀Entry P d u₀Word v₀Word msg sample
          e.hashWord.length ≤ entry₀Bound ∧ e.sigWord.length ≤ entry₀Bound ∧
          (encNat e.exp).length ≤ bankMax := by
        refine ⟨?_, ?_, hexpLen⟩ <;> enc_len [makeTab₀Entry, entry₀Bound] at hpow ⊢
      refine ⟨hmk, fun e he => (List.mem_cons.mp he).elim (· ▸ hmk) (hinv e), ?_⟩
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
        encList_cons, List.length_append, length_delimit]
      enc_len [encBDNTab₀Entry_apply, makeTab₀Entry] at hmk ⊢

private theorem bdnStepTab₁_bounds (u₁Word : List Bool) (q bankLen ansLen : ℕ) (hq : 0 < q)
    (LCanon : List (List Bool)) (st : BDNForkPassState)
    (hinv : ∀ e ∈ st.tab₁, (encNat e.forkVal).length ≤ (encNat q).length + 1) :
    let res := bdnStepTab₁ u₁Word q bankLen ansLen LCanon st
    (∀ e ∈ res.2.1, (encNat e.forkVal).length ≤ (encNat q).length + 1) ∧
    (encNat res.1.forkVal).length ≤ (encNat q).length + 1 ∧
    (encList encBDNTab₁Entry res.2.1).length ≤ (encList encBDNTab₁Entry st.tab₁).length +
      4 * (encList encBits LCanon).length + 4 * (encNat bankLen).length +
      4 * (encNat ansLen).length + 4 * ((encNat q).length + 1) + 64 ∧
    (encNat res.2.2.1).length ≤ (encNat st.nq).length + 1 ∧
    (encList encNat res.2.2.2).length ≤ (encList encNat st.remAns).length := by
  dsimp only [bdnStepTab₁]
  cases hl : lookupTab₁ st.tab₁ LCanon with
  | some e =>
      dsimp only
      exact ⟨hinv, hinv e (List.mem_of_find?_eq_some hl), by omega, Nat.le_succ _, le_rfl⟩
  | none =>
      dsimp only
      have hminLen := length_encNat_mono (Nat.min_le_right st.count bankLen)
      have hcons (fv : ℕ) (fi : Option ℕ) (hfv : (encNat fv).length ≤ (encNat q).length + 1)
          (hfi : (encSilentOption encNat fi).length ≤ (encNat ansLen).length + 2) :
          (encList encBDNTab₁Entry (⟨LCanon, min st.count bankLen, fi, fv⟩ :: st.tab₁)).length ≤
            (encList encBDNTab₁Entry st.tab₁).length + 4 * (encList encBits LCanon).length +
            4 * (encNat bankLen).length + 4 * (encNat ansLen).length +
            4 * ((encNat q).length + 1) + 64 := by
        rw [encList_cons, List.length_append, length_delimit]
        enc_len [encBDNTab₁Entry_apply]
      by_cases hcont : LCanon.contains u₁Word = true
      · simp only [hcont, ↓reduceIte]
        have hv := (length_encNat_mod_le (st.remAns.headD 0) q hq).trans (Nat.le_succ _)
        have hfLen : (encSilentOption encNat (if st.nq < ansLen then some st.nq else none)).length ≤
            (encNat ansLen).length + 2 :=
          (length_encOption_le encNat fun _ h => by
            split_ifs at h with hlt
            simp only [Option.some.injEq] at h
            exact h ▸ length_encNat_mono (Nat.le_of_lt hlt)).trans (Nat.le_succ _)
        exact ⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hv) (hinv e), hv,
          hcons _ _ hv hfLen, length_encNat_add_le st.nq 1,
          length_encList_sublist encNat st.remAns.tail_sublist⟩
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        have hv : (encNat 0).length ≤ (encNat q).length + 1 := by simp [encNat]
        exact ⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hv) (hinv e), hv,
          hcons _ _ hv (by simp [encSilentOption]), Nat.le_succ _, le_rfl⟩

private theorem isPPTOn_bdnForkReplayPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encBDNForkCaller P.toPairingGroupFamily) (encProd encBits encBDNForkPassState)
      (bdnForkReplayPass P machine c e keyC keyD) := by
  unfold bdnForkReplayPass
  let Caller := BDNForkCaller P.toPairingGroupFamily
  let bankMax (c : Caller) :=
    (encList encBLSBankSample c.bank).length + (encBLSBankSample ⟨false, 0⟩).length
  let qLen (c : Caller) := (encNat (P.G₀.order c.groupParameters)).length + 1
  let e₁Len (c : Caller) := P.G₁.toFamily.elemLenBound c.groupParameters
  obtain ⟨cS, dS, hlenS⟩ := (show ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × BLSBankSample =>
        let e := makeTab₀Entry P.toPairingGroupFamily p.1 p.2.1 p.2.2.1 [] p.2.2.2
        (e.hashWord, e.sigWord))
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBLSBankSample)))
      (encProd encBits encBits) by realize_ppt [makeTab₀Entry]).polyBounded_length.exists_le
  let entry₀Bound (c : Caller) := cS * (2 * (P.G₀.encDesc c.groupParameters).length +
    2 * c.leftZeroWord.length + 2 * c.rightZeroWord.length + bankMax c + 65) ^ dS +
    P.G₀.elemLenBound c.groupParameters + 16
  let wtValMax (c : Caller) := qLen c + (encList encBDNWtEntry c.initWtCache).length
  let resFinal (c : Caller) (req : List Bool) :=
    64 * (req.length * (2 * e₁Len c + 4)) + 64 * req.length + 64 * entry₀Bound c + 64 * e₁Len c +
      64 * wtValMax c + 64 * bankMax c + 64 * (encNat c.bank.length).length +
      64 * (encNat c.ans.length).length + 512
  let invFinal (c : Caller) (st : BDNForkPassState) : Prop :=
    (∀ e ∈ st.tab₀, e.hashWord.length ≤ entry₀Bound c ∧ e.sigWord.length ≤ entry₀Bound c ∧
      (encNat e.exp).length ≤ bankMax c) ∧ (∀ e ∈ st.tab₁, (encNat e.forkVal).length ≤ qLen c) ∧
    (encList encBLSBankSample st.remBank).length ≤ (encList encBLSBankSample c.bank).length ∧
    (encList encNat st.remAns).length ≤ (encList encNat c.ans).length ∧
    (∀ e ∈ st.wtCache, (encNat e.val).length ≤ wtValMax c)
  let inp (c : Caller) := encProd P.G₀.encDesc encBits (c.groupParameters, c.leftOneWord)
  have _ : ComputableInPolyTime inp (encBDNForkCaller P.toPairingGroupFamily) encBits :=
    (show ComputableInPolyTime (fun c : Caller => (c.groupParameters, c.leftOneWord)) _
      (encProd P.G₀.encDesc encBits) by realize_ppt).encoding_comp
  refine IsOraclePPTOn.isPPTOn_runState (isOraclePPTOn_savedRawWordReplay machine c e keyC keyD)
    (prepare := fun c : Caller => (c.secParam, inp c, c.forgerCoins))
    (by realize_ppt [encReplayInput]) (isPPTOn_bdnForkWordStep P)
    (initial := fun c : Caller => ⟨[], [], [], false, 0, 0, c.bank, c.ans, c.initWtCache⟩)
    (by realize_ppt) invFinal
    (fun caller => ⟨by simp, by simp, le_rfl, le_rfl, fun _ he => by
      have hmem := length_le_encList_of_mem encBDNWtEntry he
      enc_len [wtValMax, encBDNWtEntry_apply] at hmem ⊢⟩)
    (resources := resFinal)
    (by realize_ppt [resFinal, entry₀Bound, bankMax, wtValMax, qLen, e₁Len]) ?_
  intro caller request state hinv result hres
  have htailBank := length_encList_sublist encBLSBankSample state.remBank.tail_sublist
  have hcountStep := length_encNat_add_le state.count 1
  have hsampleLen : (encBLSBankSample (state.remBank.headD ⟨false, 0⟩)).length ≤ bankMax caller :=
    (length_encBLSBankSample_headD_le state.remBank).trans (Nat.add_le_add_right hinv.2.2.1 _)
  have htab₀Step (m : List Bool) := bdnStepTab₀_bounds P.toPairingGroupFamily
    caller.groupParameters caller.leftZeroWord caller.rightZeroWord m state.tab₀
    (state.remBank.headD ⟨false, 0⟩) hlenS hsampleLen hinv.1
  rcases request with ⟨false | true, word⟩
  · simp only [bdnForkWordStep, Bool.not_false, ↓reduceIte] at hres
    supp_cases hres
    obtain ⟨he, hti, htl⟩ := htab₀Step word
    exact ⟨⟨hti, hinv.2.1, htailBank.trans hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩,
      by enc_len [resFinal, entry₀Bound] at he ⊢,
      by enc_len [encBDNForkPassState_apply, resFinal, entry₀Bound, encList_cons] at htl ⊢⟩
  · rcases word with _ | ⟨false | true, rest⟩
    · simp only [bdnForkWordStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil] at hres
      supp_cases hres
      exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩
    · simp only [bdnForkWordStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_cons, List.headD_cons, Bool.not_false, List.tail_cons] at hres
      supp_cases hres
      obtain ⟨he, hti, htl⟩ := htab₀Step rest
      exact ⟨⟨hti, hinv.2.1, htailBank.trans hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩,
        by enc_len [resFinal, entry₀Bound] at he ⊢,
        by enc_len [encBDNForkPassState_apply, resFinal, entry₀Bound] at htl ⊢⟩
    · simp only [bdnForkWordStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_cons, List.headD_cons, List.tail_cons] at hres
      supp_cases hres with ⟨⟨w, wtCache'⟩, hwt, rfl⟩
      have hLLen : (encList encBits (((Decoder.bits.pair Decoder.bits.list).decode rest).2.map
            (cleanG₁ P caller.groupParameters))).length ≤ rest.length * (2 * e₁Len caller + 4) :=
        (length_encList_le_mul encBits (b := e₁Len caller)
          (by simpa [Decoder.pair] using
            (length_decode_list_le (dropDelimited rest)).trans (length_dropDelimited_le rest))
          fun _ hx => (List.mem_map.mp hx).elim fun _ ⟨_, h⟩ => h ▸ length_cleanG₁_le P _ _
        ).trans (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨htab₁Inv, hforkLen, htab₁L, hnqL, hremAnsL⟩ := bdnStepTab₁_bounds caller.leftOneWord
        (P.G₀.order caller.groupParameters) caller.bank.length caller.ans.length
        (P.G₀.prime_order caller.groupParameters).pos _ state hinv.2.1
      obtain ⟨hwL, hwtInv, hwtL⟩ := mem_support_lookupOrSampleWt_bounds P caller.secParam
        caller.groupParameters caller.leftOneWord caller.bank.length _ _ state.wtCache hwt
        (Nat.le_add_right (qLen caller) _) (hforkLen.trans (Nat.le_add_right _ _))
        hinv.2.2.2.2 (length_cleanG₁_le P _ _)
      have hmulL := Nat.mul_le_mul_right (2 * e₁Len caller + 4) (Nat.le_add_right rest.length 1)
      refine ⟨⟨hinv.1, htab₁Inv, htailBank.trans hinv.2.2.1, hremAnsL.trans hinv.2.2.2.1, hwtInv⟩,
        by enc_len [resFinal, wtValMax, qLen] at hwL ⊢, ?_⟩
      rcases hst : bdnStepTab₁ caller.leftOneWord (P.G₀.order caller.groupParameters)
        caller.bank.length caller.ans.length _ state with ⟨_, tab₁', nq', remAns'⟩
      rw [hst] at htab₁L hnqL hremAnsL
      dsimp only [qLen, e₁Len, wtValMax] at hLLen htab₁L hnqL hremAnsL hmulL hwtL ⊢
      enc_len [encBDNForkPassState_apply, resFinal, wtValMax, qLen, e₁Len]

private theorem isPPTOn_bdnAggLoop (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encBDNAggLoopInput P.toPairingGroupFamily) encBDNAggState (bdnAggLoop P) := by
  unfold bdnAggLoop
  let entryMax (inp : BDNAggLoopInput P.toPairingGroupFamily) : ℕ :=
    4 * (encNat inp.bankLen).length + 4 * P.G₁.toFamily.elemLenBound inp.groupParameters +
      4 * (encNat (P.G₀.order inp.groupParameters)).length + 36
  let sBound (inp : BDNAggLoopInput P.toPairingGroupFamily) : ℕ :=
    2 * (encList encBits inp.pksCanon).length + 2 * P.G₁.toFamily.elemLenBound inp.groupParameters +
      2 * ((encList encBDNWtEntry inp.initWtCache).length +
        inp.pksCanon.length * entryMax inp) + 32
  let inv (inp : BDNAggLoopInput P.toPairingGroupFamily) (i : ℕ) (st : BDNAggState) : Prop :=
    (∃ u : P.G₁.Carrier inp.groupParameters, st.aggKeyWord = P.G₁.encode inp.groupParameters u) ∧
    (encList encBits st.remPks).length ≤ (encList encBits inp.pksCanon).length ∧
    (encList encBDNWtEntry st.wtCache).length ≤
      (encList encBDNWtEntry inp.initWtCache).length + i * entryMax inp
  refine (IsPPTOn.iterateWith_spec
    (count := fun inp : BDNAggLoopInput P.toPairingGroupFamily => inp.pksCanon.length)
    (initial := fun inp => ⟨inp.pksCanon, P.G₁.encode inp.groupParameters 0, inp.initWtCache⟩)
    (by realize_ppt) (by realize_ppt)
    (by realize_ppt [bdnAggStep]) inv
    (fun _ => ⟨⟨0, rfl⟩, le_rfl, by simp⟩) ?_
    (size := sBound)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (show ComputableInPolyTime sBound (encBDNAggLoopInput P.toPairingGroupFamily) encUnary by
        realize_ppt [sBound, entryMax]).polyBounded_length)
    fun inp i st hi ⟨⟨u, hu⟩, hremL, hwtL⟩ => by
      have _ : st.aggKeyWord.length ≤ P.G₁.toFamily.elemLenBound inp.groupParameters :=
        hu ▸ P.G₁.toFamily.length_encode_le_elemLenBound inp.groupParameters u
      have _ : i * entryMax inp ≤ inp.pksCanon.length * entryMax inp :=
        Nat.mul_le_mul_right _ hi
      enc_len [sBound, encBDNAggState_apply]).1
  intro inp i st _ ⟨⟨u, hu⟩, hremL, hwtL⟩ next hnext
  cases hrem : st.remPks with
  | nil =>
      simp only [bdnAggStep, hrem, List.isEmpty_nil, ↓reduceIte] at hnext
      supp_cases hnext
      exact ⟨⟨u, hu⟩, hremL,
        hwtL.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)⟩
  | cons pkW rest =>
      simp only [bdnAggStep, hrem, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons] at hnext
      supp_cases hnext with ⟨⟨w, wtCache'⟩, hwt, rfl⟩
      let M : ℕ := ((encNat (P.G₀.order inp.groupParameters)).length + 1) +
        (encNat inp.pksEntry.forkVal).length + (encList encBDNWtEntry st.wtCache).length
      have hwtGrow := (mem_support_lookupOrSampleWt_bounds P inp.secParam inp.groupParameters
        inp.leftOneWord inp.bankLen inp.pksEntry (cleanG₁ P inp.groupParameters pkW)
        st.wtCache hwt (wtMax := M) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
        (fun e he => by
          have hm := length_le_encList_of_mem encBDNWtEntry he
          enc_len [M, encBDNWtEntry_apply] at hm ⊢)
        (length_cleanG₁_le P inp.groupParameters pkW)).2.2
      refine ⟨⟨u + (w : ZMod (P.G₀.order inp.groupParameters)) •
          (P.decode₁ inp.groupParameters pkW).getD 0, by
          rw [hu, cleanG₁_eq_encode, P.G₁.smul_encode, P.G₁.add_encode]⟩,
        (length_encList_sublist encBits (hrem ▸ List.sublist_cons_self _ _)).trans hremL, ?_⟩
      dsimp only [entryMax] at hwtL ⊢
      rw [Nat.succ_mul]
      omega

private theorem computableInPolyTime_bdnForkPrepareAgg (P : BiDecodablePairingGroupFamily)
    (c e keyC keyD : ℕ) :
    ComputableInPolyTime (bdnForkPrepareAgg P c e keyC keyD)
      (encProd (encBDNForkCaller P.toPairingGroupFamily) (encProd encBits encBDNForkPassState))
      (encSilentOption (encBDNForkAggPlan P.toPairingGroupFamily)) := by
  have _ := decWordPlainForgery.computableInPolyTime
  realize_ppt [bdnForkPrepareAgg]

private theorem computableInPolyTime_bdnForkFinalize (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : BDNForkAggPlan P.toPairingGroupFamily × BDNAggState =>
        bdnForkFinalize P p.1 p.2)
      (encProd (encBDNForkAggPlan P.toPairingGroupFamily) encBDNAggState)
      encBDNForkOutWord := by
  have _ : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => P.pairEncoded p)
      (encProd P.G₀.encDesc (encProd encBits encBits)) encBits :=
    P.toPairingGroupFamily.computableInPolyTime_pairEncoded
  realize_ppt [bdnForkFinalize]

private theorem isPPTOn_bdnForkPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encBDNForkCaller P.toPairingGroupFamily) encBDNForkOutWord
      (bdnForkPass P machine c e keyC keyD) := by
  have _ := isPPTOn_bdnForkReplayPass P machine c e keyC keyD
  have _ := isPPTOn_bdnAggLoop P
  have _ := computableInPolyTime_bdnForkPrepareAgg P c e keyC keyD
  have _ := computableInPolyTime_bdnForkFinalize P
  realize_ppt [bdnForkPass]

@[local fun_prop]
private theorem computableInPolyTime_forkExtractWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × BDNForkOutWord × BDNForkOutWord =>
        forkExtractWord P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBDNForkOutWord encBDNForkOutWord)) encBits := by
  realize_ppt [forkExtractWord]

attribute [local fun_prop] PrimeOrderGroupFamily.encCoCDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftZero_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftOne_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_rightZero_polyTime

private theorem isPPTOn_bdnForkSampleBundle (P : PairingGroupFamily) (c e keyC keyD : ℕ) :
    IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBDNForkSampleBundle
      (bdnForkSampleBundle P c e keyC keyD) := by
  realize_ppt [bdnForkSampleBundle]

private theorem list_op_min_polyTime {γ β : Type} {encIn : γ ↪ List Bool} {encOut : β ↪ List Bool}
    {l : γ → List ℕ} {j : γ → ℕ} (f : List ℕ → ℕ → β)
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hj : ComputableInPolyTime j encIn encNat)
    (hf : ∀ k : γ → ℕ, ComputableInPolyTime k encIn encUnary →
      ComputableInPolyTime (fun x => f (l x) (k x)) encIn encOut)
    (heq : ∀ xs n, xs.length ≤ n → f xs n = f xs xs.length) :
    ComputableInPolyTime (fun x => f (l x) (j x)) encIn encOut := by
  have hmin : ComputableInPolyTime (fun x => min (l x).length (j x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' (by realize_ppt) hj
  have hEq : (fun x => f (l x) (j x)) = fun x => f (l x) (min (l x).length (j x)) := by
    funext x
    by_cases h : (l x).length ≤ j x
    · rw [Nat.min_eq_left h, heq _ _ h]
    · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
  rw [hEq]
  exact hf _ hmin

@[local fun_prop]
private theorem take_encNat_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {j : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (l x).take (j x)) encIn (encList encNat) :=
  list_op_min_polyTime (fun xs n => xs.take n) hl hj (fun _ _ => by realize_ppt) fun xs n h => by
    rw [List.take_of_length_le h, List.take_length]

@[local fun_prop]
private theorem drop_encNat_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {j : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (l x).drop (j x)) encIn (encList encNat) :=
  list_op_min_polyTime (fun xs n => xs.drop n) hl hj (fun _ _ => by realize_ppt) fun xs n h => by
    rw [List.drop_of_length_le h, List.drop_length]

attribute [local fun_prop] ComputableInPolyTime.listGetD_binary

private theorem isPPTOn_bdnForkTwoPassesWord (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd (P.G₀.encCoCDHInput P.G₁) encBDNForkSampleBundle) encBits
      (bdnForkTwoPassesWord P machine c e keyC keyD) := by
  have _ := isPPTOn_bdnForkPass P machine c e keyC keyD
  realize_ppt [bdnForkTwoPassesWord]

/-- **`bdnForkCoCDHAdversary` is uniform strict PPT** for every finite-control native machine
`machine` and polynomial parameters `(c, e, keyC, keyD)`. -/
theorem isPPT_bdnForkCoCDHAdversary (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    (bdnForkCoCDHAdversary P machine c e keyC keyD).IsPPT := by
  have _ := isPPTOn_bdnForkSampleBundle P.toPairingGroupFamily c e keyC keyD
  have _ := isPPTOn_bdnForkTwoPassesWord P machine c e keyC keyD
  have hword : IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits (fun x =>
      if P.G₀.encode x.groupParameters x.rightZero == P.G₀.encode x.groupParameters 0 then
        pure (P.G₀.encode x.groupParameters 0)
      else do
        let smp ← bdnForkSampleBundle P.toPairingGroupFamily c e keyC keyD x
        let outWord ← bdnForkTwoPassesWord P machine c e keyC keyD (x, smp)
        return P.elem₀OrZero x.groupParameters outWord) := by
    realize_ppt
  refine hword.congr fun x => ?_
  dsimp only [bdnForkCoCDHAdversary]
  split_ifs
  · simp [pmf_norm]
  · simp only [pmf_norm, P.elem₀OrZero_eq_encode]

end Cslib.Crypto.BDN
