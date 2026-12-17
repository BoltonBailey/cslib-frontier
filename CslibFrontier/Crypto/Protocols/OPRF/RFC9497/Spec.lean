/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.BatchedDLEQ
import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Tactic.UniformRelabel

/-!
# RFC 9497 OPRF, VOPRF, and POPRF protocol specification

This module formalizes the three protocol modes of RFC 9497 (*Oblivious Pseudorandom Functions
(OPRFs) Using Prime-Order Groups*, [DavidsonFazHernandezSullivanWood2023], locator not verified)
over an additive `ZMod q`-module `G` with generator `g : G`:

* **Domain separation:** `Mode` (`oprf = 0x00`, `voprf = 0x01`, `poprf = 0x02`),
  `contextString = "OPRFV1-" || mode || "-" || suiteID`, and `DomainTag` (`HashToGroup`,
  `HashToScalar`, `DeriveKeyPair`, `Finalize`, `Seed`, `Composite`, `Challenge`) bound to
  `contextString` via `dst`, with joint injectivity (`contextString_injective`, `dst_injective`)
  ensuring cross-mode, cross-tag, and cross-ciphersuite disjointness. Note that RFC 9497 binds
  `HashToGroup-`, `HashToScalar-`, `DeriveKeyPair`, and `Seed-` directly to `contextString` while
  placing `Finalize`, `Composite`, and `Challenge` inside length-prefixed hash transcripts
  alongside `contextString` or `seed`; `dst` models the uniform `prefix || contextString` binding.
* **`OPRF` (`mode = 0x00`, `2HashDH`, [JareckiKiayiasKrawczyk2014], locator not verified):**
  `blind`, `blindEvaluate`, `finalize`, and `evaluate`, rejecting the identity element `0`.
* **`VOPRF` (`mode = 0x01`, verifiable `2HashDH`, [JareckiKiayiasKrawczyk2014], locator not
  verified):** `voprfBlindEvaluate` and `voprfFinalize` using `BatchedDLEQ` proofs against
  `(pk, blinded, evaluated)` (sharing `blind` and `evaluate` with `OPRF`).
* **`POPRF` (`mode = 0x02`, `3HashTDH`, [TyagiCeliRistenpartSullivanTessaroWood2022], locator not
  verified):** `tweakedKey sk info = sk + H3 info`, `tweakedPublicKey pk info = pk + H3 info • g`,
  explicit zero-tweak (`tweakedKey = 0` / `tweakedPublicKey = 0`) and identity-element abort
  guards, `poprfBlindEvaluate` returning `tweakedKey⁻¹ • blinded` with a swapped-role DLEQ proof
  against `(tweakedPK, evaluated, blinded)` (certifying `tweakedKey • evaluated = blinded`),
  `poprfFinalize`, and `poprfEvaluate`.
* **Wire decoding boundary:** `decodeNonzero` layers RFC 9497's `DeserializeElement`
  identity-element rejection onto `DecodablePrimeOrderGroupFamily.decode`.

## Scope

This module specifies protocol operations, domain separation, honest-run correctness across all
three modes, exact blinding uniformity and input independence (reusing
`Cslib.Crypto.Protocols.OPRF.uniformOfFintype_bind_units_smul_of_ne_zero` and
`ZMod.units_smul_left_bijective_of_card_eq`), and boundary abort characterizations. Interactive UC
emulation, programmable random-oracle reductions, and strict-PPT realizations are tracked under
`#17987` (Milestones 2–5).

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.RFC9497.Mode`, `Cslib.Crypto.Protocols.OPRF.RFC9497.Mode.toByte`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.asciiBytes`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.contextString`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.DomainTag`, `Cslib.Crypto.Protocols.OPRF.RFC9497.dst`:
  RFC 9497 execution modes, context strings, and domain-separation tags.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.blind`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.blindEvaluate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.finalize`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.evaluate`: `OPRF` (`mode = 0x00`) operations.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.VerifiableEvaluation`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.voprfBlindEvaluate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.voprfFinalize`: `VOPRF` (`mode = 0x01`) operations.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.tweakedKey`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.tweakedPublicKey`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.poprfBlindEvaluate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.poprfFinalize`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.poprfEvaluate`: `POPRF` (`mode = 0x02`) operations.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.decodeNonzero`: identity-rejecting decoder over a
  `DecodablePrimeOrderGroupFamily`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.RFC9497.contextString_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.dst_injective`: injectivity of `contextString` and joint
  cross-mode/cross-tag/cross-suite disjointness of `dst`.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.finalize_blindEvaluate_eq_evaluate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.voprfFinalize_voprfBlindEvaluate_eq_evaluate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate`: exact
  honest-run correctness for `OPRF`, `VOPRF`, and `POPRF`.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.blind_uniform_nonzero`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.blind_distrib_eq_of_ne_zero`: exact uniformity of
  `r • H1 x` over `G \ {0}` and input-independent obliviousness for `H1 x ≠ 0`.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.blind_eq_none_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.blindEvaluate_eq_none_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.evaluate_eq_none_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.voprfBlindEvaluate_eq_none_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.poprfBlindEvaluate_eq_none_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.poprfEvaluate_eq_none_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.poprfFinalize_of_tweakedPublicKey_zero`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.decodeNonzero_eq_some_iff`: zero-tweak and identity-element
  rejection boundary theorems.

## References

* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497][DavidsonFazHernandezSullivanWood2023]
  (locator not verified).
* [S. Jarecki, A. Kiayias, and H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*, ASIACRYPT 2014][JareckiKiayiasKrawczyk2014]
  (locator not verified).
* [N. Tyagi, S. Celi, T. Ristenpart, N. Sullivan, S. Tessaro, and C. A. Wood, *A Fast and Simple
  Partially Oblivious PRF, with Applications*, EUROCRYPT 2022]
  [TyagiCeliRistenpartSullivanTessaroWood2022] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.RFC9497

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF
open Cslib.Probability

/-! ### Modes, context strings, and domain-separation tags -/

/-- Execution modes of RFC 9497 ([DavidsonFazHernandezSullivanWood2023], locator not verified):
base `OPRF` (`0x00`), verifiable `VOPRF` (`0x01`), and partially oblivious `POPRF` (`0x02`). -/
inductive Mode where
  /-- Base Oblivious PRF (`mode = 0x00`, `2HashDH`). -/
  | oprf
  /-- Verifiable Oblivious PRF (`mode = 0x01`, `2HashDH` with batched DLEQ). -/
  | voprf
  /-- Partially Oblivious PRF (`mode = 0x02`, `3HashTDH` with tweaked key and batched DLEQ). -/
  | poprf
  deriving DecidableEq, Repr

/-- Single-byte mode tag (`0x00`, `0x01`, `0x02`) of RFC 9497. -/
@[expose] def Mode.toByte : Mode → UInt8
  | .oprf => 0x00
  | .voprf => 0x01
  | .poprf => 0x02

/-- `Mode.toByte` is injective across the three RFC 9497 modes. -/
theorem Mode.toByte_injective : Function.Injective Mode.toByte := by
  intro m₁ m₂ h
  cases m₁ <;> cases m₂ <;> first | rfl | cases h

/-- Encode an ASCII label string as a list of octets (`List UInt8`). -/
@[expose] def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- RFC 9497 context string `"OPRFV1-" || mode || "-" || suiteID`
([DavidsonFazHernandezSullivanWood2023], locator not verified). -/
@[expose] def contextString (mode : Mode) (suiteID : List UInt8) : List UInt8 :=
  asciiBytes "OPRFV1-" ++ [mode.toByte] ++ asciiBytes "-" ++ suiteID

/-- `contextString` is jointly injective in the execution mode and ciphersuite identifier. -/
theorem contextString_injective {m₁ m₂ : Mode} {s₁ s₂ : List UInt8}
    (h : contextString m₁ s₁ = contextString m₂ s₂) :
    m₁ = m₂ ∧ s₁ = s₂ := by
  simp only [contextString, List.append_assoc, List.cons_append, List.nil_append] at h
  have htail := List.append_cancel_left h
  simp only [List.cons.injEq] at htail
  exact ⟨Mode.toByte_injective htail.1, List.append_cancel_left htail.2⟩

/-- Domain-separation tag kinds used in RFC 9497
([DavidsonFazHernandezSullivanWood2023], locator not verified). -/
inductive DomainTag where
  /-- `HashToGroup-` tag for input-to-group hashing `H1`. -/
  | hashToGroup
  /-- `HashToScalar-` tag for scalar hashing `H3` and composite scalars. -/
  | hashToScalar
  /-- `DeriveKeyPair` tag for deterministic key-pair derivation. -/
  | deriveKeyPair
  /-- `Finalize` tag for finalization hashing `H2`. -/
  | finalize
  /-- `Seed-` tag for batched DLEQ composite-weight seed derivation. -/
  | seed
  /-- `Composite` tag for per-index batched DLEQ composite weights. -/
  | composite
  /-- `Challenge` tag for batched DLEQ Fiat–Shamir challenge hashing. -/
  | challenge
  deriving DecidableEq, Repr

/-- ASCII prefix bytes for each RFC 9497 domain-separation tag. -/
@[expose] def DomainTag.prefixBytes : DomainTag → List UInt8
  | .hashToGroup => asciiBytes "HashToGroup-"
  | .hashToScalar => asciiBytes "HashToScalar-"
  | .deriveKeyPair => asciiBytes "DeriveKeyPair"
  | .finalize => asciiBytes "Finalize"
  | .seed => asciiBytes "Seed-"
  | .composite => asciiBytes "Composite"
  | .challenge => asciiBytes "Challenge"

/-- Domain-separation tag binding a `DomainTag` prefix to `contextString mode suiteID`. -/
@[expose] def dst (tag : DomainTag) (mode : Mode) (suiteID : List UInt8) : List UInt8 :=
  tag.prefixBytes ++ contextString mode suiteID

/-- The seven `DomainTag.prefixBytes` prefixes are pairwise prefix-free, so concatenating them
with arbitrary suffixes recovers both the tag and the suffix. -/
private theorem prefixBytes_append_inj {t₁ t₂ : DomainTag} {a b : List UInt8}
    (h : t₁.prefixBytes ++ a = t₂.prefixBytes ++ b) :
    t₁ = t₂ ∧ a = b := by
  by_cases ht : t₁ = t₂
  · subst ht
    exact ⟨rfl, List.append_cancel_left h⟩
  · exfalso
    cases t₁ <;> cases t₂ <;> first | exact ht rfl | simp [DomainTag.prefixBytes, asciiBytes] at h

/-- Joint injectivity of `dst`: distinct tags, distinct RFC 9497 modes (`oprf`, `voprf`, `poprf`),
or distinct ciphersuite identifiers always produce distinct domain-separation tags. -/
theorem dst_injective {t₁ t₂ : DomainTag} {m₁ m₂ : Mode} {s₁ s₂ : List UInt8}
    (h : dst t₁ m₁ s₁ = dst t₂ m₂ s₂) :
    t₁ = t₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  obtain ⟨ht, hctx⟩ := prefixBytes_append_inj h
  exact ⟨ht, contextString_injective hctx⟩

/-! ### Protocol operations: OPRF (`0x00`), VOPRF (`0x01`), and POPRF (`0x02`) -/

section Protocol

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
variable {Input Info : Type*} {Output : Type}

/-! #### Shared blinding and OPRF (`mode = 0x00`) -/

/-- RFC 9497 `Blind` (shared across `OPRF`, `VOPRF`, and `POPRF`;
[DavidsonFazHernandezSullivanWood2023], locator not verified): hash `x` to `H1 x`, reject the
identity element `0` with `none`, and otherwise blind with the unit scalar `r : (ZMod q)ˣ`. -/
@[expose] def blind (H1 : Input → G) (x : Input) (r : (ZMod q)ˣ) : Option G :=
  if H1 x = 0 then none else some (r • H1 x)

/-- RFC 9497 `OPRF.BlindEvaluate` (`mode = 0x00`): reject the identity element `0`, and otherwise
return `sk • blinded`. -/
@[expose] def blindEvaluate (sk : ZMod q) (blinded : G) : Option G :=
  if blinded = 0 then none else some (sk • blinded)

/-- RFC 9497 `OPRF.Finalize` unblinding and finalization (`mode = 0x00`, also used after DLEQ
verification in `VOPRF`): compute `H2 x (r⁻¹ • evaluated)`. -/
@[expose] def finalize (H2 : Input → G → Output) (x : Input) (r : (ZMod q)ˣ) (evaluated : G) :
    Output :=
  H2 x (r⁻¹ • evaluated)

/-- RFC 9497 `Evaluate` for `OPRF` (`mode = 0x00`) and `VOPRF` (`mode = 0x01`): reject `H1 x = 0`
with `none`, and otherwise return `H2 x (sk • H1 x)`. -/
@[expose] def evaluate (H1 : Input → G) (H2 : Input → G → Output) (sk : ZMod q) (x : Input) :
    Option Output :=
  if H1 x = 0 then none else some (H2 x (sk • H1 x))

/-- `blind` aborts with `none` if and only if `H1 x = 0`. -/
@[simp, scoped grind =]
theorem blind_eq_none_iff (H1 : Input → G) (x : Input) (r : (ZMod q)ˣ) :
    blind H1 x r = none ↔ H1 x = 0 := by
  simp only [blind, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]

/-- Every blinded element produced by `blind` is nonzero (since `r` is a unit and `H1 x ≠ 0`). -/
theorem blind_ne_zero_of_eq_some {H1 : Input → G} {x : Input} {r : (ZMod q)ˣ} {b : G}
    (hb : blind H1 x r = some b) : b ≠ 0 := by
  by_cases hx : H1 x = 0
  · simp [blind, hx] at hb
  · simp only [blind, ite_eq_right hx, Option.some.injEq] at hb
    subst hb
    intro h0
    exact hx (by simpa only [inv_smul_smul, smul_zero] using congrArg (r⁻¹ • ·) h0)

/-- `blindEvaluate` aborts with `none` if and only if `blinded = 0`. -/
@[simp, scoped grind =]
theorem blindEvaluate_eq_none_iff (sk : ZMod q) (blinded : G) :
    blindEvaluate sk blinded = none ↔ blinded = 0 := by
  simp only [blindEvaluate, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]

/-- `evaluate` aborts with `none` if and only if `H1 x = 0`. -/
@[simp, scoped grind =]
theorem evaluate_eq_none_iff (H1 : Input → G) (H2 : Input → G → Output) (sk : ZMod q) (x : Input) :
    evaluate H1 H2 sk x = none ↔ H1 x = 0 := by
  simp only [evaluate, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]

omit [DecidableEq G] in
/-- Unblinding cancellation `r⁻¹ • (sk • (r • h)) = sk • h`. -/
private theorem inv_units_smul_smul_units_smul (r : (ZMod q)ˣ) (sk : ZMod q) (h : G) :
    r⁻¹ • (sk • (r • h)) = sk • h := by
  rw [Units.smul_def r h, smul_comm sk (r : ZMod q) h, ← Units.smul_def r (sk • h), inv_smul_smul]

/-- **Exact honest-run correctness for RFC 9497 `OPRF` (`mode = 0x00`)**: blinding, server
evaluation, and finalization agree identically with `evaluate` on every input `x` (returning
`some (H2 x (sk • H1 x))` when `H1 x ≠ 0`, and `none` when `H1 x = 0`). -/
theorem finalize_blindEvaluate_eq_evaluate (H1 : Input → G) (H2 : Input → G → Output)
    (sk : ZMod q) (x : Input) (r : (ZMod q)ˣ) :
    (do
      let blinded ← blind H1 x r
      let evaluated ← blindEvaluate sk blinded
      return finalize H2 x r evaluated) = evaluate H1 H2 sk x := by
  by_cases hx : H1 x = 0
  · simp [blind, evaluate, hx]
  · have hbne : r • H1 x ≠ 0 :=
      blind_ne_zero_of_eq_some (H1 := H1) (x := x) (r := r) (by simp [blind, hx])
    simp only [blind, blindEvaluate, finalize, evaluate, ite_eq_right hx, ite_eq_right hbne,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, inv_units_smul_smul_units_smul]

/-! #### Blinding uniformity and obliviousness -/

/-- **Exact blinding uniformity over `G \ {0}`**: in a group of prime order `q`
(`Fintype.card G = q`), for every input `x` with `H1 x ≠ 0`, `blind H1 x r` for a uniform unit
`r : (ZMod q)ˣ` is uniformly distributed on the nonzero elements `{y : G // y ≠ 0}` (wrapped in
`some`), independent of `x`. Reuses `ZMod.units_smul_left_bijective_of_card_eq`. -/
theorem blind_uniform_nonzero [Fact q.Prime] [Fintype G] (hcard : Fintype.card G = q)
    (H1 : Input → G) {x : Input} (hx : H1 x ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨H1 x, hx⟩⟩
    (PMF.uniformOfFintype (ZMod q)ˣ).map (blind H1 x) =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y => some y.val := by
  intro _
  relabel_uniform (Equiv.ofBijective _ (ZMod.units_smul_left_bijective_of_card_eq hcard hx)) with r
  simp [blind, hx]

/-- **Blinding obliviousness (input independence)**: in a prime-order group generated by `g`, any
two inputs `x₁, x₂` with `H1 x₁ ≠ 0` and `H1 x₂ ≠ 0` induce identical blinded-request
distributions under uniform `r : (ZMod q)ˣ`. Reuses
`Cslib.Crypto.Protocols.OPRF.uniformOfFintype_bind_units_smul_of_ne_zero`. -/
theorem blind_distrib_eq_of_ne_zero [Fact q.Prime] {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (H1 : Input → G)
    {x₁ x₂ : Input} (hx₁ : H1 x₁ ≠ 0) (hx₂ : H1 x₂ ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map (blind H1 x₁) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map (blind H1 x₂) := by
  have h1 : (PMF.uniformOfFintype (ZMod q)ˣ).map (blind H1 x₁) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r => PMF.pure (some (r • H1 x₁)) := by
    simp only [PMF.map, Function.comp_def, blind, ite_eq_right hx₁]
  have h2 : (PMF.uniformOfFintype (ZMod q)ˣ).map (blind H1 x₂) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r => PMF.pure (some (r • H1 x₂)) := by
    simp only [PMF.map, Function.comp_def, blind, ite_eq_right hx₂]
  rw [h1, h2,
    uniformOfFintype_bind_units_smul_of_ne_zero hg hx₁ (fun y => PMF.pure (some y)),
    uniformOfFintype_bind_units_smul_of_ne_zero hg hx₂ (fun y => PMF.pure (some y))]

/-! #### Verifiable OPRF (`VOPRF`, `mode = 0x01`) -/

/-- Server response in RFC 9497 `VOPRF` (`mode = 0x01`) and `POPRF` (`mode = 0x02`): the evaluated
group element paired with its batched Chaum–Pedersen DLEQ proof. -/
@[ext] structure VerifiableEvaluation (q : ℕ) (G : Type) where
  /-- Evaluated group element (`sk • blinded` in `VOPRF`; `tweakedKey⁻¹ • blinded` in `POPRF`). -/
  evaluatedElement : G
  /-- Batched Chaum–Pedersen DLEQ proof certifying correct evaluation. -/
  proof : BatchedProof q
  deriving DecidableEq

/-- RFC 9497 `VOPRF.BlindEvaluate` (`mode = 0x01`; [DavidsonFazHernandezSullivanWood2023],
locator not verified): reject `blinded = 0`, otherwise return `evaluated = sk • blinded` together
with a batched Chaum–Pedersen DLEQ proof for `(sk • g, [blinded], [evaluated])`. -/
@[expose] def voprfBlindEvaluate (g : G) (hashes : DLEQHashes q G) (sk : ZMod q) (blinded : G)
    (nonce : ZMod q) : Option (VerifiableEvaluation q G) :=
  if blinded = 0 then
    none
  else
    let evaluated := sk • blinded
    let stmt := BatchedStatement.singleton (sk • g) blinded evaluated
    some ⟨evaluated, generateProof g hashes.challenge stmt (hashes.weights stmt) sk nonce⟩

/-- RFC 9497 `VOPRF.Finalize` (`mode = 0x01`; [DavidsonFazHernandezSullivanWood2023],
locator not verified): reject `blinded = 0` or an invalid DLEQ proof on
`(pk, [blinded], [resp.evaluatedElement])`, and otherwise unblind and apply `H2`. -/
@[expose] def voprfFinalize (g : G) (hashes : DLEQHashes q G) (H2 : Input → G → Output)
    (pk : G) (x : Input) (r : (ZMod q)ˣ) (blinded : G) (resp : VerifiableEvaluation q G) :
    Option Output :=
  if blinded = 0 then
    none
  else
    let stmt := BatchedStatement.singleton pk blinded resp.evaluatedElement
    if verifyProof g hashes.challenge stmt (hashes.weights stmt) resp.proof then
      some (finalize H2 x r resp.evaluatedElement)
    else
      none

/-- `voprfBlindEvaluate` aborts with `none` if and only if `blinded = 0`. -/
@[simp, scoped grind =]
theorem voprfBlindEvaluate_eq_none_iff (g : G) (hashes : DLEQHashes q G) (sk : ZMod q)
    (blinded : G) (nonce : ZMod q) :
    voprfBlindEvaluate g hashes sk blinded nonce = none ↔ blinded = 0 := by
  simp only [voprfBlindEvaluate, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]

/-- `voprfFinalize` rejects the identity element `blinded = 0`. -/
@[simp, scoped grind =]
theorem voprfFinalize_zero_blinded (g : G) (hashes : DLEQHashes q G) (H2 : Input → G → Output)
    (pk : G) (x : Input) (r : (ZMod q)ˣ) (resp : VerifiableEvaluation q G) :
    voprfFinalize g hashes H2 pk x r 0 resp = none := by
  simp only [voprfFinalize, ↓reduceIte]

/-- **Exact honest-run correctness for RFC 9497 `VOPRF` (`mode = 0x01`)**: blinding, verifiable
evaluation, and proof-checked finalization under `pk = sk • g` agree identically with `evaluate`
on every input `x`. -/
theorem voprfFinalize_voprfBlindEvaluate_eq_evaluate (g : G) (hashes : DLEQHashes q G)
    (H1 : Input → G) (H2 : Input → G → Output) (sk : ZMod q) (x : Input) (r : (ZMod q)ˣ)
    (nonce : ZMod q) :
    (do
      let blinded ← blind H1 x r
      let resp ← voprfBlindEvaluate g hashes sk blinded nonce
      voprfFinalize g hashes H2 (sk • g) x r blinded resp) = evaluate H1 H2 sk x := by
  by_cases hx : H1 x = 0
  · simp [blind, evaluate, hx]
  · have hbne : r • H1 x ≠ 0 :=
      blind_ne_zero_of_eq_some (H1 := H1) (x := x) (r := r) (by simp [blind, hx])
    let stmt := BatchedStatement.singleton (sk • g) (r • H1 x) (sk • (r • H1 x))
    have hvalid : stmt.Valid g sk :=
      (BatchedStatement.valid_singleton_iff g sk _ _ _).mpr ⟨rfl, rfl⟩
    have hver := verifyProof_generateProof g hashes.challenge hvalid (hashes.weights stmt) nonce
    simp only [blind, voprfBlindEvaluate, voprfFinalize, finalize, evaluate, ite_eq_right hx,
      ite_eq_right hbne, Option.bind_eq_bind, Option.bind_some, inv_units_smul_smul_units_smul]
    rw [ite_eq_left hver]

/-! #### Partially Oblivious PRF (`POPRF`, `mode = 0x02`) -/

/-- RFC 9497 `POPRF` tweaked secret key `sk + H3 info`
([DavidsonFazHernandezSullivanWood2023], [TyagiCeliRistenpartSullivanTessaroWood2022],
locators not verified). -/
@[expose] def tweakedKey (H3 : Info → ZMod q) (sk : ZMod q) (info : Info) : ZMod q :=
  sk + H3 info

/-- RFC 9497 `POPRF` tweaked public key `pk + H3 info • g`. -/
@[expose] def tweakedPublicKey (g : G) (H3 : Info → ZMod q) (pk : G) (info : Info) : G :=
  pk + H3 info • g

omit [DecidableEq G] in
/-- For an honest key pair `pk = sk • g`, `tweakedPublicKey` equals `tweakedKey • g`. -/
@[simp, scoped grind =]
theorem tweakedPublicKey_smul_eq (g : G) (H3 : Info → ZMod q) (sk : ZMod q) (info : Info) :
    tweakedPublicKey g H3 (sk • g) info = tweakedKey H3 sk info • g := by
  simp only [tweakedPublicKey, tweakedKey, add_smul]

/-- RFC 9497 `POPRF.BlindEvaluate` (`mode = 0x02`; [DavidsonFazHernandezSullivanWood2023],
[TyagiCeliRistenpartSullivanTessaroWood2022], locators not verified): reject `blinded = 0` or
`tweakedKey = 0`, otherwise compute `evaluated = tweakedKey⁻¹ • blinded` and attach a batched
Chaum–Pedersen DLEQ proof with swapped roles `(evaluated, blinded)` against `tweakedKey • g`
(certifying `tweakedKey • evaluated = blinded`). -/
@[expose] def poprfBlindEvaluate [Fact q.Prime] (g : G) (hashes : DLEQHashes q G)
    (H3 : Info → ZMod q) (sk : ZMod q) (info : Info) (blinded : G) (nonce : ZMod q) :
    Option (VerifiableEvaluation q G) :=
  let tk := tweakedKey H3 sk info
  if blinded = 0 ∨ tk = 0 then
    none
  else
    let evaluated := tk⁻¹ • blinded
    let stmt := BatchedStatement.singleton (tk • g) evaluated blinded
    some ⟨evaluated, generateProof g hashes.challenge stmt (hashes.weights stmt) tk nonce⟩

/-- RFC 9497 `POPRF.Finalize` (`mode = 0x02`; [DavidsonFazHernandezSullivanWood2023],
[TyagiCeliRistenpartSullivanTessaroWood2022], locators not verified): reject `blinded = 0`,
`tweakedPublicKey = 0`, `resp.evaluatedElement = 0`, or an invalid swapped-role DLEQ proof on
`(tweakedPK, [resp.evaluatedElement], [blinded])`, and otherwise unblind and apply
`H2 x info (r⁻¹ • resp.evaluatedElement)`. -/
@[expose] def poprfFinalize (g : G) (hashes : DLEQHashes q G) (H2 : Input → Info → G → Output)
    (H3 : Info → ZMod q) (pk : G) (x : Input) (info : Info) (r : (ZMod q)ˣ) (blinded : G)
    (resp : VerifiableEvaluation q G) : Option Output :=
  let tweakedPK := tweakedPublicKey g H3 pk info
  if blinded = 0 ∨ tweakedPK = 0 ∨ resp.evaluatedElement = 0 then
    none
  else
    let stmt := BatchedStatement.singleton tweakedPK resp.evaluatedElement blinded
    if verifyProof g hashes.challenge stmt (hashes.weights stmt) resp.proof then
      some (H2 x info (r⁻¹ • resp.evaluatedElement))
    else
      none

/-- RFC 9497 `POPRF.Evaluate` (`mode = 0x02`): reject `H1 x = 0` or `tweakedKey = 0`, otherwise
return `H2 x info (tweakedKey⁻¹ • H1 x)`. -/
@[expose] def poprfEvaluate [Fact q.Prime] (H1 : Input → G) (H2 : Input → Info → G → Output)
    (H3 : Info → ZMod q) (sk : ZMod q) (x : Input) (info : Info) : Option Output :=
  let tk := tweakedKey H3 sk info
  if H1 x = 0 ∨ tk = 0 then
    none
  else
    some (H2 x info (tk⁻¹ • H1 x))

/-- `poprfBlindEvaluate` aborts with `none` if and only if `blinded = 0` or
`tweakedKey H3 sk info = 0`. -/
@[simp, scoped grind =]
theorem poprfBlindEvaluate_eq_none_iff [Fact q.Prime] (g : G) (hashes : DLEQHashes q G)
    (H3 : Info → ZMod q) (sk : ZMod q) (info : Info) (blinded : G) (nonce : ZMod q) :
    poprfBlindEvaluate g hashes H3 sk info blinded nonce = none ↔
      blinded = 0 ∨ tweakedKey H3 sk info = 0 := by
  simp only [poprfBlindEvaluate, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]

/-- `poprfEvaluate` aborts with `none` if and only if `H1 x = 0` or
`tweakedKey H3 sk info = 0`. -/
@[simp, scoped grind =]
theorem poprfEvaluate_eq_none_iff [Fact q.Prime] (H1 : Input → G)
    (H2 : Input → Info → G → Output) (H3 : Info → ZMod q) (sk : ZMod q) (x : Input)
    (info : Info) :
    poprfEvaluate H1 H2 H3 sk x info = none ↔ H1 x = 0 ∨ tweakedKey H3 sk info = 0 := by
  simp only [poprfEvaluate, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]

/-- `poprfFinalize` aborts with `none` whenever `tweakedPublicKey g H3 pk info = 0`. -/
theorem poprfFinalize_of_tweakedPublicKey_zero (g : G) (hashes : DLEQHashes q G)
    (H2 : Input → Info → G → Output) (H3 : Info → ZMod q) {pk : G} (x : Input) {info : Info}
    (htpk : tweakedPublicKey g H3 pk info = 0) (r : (ZMod q)ˣ) (blinded : G)
    (resp : VerifiableEvaluation q G) :
    poprfFinalize g hashes H2 H3 pk x info r blinded resp = none := by
  simp only [poprfFinalize, htpk, true_or, or_true, ↓reduceIte]

/-- `poprfFinalize` rejects the identity element `blinded = 0`. -/
@[simp, scoped grind =]
theorem poprfFinalize_zero_blinded (g : G) (hashes : DLEQHashes q G)
    (H2 : Input → Info → G → Output) (H3 : Info → ZMod q) (pk : G) (x : Input) (info : Info)
    (r : (ZMod q)ˣ) (resp : VerifiableEvaluation q G) :
    poprfFinalize g hashes H2 H3 pk x info r 0 resp = none := by
  simp only [poprfFinalize, true_or, ↓reduceIte]

/-- **Exact honest-run correctness for RFC 9497 `POPRF` (`mode = 0x02`)**: for prime `q` and
nonzero generator `g ≠ 0`, blinding, tweaked-key evaluation with swapped-role DLEQ proof, and
proof-checked finalization under `pk = sk • g` agree identically with `poprfEvaluate` on every
`(x, info)` (returning `some (H2 x info ((sk + H3 info)⁻¹ • H1 x))` when `H1 x ≠ 0` and
`sk + H3 info ≠ 0`, and `none` whenever either guard triggers). -/
theorem poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (hashes : DLEQHashes q G) (H1 : Input → G) (H2 : Input → Info → G → Output)
    (H3 : Info → ZMod q) (sk : ZMod q) (x : Input) (info : Info) (r : (ZMod q)ˣ)
    (nonce : ZMod q) :
    (do
      let blinded ← blind H1 x r
      let resp ← poprfBlindEvaluate g hashes H3 sk info blinded nonce
      poprfFinalize g hashes H2 H3 (sk • g) x info r blinded resp) =
      poprfEvaluate H1 H2 H3 sk x info := by
  by_cases hx : H1 x = 0
  · simp [blind, poprfEvaluate, hx]
  · by_cases htk : tweakedKey H3 sk info = 0
    · simp [blind, poprfBlindEvaluate, poprfEvaluate, hx, htk]
    · have hbne : r • H1 x ≠ 0 :=
        blind_ne_zero_of_eq_some (H1 := H1) (x := x) (r := r) (by simp [blind, hx])
      have htpk : tweakedKey H3 sk info • g ≠ 0 := smul_ne_zero htk hg
      have hevalne : (tweakedKey H3 sk info)⁻¹ • (r • H1 x) ≠ 0 :=
        smul_ne_zero (inv_ne_zero htk) hbne
      let stmt := BatchedStatement.singleton (tweakedKey H3 sk info • g)
        ((tweakedKey H3 sk info)⁻¹ • (r • H1 x)) (r • H1 x)
      have hvalid : stmt.Valid g (tweakedKey H3 sk info) :=
        (BatchedStatement.valid_singleton_iff g (tweakedKey H3 sk info) _ _ _).mpr
          ⟨rfl, by rw [smul_smul, mul_inv_cancel₀ htk, one_smul]⟩
      have hver := verifyProof_generateProof g hashes.challenge hvalid (hashes.weights stmt) nonce
      dsimp only [stmt] at hver
      simp only [blind, poprfBlindEvaluate, poprfFinalize, poprfEvaluate, ite_eq_right hx,
        Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right (not_or.mpr ⟨hbne, htk⟩)]
      simp only [Option.bind_some, tweakedPublicKey_smul_eq, inv_units_smul_smul_units_smul]
      rw [ite_eq_right (not_or.mpr ⟨hbne, not_or.mpr ⟨htpk, hevalne⟩⟩), tweakedPublicKey_smul_eq,
        ite_eq_left hver, ite_eq_right (not_or.mpr ⟨hx, htk⟩)]

end Protocol

/-! ### Wire decoding with identity-element rejection over `DecodablePrimeOrderGroupFamily` -/

/-- Decode a candidate bit-string group element through `F.decode d` and reject the identity
element `0`, modeling RFC 9497's `DeserializeElement` identity check
([DavidsonFazHernandezSullivanWood2023], locator not verified). -/
@[expose] def decodeNonzero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) :
    Option (F.Carrier d) :=
  match F.decode d w with
  | none => none
  | some x => if x = 0 then none else some x

/-- `decodeNonzero F d w = some x` if and only if `w = F.encode d x` and `x ≠ 0`. -/
@[simp, scoped grind =]
theorem decodeNonzero_eq_some_iff {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {w : List Bool} {x : F.Carrier d} :
    decodeNonzero F d w = some x ↔ w = F.encode d x ∧ x ≠ 0 := by
  simp only [decodeNonzero]
  cases hdec : F.decode d w with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl
    exact absurd (F.decode_encode d x) (by simp [hdec])
  | some y =>
    have hw : w = F.encode d y := F.encode_eq_of_decode_eq_some hdec
    by_cases hy : y = 0
    · subst hy
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_and, not_not]
      intro hwx
      exact (F.encode_injective d (hw.symm.trans hwx)).symm
    · simp only [ite_eq_right hy, Option.some.injEq, hw]
      exact ⟨fun h => ⟨by rw [h], h ▸ hy⟩, fun ⟨henc, _⟩ => F.encode_injective d henc⟩

/-- Decoding the canonical encoding of the identity element `0` is rejected by `decodeNonzero`. -/
@[simp, scoped grind =]
theorem decodeNonzero_encode_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    decodeNonzero F d (F.encode d 0) = none := by
  simp only [decodeNonzero, F.decode_encode, ↓reduceIte]

end Cslib.Crypto.Protocols.OPRF.RFC9497
