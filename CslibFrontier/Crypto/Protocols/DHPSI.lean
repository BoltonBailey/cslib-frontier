/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Finset.Powerset
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UniformRelabel

/-!
# Diffie–Hellman Private Set Intersection (`DH-PSI`)

This module formalizes the commutative Diffie–Hellman private set intersection core (classically
attributed to Meadows (1986) and Huberman–Franklin–Hogg (1999)) over a finite commutative group
written additively as a `ZMod q`-module `G`, matching
`CslibFrontier/Crypto/Protocols/OPRF/DiffieHellman.lean`. Textbook exponentiation `H(x)^α` is
written `α • H x` for units `α : (ZMod q)ˣ`.

## Protocol overview

For client input set `A : Finset X`, server input set `B : Finset X`, hash function `H : X → G`,
client blinding key `α : (ZMod q)ˣ`, and server blinding key `β : (ZMod q)ˣ`:

1. **Client Round 1 (`clientRound1`):** the client hashes and blinds its set, sending
   `msg₁ = blindSet α (A.image H) = {α • H x | x ∈ A}`.
2. **Server Round 2 (`serverRound2`):** the server returns `doubleBlind β msg₁` (pairing each
   `u ∈ msg₁` with `β • u`) together with
   `serverBlinded = clientRound1 H β B = {β • H y | y ∈ B}`.
3. **2-message client output (`clientOutput`):** the client blinds `resp.serverBlinded` by `α`,
   matches each `x ∈ A` via `resp.echoed`, and recovers
   `{x ∈ A | (α * β) • H x ∈ {(β * α) • H y | y ∈ B}}`.
4. **3-message symmetric variant (`serverOutput`):** sending `doubleBlind α resp.serverBlinded` back
   lets the server recover `A ∩ B` symmetrically (`serverOutput_eq_inter`).

## Scope

* **Model and group notation:** All algebraic correctness laws work over an arbitrary
  `AddCommGroup G` with `Module (ZMod q) G`; no primality or finiteness is needed for correctness
  (`clientOutput_eq_inter`, `serverOutput_eq_inter`), while single-element nonzero uniformity
  (`map_units_smul_eq_uniformOfFinset`, `map_clientRound1_singleton`) uses `[Fact q.Prime]` and
  `Fintype.card G = q`.
* **Computational vs. secret random-function invariance:** Against a polynomial-time adversary,
  privacy of `DH-PSI` requires computational assumptions (DDH / One-More-Gap-DH) both for fixed
  public `H` and in the public random-oracle model (ROM), where the adversary may query `H` on
  arbitrary points. Full adaptive-ROM semi-honest `DH-PSI` security under `DDH` is proved in
  `CslibFrontier.Crypto.Protocols.DHPSI.Security` (`dhpsiClient2Secure`, `dhpsiClient3Secure`,
  `dhpsiServer2Secure`, `dhpsiServer3Secure`). The `PMF` laws in this module are instead exact
  distribution-invariance identities for a secret (unqueried or `A`-restricted) uniform random
  function `H : X → G` or uniform random injection `H : X ↪ G` (not ROM privacy): (i) for any fixed
  key `α` (including `α = 1`), the Round 1 message alone (without oracle access to `H`) has
  distribution depending only on `A.card`; and (ii) for any fixed keys `α, β` (including
  `α = β = 1`), the `A`-restricted transcript `clientView` (with no oracle access to `H` outside
  `A`, honest Round 1, and `Finset` abstracting wire order) factors through the fixed-`(α, β)`
  helper `simClientView` (which also takes the server's key `β`) and is unchanged when `B` is
  replaced by any `B₂` sharing `A ∩ B` and `B.card`.
* **Literature and project scope:** The primary papers by Meadows (1986) and
  Huberman–Franklin–Hogg (1999) were not consulted at source and are mentioned only as background
  context. This is a standalone formalization of the finite-set algebraic core and secret
  random-function `PMF` invariance identities (no asymptotic adversary complexity, computational
  reductions, or `CslibFrontierResults/` registration; adaptive-ROM `DDH` security lives in
  `CslibFrontier.Crypto.Protocols.DHPSI.Security`).

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.DoubleBlindedPair`, `Cslib.Crypto.Protocols.DHPSI.ServerResponse`,
  `Cslib.Crypto.Protocols.DHPSI.ClientTranscript`: typed protocol records.
* `Cslib.Crypto.Protocols.DHPSI.blindSet`, `Cslib.Crypto.Protocols.DHPSI.doubleBlind`: single- and
  paired-element blinding operations on finite sets of group elements.
* `Cslib.Crypto.Protocols.DHPSI.clientRound1`, `Cslib.Crypto.Protocols.DHPSI.serverRound2`,
  `Cslib.Crypto.Protocols.DHPSI.finalizeIntersection`, `Cslib.Crypto.Protocols.DHPSI.clientOutput`,
  `Cslib.Crypto.Protocols.DHPSI.serverOutput`: 2-message and 3-message `DH-PSI` execution.
* `Cslib.Crypto.Protocols.DHPSI.clientView`, `Cslib.Crypto.Protocols.DHPSI.simClientView`:
  `A`-restricted client transcript record and fixed-`(α, β)` factorization helper under a secret
  uniform random function (not a ROM simulator).

## Main results

* `Cslib.Crypto.Protocols.DHPSI.blindSet_comm`, `Cslib.Crypto.Protocols.DHPSI.blindSet_inv`: exact
  commutativity and invertibility of unit blinding.
* `Cslib.Crypto.Protocols.DHPSI.clientOutput_eq_filter`,
  `Cslib.Crypto.Protocols.DHPSI.clientOutput_eq_inter`,
  `Cslib.Crypto.Protocols.DHPSI.serverOutput_eq_inter`: exact 2-message and 3-message intersection
  correctness when `H` has no collisions across `A` and `B`.
* `Cslib.Crypto.Protocols.DHPSI.map_units_smul_eq_uniformOfFinset`,
  `Cslib.Crypto.Protocols.DHPSI.map_clientRound1_singleton`: exact uniformity over `G \ {0}` for
  single nonzero inputs under uniform `α : (ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.DHPSI.map_clientRound1_uniform`,
  `Cslib.Crypto.Protocols.DHPSI.map_clientRound1_embedding`: under a secret (unqueried) uniform
  random function `H : X → G` or uniform random injection `H : X ↪ G` (no oracle access to `H`;
  not ROM privacy), the Round 1 message alone depends only on `A.card` (and is uniform on
  `powersetCard A.card` for `X ↪ G`).
* `Cslib.Crypto.Protocols.DHPSI.map_clientView_uniform`,
  `Cslib.Crypto.Protocols.DHPSI.map_clientView_embedding_eq_of_inter_eq_card_eq`: under a secret
  `A`-restricted uniform random function / uniform random injection (fixed `α`, `β`; no oracle
  access to `H` outside `A`; not ROM privacy), `clientView` factors through `simClientView` and is
  invariant under replacing unmatched items `B \ A` preserving `A ∩ B` and `B.card`.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability
open scoped ENNReal

/-! ### Protocol messages and transcript records -/

/-- A client-supplied blinded element `input = u` paired with the peer's double-blinded response
`output = β • u`, preserving lookup correspondence over unordered finite sets. -/
@[ext]
structure DoubleBlindedPair (G : Type) where
  /-- The single-blinded element supplied in Round 1 (or server's message in Round 2). -/
  input : G
  /-- The double-blinded element returned by the peer. -/
  output : G

instance {G : Type} [DecidableEq G] : DecidableEq (DoubleBlindedPair G) :=
  fun p₁ p₂ => decidable_of_iff (p₁.input = p₂.input ∧ p₁.output = p₂.output)
    ⟨fun ⟨h₁, h₂⟩ => DoubleBlindedPair.ext h₁ h₂, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Server's Round 2 message in `DH-PSI`: double-blinded echoes of the client's Round 1 set paired
with the server's own single-blinded elements. -/
@[ext]
structure ServerResponse (G : Type) where
  /-- Echoed `(u, β • u)` pairs for every `u` sent in Round 1. -/
  echoed : Finset (DoubleBlindedPair G)
  /-- Server's single-blinded set `{β • H y | y ∈ B}`. -/
  serverBlinded : Finset G

instance {G : Type} [DecidableEq G] : DecidableEq (ServerResponse G) :=
  fun r₁ r₂ => decidable_of_iff (r₁.echoed = r₂.echoed ∧ r₁.serverBlinded = r₂.serverBlinded)
    ⟨fun ⟨h₁, h₂⟩ => ServerResponse.ext h₁ h₂, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `A`-restricted client transcript given input set `A` (secret function `H` restricted to `A`,
no oracle access outside `A`, fixed `α`, `β`, honest Round 1): `H x` on `x ∈ A` together with the
server's Round 2 response. -/
@[ext]
structure ClientTranscript {X : Type*} (A : Finset X) (G : Type) where
  /-- Hash values of the client's elements `A`. -/
  hashOnClient : A → G
  /-- The server's Round 2 response. -/
  response : ServerResponse G

/-! ### Protocol operations -/

section Protocol

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} [Module (ZMod q) G]

/-- Blind every group element in `S` by the invertible exponent `α : (ZMod q)ˣ`. -/
@[expose] def blindSet (α : (ZMod q)ˣ) (S : Finset G) : Finset G :=
  S.image fun g => α • g

/-- Pair each received group element `u ∈ S` with its double-blinded image `β • u`. -/
@[expose] def doubleBlind (β : (ZMod q)ˣ) (S : Finset G) : Finset (DoubleBlindedPair G) :=
  S.image fun u => { input := u, output := β • u }

/-- Client's Round 1 message: `{α • H x | x ∈ A}`. -/
@[expose] def clientRound1 {X : Type*} (H : X → G) (α : (ZMod q)ˣ) (A : Finset X) : Finset G :=
  blindSet α (A.image H)

/-- Server's Round 2 message: echo `(u, β • u)` for `u ∈ msg₁` alongside `{β • H y | y ∈ B}`. -/
@[expose] def serverRound2 {X : Type*} (H : X → G) (β : (ZMod q)ˣ) (msg₁ : Finset G)
    (B : Finset X) : ServerResponse G :=
  { echoed := doubleBlind β msg₁, serverBlinded := clientRound1 H β B }

/-- Shared final intersection step: keep elements `x ∈ S` whose blinded image `e • H x` appears in
`echoed` paired with an output belonging to `blindSet e peerBlinded`. -/
@[expose] def finalizeIntersection {X : Type*} (H : X → G) (e : (ZMod q)ˣ) (S : Finset X)
    (peerBlinded : Finset G) (echoed : Finset (DoubleBlindedPair G)) : Finset X :=
  S.filter fun x => ∃ p ∈ echoed, p.input = e • H x ∧ p.output ∈ blindSet e peerBlinded

/-- 2-message client output of `DH-PSI` for inputs `A`, `B` and unit keys `α`, `β`. -/
@[expose] def clientOutput {X : Type*} (H : X → G) (α β : (ZMod q)ˣ)
    (A B : Finset X) : Finset X :=
  finalizeIntersection H α A
    (serverRound2 H β (clientRound1 H α A) B).serverBlinded
    (serverRound2 H β (clientRound1 H α A) B).echoed

/-- 3-message server output when the client returns `doubleBlind α resp.serverBlinded`. -/
@[expose] def serverOutput {X : Type*} (H : X → G) (α β : (ZMod q)ˣ)
    (A B : Finset X) : Finset X :=
  finalizeIntersection H β B (clientRound1 H α A)
    (doubleBlind α (serverRound2 H β (clientRound1 H α A) B).serverBlinded)

/-- `A`-restricted client transcript record (fixed `α`, `β`; `H` restricted to `A` with no oracle
access outside `A`; honest Round 1) for a secret function `H : X → G`. -/
@[expose] def clientView {X : Type*} (H : X → G) (α β : (ZMod q)ˣ)
    (A B : Finset X) : ClientTranscript A G :=
  { hashOnClient := A.restrict H
    response := serverRound2 H β (clientRound1 H α A) B }

/-- Fixed-`(α, β)` factorization helper for `clientView` (not a client-side ROM simulator, as it
takes the server's secret key `β` alongside `α`, the restriction `hA : A → G`, intersection `I`,
and `k` fresh group elements `r : Fin k → G` for unmatched server items). -/
@[expose] def simClientView {X : Type*} [DecidableEq X] (A I : Finset X) (k : ℕ) (α β : (ZMod q)ˣ)
    (hA : A → G) (r : Fin k → G) : ClientTranscript A G :=
  { hashOnClient := hA
    response :=
      { echoed := doubleBlind β (blindSet α (Finset.univ.image hA))
        serverBlinded :=
          blindSet β ((A.attach.filter fun x => x.val ∈ I).image hA) ∪ Finset.univ.image r } }

end Protocol

/-! ### Algebraic laws and protocol correctness -/

section Algebra

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} [Module (ZMod q) G]

omit [DecidableEq G] in
private theorem smul_unit_injective (α : (ZMod q)ˣ) : Function.Injective (fun g : G => α • g) :=
  fun _ _ h => by simpa only [inv_smul_smul] using congrArg (α⁻¹ • ·) h

@[simp]
theorem mem_blindSet_iff (α : (ZMod q)ˣ) (S : Finset G) (g : G) :
    α • g ∈ blindSet α S ↔ g ∈ S := by
  simp only [blindSet, Finset.mem_image]
  exact ⟨fun ⟨g', hg', heq⟩ => smul_unit_injective α heq ▸ hg', fun hg => ⟨g, hg, rfl⟩⟩

@[simp]
theorem blindSet_blindSet (α β : (ZMod q)ˣ) (S : Finset G) :
    blindSet α (blindSet β S) = blindSet (α * β) S := by
  ext g
  simp [blindSet, mul_smul]

/-- Blinding by two units `α, β : (ZMod q)ˣ` commutes on every finite set `S : Finset G`. -/
theorem blindSet_comm (α β : (ZMod q)ˣ) (S : Finset G) :
    blindSet α (blindSet β S) = blindSet β (blindSet α S) := by
  rw [blindSet_blindSet, blindSet_blindSet, mul_comm]

/-- Unblinding by `α⁻¹` recovers `S` for any unit `α : (ZMod q)ˣ`. -/
theorem blindSet_inv (α : (ZMod q)ˣ) (S : Finset G) :
    blindSet α⁻¹ (blindSet α S) = S := by
  rw [blindSet_blindSet, inv_mul_cancel]
  ext g
  simp [blindSet, one_smul]

@[simp]
theorem blindSet_union (α : (ZMod q)ˣ) (S T : Finset G) :
    blindSet α (S ∪ T) = blindSet α S ∪ blindSet α T :=
  Finset.image_union _ _

section Sets

variable {X : Type*}

private theorem finalizeIntersection_doubleBlind (H : X → G) (e₁ e₂ : (ZMod q)ˣ) (S P : Finset X) :
    finalizeIntersection H e₁ S (blindSet e₂ (P.image H))
        (doubleBlind e₂ (blindSet e₁ (S.image H))) =
      S.filter fun x => (e₁ * e₂) • H x ∈ blindSet (e₂ * e₁) (P.image H) := by
  ext x
  simp only [finalizeIntersection]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [doubleBlind, blindSet, Finset.mem_image]
  constructor
  · rintro ⟨hx, p, ⟨u, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩, hin, _, ⟨_, ⟨y, hyP, rfl⟩, rfl⟩, hsmul⟩
    refine ⟨hx, H y, ⟨y, hyP, rfl⟩, ?_⟩
    dsimp only at hin hsmul
    rw [mul_comm e₂ e₁, mul_smul, hsmul, hin, ← mul_smul, mul_comm e₂ e₁]
  · rintro ⟨hx, _, ⟨y, hyP, rfl⟩, hmem⟩
    refine ⟨hx, ⟨e₁ • H x, e₂ • (e₁ • H x)⟩,
      ⟨e₁ • H x, ⟨H x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl, e₂ • H y, ⟨H y, ⟨y, hyP, rfl⟩, rfl⟩, ?_⟩
    rw [← mul_smul, mul_comm e₁ e₂, hmem, mul_comm e₁ e₂, mul_smul]

/-- Closed-form characterization of `clientOutput H α β A B` matching
`{x ∈ A | (α * β) • H x ∈ {(β * α) • H y | y ∈ B}}`. -/
theorem clientOutput_eq_filter (H : X → G) (α β : (ZMod q)ˣ) (A B : Finset X) :
    clientOutput H α β A B =
      A.filter fun x => (α * β) • H x ∈ blindSet (β * α) (B.image H) := by
  simpa only [clientOutput, serverRound2, clientRound1] using
    finalizeIntersection_doubleBlind H α β A B

/-- Exact 2-message `DH-PSI` correctness: whenever `H` has no collisions between `A` and `B` (in
particular whenever `H` is injective on `A ∪ B`), `clientOutput H α β A B = A ∩ B`. -/
theorem clientOutput_eq_inter [DecidableEq X] (H : X → G) (α β : (ZMod q)ˣ) {A B : Finset X}
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    clientOutput H α β A B = A ∩ B := by
  rw [clientOutput_eq_filter]
  ext x
  rw [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hxA, hmem⟩
    rw [mul_comm β α, mem_blindSet_iff, Finset.mem_image] at hmem
    obtain ⟨y, hyB, hyx⟩ := hmem
    exact ⟨hxA, (hH x hxA y hyB hyx.symm) ▸ hyB⟩
  · rintro ⟨hxA, hxB⟩
    refine ⟨hxA, ?_⟩
    rw [mul_comm β α, mem_blindSet_iff]
    exact Finset.mem_image_of_mem H hxB

/-- Exact 3-message `DH-PSI` correctness for the server: when the client returns
`doubleBlind α resp.serverBlinded`, `serverOutput H α β A B = A ∩ B`. -/
theorem serverOutput_eq_inter [DecidableEq X] (H : X → G) (α β : (ZMod q)ˣ) {A B : Finset X}
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    serverOutput H α β A B = A ∩ B :=
  (clientOutput_eq_inter H β α fun y hy x hx heq => (hH x hx y hy heq.symm).symm).trans
    (Finset.inter_comm B A)

end Sets

end Algebra

/-! ### Secret random-function distribution-invariance laws -/

section DistributionInvariance

private theorem exists_perm_fixing_image_eq {α : Type*} [DecidableEq α]
    {A B₁ B₂ : Finset α} (hinter : A ∩ B₁ = A ∩ B₂) (hcard : B₁.card = B₂.card) :
    ∃ π : Equiv.Perm α, (∀ a ∈ A, π a = a) ∧ B₁.image π = B₂ := by
  have hsdiff : (B₁ \ A).card = (B₂ \ A).card := by finset_card
  have hsub (B : Finset α) : (B.subtype (· ∉ A)).card = (B \ A).card := by
    rw [Finset.card_subtype]
    refine congrArg Finset.card ?_
    ext x
    simp [Finset.mem_sdiff]
  obtain ⟨π', hπ'⟩ := Equiv.Perm.exists_map_finset_eq (B₁.subtype (· ∉ A)) (B₂.subtype (· ∉ A))
    ((hsub B₁).trans (hsdiff.trans (hsub B₂).symm))
  have hπ'_img : (B₁.subtype (· ∉ A)).image π' = B₂.subtype (· ∉ A) := by
    simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hπ'
  let π : Equiv.Perm α := Equiv.Perm.ofSubtype π'
  refine ⟨π, fun a ha => Equiv.Perm.ofSubtype_apply_of_not_mem π' (not_not.mpr ha), ?_⟩
  ext b
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a, haB₁, rfl⟩
    by_cases haA : a ∈ A
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem π' (not_not.mpr haA)]
      exact (Finset.mem_inter.mp (hinter ▸ Finset.mem_inter.mpr ⟨haA, haB₁⟩)).right
    · have hm : π' ⟨a, haA⟩ ∈ B₂.subtype (· ∉ A) :=
        hπ'_img ▸ Finset.mem_image_of_mem π' (Finset.mem_subtype.mpr haB₁)
      simpa only [π, Equiv.Perm.ofSubtype_apply_of_mem π' haA, Finset.mem_subtype] using hm
  · intro hbB₂
    by_cases hbA : b ∈ A
    · refine ⟨b, (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_inter.mpr ⟨hbA, hbB₂⟩)).right, ?_⟩
      exact Equiv.Perm.ofSubtype_apply_of_not_mem π' (not_not.mpr hbA)
    · have hm : ⟨b, hbA⟩ ∈ (B₁.subtype (· ∉ A)).image π' :=
        hπ'_img ▸ Finset.mem_subtype.mpr hbB₂
      obtain ⟨⟨a, haA⟩, haS₁, haeq⟩ := Finset.mem_image.mp hm
      refine ⟨a, Finset.mem_subtype.mp haS₁, ?_⟩
      simp [π, Equiv.Perm.ofSubtype_apply_of_mem π' haA, haeq]

section PrimeOrderUnit

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {q : ℕ} [Fact q.Prime] [Module (ZMod q) G]

/-- In a group `G` of prime order `q`, blinding any nonzero element `h ≠ 0` by a uniform unit
`α : (ZMod q)ˣ` gives the uniform distribution on `G \ {0}`. -/
theorem map_units_smul_eq_uniformOfFinset (hq : Fintype.card G = q) {h : G} (hh : h ≠ 0) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).map fun α => α • h) =
      PMF.uniformOfFinset ((Finset.univ : Finset G).erase 0)
        ⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩ := by
  let _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let S : Finset G := (Finset.univ : Finset G).erase 0
  let e : (ZMod q)ˣ ≃ S :=
    (Equiv.ofBijective _ (ZMod.units_smul_left_bijective_of_card_eq hq hh)).trans
      (Equiv.subtypeEquivRight fun x => by simp [S])
  let _ : Nonempty S := ⟨e 1⟩
  calc ((PMF.uniformOfFintype (ZMod q)ˣ).map fun α => α • h)
      = ((PMF.uniformOfFintype (ZMod q)ˣ).map e).map Subtype.val := by rw [PMF.map_comp]; rfl
    _ = (PMF.uniformOfFintype S).map Subtype.val := by rw [PMF.uniformOfFintype_map_equiv e]
    _ = PMF.uniformOfFinset S ⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩ :=
          PMF.uniformOfFintype_finset_map_val S

/-- A single-element Round 1 message `{α • H x}` alone (for any `H x ≠ 0` and uniform
`α : (ZMod q)ˣ`) is distributed as `{g}` for uniform `g ∈ G \ {0}`, independent of `x`. -/
theorem map_clientRound1_singleton {X : Type*} (hq : Fintype.card G = q)
    (H : X → G) {x : X} (hx : H x ≠ 0) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).map fun α => clientRound1 H α {x}) =
      (PMF.uniformOfFinset ((Finset.univ : Finset G).erase 0)
        ⟨H x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ (H x)⟩⟩).map fun g => ({g} : Finset G) := by
  have hcomp : (fun α : (ZMod q)ˣ => clientRound1 H α {x}) =
      (fun g : G => ({g} : Finset G)) ∘ (fun α : (ZMod q)ˣ => α • H x) := by
    funext α
    simp [clientRound1, blindSet]
  rw [hcomp, ← PMF.map_comp, map_units_smul_eq_uniformOfFinset hq hx]

end PrimeOrderUnit

section SecretRandomFunction

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {q : ℕ} [Module (ZMod q) G] {X : Type*} [Fintype X] [DecidableEq X]

/-- Does not grant oracle access to `H` and is not ROM privacy. Under a secret (unqueried) uniform
random function `H : X → G` with fixed key `α`, the Round 1 message `clientRound1 H α A` has the
same distribution as the image of `A.card` independent uniform group elements, depending only on
`A.card` (including for `α = 1`, by scaling invariance of `H`). -/
theorem map_clientRound1_uniform (α : (ZMod q)ˣ) (A : Finset X) :
    ((PMF.uniformOfFintype (X → G)).map fun H => clientRound1 H α A) =
      (PMF.uniformOfFintype (Fin A.card → G)).map fun h => Finset.univ.image h := by
  let eScale : (X → G) ≃ (X → G) := Equiv.piCongrRight fun _ => MulAction.toPerm α
  have hdrop :
      ((PMF.uniformOfFintype (X → G)).map fun H => clientRound1 H α A) =
        (PMF.uniformOfFintype (X → G)).map fun H => A.image H := by
    relabel_uniform eScale with H
    ext g
    simp [clientRound1, blindSet, eScale]
  let eCard : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let e : Fin A.card ↪ X :=
    ⟨fun i => (eCard.symm i).val, fun _ _ h => eCard.symm.injective (Subtype.ext h)⟩
  have he (i : Fin A.card) : e i = (eCard.symm i).val := rfl
  have himg : (fun H : X → G => A.image H) =
      (fun h : Fin A.card → G => Finset.univ.image h) ∘ fun H i => H (e i) := by
    funext H
    ext g
    simp only [Function.comp_apply, Finset.mem_image, Finset.mem_univ, true_and, he]
    exact ⟨fun ⟨a, ha, hga⟩ =>
        ⟨eCard ⟨a, ha⟩, by simpa only [Equiv.symm_apply_apply] using hga⟩,
      fun ⟨i, hi⟩ => ⟨(eCard.symm i).val, (eCard.symm i).property, hi⟩⟩
  rw [hdrop, himg, ← PMF.map_comp, PMF.uniformOfFintype_pi_map_comp_embedding e]

omit [DecidableEq X] in
/-- Does not grant oracle access to `H` and is not ROM privacy. Under a secret (unqueried) uniform
random injection `H : X ↪ G` with fixed key `α`, the Round 1 message `clientRound1 H α A` is
uniformly distributed over `A.card`-element subsets of `G`. -/
theorem map_clientRound1_embedding [Nonempty (X ↪ G)] (α : (ZMod q)ˣ) (A : Finset X) :
    ((PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientRound1 H α A) =
      PMF.uniformOfFinset ((Finset.univ : Finset G).powersetCard A.card)
        (Finset.powersetCard_nonempty.mpr (by
          rw [Finset.card_univ]
          exact (Finset.card_le_univ A).trans
            (Fintype.card_le_of_injective _ (Classical.arbitrary (X ↪ G)).injective))) := by
  have hdrop :
      ((PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientRound1 H α A) =
        (PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => A.image H := by
    relabel_uniform ((Equiv.refl X).embeddingCongr (MulAction.toPerm (β := G) α)) with H
    ext g
    simp [clientRound1, blindSet]
  rw [hdrop]
  set ν : PMF (Finset G) := (PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => A.image H
  let H₀ : X ↪ G := Classical.arbitrary (X ↪ G)
  let S₀ : Finset G := A.image H₀
  let P : Finset (Finset G) := (Finset.univ : Finset G).powersetCard A.card
  have hP : P.Nonempty := Finset.powersetCard_nonempty.mpr (by
    rw [Finset.card_univ]
    exact (Finset.card_le_univ A).trans (Fintype.card_le_of_injective _ H₀.injective))
  refine PMF.pmf_eq_uniformOfFinset_of_ite_const hP (c := ν S₀) fun S => ?_
  split_ifs with hS
  · obtain ⟨π, hπ_map⟩ := Equiv.Perm.exists_map_finset_eq S₀ S
      ((Finset.card_image_of_injective A H₀.injective).trans
        (Finset.mem_powersetCard.mp hS).right.symm)
    have hπ : S₀.image π = S := by
      simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hπ_map
    conv_lhs =>
      dsimp only [ν]
      rw [← PMF.uniformOfFintype_map_equiv ((Equiv.refl X).embeddingCongr π), PMF.map_comp]
    simp only [ν, PMF.map_apply]
    refine tsum_congr fun H => ?_
    have himg : A.image ((Equiv.refl X).embeddingCongr π H) = (A.image H).image π := by
      ext g
      simp
    have heq : (S = (A.image H).image π) ↔ (S₀ = A.image H) := by
      rw [← hπ]
      exact ⟨fun h => (Finset.image_injective π.injective h.symm).symm, fun h => by rw [h]⟩
    rw [Function.comp_apply, himg]
    by_cases h0 : S₀ = A.image H
    · simp [h0, heq.mpr h0]
    · have h1 : S ≠ (A.image H).image π := fun h => h0 (heq.mp h)
      simp [h0, h1]
  · exact Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun H _ heq => hS <|
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        heq ▸ Finset.card_image_of_injective A H.injective⟩

/-- Does not grant oracle access to `H` outside `A` and is not ROM privacy (the factorization
helper `simClientView` also takes the server's secret key `β`). Under a secret uniform random
function `H : X → G`, the `A`-restricted transcript `clientView H α β A B` (fixed `α`, `β`; honest
Round 1) has the same distribution as `simClientView`, depending on `B` only via `A ∩ B` and
`(B \ A).card`. -/
theorem map_clientView_uniform (α β : (ZMod q)ˣ) (A B : Finset X) :
    ((PMF.uniformOfFintype (X → G)).map fun H => clientView H α β A B) =
      (PMF.uniformOfFintype (A → G)).bind fun hA =>
        (PMF.uniformOfFintype (Fin (B \ A).card → G)).map fun r =>
          simClientView A (A ∩ B) (B \ A).card α β hA r := by
  let eSplit : (X → G) ≃ (A → G) × ({x : X // x ∉ A} → G) :=
    Equiv.piEquivPiSubtypeProd (fun x => x ∈ A) (fun _ => G)
  have hsplit : ((PMF.uniformOfFintype (X → G)).map fun H => clientView H α β A B) =
      (PMF.uniformOfFintype (A → G)).bind fun hA =>
        (PMF.uniformOfFintype ({x : X // x ∉ A} → G)).map fun hC =>
          clientView (eSplit.symm (hA, hC)) α β A B := by
    relabel_uniform eSplit.symm
  rw [hsplit]
  refine congrArg _ (funext fun hA => ?_)
  let eB : Fin (B \ A).card ≃ {x : X // x ∈ B \ A} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (B \ A))).symm
  let emb : Fin (B \ A).card ↪ {x : X // x ∉ A} :=
    ⟨fun i => ⟨(eB i).val, (Finset.mem_sdiff.mp (eB i).property).right⟩,
      fun _ _ h => eB.injective (Subtype.ext (Subtype.mk.inj h))⟩
  have hemb (i : Fin (B \ A).card) :
      emb i = ⟨(eB i).val, (Finset.mem_sdiff.mp (eB i).property).right⟩ := rfl
  let eScale : ({x : X // x ∉ A} → G) ≃ ({x : X // x ∉ A} → G) :=
    Equiv.piCongrRight fun _ => MulAction.toPerm β
  have hinner (hC : {x : X // x ∉ A} → G) :
      clientView (eSplit.symm (hA, hC)) α β A B =
        simClientView A (A ∩ B) (B \ A).card α β hA (fun i => (eScale hC) (emb i)) := by
    have himgSub {S : Finset X} (hSA : S ⊆ A) :
        S.image (eSplit.symm (hA, hC)) = (A.attach.filter fun x => x.val ∈ S).image hA := by
      ext g
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun ⟨x, hx, hg⟩ =>
          ⟨⟨x, hSA hx⟩, hx, by simp only [eSplit] at hg; simpa [hSA hx] using hg⟩,
        fun ⟨⟨x, hxA⟩, hxS, hg⟩ => ⟨x, hxS, by simp [eSplit, hxA, hg]⟩⟩
    have himgDiff : blindSet β ((B \ A).image (eSplit.symm (hA, hC))) =
        Finset.univ.image fun i => (eScale hC) (emb i) := by
      ext g
      simp only [blindSet, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, eScale,
        hemb]
      constructor
      · rintro ⟨_, ⟨x, ⟨hxB, hxA⟩, rfl⟩, rfl⟩
        exact ⟨eB.symm ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩, by simp [eSplit, hxA]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp (eB i).property
        exact ⟨eSplit.symm (hA, hC) (eB i).val, ⟨(eB i).val, ⟨hxB, hxA⟩, rfl⟩, by
          simp [eSplit, hxA]⟩
    have hsplitB : blindSet β (B.image (eSplit.symm (hA, hC))) =
        blindSet β ((A ∩ B).image (eSplit.symm (hA, hC))) ∪
          blindSet β ((B \ A).image (eSplit.symm (hA, hC))) := by
      rw [← blindSet_union, ← Finset.image_union]
      congr 2; ext x; by_cases hx : x ∈ A <;> simp [hx]
    ext
    · simp [clientView, simClientView, eSplit, Finset.restrict]
    · simp only [clientView, simClientView, serverRound2, clientRound1, himgSub Finset.Subset.rfl]
      rw [Finset.filter_true_of_mem fun x _ => x.property, Finset.attach_eq_univ]
    · simp only [clientView, simClientView, serverRound2, clientRound1, hsplitB,
        himgSub Finset.inter_subset_left, himgDiff]
  rw [← PMF.uniformOfFintype_pi_map_comp_embedding emb]
  relabel_uniform eScale with hC
  exact hinner hC

/-- Does not grant oracle access to `H` outside `A` and is not ROM privacy. Under a secret uniform
random injection `H : X ↪ G` with fixed keys `α, β`, replacing `B₁` with any `B₂` sharing
`A ∩ B₁ = A ∩ B₂` and `B₁.card = B₂.card` leaves the `A`-restricted transcript distribution
(honest Round 1) unchanged. -/
theorem map_clientView_embedding_eq_of_inter_eq_card_eq [Nonempty (X ↪ G)] (α β : (ZMod q)ˣ)
    {A B₁ B₂ : Finset X} (hinter : A ∩ B₁ = A ∩ B₂) (hcard : B₁.card = B₂.card) :
    ((PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientView H α β A B₁) =
      (PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientView H α β A B₂ := by
  obtain ⟨π, hfix, himg⟩ := exists_perm_fixing_image_eq hinter hcard
  symm
  relabel_uniform (π.symm.embeddingCongr (Equiv.refl G)) with H
  have hcoe : (⇑((π.symm.embeddingCongr (Equiv.refl G)) H) : X → G) = H ∘ π := by
    funext x
    simp
  have hrest : A.restrict (H ∘ π) = A.restrict H := by
    funext x
    simp [Finset.restrict, hfix x.val x.property]
  have himgA : clientRound1 (H ∘ π) α A = clientRound1 H α A := by
    simp only [clientRound1]
    congr 1
    exact Finset.image_congr fun x hx => congrArg H (hfix x hx)
  have himgB : clientRound1 (H ∘ π) β B₁ = clientRound1 H β B₂ := by
    simp only [clientRound1]
    congr 1
    rw [← Finset.image_image, himg]
  rw [hcoe]
  simp only [clientView, serverRound2, hrest, himgA, himgB]

end SecretRandomFunction

end DistributionInvariance

end Cslib.Crypto.Protocols.DHPSI
