/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Cslib.Probability.PMF
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Additive Hierarchical Deterministic Key Derivation

Additive hierarchical deterministic (HD) key derivation in the style of BIP-32 (background context:
Wuille, 2012; Gutoski and Stebila, FC 2015 — neither primary source consulted directly), over
both an abstract `ZMod q`-module `G` and a `PrimeOrderGroupFamily`:

1. **Algebraic core and mixed paths:** `ExtPrivKey q C`, `ExtPubKey G C`, and `TweakOut q C`, with
   single-step unhardened (`ckdPriv`, `ckdPub`), hardened (`ckdPrivHardened`), and mixed
   (`KeyHop`, `ckdPrivStep`, `List.foldl`-based `derivePrivPath`, `derivePubPath`,
   `deriveMixedPath`) derivation, public-private homomorphism (`toExtPubKey_ckdPriv`,
   `toExtPubKey_derivePrivPath` via `List.foldl_hom`), and unhardened extended-key recovery
   (`recoverParentXprv`, `recoverRootXprv`, `recoverSuffixXprv_deriveMixedPath`).
2. **Query-model hardened unpredictability:** In the finite random-oracle model (`ProbOracleComp`),
   given the full extended public key `toExtPubKey g xprv` (including `xprv.chainCode`) — and even
   a leaked sibling hardened child `ckdPrivHardened H xprv i` — any adversary predicting the public
   key `(toExtPubKey g (ckdPrivHardened H xprv j)).pk` of a distinct hardened child succeeds with
   probability at most the oracle-hit probability on `⟨xprv.sk, xprv.chainCode, j⟩` plus `1 / q`
   (`succProbability_hardenedPredict_le_hit`, `succProbability_hardenedSiblingPredict_le_hit`).
3. **PRF-based multi-child unhardened unlinkability:** Over a `PrimeOrderGroupFamily`, keeping the
   root chain code `cc` secret and deriving `ℓ n` unhardened children via `ckdPub` with a
   `PseudorandomFunctionOver` (`hdPRFTweak`) yields a distribution computationally indistinguishable
   from independent uniform `(u_i • g, randCC_i)` pairs (`advantage_hdMultiChild_le`,
   `hdRealChildren_indistinguishable`).

## Main definitions

* `Cslib.Crypto.Protocols.HDWallet.ExtPrivKey`, `Cslib.Crypto.Protocols.HDWallet.ExtPubKey`,
  `Cslib.Crypto.Protocols.HDWallet.TweakOut`, `Cslib.Crypto.Protocols.HDWallet.KeyHop`: key pairs,
  tweak outputs, and normal/hardened path hops.
* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey`, `Cslib.Crypto.Protocols.HDWallet.ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.ckdPub`, `Cslib.Crypto.Protocols.HDWallet.ckdPrivHardened`,
  `Cslib.Crypto.Protocols.HDWallet.ckdPrivStep`: key projection and single-step derivations.
* `Cslib.Crypto.Protocols.HDWallet.derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.derivePubPath`,
  `Cslib.Crypto.Protocols.HDWallet.deriveMixedPath`: `List.foldl` path derivations.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentXprv`,
  `Cslib.Crypto.Protocols.HDWallet.recoverRootXprv`: unhardened parent and root extended-key
  recovery.
* `Cslib.Crypto.Protocols.HDWallet.HardQuery`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedPredictGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedPredictHitGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedSiblingPredictGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedSiblingPredictHitGame`: query-model hardened
  unpredictability and hit-event games.
* `Cslib.Crypto.Protocols.HDWallet.HDChildWord`, `Cslib.Crypto.Protocols.HDWallet.encHDChildWord`,
  `Cslib.Crypto.Protocols.HDWallet.HDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.encHDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.hdPRFInput`, `Cslib.Crypto.Protocols.HDWallet.hdPRFTweak`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.hdIdealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.hdToPRFDistinguisher`: PRF-backed unhardened multi-child
  derivation ensembles and reduction.

## Main results

* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_derivePrivPath`: algebraic commutation.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentXprv_ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.recoverRootXprv_derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.recoverSuffixXprv_deriveMixedPath`: unhardened parent, root,
  and mixed-path unhardened-suffix key recovery.
* `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_le_hit`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedSiblingPredict_le_hit`: ROM bounds for
  hardened child public-key prediction.
* `Cslib.Crypto.Protocols.HDWallet.isOraclePPT_hdToPRFDistinguisher`,
  `Cslib.Crypto.Protocols.HDWallet.isQueryBounded_hdToPRFDistinguisher`,
  `Cslib.Crypto.Protocols.HDWallet.exists_hdToPRFPrefix_isOraclePPTOn`,
  `Cslib.Crypto.Protocols.HDWallet.advantage_hdMultiChild_le`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren_indistinguishable`: reduction efficiency,
  exact query bound, prefix factorization, and concrete/asymptotic multi-child unhardened
  unlinkability under `PseudorandomFunctionOver`.

## Scope

This module models algebraic HD derivation, ROM query-model bounds for `ckdPrivHardened` (treating
the oracle-hit bound abstractly; an explicit `PrimeOrderGroupFamily.DiscreteLog` reduction is out of
scope here), and computational multi-child unlinkability when the parent chain code is kept secret
under a `PseudorandomFunctionOver`. Concrete HMAC-SHA512 instantiation, ECDSA/Schnorr related-key
signatures, byte serialization, and primary-source BIP-32/Gutoski–Stebila locators are not
formalized or claimed.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 3.11 (p. 84), Attack Game 4.2 and Definition 4.2 (Section 4.4, pp. 132–133), and
  Definition 10.9 (Section 10.5.2, p. 413).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986]
  (pseudorandom function background).
-/

public section

namespace Cslib.Crypto.Protocols.HDWallet

open Cslib Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable {q : ℕ} {G C Idx : Type*}

/-! ### Extended Keys, Single-Step Derivation, and Paths -/

section Algebraic

/-- Extended private key pairing a scalar in `ZMod q` with a chain code. -/
@[ext] structure ExtPrivKey (q : ℕ) (C : Type*) where
  /-- Secret scalar modulo `q`. -/
  sk : ZMod q
  /-- Chain code used to domain-separate child tweaks. -/
  chainCode : C
  deriving DecidableEq

/-- Extended public key pairing a group element in `G` with a chain code. -/
@[ext] structure ExtPubKey (G C : Type*) where
  /-- Public group element `sk • g`. -/
  pk : G
  /-- Chain code forwarded from the corresponding extended private key. -/
  chainCode : C
  deriving DecidableEq

/-- Output of a child tweak oracle: scalar offset `delta` and child chain code. -/
structure TweakOut (q : ℕ) (C : Type*) where
  /-- Additive scalar tweak modulo `q`. -/
  delta : ZMod q
  /-- Derived child chain code. -/
  chainCode : C
  deriving DecidableEq

/-- Derivation hop along a hierarchical path: either unhardened (`normal`) or `hardened`. -/
inductive KeyHop (Idx : Type*) where
  /-- Unhardened hop deriving from public `(pk, chainCode, idx)`. -/
  | normal (idx : Idx)
  /-- Hardened hop deriving from secret `(sk, chainCode, idx)`. -/
  | hardened (idx : Idx)
  deriving DecidableEq

/-- Project an extended private key to its extended public key with respect to generator `g`. -/
@[expose] def toExtPubKey [SMul (ZMod q) G] (g : G) (xprv : ExtPrivKey q C) : ExtPubKey G C :=
  ⟨xprv.sk • g, xprv.chainCode⟩

/-- Single-step unhardened private child key derivation from `(xprv.sk • g, xprv.chainCode, idx)`.
-/
@[expose] def ckdPriv [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : ExtPrivKey q C :=
  let out := H (xprv.sk • g) xprv.chainCode idx
  ⟨xprv.sk + out.delta, out.chainCode⟩

/-- Single-step unhardened public child key derivation from `(xpub.pk, xpub.chainCode, idx)`. -/
@[expose] def ckdPub [Add G] [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) : ExtPubKey G C :=
  let out := H xpub.pk xpub.chainCode idx
  ⟨xpub.pk + out.delta • g, out.chainCode⟩

/-- Single-step hardened private child derivation keyed by `(xprv.sk, xprv.chainCode, idx)`. -/
@[expose] def ckdPrivHardened (H : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : ExtPrivKey q C :=
  let out := H xprv.sk xprv.chainCode idx
  ⟨xprv.sk + out.delta, out.chainCode⟩

/-- Single private-key derivation step along either a `normal` or `hardened` hop. -/
@[expose] def ckdPrivStep [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) : KeyHop Idx → ExtPrivKey q C
  | .normal idx => ckdPriv g pubH xprv idx
  | .hardened idx => ckdPrivHardened hardH xprv idx

/-- Multi-step unhardened private key derivation along `path` via `List.foldl`. -/
@[expose] def derivePrivPath [SMul (ZMod q) G] (g : G)
    (H : G → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (path : List Idx) :
    ExtPrivKey q C :=
  path.foldl (ckdPriv g H) xprv

/-- Multi-step unhardened public key derivation along `path` via `List.foldl`. -/
@[expose] def derivePubPath [Add G] [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) : ExtPubKey G C :=
  path.foldl (ckdPub g H) xpub

/-- Multi-step mixed private key derivation along `path` via `List.foldl`. -/
@[expose] def deriveMixedPath [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List (KeyHop Idx)) : ExtPrivKey q C :=
  path.foldl (ckdPrivStep g pubH hardH) xprv

/-- Mixed path derivation restricted to `.normal` hops agrees with `derivePrivPath`. -/
theorem deriveMixedPath_map_normal [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    deriveMixedPath g pubH hardH xprv (path.map KeyHop.normal) =
      derivePrivPath g pubH xprv path := by
  simp only [deriveMixedPath, derivePrivPath, List.foldl_map]
  rfl

/-- Recover the parent extended private key from the parent extended public key and one leaked
unhardened child private scalar `childSk` at index `idx`. -/
@[expose] def recoverParentXprv (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) (childSk : ZMod q) : ExtPrivKey q C :=
  ⟨childSk - (H xpub.pk xpub.chainCode idx).delta, xpub.chainCode⟩

/-- Recover the root extended private key from the root extended public key, the unhardened
derivation path, and the leaked leaf private scalar. -/
@[expose] def recoverRootXprv [Add G] [SMul (ZMod q) G] (g : G)
    (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) (leafSk : ZMod q) : ExtPrivKey q C :=
  match path with
  | [] => ⟨leafSk, xpub.chainCode⟩
  | idx :: rest =>
    recoverParentXprv H xpub idx (recoverRootXprv g H (ckdPub g H xpub idx) rest leafSk).sk

/-- Leaking any single unhardened child scalar together with `toExtPubKey g xprv` recovers the
full parent extended private key `xprv`. -/
theorem recoverParentXprv_ckdPriv [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) :
    recoverParentXprv H (toExtPubKey g xprv) idx (ckdPriv g H xprv idx).sk = xprv := by
  simp only [recoverParentXprv, toExtPubKey, ckdPriv, add_sub_cancel_right]

section ModuleOps

variable [AddCommMonoid G] [Module (ZMod q) G]

/-- Unhardened private and public child derivation commute with `toExtPubKey`. -/
theorem toExtPubKey_ckdPriv (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) :
    toExtPubKey g (ckdPriv g H xprv idx) = ckdPub g H (toExtPubKey g xprv) idx := by
  simp only [toExtPubKey, ckdPriv, ckdPub, add_smul]

/-- Multi-step unhardened private and public path derivation commute with `toExtPubKey`. -/
theorem toExtPubKey_derivePrivPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    toExtPubKey g (derivePrivPath g H xprv path) =
      derivePubPath g H (toExtPubKey g xprv) path :=
  (List.foldl_hom (toExtPubKey g) fun x idx => (toExtPubKey_ckdPriv g H x idx).symm).symm

/-- Leaking any unhardened descendant scalar along `path` together with the root extended public
key recovers the full root extended private key `xprv`. -/
theorem recoverRootXprv_derivePrivPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    recoverRootXprv g H (toExtPubKey g xprv) path (derivePrivPath g H xprv path).sk = xprv := by
  induction path generalizing xprv with
  | nil => rfl
  | cons idx rest ih =>
    simp only [derivePrivPath, List.foldl_cons] at ih ⊢
    simp only [recoverRootXprv, ← toExtPubKey_ckdPriv]
    rw [ih (ckdPriv g H xprv idx)]
    exact recoverParentXprv_ckdPriv g H xprv idx

/-- Along any mixed path `prefixHops ++ suffixNorms.map KeyHop.normal`, unhardened recovery from
the intermediate extended public key `toExtPubKey g midXprv` after `prefixHops` and the leaf
scalar recovers `midXprv`. -/
theorem recoverSuffixXprv_deriveMixedPath (g : G) (pubH : G → C → Idx → TweakOut q C)
    (hardH : ZMod q → C → Idx → TweakOut q C) (rootXprv : ExtPrivKey q C)
    (prefixHops : List (KeyHop Idx)) (suffixNorms : List Idx) :
    let midXprv := deriveMixedPath g pubH hardH rootXprv prefixHops
    let fullPath := prefixHops ++ suffixNorms.map KeyHop.normal
    recoverRootXprv g pubH (toExtPubKey g midXprv) suffixNorms
      (deriveMixedPath g pubH hardH rootXprv fullPath).sk = midXprv := by
  intro midXprv fullPath
  have hsplit :
      deriveMixedPath g pubH hardH rootXprv fullPath =
        derivePrivPath g pubH midXprv suffixNorms := by
    simp only [fullPath, midXprv, deriveMixedPath, List.foldl_append]
    exact deriveMixedPath_map_normal g pubH hardH _ suffixNorms
  rw [hsplit]
  exact recoverRootXprv_derivePrivPath g pubH midXprv suffixNorms

end ModuleOps

end Algebraic

/-! ### Query-Model Hardened Child-Key Unpredictability -/

section HardenedROM

/-- Query input for the hardened tweak random oracle. -/
structure HardQuery (q : ℕ) (C Idx : Type*) where
  /-- Parent secret scalar modulo `q`. -/
  sk : ZMod q
  /-- Parent chain code. -/
  chainCode : C
  /-- Hardened child index. -/
  idx : Idx
  deriving DecidableEq

instance (q : ℕ) [NeZero q] (C Idx : Type*) [Fintype C] [Fintype Idx] :
    Fintype (HardQuery q C Idx) :=
  Fintype.ofEquiv (ZMod q × C × Idx)
    { toFun := fun (sk, cc, idx) => ⟨sk, cc, idx⟩
      invFun := fun r => (r.sk, r.chainCode, r.idx)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private def tweakEquiv (q : ℕ) (C : Type*) : TweakOut q C ≃ ZMod q × C where
  toFun v := (v.delta, v.chainCode)
  invFun := fun (d, c) => ⟨d, c⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun (_, _) => rfl

instance (q : ℕ) [NeZero q] (C : Type*) [Fintype C] : Fintype (TweakOut q C) :=
  Fintype.ofEquiv (ZMod q × C)
    { toFun := fun (d, c) => ⟨d, c⟩
      invFun := fun v => (v.delta, v.chainCode)
      left_inv := fun (_, _) => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance (q : ℕ) (C : Type*) [Nonempty C] : Nonempty (TweakOut q C) :=
  ⟨⟨0, Classical.arbitrary C⟩⟩

section
variable {q : ℕ} {G C Idx : Type} [NeZero q] [SMul (ZMod q) G] [Fintype C] [Nonempty C]

private theorem tweak_guess_prob_le (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (sk : ZMod q) (guess : G) :
    open Classical in
    ((PMF.uniformOfFintype (TweakOut q C)).map
      fun v => decide (guess = (sk + v.delta) • g)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  classical
  have hdelta : (PMF.uniformOfFintype (TweakOut q C)).map TweakOut.delta =
      PMF.uniformOfFintype (ZMod q) := by
    rw [← PMF.uniformOfFintype_prod_map_fst (α := ZMod q) (β := C)]
    relabel_uniform (tweakEquiv q C)
  have hmap : ((PMF.uniformOfFintype (TweakOut q C)).map
        fun v => decide (guess = (sk + v.delta) • g)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun d =>
        PMF.pure (decide (guess = (sk + d) • g)) := by
    rw [← hdelta, PMF.bind_map]
    rfl
  rw [hmap]
  simpa only [ZMod.card] using PMF.uniformOfFintype_bind_pure_apply_true_le fun a ha b hb =>
    add_left_cancel (hg ((of_decide_eq_true ha).symm.trans (of_decide_eq_true hb)))

private theorem runLog_update_le_hit_add (H₀ : HardQuery q C Idx → TweakOut q C)
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g) (xprv : ExtPrivKey q C) (i : Idx)
    (M : ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    let q₀ : HardQuery q C Idx := ⟨xprv.sk, xprv.chainCode, i⟩
    open Classical in
    ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
      (ProbComp.eval (M.runLog fun r => pure (Function.update H₀ q₀ v r))).bind fun z =>
        PMF.pure (decide (z.fst = (xprv.sk + v.delta) • g))) true ≤
      ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        (ProbComp.eval (M.runLog fun r => pure (Function.update H₀ q₀ v r))).bind fun z =>
          PMF.pure (decide (q₀ ∈ z.snd.map Prod.fst))) true + (q : ℝ≥0∞)⁻¹ := by
  classical
  intro q₀
  let μ₀ := ProbComp.eval (M.runLog fun r => pure (H₀ r))
  let pV := PMF.uniformOfFintype (TweakOut q C)
  let hit (z : G × List (HardQuery q C Idx × TweakOut q C)) : Bool :=
    decide (q₀ ∈ z.snd.map Prod.fst)
  let win (v : TweakOut q C) (z : G × List (HardQuery q C Idx × TweakOut q C)) : Bool :=
    decide (z.fst = (xprv.sk + v.delta) • g)
  let μ (v : TweakOut q C) :=
    ProbComp.eval (M.runLog fun r => pure (Function.update H₀ q₀ v r))
  have hpoint (v : TweakOut q C) :
      ((μ v).bind fun z => PMF.pure (win v z)) true ≤
        ((μ v).bind fun z => PMF.pure (hit z)) true +
          (μ₀.bind fun z => PMF.pure (win v z)) true := by
    simp only [PMF.bind_apply, PMF.pure_apply, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases hhit : hit z = true
    · cases hwin : win v z <;> simp [hhit]
    · have hμ : μ v z = μ₀ z := ProbOracleComp.eval_runLog_apply_eq_of_agree
        (fun r (hr : r ≠ q₀) => by rw [Function.update_of_ne hr]) M fun p hp hpeq =>
          hhit (decide_eq_true (List.mem_map.mpr ⟨p, hp, hpeq⟩))
      simp [hhit, hμ]
  have hsecond : (pV.bind fun v => μ₀.bind fun z => PMF.pure (win v z)) true ≤ (q : ℝ≥0∞)⁻¹ := by
    have hcomm : (pV.bind fun v => μ₀.bind fun z => PMF.pure (win v z)) =
        μ₀.bind fun z => pV.map fun v => win v z := by
      pmf_swap with z
      rfl
    rw [hcomm]
    exact PMF.bind_apply_le_on_support μ₀ fun z _ => tweak_guess_prob_le g hg xprv.sk z.fst
  exact (PMF.bind_apply_le_add_on_support pV true fun v _ => hpoint v).trans
    (add_le_add le_rfl hsecond)
end

private noncomputable def hardROMPredict {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (g : G) (xprv : ExtPrivKey q C) (i : Idx) : ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (guess, _) ← (adv (auxFn H)).runLog fun r => pure (H r)
    return decide
      (guess = (toExtPubKey g (ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i)).pk)

private noncomputable def hardROMHit {q : ℕ} {G C Idx : Type} [NeZero q]
    [Finite C] [Finite Idx] {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (xprv : ExtPrivKey q C) (i : Idx) : ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (_, log) ← (adv (auxFn H)).runLog fun r => pure (H r)
    return decide (⟨xprv.sk, xprv.chainCode, i⟩ ∈ log.map Prod.fst)

private theorem succProbability_romPredict_le_hit {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (haux : open Classical in
      ∀ H v, auxFn (Function.update H ⟨xprv.sk, xprv.chainCode, i⟩ v) = auxFn H) :
    Game.succProbability (ProbComp.eval (hardROMPredict auxFn adv g xprv i)) ≤
      Game.succProbability (ProbComp.eval (hardROMHit auxFn adv xprv i)) + 1 / q := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype Idx := Fintype.ofFinite Idx
  let _ : Nonempty C := ⟨xprv.chainCode⟩
  let q₀ : HardQuery q C Idx := ⟨xprv.sk, xprv.chainCode, i⟩
  have hev : (ProbComp.eval (hardROMPredict auxFn adv g xprv i)) true ≤
      (ProbComp.eval (hardROMHit auxFn adv xprv i)) true + (q : ℝ≥0∞)⁻¹ := by
    simp only [hardROMPredict, hardROMHit, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    conv_lhs => rw [PMF.bind_uniformOfFintype_update q₀, PMF.bind_comm]
    conv_rhs =>
      arg 1
      rw [PMF.bind_uniformOfFintype_update q₀, PMF.bind_comm]
    refine PMF.bind_apply_le_add_const_on_support _ true fun H₀ _ => ?_
    simpa only [toExtPubKey, ckdPrivHardened, q₀, Function.update_self, haux H₀] using
      runLog_update_le_hit_add H₀ g hg xprv i (adv (auxFn H₀))
  ennreal_to_nnreal [Game.succProbability, one_div] using hev

/-- Query-model hardened child-key prediction game: given `(toExtPubKey g xprv, i)` and query
access to a uniform random hardened tweak table `H`, the adversary tries to predict the hardened
child public key `(toExtPubKey g (ckdPrivHardened H xprv i)).pk`. -/
@[expose] noncomputable def hardenedPredictGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (guess, _) ← (adv (toExtPubKey g xprv) i).runLog fun r => pure (H r)
    return decide
      (guess = (toExtPubKey g (ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i)).pk)

/-- Hit-event game for `hardenedPredictGame`: outputs `true` when the adversary queries `H` at
`⟨xprv.sk, xprv.chainCode, i⟩`. -/
@[expose] noncomputable def hardenedPredictHitGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (_, log) ← (adv (toExtPubKey g xprv) i).runLog fun r => pure (H r)
    return decide (⟨xprv.sk, xprv.chainCode, i⟩ ∈ log.map Prod.fst)

/-- Even with `toExtPubKey g xprv` (including `chainCode`) public, any ROM adversary predicting
`(toExtPubKey g (ckdPrivHardened H xprv i)).pk` succeeds with probability at most the oracle-hit
probability on `⟨xprv.sk, xprv.chainCode, i⟩` plus `1 / q`. -/
theorem succProbability_hardenedPredict_le_hit {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) ≤
      Game.succProbability (ProbComp.eval (hardenedPredictHitGame g xprv i adv)) + 1 / q :=
  succProbability_romPredict_le_hit (fun _ => toExtPubKey g xprv) (fun x => adv x i) g hg xprv i
    fun _ _ => rfl

/-- Query-model hardened sibling-key prediction game: given `(toExtPubKey g xprv, i, j)` and the
leaked hardened child private key `ckdPrivHardened H xprv i`, the adversary tries to predict a
distinct hardened sibling public key `(toExtPubKey g (ckdPrivHardened H xprv j)).pk`. -/
@[expose] noncomputable def hardenedSiblingPredictGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let childI := ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i
    let (guess, _) ← (adv (toExtPubKey g xprv) i j childI).runLog fun r => pure (H r)
    return decide
      (guess = (toExtPubKey g (ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv j)).pk)

/-- Hit-event game for `hardenedSiblingPredictGame`: outputs `true` when the adversary queries
`H` at `⟨xprv.sk, xprv.chainCode, j⟩`. -/
@[expose] noncomputable def hardenedSiblingPredictHitGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let childI := ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i
    let (_, log) ← (adv (toExtPubKey g xprv) i j childI).runLog fun r => pure (H r)
    return decide (⟨xprv.sk, xprv.chainCode, j⟩ ∈ log.map Prod.fst)

/-- Even when `(pk, chainCode)` and a leaked hardened sibling `ckdPrivHardened H xprv i` are
given to the adversary, predicting a distinct hardened sibling public key (`i ≠ j`) succeeds with
probability at most the oracle-hit probability on `⟨xprv.sk, xprv.chainCode, j⟩` plus `1 / q`. -/
theorem succProbability_hardenedSiblingPredict_le_hit {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) {i j : Idx} (hne : i ≠ j)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j adv)) ≤
      Game.succProbability (ProbComp.eval (hardenedSiblingPredictHitGame g xprv i j adv)) +
        1 / q :=
  succProbability_romPredict_le_hit (fun H => ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i)
    (fun childI => adv (toExtPubKey g xprv) i j childI) g hg xprv j fun H v => by
    classical
    simp [ckdPrivHardened, Function.update, hne]

end HardenedROM

/-! ### PRF-Based Multi-Child Unhardened Unlinkability -/

section MultiChildPRF

/-- Encoded child extended public key `(pkWord, chainCode)`. -/
structure HDChildWord where
  /-- Bit-string encoding of the child public group element. -/
  pkWord : List Bool
  /-- Child chain code bits. -/
  chainCode : List Bool
  deriving DecidableEq

/-- Encoding of `HDChildWord` via `encProd encBits encBits`: `pkWord` (framed) followed by raw
`chainCode`, in declaration order with no tag bits. -/
enc_structure encHDChildWord : HDChildWord where
  pkWord : encBits,
  chainCode : encBits

/-- Encoded multi-child HD wallet output: root public key word and derived child words. -/
structure HDMultiChildSample where
  /-- Bit-string encoding of the parent public group element. -/
  parentPk : List Bool
  /-- Derived child extended public keys. -/
  children : List HDChildWord
  deriving DecidableEq

/-- Encoding of `HDMultiChildSample` via `encProd encBits (encList encHDChildWord)`: `parentPk`
(framed) followed by `children` (framed list of `encHDChildWord` entries), in declaration order
with no tag bits. -/
enc_structure encHDMultiChildSample : HDMultiChildSample where
  parentPk : encBits,
  children : (encList encHDChildWord)

private structure HDParentState where
  secParam : ℕ
  pkWord : List Bool

private enc_structure encHDParentState : HDParentState where
  secParam : encUnary,
  pkWord : encBits

/-- Fixed-length PRF query input built by self-delimiting padding of `pkWord` to `b` bits
followed by `idxWord`. -/
@[expose] def hdPRFInput (b : ℕ) (pkWord idxWord : List Bool) : List Bool :=
  Cslib.BitString.padWord b pkWord ++ idxWord

private theorem hdPRFInput_inj {b : ℕ} {pk₁ pk₂ idx₁ idx₂ : List Bool}
    (hpk₁ : pk₁.length ≤ b) (hpk₂ : pk₂.length ≤ b)
    (h : hdPRFInput b pk₁ idx₁ = hdPRFInput b pk₂ idx₂) :
    pk₁ = pk₂ ∧ idx₁ = idx₂ := by
  have hlen : (Cslib.BitString.padWord b pk₁).length =
      (Cslib.BitString.padWord b pk₂).length := by
    rw [Cslib.BitString.length_padWord hpk₁, Cslib.BitString.length_padWord hpk₂]
  obtain ⟨hp, hi⟩ := List.append_inj h hlen
  exact ⟨Cslib.BitString.word_eq_of_padWord_eq hp, hi⟩

/-- PRF-backed unhardened tweak function: evaluates `family cc (hdPRFInput b (F.encode d pk) idx)`
and splits the reply into a scalar tweak modulo `F.order d` and the child chain code. -/
@[expose] def hdPRFTweak (F : PrimeOrderGroupFamily) (b tweakLen : ℕ)
    (family : List Bool → List Bool → List Bool) (d : F.Desc) (pk : F.Carrier d)
    (cc idxWord : List Bool) : TweakOut (F.order d) (List Bool) :=
  let raw := family cc (hdPRFInput b (F.encode d pk) idxWord)
  ⟨(Cslib.BitString.binaryValue (raw.take tweakLen) : ZMod (F.order d)), raw.drop tweakLen⟩

/-- Real multi-child unhardened HD wallet ensemble using `F.sampleExp`, secret chain code
`cc ← BitString.sampleList n`, and `ckdPub` with `hdPRFTweak`. -/
@[expose] noncomputable def hdRealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let d := desc n
    let skNat ← F.sampleExp n d
    let cc ← BitString.sampleList n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    let xpub : ExtPubKey (F.Carrier d) (List Bool) := ⟨pk, cc⟩
    let children := List.ofFn fun i : Fin (ℓ n) =>
      let ch := ckdPub (F.generator d) (hdPRFTweak F (bound n) (tweakLen n) family d) xpub
        (List.ofFn (indices n i))
      HDChildWord.mk (F.encode d ch.pk) ch.chainCode
    return encHDMultiChildSample ⟨F.encode d pk, children⟩

/-- Ideal multi-child ensemble pairing the same parent public key with `ℓ n` independent uniform
group elements `u_i • g` and `ccLen n`-bit child chain codes. -/
@[expose] noncomputable def hdIdealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (ccLen ℓ : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n (desc n))).bind fun skNat =>
    let d := desc n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    (PMF.iid
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList (ccLen n)).map fun randCC =>
          HDChildWord.mk (F.encode d (u • F.generator d)) randCC) (ℓ n)).map fun children =>
      encHDMultiChildSample ⟨F.encode d pk, List.ofFn children⟩

private noncomputable def hdSampleParent (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (n : ℕ) : ProbComp HDParentState := do
  let skNat ← F.sampleExp n (desc n)
  let pkWord := F.smul (desc n, skNat, F.encode (desc n) (F.generator (desc n)))
  return ⟨n, pkWord⟩

private noncomputable def hdQueryChildren (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (st : HDParentState) :
    FunctionOracleComp Unit (List (List Bool)) :=
  (List.ofFn fun i : Fin (ℓ st.secParam) =>
    hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i))).mapM fun q =>
      List.take (tweakLen st.secParam + ccLen st.secParam) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)

private def hdBuildChildrenWord (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen : ℕ → ℕ) (st : HDParentState) (replies : List (List Bool)) : List Bool :=
  let d := desc st.secParam
  let genWord := F.encode d (F.generator d)
  let children := replies.map fun raw =>
    let deltaNat := Cslib.BitString.binaryValue (raw.take (tweakLen st.secParam))
    let deltaWord := F.smul (d, deltaNat, genWord)
    HDChildWord.mk (F.add (d, st.pkWord, deltaWord)) (raw.drop (tweakLen st.secParam))
  encHDMultiChildSample ⟨st.pkWord, children⟩

/-- Explicit PRF distinguisher bridging `hdRealChildren` and the uniform-table intermediate. -/
noncomputable def hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) :
    OracleDistinguisher := fun n _ => do
  let st ← ProbOracleComp.sample (hdSampleParent F desc n)
  let replies ← hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st
  ProbOracleComp.sample (A st.secParam (hdBuildChildrenWord F desc tweakLen st replies))

private theorem isPPTOn_hdSampleParent (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    IsPPTOn encUnary encHDParentState (hdSampleParent F desc) := by
  unfold hdSampleParent
  realize_ppt

private theorem computableInPolyTime_hdBuildChildrenWord
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (tweakLen : ℕ → ℕ)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : HDParentState × List (List Bool) =>
        hdBuildChildrenWord F desc tweakLen p.fst p.snd)
      (encProd encHDParentState (encList encBits)) encBits := by
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_add
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d)) F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.bitsBinaryValue
  have _ : ComputableInPolyTime encHDMultiChildSample encHDMultiChildSample encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  unfold hdBuildChildrenWord
  realize_ppt

private theorem isOraclePPTOn_hdQueryChildren
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary
        (encList encBits)) :
    IsOraclePPTOn (Operation := Unit) encHDParentState (encList encBits)
      (hdQueryChildren bound tweakLen ccLen idxLen ℓ indices) := by
  have hqList : ComputableInPolyTime
      (fun st : HDParentState => List.ofFn fun i : Fin (ℓ st.secParam) =>
        hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i)))
      encHDParentState (encList encBits) := by
    have hpad : ComputableInPolyTime
        (fun q : HDParentState × List Bool =>
          Cslib.BitString.padWord (bound q.fst.secParam) q.fst.pkWord)
        (encProd encHDParentState encBits) encBits :=
      ComputableInPolyTime.bitsPadWord (by realize_ppt) (by realize_ppt)
    have hstep : ComputableInPolyTime
        (fun q : HDParentState × List Bool =>
          hdPRFInput (bound q.fst.secParam) q.fst.pkWord q.snd)
        (encProd encHDParentState encBits) encBits := by
      unfold hdPRFInput
      realize_ppt
    simpa only [List.map_ofFn, Function.comp_def] using
      (show ComputableInPolyTime
          (fun st : HDParentState => List.ofFn fun i : Fin (ℓ st.secParam) =>
            List.ofFn (indices st.secParam i)) encHDParentState (encList encBits) by
        realize_ppt).mapWithInput hstep
  unfold hdQueryChildren
  exact IsOraclePPTOn.mapM_query_take () hqList (by realize_ppt)

/-- For every uniform strict PPT distinguisher `A`, `hdToPRFDistinguisher` is uniform strict
oracle PPT whenever `desc`, `bound`, `tweakLen`, `ccLen`, and the index schedule are deterministic
polynomial time. -/
theorem isOraclePPT_hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hA : IsPPT encBool A) :
    IsOraclePPT encBool (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) := by
  have hqc := isOraclePPTOn_hdQueryChildren bound tweakLen ccLen idxLen ℓ indices hbound htweak hcc
    hidx
  have hsp := isPPTOn_hdSampleParent F desc hdesc
  have hbw := computableInPolyTime_hdBuildChildrenWord F desc tweakLen hdesc htweak
  unfold hdToPRFDistinguisher
  realize_ppt

private noncomputable def hdToPRFPrefix (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) :
    ℕ → FunctionOracleComp Unit (ℕ × List Bool) := fun n => do
  let st ← ProbOracleComp.sample (hdSampleParent F desc n)
  let replies ← hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st
  return (st.secParam, hdBuildChildrenWord F desc tweakLen st replies)

private theorem isQueryBounded_hdQueryChildren (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (st : HDParentState) :
    (hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st).IsQueryBounded (ℓ st.secParam) := by
  have hmap := OracleComp.IsCostBounded.mapM (n := 1)
    (inputs := List.ofFn fun i : Fin (ℓ st.secParam) =>
      hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i)))
    (program := fun q => List.take (tweakLen st.secParam + ccLen st.secParam) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q))
    fun q _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  simpa only [hdQueryChildren, List.length_ofFn, mul_one] using hmap

/-- Every execution of `hdToPRFDistinguisher` makes at most `ℓ n` external PRF queries. -/
theorem isQueryBounded_hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher)
    (n : ℕ) (aux : List Bool) :
    (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n aux).IsQueryBounded
      (ℓ n) := by
  simp only [hdToPRFDistinguisher, hdSampleParent, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  simpa only [Nat.zero_add, Nat.add_zero] using
    (ProbOracleComp.IsQueryBounded.sample _).bind fun skNat =>
      (isQueryBounded_hdQueryChildren bound tweakLen ccLen idxLen ℓ indices
        ⟨n, F.smul (desc n, skNat, F.encode (desc n) (F.generator (desc n)))⟩).bind
        fun _ => ProbOracleComp.IsQueryBounded.sample _

/-- Factor `hdToPRFDistinguisher` through an `A`-independent `IsOraclePPTOn` prefix program
depending only on `n`. -/
theorem exists_hdToPRFPrefix_isOraclePPTOn (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))
      encUnary (encList encBits)) :
    ∃ prefixProg : ℕ → FunctionOracleComp Unit (ℕ × List Bool),
      IsOraclePPTOn (Operation := Unit) encUnary (encProd encUnary encBits) prefixProg ∧
        (∀ n (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s s' p,
          (p, s') ∈ (ProbOracleComp.runWith oracle (prefixProg n) s).support → p.1 = n) ∧
        (∀ (A : Crypto.Distinguisher) (n : ℕ) (aux : List Bool),
          hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n aux = do
            let p ← prefixProg n
            ProbOracleComp.sample (A p.1 p.2)) := by
  have hqc := isOraclePPTOn_hdQueryChildren bound tweakLen ccLen idxLen ℓ indices hbound htweak hcc
    hidx
  have hsp := isPPTOn_hdSampleParent F desc hdesc
  have hbw := computableInPolyTime_hdBuildChildrenWord F desc tweakLen hdesc htweak
  refine ⟨hdToPRFPrefix F desc bound tweakLen ccLen idxLen ℓ indices, ?_,
    fun n State oracle s s' p hp => ?_, fun A n _ => ?_⟩
  · unfold hdToPRFPrefix
    realize_ppt
  · supp_cases hp [hdToPRFPrefix, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure] with ⟨st, hst, replies, -, hmk⟩
    obtain ⟨a, ha, rfl⟩ := hst
    supp_cases ha [hdSampleParent] with ⟨skNat, -, rfl⟩
    exact congrArg Prod.fst hmk.1
  · simp [hdToPRFPrefix, hdToPRFDistinguisher, bind_assoc]

private theorem length_hdPRFInput {b idxLen : ℕ} {pkWord : List Bool}
    (hpklen : pkWord.length ≤ b) (idx : BitString idxLen) :
    (hdPRFInput b pkWord (List.ofFn idx)).length = (2 * b + 1) + idxLen := by
  simp [hdPRFInput, Cslib.BitString.length_padWord hpklen]

private theorem eval_prfRealGame_hdToPRF (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ key query, key.length = n →
      query.length = (2 * bound n + 1) + idxLen n →
      (family key query).length ≤ tweakLen n + ccLen n) :
    ProbComp.eval
        (prfRealGame (fun m => (2 * bound m + 1) + idxLen m) family
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n) =
      distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n) := by
  simp only [prfRealGame, hdToPRFDistinguisher, hdRealChildren, hdSampleParent, hdQueryChildren,
    hdBuildChildrenWord, distinguishingGame_eq_bind, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_mapM,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, List.mapM_pure,
    PMF.bind_bind, PMF.pure_bind]
  pmf_swap with skNat
  refine PMF.bind_congr_on_support _ _ _ fun cc hcc => ?_
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  have hpk : F.smul (d, skNat, F.encode d (F.generator d)) = F.encode d pk :=
    F.smul_encode d skNat (F.generator d)
  rw [hpk]
  simp only [prfOracle, List.map_ofFn, Function.comp_def]
  refine congrArg (fun l => ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk, l⟩)))
    (congrArg List.ofFn (funext fun i => ?_))
  have hqlen := length_hdPRFInput (hbound pk) (indices n i)
  have hrlen := hlen cc _ (BitString.length_of_mem_support_uniformList hcc) hqlen
  simp only [hqlen, List.take_of_length_le hrlen, ite_true, ckdPub, hdPRFTweak,
    F.smul_encode, F.add_encode]

private noncomputable def hdIdealOne (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : F.Carrier d)
    (tLen cLen : ℕ) : PMF HDChildWord :=
  (BitString.uniformList (tLen + cLen)).map fun raw =>
    let u := (Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d))
    HDChildWord.mk (F.encode d (pk + u • F.generator d)) (raw.drop tLen)

private noncomputable def hdIdealPRFChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen ccLen ℓ : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n (desc n))).bind fun skNat =>
    let d := desc n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    (PMF.iid (hdIdealOne F d pk (tweakLen n) (ccLen n)) (ℓ n)).map fun children =>
      encHDMultiChildSample ⟨F.encode d pk, List.ofFn children⟩

private def hdPRFQEmb {b idxLen k : ℕ} (pkWord : List Bool) (indices : Fin k ↪ BitString idxLen)
    (hpklen : pkWord.length ≤ b) : Fin k ↪ BitString ((2 * b + 1) + idxLen) where
  toFun i := BitString.ofList _ (hdPRFInput b pkWord (List.ofFn (indices i)))
  inj' i j hij := by
    dsimp only at hij
    have heq := congrArg List.ofFn hij
    rw [BitString.ofFn_ofList (length_hdPRFInput hpklen (indices i)),
      BitString.ofFn_ofList (length_hdPRFInput hpklen (indices j))] at heq
    have hinj := (hdPRFInput_inj hpklen hpklen heq).right
    exact indices.injective (by
      simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList idxLen) hinj)

private theorem eval_prfIdealGame_hdToPRF (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n) :
    ProbComp.eval
        (prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
          (fun m => tweakLen m + ccLen m)
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n) =
      distinguishingGame (hdIdealPRFChildren F desc tweakLen ccLen ℓ n) (A n) := by
  classical
  simp only [prfIdealGame, hdToPRFDistinguisher, hdIdealPRFChildren, hdSampleParent,
    hdQueryChildren, hdBuildChildrenWord, distinguishingGame_eq_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_mapM,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, List.mapM_pure,
    PMF.bind_bind, PMF.pure_bind, List.map_ofFn]
  pmf_swap with skNat
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  have hpk : F.smul (d, skNat, F.encode d (F.generator d)) = F.encode d pk :=
    F.smul_encode d skNat (F.generator d)
  rw [hpk]
  have hpklen : (F.encode d pk).length ≤ bound n := hbound pk
  let step : BitString (tweakLen n + ccLen n) → HDChildWord := fun b =>
    let raw := List.ofFn b
    let u := (Cslib.BitString.binaryValue (raw.take (tweakLen n)) : ZMod (F.order d))
    HDChildWord.mk (F.encode d (pk + u • F.generator d)) (raw.drop (tweakLen n))
  have hpull : (PMF.uniformOfFintype
        (BitString ((2 * bound n + 1) + idxLen n) → BitString (tweakLen n + ccLen n))).map
        ((fun vals i => step (vals i)) ∘ fun table i =>
          table (hdPRFQEmb (F.encode d pk) (indices n) hpklen i)) =
      PMF.iid (hdIdealOne F d pk (tweakLen n) (ccLen n)) (ℓ n) := by
    rw [← PMF.map_comp, PMF.uniformOfFintype_pi_map_comp_embedding,
      ← PMF.iid_uniformOfFintype, ← PMF.iid_map, hdIdealOne, BitString.uniformList, PMF.map_comp]
    rfl
  rw [PMF.bind_map, ← hpull, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun table =>
    congrArg (fun c => ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk, c⟩)))
      (congrArg List.ofFn (funext fun i => ?_)))
  simp only [step, Function.comp_def, hdPRFQEmb, randomFunctionOracle,
    length_hdPRFInput hpklen (indices n i), ite_true,
    List.take_of_length_le List.length_ofFn.le, F.smul_encode, F.add_encode]
  rfl

private theorem closeTo_hdIdealOne (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : F.Carrier d)
    (tLen cLen : ℕ) :
    CloseTo (hdIdealOne F d pk tLen cLen)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList cLen).map fun randCC =>
          HDChildWord.mk (F.encode d (u • F.generator d)) randCC)
      ((F.order d : ℝ≥0) / 2 ^ tLen : ℝ≥0∞) := by
  let k (x : F.Carrier d) : PMF HDChildWord :=
    (BitString.uniformList cLen).map fun randCC => HDChildWord.mk (F.encode d x) randCC
  have hleft : hdIdealOne F d pk tLen cLen =
      ((ProbComp.eval (ProbComp.sampleModNat tLen (F.order d))).map
          (Nat.cast : ℕ → ZMod (F.order d))).bind fun u => k (pk + u • F.generator d) := by
    dsimp only [hdIdealOne, PMF.map, Function.comp_def]
    rw [BitString.uniformList_bind_split tLen cLen (fun front back =>
      PMF.pure (HDChildWord.mk
        (F.encode d (pk + (Cslib.BitString.binaryValue front : ZMod (F.order d)) • F.generator d))
        back))]
    simp only [k, ProbComp.sampleModNat, ProbComp.sampleBinaryNat, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      ZMod.natCast_mod]
  have hright : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        k (pk + u • F.generator d)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u => k (u • F.generator d) := by
    simpa only [add_comm pk] using F.uniform_smul_generator_add d pk k
  rw [hleft, ← hright]
  simpa only [ENNReal.coe_natCast] using
    (Cslib.Probability.closeTo_uniform_sampleModNat tLen (F.order d)).symm.bind_left _

private theorem distinguishingGame_bind_iid_map {α : Type} (μ : PMF α)
    (step : α → PMF HDChildWord) (word : α → List Bool) (k : ℕ) (D : List Bool → ProbComp Bool) :
    distinguishingGame
        (μ.bind fun a => (PMF.iid (step a) k).map fun ch =>
          encHDMultiChildSample ⟨word a, List.ofFn ch⟩) D =
      μ.bind fun a => (PMF.iid (step a) k).bind fun ch =>
        ProbComp.eval (D (encHDMultiChildSample ⟨word a, List.ofFn ch⟩)) := by
  rw [distinguishingGame_eq_bind]
  exact (PMF.bind_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_map _ _ _))

private theorem advantage_hdIdealPRF_ideal_le (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen ccLen ℓ : ℕ → ℕ) (A : Crypto.Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (hdIdealPRFChildren F desc tweakLen ccLen ℓ n) (A n))
        (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
      (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n) := by
  rw [hdIdealPRFChildren, hdIdealChildren,
    distinguishingGame_bind_iid_map _ _ _ (ℓ n) (A n),
    distinguishingGame_bind_iid_map _ _ _ (ℓ n) (A n)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun skNat => ?_
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  have hcoe := Game.coe_advantage_bind_le_of_closeTo
    ((closeTo_hdIdealOne F d pk (tweakLen n) (ccLen n)).iid (ℓ n))
    (fun ch => ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk, List.ofFn ch⟩)))
  ennreal_to_nnreal using hcoe

/-- Concrete multi-child unhardened unlinkability bound: the distinguishing advantage of any
`A` between `hdRealChildren` and `hdIdealChildren` is at most `hdToPRFDistinguisher`'s PRF
advantage plus `ℓ n * (F.order (desc n) / 2 ^ tweakLen n)`. -/
theorem advantage_hdMultiChild_le (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ key query, key.length = n →
      query.length = (2 * bound n + 1) + idxLen n →
      (family key query).length ≤ tweakLen n + ccLen n) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame (fun m => (2 * bound m + 1) + idxLen m) family
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n))
        (ProbComp.eval (prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
          (fun m => tweakLen m + ccLen m)
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n)) +
      (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n) := by
  rw [← eval_prfRealGame_hdToPRF F desc bound tweakLen ccLen idxLen ℓ family indices A n
      hbound hlen]
  have h2 := advantage_hdIdealPRF_ideal_le F desc tweakLen ccLen ℓ A n
  rw [← eval_prfIdealGame_hdToPRF F desc bound tweakLen ccLen idxLen ℓ indices A n hbound] at h2
  game_trans _ using [le_rfl, h2]

/-- Multi-child unhardened unlinkability: when `family` is a `PseudorandomFunctionOver` and the
per-step modular rounding error `ℓ n * F.order (desc n) / 2 ^ tweakLen n` is negligible,
`hdRealChildren` and `hdIdealChildren` are computationally indistinguishable. -/
theorem hdRealChildren_indistinguishable (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_pt : ComputableInPolyTime bound encUnary encUnary)
    (htweak_pt : ComputableInPolyTime tweakLen encUnary encUnary)
    (hidx_pt : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hbound : ∀ n (x : F.Carrier (desc n)), (F.encode (desc n) x).length ≤ bound n)
    (hfamily : PseudorandomFunctionOver
      (fun m => (2 * bound m + 1) + idxLen m) (fun m => tweakLen m + ccLen m) family)
    (hneg : Negligible fun n => (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n)) :
    ComputationallyIndistinguishable
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
      (hdIdealChildren F desc ccLen ℓ) := by
  let inLen (m : ℕ) := (2 * bound m + 1) + idxLen m
  let q₀ (n : ℕ) : List Bool :=
    hdPRFInput (bound n) [] ((List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)).headD [])
  let ccLen' (n : ℕ) : ℕ := (family (List.replicate n false) (q₀ n)).length - tweakLen n
  have hq₀_pt : ComputableInPolyTime q₀ encUnary encBits := by
    have _ : ComputableInPolyTime
        (fun n => (List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)).headD [])
        encUnary encBits := (ComputableInPolyTime.headD []).comp hidx_pt
    have _ : ComputableInPolyTime (fun n => Cslib.BitString.padWord (bound n) [])
        encUnary encBits := ComputableInPolyTime.bitsPadWord hbound_pt (by realize_ppt)
    unfold q₀ hdPRFInput
    realize_ppt
  have hcc'_pt : ComputableInPolyTime ccLen' encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((prfOutLen_polyTime_of_query hfamily.polyTime hq₀_pt fun _ => rfl).prod htweak_pt)
  have hcc_eq (n : ℕ) (hpos : 0 < ℓ n) : ccLen' n = ccLen n := by
    have hqlen : (q₀ n).length = inLen n := by
      simpa only [q₀, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn, hpos,
        ↓reduceDIte, Option.getD_some] using
        length_hdPRFInput (Nat.zero_le (bound n)) (indices n ⟨0, hpos⟩)
    have hlen : (family (List.replicate n false) (q₀ n)).length = tweakLen n + ccLen n := by
      simpa only [List.length_replicate] using
        hfamily.length_eq (List.replicate n false) (q₀ n) (by simpa only [List.length_replicate])
    simp only [ccLen', hlen, Nat.add_sub_cancel_left]
  intro A hA
  let D := hdToPRFDistinguisher F desc bound tweakLen ccLen' idxLen ℓ indices A
  have _ := hfamily.secure D
    (isOraclePPT_hdToPRFDistinguisher F desc bound tweakLen ccLen' idxLen ℓ indices A
      hdesc hbound_pt htweak_pt hcc'_pt hidx_pt hA)
  have hle (n : ℕ) :
      Game.advantage
          (distinguishingGame
            (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n))
          (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
        Game.advantage (ProbComp.eval (prfRealGame inLen family D n))
          (ProbComp.eval (prfIdealGame inLen (fun m => tweakLen m + ccLen m) D n)) +
        (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n) := by
    by_cases hpos : 0 < ℓ n
    · have hboundN := advantage_hdMultiChild_le F desc bound tweakLen ccLen' idxLen ℓ family
        indices A n (hbound n) fun key query hkey hq => by
          subst hkey
          rw [hcc_eq _ hpos]
          exact (hfamily.length_eq key query hq).le
      have hprf : prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
            (fun m => tweakLen m + ccLen' m)
            (hdToPRFDistinguisher F desc bound tweakLen ccLen' idxLen ℓ indices A) n =
          prfIdealGame inLen (fun m => tweakLen m + ccLen m) D n :=
        congrArg (fun c => prfIdealGame inLen (fun _ => tweakLen n + c) D n) (hcc_eq n hpos)
      rw [hprf] at hboundN
      simpa only [hdIdealChildren, hcc_eq n hpos] using hboundN
    · have hzero : ℓ n = 0 := Nat.eq_zero_of_not_pos hpos
      have heq : hdRealChildren F desc bound tweakLen idxLen ℓ family indices n =
          hdIdealChildren F desc ccLen ℓ n := by
        simp only [hdRealChildren, hdIdealChildren, List.ofFn_eq_nil_iff.mpr hzero,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_const]
      rw [heq, Game.advantage_self]
      exact zero_le
  negligible using hle

end MultiChildPRF

end Cslib.Crypto.Protocols.HDWallet
