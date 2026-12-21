/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# InspiRING 2-KSK LWE-to-RLWE Ring Packing and Fixed-Query Pseudorandomness

Formalizes concrete and asymptotic pseudorandomness and fixed-query indistinguishability for the
InspiRING 2-KSK key bundle `(ksk5, kskNeg)` paired with `Q` scalar LWE queries `encryptLWEQueries`
over `Negacyclic (ZMod q) (2 ^ m)`, stacked on and re-exporting
`CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack`:

1. **Shared query extraction & concrete two-hop bound** (`extractLWEQueries`,
   `extractLWEQueries_uniform_eq`, `clientViewLaw`, `clientViewLaw_eq_map`,
   `keyBundle_and_queries_advantage_le`): extracts `Q` scalar LWE queries from a rank-1 `Q × 1`
   Module-LWE sample via `negacyclicRevInv` and constant-coefficient projection, tying
   `clientViewLaw` directly to `encryptLWEQueries` and separating evaluation-key decoupling from
   rank-1 `ModuleLWE.advantage`.
2. **Explicit key-decoupling assumption** (`AutomorphCircularSecure`, novel to this library):
   asserts that the 2-KSK key bundle `(ksk5, kskNeg)` encrypting `(τ_5(s), τ_{2d - 1}(s))` under
   `s` is computationally indistinguishable from an independent uniform key bundle in the presence
   of real rank-1 `Q × 1` Module-LWE samples `(A, A · s + e)` under the same secret `s`. Because
   the Module-LWE samples remain real in both worlds, `AutomorphCircularSecure` does not subsume
   `DecisionModuleLWEWith`.
3. **Asymptotic uniform strict-PPT reductions**
   (`seededClientView_indistinguishable_uniform_of_automorphCircularSecure`,
   `clientView_indistinguishable_hybrid_of_automorphCircularSecure`,
   `hybridView_indistinguishable_uniform_of_moduleLWEWith`,
   `keyBundle_and_queries_indistinguishable_of_automorphCircularSecure`,
   `fixedQueries_indistinguishable_of_automorphCircularSecure`): modular four-hop hybrid for
   arbitrary nonzero binary modulus families `q κ` (including odd moduli) using
   `ProbComp.sampleModNat` (statistical error `4 * ℓ * d / 2 ^ κ`) and rank-1
   `DecisionModuleLWEWith`. The hybrid is proved once, for *seeded* views whose query plaintexts
   are computed in polynomial time from a seed that a uniform strict-PPT sampler draws and that
   the distinguisher also sees; the fixed-query statements are its empty-seed case.

## Scope

Packing correctness in `CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack` proves
deterministic algebraic phase recovery and worst-case `ℓ_∞` noise bounds for offline CRS
`preprocessPack` and online `pack` given caller-supplied `IsKeyBundle` parameters (`1 ≤ m`, odd
`q`, `q ≤ 2 ^ (ℓ * b)`). Security here proves fixed-query pseudorandomness and two-message
fixed-query indistinguishability of `(kb, queries)` for preselected poly-time computable query
plaintext vectors chosen independently of the sampled key bundle under rank-1
`DecisionModuleLWEWith` and the novel key-decoupling assumption `AutomorphCircularSecure`. The
seeded statement extends this to plaintexts that are a polynomial-time function of an efficiently
sampled seed revealed to the distinguisher, so they may depend on keys of a surrounding protocol
but still not on the InspiRING secret or key bundle. It does not construct a full PIR protocol,
adaptive chosen-query PIR privacy, sampled-noise decryption failure bounds, or machine runtime
certificates; full PIR and FHE objectives are tracked in
[roadmap/cryptography.md](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.extractLWEQueries`: extracts `LWEQueries Q d q` from a rank-1
  `Q × 1` Module-LWE pair `(A, B)`.
* `Cslib.Crypto.RLWE.InspiRING.keyBundleLaw`, `Cslib.Crypto.RLWE.InspiRING.clientViewLaw`,
  `Cslib.Crypto.RLWE.InspiRING.uniformViewLaw`: key-bundle and joint `(kb, queries)` distributions
  built on `Cslib.Crypto.RLWE.InspiRING.encryptLWEQueries`.
* `Cslib.Crypto.RLWE.InspiRING.encodeKeyBundle`, `Cslib.Crypto.RLWE.InspiRING.encodeLWEQueries`,
  `Cslib.Crypto.RLWE.InspiRING.encodeClientView`, `Cslib.Crypto.RLWE.InspiRING.encodeBase`:
  injective framed word encodings.
* `Cslib.Crypto.RLWE.InspiRING.AutomorphCircularSecure`: explicit two-key RLWE automorphism
  key-decoupling assumption (novel to this library).
* `Cslib.Crypto.RLWE.InspiRING.sampleApproxKeyBundleWord`,
  `Cslib.Crypto.RLWE.InspiRING.sampleApproxClientViewWord`: `ProbComp.sampleModNat`-based word
  samplers approximating the encoded uniform key bundle and the encoded joint ideal view.
* `Cslib.Crypto.RLWE.InspiRING.seededClientViewEnsemble`,
  `Cslib.Crypto.RLWE.InspiRING.seededUniformViewEnsemble`: real and ideal encoded views paired
  with the seed word that determines the query plaintexts.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.extractLWEQueries_uniform_eq`,
  `Cslib.Crypto.RLWE.InspiRING.clientViewLaw_eq_map`: uniformity preservation and rank-1 Module-LWE
  pushforward identity.
* `Cslib.Crypto.RLWE.InspiRING.keyBundle_and_queries_advantage_le`: concrete two-hop
  pseudorandomness advantage bound.
* `Cslib.Crypto.RLWE.InspiRING.closeTo_exact_approxClientViewWord`,
  `Cslib.Crypto.RLWE.InspiRING.isPPTOn_sampleApproxClientViewWord`: the encoded ideal view
  `uniformViewLaw` is within `(4 * ℓ * d + Q * d + Q) / 2 ^ prec` of a uniform strict-PPT sampler,
  so reductions that pair it with other data can sample it themselves.
* `seededClientView_indistinguishable_uniform_of_automorphCircularSecure`: seeded pseudorandomness
  of the seed word together with `(kb, queries)` under `AutomorphCircularSecure` and rank-1
  `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.InspiRING.clientView_indistinguishable_hybrid_of_automorphCircularSecure`,
  `Cslib.Crypto.RLWE.InspiRING.hybridView_indistinguishable_uniform_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.InspiRING.keyBundle_and_queries_indistinguishable_of_automorphCircularSecure`,
  `Cslib.Crypto.RLWE.InspiRING.fixedQueries_indistinguishable_of_automorphCircularSecure`: modular
  asymptotic PPT reductions combining `AutomorphCircularSecure` with rank-1
  `DecisionModuleLWEWith`.

## References

Background references for InspiRING ring packing, LWE-to-RLWE conversion, and RLWE circular
security (primary PDFs were not locally inspected for internal theorem/section locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh, S. Halevi, M. Hamburg, and R. Ostrovsky, *Circular-Secure Encryption from Decision
  Diffie-Hellman*][BonehHaleviHamburgOstrovsky2008], CRYPTO 2008.
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Finite-Type Instances and Encodings for `KeyBundle` and `LWEQueries` -/

/-- View a `KeyBundle d q ℓ` as a `2 × ℓ × 2 × d` array of `ZMod q` coefficients. -/
@[expose] def keyBundleArray {d q ℓ : ℕ} (kb : KeyBundle d q ℓ) :
    Fin 2 → Fin ℓ → Fin 2 → Fin d → ZMod q :=
  fun k j c i =>
    let ct := if k.val = 0 then kb.ksk5.entries j else kb.kskNeg.entries j
    if c.val = 0 then ct.mask.coeffs i else ct.body.coeffs i

/-- Bijection between `KeyBundle d q ℓ` and `2 × ℓ × 2 × d` coefficient arrays over `ZMod q`. -/
@[expose] def keyBundleArrayEquiv (d q ℓ : ℕ) :
    KeyBundle d q ℓ ≃ (Fin 2 → Fin ℓ → Fin 2 → Fin d → ZMod q) where
  toFun := keyBundleArray
  invFun arr :=
    ⟨⟨fun j => ⟨Negacyclic.ofCoeffs (arr 0 j 0), Negacyclic.ofCoeffs (arr 0 j 1)⟩⟩,
     ⟨fun j => ⟨Negacyclic.ofCoeffs (arr 1 j 0), Negacyclic.ofCoeffs (arr 1 j 1)⟩⟩⟩
  left_inv kb := by
    rcases kb with ⟨⟨k5⟩, ⟨kn⟩⟩
    rfl
  right_inv arr := by
    funext k j c i
    fin_cases k <;> fin_cases c <;> rfl

instance {d q ℓ : ℕ} [NeZero q] : Fintype (KeyBundle d q ℓ) :=
  Fintype.ofEquiv _ (keyBundleArrayEquiv d q ℓ).symm

instance {d q ℓ : ℕ} : Nonempty (KeyBundle d q ℓ) :=
  ⟨⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩⟩

/-- Bijection between `LWEQueries Q d q` and mask/body pairs. -/
@[expose] def lweQueriesEquiv (Q d q : ℕ) :
    LWEQueries Q d q ≃ ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q)) where
  toFun qs := (qs.masks, qs.bodies)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {Q d q : ℕ} [NeZero q] : Fintype (LWEQueries Q d q) :=
  Fintype.ofEquiv _ (lweQueriesEquiv Q d q).symm

instance {Q d q : ℕ} : Nonempty (LWEQueries Q d q) :=
  ⟨⟨0, 0⟩⟩

/-! ### Query Extraction and Concrete Two-Hop Advantage Bounds -/

/-- Extract `Q` scalar LWE query ciphertexts from a rank-1 `Q × 1` Module-LWE pair `(A, B)` by
applying `negacyclicRevInv` to each mask polynomial `A r 0`, taking constant coefficient `B r 0`,
and shifting by query plaintext vector `msg : Fin Q → ZMod q`. -/
@[expose] def extractLWEQueries {d Q q : ℕ} (hd : d ≠ 0) (msg : Fin Q → ZMod q)
    (p : Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q)) :
    LWEQueries Q d q where
  masks r := negacyclicRevInv (p.1 r 0)
  bodies r := p.2 r ⟨0, Nat.pos_of_ne_zero hd⟩ + msg r

private def maskMatrixEquiv (Q d q : ℕ) :
    Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) ≃ (Fin Q → Fin d → ZMod q) where
  toFun A r := (negacyclicRevEquiv (ZMod q) d).symm (Negacyclic.ofCoeffs (A r 0))
  invFun a := Matrix.of fun r _ => (negacyclicRevEquiv (ZMod q) d (a r)).coeffs
  left_inv A := by
    ext r j i
    rw [Fin.eq_zero j]
    exact congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i)
      ((negacyclicRevEquiv (ZMod q) d).apply_symm_apply (Negacyclic.ofCoeffs (A r 0)))
  right_inv a := by
    funext r
    exact (negacyclicRevEquiv (ZMod q) d).left_inv (a r)

private theorem uniform_map_eval_zero_add {d Q q : ℕ} [NeZero q] (hd : d ≠ 0)
    (msg : Fin Q → ZMod q) :
    (PMF.uniformOfFintype (Fin Q → Fin d → ZMod q)).map
        (fun u r => u r ⟨0, Nat.pos_of_ne_zero hd⟩ + msg r) =
      PMF.uniformOfFintype (Fin Q → ZMod q) := by
  have heval :
      (PMF.uniformOfFintype (Fin Q → Fin d → ZMod q)).map
          (fun u r => u r ⟨0, Nat.pos_of_ne_zero hd⟩) =
        PMF.uniformOfFintype (Fin Q → ZMod q) := by
    calc (PMF.uniformOfFintype (Fin Q → Fin d → ZMod q)).map
            (fun u r => u r ⟨0, Nat.pos_of_ne_zero hd⟩)
        = (PMF.uniformOfFintype (Fin d → Fin Q → ZMod q)).map
            (fun f => f ⟨0, Nat.pos_of_ne_zero hd⟩) := by
              relabel_uniform (Equiv.piComm fun _ _ => ZMod q)
      _ = PMF.uniformOfFintype (Fin Q → ZMod q) :=
            PMF.uniformOfFintype_pi_map_eval (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d)
  have hshift :
      (PMF.uniformOfFintype (Fin Q → ZMod q)).map (Equiv.addRight msg) =
        PMF.uniformOfFintype (Fin Q → ZMod q) := by
    relabel_uniform (Equiv.addRight msg)
  rw [← hshift, ← heval, PMF.map_comp]
  rfl

/-- Pushing forward a uniform rank-1 `(A, B)` pair under `extractLWEQueries hd msg` produces the
exact uniform distribution on `LWEQueries Q d q`, independent of `msg`. -/
theorem extractLWEQueries_uniform_eq {d Q q : ℕ} [NeZero q] (hd : d ≠ 0) (msg : Fin Q → ZMod q) :
    (PMF.uniformOfFintype
        (Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q))).map
        (extractLWEQueries hd msg) =
      PMF.uniformOfFintype (LWEQueries Q d q) := by
  have hpair :
      (PMF.uniformOfFintype
          (Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q))).map
          (fun p => ((maskMatrixEquiv Q d q) p.1,
            fun r => p.2 r ⟨0, Nat.pos_of_ne_zero hd⟩ + msg r)) =
        PMF.uniformOfFintype ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q)) := by
    rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
    have hA : (PMF.uniformOfFintype (Matrix (Fin Q) (Fin 1) (Fin d → ZMod q))).map
        (maskMatrixEquiv Q d q) = PMF.uniformOfFintype (Fin Q → Fin d → ZMod q) := by
      relabel_uniform (maskMatrixEquiv Q d q)
    conv_rhs => rw [← hA, ← uniform_map_eval_zero_add (Q := Q) (q := q) hd msg]
    simp only [pmf_norm]
  have hlwe : (PMF.uniformOfFintype ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q))).map
      (lweQueriesEquiv Q d q).symm = PMF.uniformOfFintype (LWEQueries Q d q) := by
    relabel_uniform (lweQueriesEquiv Q d q).symm
  rw [← hlwe, ← hpair, PMF.map_comp]
  rfl

/-- Distribution of an InspiRING 2-KSK key bundle `(ksk5, kskNeg)` for secret `s`. -/
@[expose] noncomputable def keyBundleLaw {m q : ℕ} [NeZero q] (b ℓ : ℕ)
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (s : Negacyclic (ZMod q) (2 ^ m)) : PMF (KeyBundle (2 ^ m) q ℓ) := do
  let ksk5 ← kskLaw ℓ b kskErrorLaw s (galoisAutomorph 5 odd_five s)
  let kskNeg ← kskLaw ℓ b kskErrorLaw s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
  return ⟨ksk5, kskNeg⟩

/-- Real joint base distribution of `(kb(s), (A, A · s + e))` sharing secret `s`. -/
@[expose] noncomputable def realBaseLaw {m Q q : ℕ} [NeZero q] (b ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q)) :
    PMF (KeyBundle (2 ^ m) q ℓ ×
      (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q) × (Fin Q → Fin (2 ^ m) → ZMod q))) := do
  let s ← secretLaw
  let kb ← keyBundleLaw b ℓ kskErrorLaw (Negacyclic.ofCoeffs (s 0))
  let A ← PMF.uniformOfFintype (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q))
  let e ← queryErrorLaw
  return (kb, (A, ModuleLWE.sample A s e))

/-- Hybrid base distribution replacing `kb(s)` with an independent uniform key bundle while keeping
the rank-1 Module-LWE samples `(A, A · s + e)` real. -/
@[expose] noncomputable def hybridBaseLaw {m Q q : ℕ} [NeZero q] (ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q)) :
    PMF (KeyBundle (2 ^ m) q ℓ ×
      (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q) × (Fin Q → Fin (2 ^ m) → ZMod q))) := do
  let kb ← PMF.uniformOfFintype (KeyBundle (2 ^ m) q ℓ)
  let p ← ModuleLWE.sampleLaw secretLaw queryErrorLaw
  return (kb, p)

/-- Real client view: the 2-KSK key bundle `kb(s)` paired with `Q` scalar LWE queries generated by
`Pack.encryptLWEQueries` under the same secret `s`. -/
@[expose] noncomputable def clientViewLaw {m Q q : ℕ} [NeZero q] (b ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q))
    (msg : Fin Q → ZMod q) : PMF (KeyBundle (2 ^ m) q ℓ × LWEQueries Q (2 ^ m) q) := do
  let s ← secretLaw
  let sPoly := Negacyclic.ofCoeffs (s 0)
  let kb ← keyBundleLaw b ℓ kskErrorLaw sPoly
  let a ← PMF.uniformOfFintype (Fin Q → Fin (2 ^ m) → ZMod q)
  let e ← queryErrorLaw
  return (kb, encryptLWEQueries sPoly a (fun r => e r ⟨0, Nat.two_pow_pos m⟩) msg)

/-- Ideal uniform view: independent uniform 2-KSK key bundle and uniform `LWEQueries`. -/
@[expose] noncomputable def uniformViewLaw (m Q q ℓ : ℕ) [NeZero q] :
    PMF (KeyBundle (2 ^ m) q ℓ × LWEQueries Q (2 ^ m) q) :=
  PMF.uniformOfFintype _

private theorem sample_const_coeff_eq_dotProduct {d Q q : ℕ} (hd : d ≠ 0)
    (a : Fin Q → Fin d → ZMod q) (s : Fin 1 → Fin d → ZMod q) (e : Fin Q → Fin d → ZMod q)
    (r : Fin Q) :
    ModuleLWE.sample ((maskMatrixEquiv Q d q).symm a) s e r ⟨0, Nat.pos_of_ne_zero hd⟩ =
      a r ⬝ᵥ s 0 + e r ⟨0, Nat.pos_of_ne_zero hd⟩ := by
  have h1 : ModuleLWE.sample ((maskMatrixEquiv Q d q).symm a) s e r =
      negacyclicMul (negacyclicRev (a r)).coeffs (s 0) + e r := by
    simp [ModuleLWE.sample, moduleSISMap, maskMatrixEquiv, negacyclicRevEquiv]
  rw [h1, Pi.add_apply]
  congr 1
  exact coeffs_zero_negacyclicRev_mul hd (a r) (Negacyclic.ofCoeffs (s 0))

/-- Pushing forward `realBaseLaw` by `extractLWEQueries` yields `clientViewLaw` identically. -/
theorem clientViewLaw_eq_map {m Q q : ℕ} [NeZero q] (b ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q))
    (msg : Fin Q → ZMod q) :
    clientViewLaw b ℓ secretLaw kskErrorLaw queryErrorLaw msg =
      (realBaseLaw b ℓ secretLaw kskErrorLaw queryErrorLaw).map
        (Prod.map id (extractLWEQueries (Nat.two_pow_pos m).ne' msg)) := by
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  unfold clientViewLaw realBaseLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun kb => ?_))
  have hA :
      PMF.uniformOfFintype (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q)) =
        (PMF.uniformOfFintype (Fin Q → Fin (2 ^ m) → ZMod q)).map
          (maskMatrixEquiv Q (2 ^ m) q).symm :=
    (PMF.uniformOfFintype_map_equiv (maskMatrixEquiv Q (2 ^ m) q).symm).symm
  rw [hA, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun e => ?_))
  refine congrArg PMF.pure (Prod.ext rfl (LWEQueries.ext ?_ ?_))
  · exact ((maskMatrixEquiv Q (2 ^ m) q).apply_symm_apply a).symm
  · funext r
    simp only [encryptLWEQueries, Prod.map_apply, extractLWEQueries,
      sample_const_coeff_eq_dotProduct hd]

/-- Concrete two-hop advantage bound: for any distinguisher `D`, the distinguishing advantage
between `clientViewLaw` (2-KSK key bundle + encrypted LWE queries) and `uniformViewLaw` is bounded
by the sum of key-decoupling advantage (`realBaseLaw` vs `hybridBaseLaw`) and rank-1 `Q × 1`
`ModuleLWE.advantage`. -/
theorem keyBundle_and_queries_advantage_le {m Q q ℓ : ℕ} [NeZero q] (b : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q))
    (msg : Fin Q → ZMod q)
    (D : KeyBundle (2 ^ m) q ℓ × LWEQueries Q (2 ^ m) q → ProbComp Bool) :
    let hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
    Game.advantage
        ((clientViewLaw b ℓ secretLaw kskErrorLaw queryErrorLaw msg).bind fun v =>
          ProbComp.eval (D v))
        ((uniformViewLaw m Q q ℓ).bind fun v => ProbComp.eval (D v)) ≤
      Game.advantage
        ((realBaseLaw b ℓ secretLaw kskErrorLaw queryErrorLaw).bind fun x =>
          ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2)))
        ((hybridBaseLaw ℓ secretLaw queryErrorLaw).bind fun x =>
          ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2))) +
      ModuleLWE.advantage secretLaw queryErrorLaw (fun A b_vec => do
        let kb ← ProbComp.uniform (KeyBundle (2 ^ m) q ℓ)
        D (kb, extractLWEQueries hd msg (A, b_vec))) := by
  dsimp only
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have hreal :
      (clientViewLaw b ℓ secretLaw kskErrorLaw queryErrorLaw msg).bind
          (fun v => ProbComp.eval (D v)) =
        (realBaseLaw b ℓ secretLaw kskErrorLaw queryErrorLaw).bind fun x =>
          ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2)) := by
    rw [clientViewLaw_eq_map, PMF.bind_map]
    rfl
  have hhyb :
      (hybridBaseLaw ℓ secretLaw queryErrorLaw).bind
          (fun x => ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2))) =
        ModuleLWE.realGame secretLaw queryErrorLaw (fun A b_vec => do
          let kb ← ProbComp.uniform (KeyBundle (2 ^ m) q ℓ)
          D (kb, extractLWEQueries hd msg (A, b_vec))) := by
    unfold hybridBaseLaw ModuleLWE.sampleLaw ModuleLWE.realGame
    simp only [ModuleLWE.eval_realExperiment, pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  have hunif :
      (uniformViewLaw m Q q ℓ).bind (fun v => ProbComp.eval (D v)) =
        ModuleLWE.randomGame (fun A b_vec => do
          let kb ← ProbComp.uniform (KeyBundle (2 ^ m) q ℓ)
          D (kb, extractLWEQueries hd msg (A, b_vec))) := by
    rw [ModuleLWE.randomGame_eq, uniformViewLaw, ← PMF.uniformOfFintype_prod,
      ← extractLWEQueries_uniform_eq (Q := Q) (q := q) hd msg]
    simp only [pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  rw [hreal, hunif]
  have hmid :
      Game.advantage
          ((hybridBaseLaw ℓ secretLaw queryErrorLaw).bind fun x =>
            ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2)))
          (ModuleLWE.randomGame fun A b_vec => do
            let kb ← ProbComp.uniform (KeyBundle (2 ^ m) q ℓ)
            D (kb, extractLWEQueries hd msg (A, b_vec))) ≤
        ModuleLWE.advantage secretLaw queryErrorLaw (fun A b_vec => do
          let kb ← ProbComp.uniform (KeyBundle (2 ^ m) q ℓ)
          D (kb, extractLWEQueries hd msg (A, b_vec))) := by
    rw [hhyb]
    rfl
  game_trans ((hybridBaseLaw ℓ secretLaw queryErrorLaw).bind fun x =>
    ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2))) using [le_rfl, hmid]

/-! ### Asymptotic PPT Encodings and Explicit Key-Decoupling Assumption -/

/-- Canonical framed word encoding of `KeyBundle d q ℓ`. -/
@[expose] def encodeKeyBundle {d q ℓ : ℕ} (kb : KeyBundle d q ℓ) : List Bool :=
  encList (encList (encList (encList encNat)))
    (List.ofFn fun k : Fin 2 => List.ofFn fun j : Fin ℓ =>
      List.ofFn fun c : Fin 2 => List.ofFn fun i : Fin d => (keyBundleArray kb k j c i).val)

/-- `encodeKeyBundle` is injective for `[NeZero q]`. -/
theorem encodeKeyBundle_injective {d q ℓ : ℕ} [NeZero q] :
    Function.Injective (encodeKeyBundle (d := d) (q := q) (ℓ := ℓ)) := by
  intro kb₁ kb₂ h
  have h1 := List.ofFn_injective ((encList _).injective h)
  apply (keyBundleArrayEquiv d q ℓ).injective
  funext k j c i
  exact ZMod.val_injective q (congrFun (List.ofFn_injective (congrFun
    (List.ofFn_injective (congrFun (List.ofFn_injective (congrFun h1 k)) j)) c)) i)

/-- Canonical framed word encoding of `LWEQueries Q d q`. -/
@[expose] def encodeLWEQueries {Q d q : ℕ} (qs : LWEQueries Q d q) : List Bool :=
  encProd (encList (encList encNat)) (encList encNat)
    (List.ofFn fun r : Fin Q => List.ofFn fun j : Fin d => (qs.masks r j).val,
     List.ofFn fun r : Fin Q => (qs.bodies r).val)

/-- `encodeLWEQueries` is injective for `[NeZero q]`. -/
theorem encodeLWEQueries_injective {Q d q : ℕ} [NeZero q] :
    Function.Injective (encodeLWEQueries (Q := Q) (d := d) (q := q)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [encodeLWEQueries, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨ha, hb⟩ := h
  refine LWEQueries.ext (funext fun r => funext fun j => ?_) (funext fun r => ?_)
  · exact ZMod.val_injective q
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective ha) r)) j)
  · exact ZMod.val_injective q (congrFun (List.ofFn_injective hb) r)

/-- Canonical word encoding of the joint client view `(kb, qs)`. -/
@[expose] def encodeClientView {d Q q ℓ : ℕ}
    (v : KeyBundle d q ℓ × LWEQueries Q d q) : List Bool :=
  encProd encBits encBits (encodeKeyBundle v.1, encodeLWEQueries v.2)

/-- Canonical word encoding of a base pair `(kb, sample)` for the key-decoupling experiment. -/
@[expose] def encodeBase {d Q q ℓ : ℕ}
    (x : KeyBundle d q ℓ ×
      (Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q))) : List Bool :=
  encProd encBits encBits (encodeKeyBundle x.1, ModuleLWE.encodeSample x.2)

/-- Canonical residue list of a query plaintext vector `msg : Fin Q → ZMod q`. -/
@[expose] def msgCoeffs {Q q : ℕ} (msg : Fin Q → ZMod q) : List ℕ :=
  List.ofFn fun r : Fin Q => (msg r).val

/-- Real key-decoupling ensemble: encoded `(kb(s), (A, A · s + e))` sharing secret `s`. -/
@[expose] noncomputable def circularRealEnsemble (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))) (κ : ℕ) :
    PMF (List Bool) :=
  (realBaseLaw (b κ) (ℓ κ) (secret κ) (kskError κ) (queryError κ)).map encodeBase

/-- Hybrid key-decoupling ensemble: encoded `(kb_unif, (A, A · s + e))` with uniform `kb`. -/
@[expose] noncomputable def circularHybridEnsemble (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))) (κ : ℕ) :
    PMF (List Bool) :=
  (hybridBaseLaw (ℓ κ) (secret κ) (queryError κ)).map encodeBase

/-- Explicit two-key RLWE automorphism key-decoupling (circular-security) assumption for InspiRING.

This assumption is novel to this library. It asserts that the InspiRING 2-KSK key bundle
`(ksk5, kskNeg)` encrypting `(τ_5(s), τ_{2d - 1}(s))` under `s` is computationally
indistinguishable from an independent uniform key bundle in the presence of real rank-1 `Q × 1`
Module-LWE samples `(A, A · s + e)` under the same secret `s`. Neither `AutomorphCircularSecure`
nor `DecisionModuleLWEWith` is proved to imply the other (the Module-LWE samples remain real in
both worlds, so the two assumptions are kept distinct and combined in the hybrid reduction).
Analogous in role to `Encryption.CircularSecure` for single-key RLWE automorphism keys, it is
plausible under standard Ring-LWE circular-security assumptions for automorphism key-switching keys
when the parameter families grow with `κ` and the secret, KSK, and query error distributions are
appropriately chosen (and does not hold for fixed small parameters or zero-noise distributions). -/
@[expose] def AutomorphCircularSecure (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable
    (circularRealEnsemble m Q q b ℓ secret kskError queryError)
    (circularHybridEnsemble m Q q ℓ secret queryError)

/-- Encoded real client view ensemble `(kb(s), encrypted LWE queries for msg κ)`. -/
@[expose] noncomputable def clientViewEnsemble (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (clientViewLaw (b κ) (ℓ κ) (secret κ) (kskError κ) (queryError κ) (msg κ)).map encodeClientView

/-- Encoded hybrid view ensemble `(kb_unif, encrypted LWE queries extracted from real Module-LWE)`.
-/
@[expose] noncomputable def hybridViewEnsemble (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (hybridBaseLaw (ℓ κ) (secret κ) (queryError κ)).map fun x =>
    encodeClientView (x.1, extractLWEQueries (Nat.two_pow_pos (m κ)).ne' (msg κ) x.2)

/-- Encoded uniform view ensemble `(kb_unif, uniform LWE queries)`. -/
@[expose] noncomputable def uniformViewEnsemble (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) :=
  (uniformViewLaw (m κ) (Q κ) (q κ) (ℓ κ)).map encodeClientView

/-! ### Word-Level Extraction and Modular Four-Hop PPT Reductions -/

/-- Word-level extraction of `Q` scalar LWE query ciphertexts from an encoded rank-1 `Q × 1`
Module-LWE sample. -/
def extractLWEQueriesWord (Q d q : ℕ) (mCoeffs : List ℕ) (word : List Bool) :
    List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let aRows := (List.range Q).map fun r => mat.getD (r * d) []
  let bEntries := (List.range Q).map fun r =>
    (p.2.getD (r * d) 0 + mCoeffs.getD r 0) % q
  encProd (encList (encList encNat)) (encList encNat) (aRows, bEntries)

/-- `extractLWEQueriesWord` commutes with `ModuleLWE.encodeSample` and `encodeLWEQueries`. -/
theorem extractLWEQueriesWord_encodeSample {d Q q : ℕ} [NeZero q] (hd : d ≠ 0)
    (msg : Fin Q → ZMod q)
    (p : Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q)) :
    extractLWEQueriesWord Q d q (msgCoeffs msg) (ModuleLWE.encodeSample p) =
      encodeLWEQueries (extractLWEQueries hd msg p) := by
  rcases p with ⟨A, B⟩
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  unfold extractLWEQueriesWord ModuleLWE.encodeSample encodeLWEQueries ModuleSIS.encodeMatrix
    SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  refine congrArg (encProd (encList (encList encNat)) (encList encNat)) (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp) fun r hr _ => ?_
    have hrQ : r < Q := by simpa using hr
    have hidx : r * d < Q * d := Nat.mul_lt_mul_of_pos_right hrQ hpos
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjd : j < d := by simpa using hj
    simp only [List.getElem_ofFn]
    have hp : (⟨r * d, hidx⟩ : Fin (Q * d)) = finProdFinEquiv (⟨r, hrQ⟩, ⟨0, hpos⟩) := by
      ext
      simp [finProdFinEquiv, Nat.mul_comm]
    have hc : (⟨j, by omega⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨j, hjd⟩) := by
      ext
      simp [finProdFinEquiv]
    have hmat :
        expandModuleMatrix A ⟨r * d, hidx⟩ ⟨j, by omega⟩ =
          rotMatrix (A ⟨r, hrQ⟩ 0) ⟨0, hpos⟩ ⟨j, hjd⟩ := by
      rw [hp, hc, expandModuleMatrix_apply]
    change (expandModuleMatrix A ⟨r * d, hidx⟩ ⟨j, by omega⟩).val = _
    rw [hmat, rotMatrix_zero_eq_negacyclicRevInv hd]
    rfl
  · refine List.ext_getElem (by simp) fun r hr _ => ?_
    have hrQ : r < Q := by simpa using hr
    have hidx : r * d < Q * d := Nat.mul_lt_mul_of_pos_right hrQ hpos
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, msgCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, dite_eq_left hrQ,
      Option.getD_some]
    have hp : (⟨r * d, hidx⟩ : Fin (Q * d)) = finProdFinEquiv (⟨r, hrQ⟩, ⟨0, hpos⟩) := by
      ext
      simp [finProdFinEquiv, Nat.mul_comm]
    rw [hp, flattenPolyVec_apply]
    simpa only [extractLWEQueries, ZMod.val_natCast] using congrArg ZMod.val
      (show (((B ⟨r, hrQ⟩ ⟨0, hpos⟩).val + (msg ⟨r, hrQ⟩).val : ℕ) : ZMod q) =
          B ⟨r, hrQ⟩ ⟨0, hpos⟩ + msg ⟨r, hrQ⟩ by simp [Nat.cast_add])

/-- Polynomial-time computability of `extractLWEQueriesWord` over an arbitrary input encoding, from
polynomial-time schedules, plaintext coefficient lists, and sample words that may all depend on
the input (for example on a seed sampled by a reduction). -/
@[fun_prop]
theorem computableInPolyTime_extractLWEQueriesWord_comp {α : Type} {encIn : α ↪ List Bool}
    {Q d q : α → ℕ} {mCoeffs : α → List ℕ} {word : α → List Bool}
    (hQ : ComputableInPolyTime Q encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hmsg : ComputableInPolyTime mCoeffs encIn (encList encNat))
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime
      (fun a => extractLWEQueriesWord (Q a) (d a) (q a) (mCoeffs a) (word a)) encIn encBits := by
  have hdec1 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hdecMat := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have haRows : ComputableInPolyTime
      (fun a =>
        (List.range (Q a)).map fun r =>
          ((Decoder.list (Decoder.list Decoder.nat)).decode
            ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (word a)).1).getD
            (r * d a) [])
      encIn (encList (encList encNat)) := by
    polytime
  have hbEntries : ComputableInPolyTime
      (fun a =>
        (List.range (Q a)).map fun r =>
          (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (word a)).2.getD
            (r * d a) 0 + (mCoeffs a).getD r 0) % q a)
      encIn (encList encNat) := by
    polytime
  exact (haRows.prod hbEntries).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `extractLWEQueriesWord` from polynomial-time schedules and
plaintext coefficient lists. -/
theorem computableInPolyTime_extractLWEQueriesWord {Q d q : ℕ → ℕ}
    {mCoeffs : ℕ → List ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => extractLWEQueriesWord (Q p.1) (d p.1) (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  polytime

/-- Word-level extraction of `(kb, queries)` client view from an encoded `(kb, sample)` pair. -/
def extractClientViewWord (Q d q : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
  encProd encBits encBits (pair.1, extractLWEQueriesWord Q d q mCoeffs pair.2)

/-- Polynomial-time computability of `extractClientViewWord` over an arbitrary input encoding, from
polynomial-time schedules, plaintext coefficient lists, and base words that may all depend on the
input. -/
@[fun_prop]
theorem computableInPolyTime_extractClientViewWord_comp {α : Type} {encIn : α ↪ List Bool}
    {Q d q : α → ℕ} {mCoeffs : α → List ℕ} {word : α → List Bool}
    (hQ : ComputableInPolyTime Q encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hm : ComputableInPolyTime mCoeffs encIn (encList encNat))
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime
      (fun a => extractClientViewWord (Q a) (d a) (q a) (mCoeffs a) (word a)) encIn encBits := by
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hpair : ComputableInPolyTime
      (fun a => (Decoder.pair Decoder.bits Decoder.bits).decode (word a))
      encIn (encProd encBits encBits) := by polytime
  exact (hpair.fst'.prod
    (computableInPolyTime_extractLWEQueriesWord_comp hQ hd hq hm hpair.snd')).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `extractClientViewWord` from polynomial-time schedules and
plaintext coefficient lists. -/
theorem computableInPolyTime_extractClientViewWord {Q d q : ℕ → ℕ}
    {mCoeffs : ℕ → List ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => extractClientViewWord (Q p.1) (d p.1) (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  polytime

private theorem extractClientViewWord_encodeBase {m Q q ℓ : ℕ} [NeZero q]
    (msg : Fin Q → ZMod q) (kb : KeyBundle (2 ^ m) q ℓ)
    (p : Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q) × (Fin Q → Fin (2 ^ m) → ZMod q)) :
    extractClientViewWord Q (2 ^ m) q (msgCoeffs msg) (encodeBase (kb, p)) =
      encodeClientView (kb, extractLWEQueries (Nat.two_pow_pos m).ne' msg p) := by
  simp only [extractClientViewWord, encodeBase, encodeClientView, Decoder.decode_enc,
    extractLWEQueriesWord_encodeSample (Nat.two_pow_pos m).ne']

/-- Pushing `circularRealEnsemble` forward along `extractClientViewWord` yields
`clientViewEnsemble`. -/
theorem circularRealEnsemble_map_extractClientViewWord (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) (κ : ℕ) :
    (circularRealEnsemble m Q q b ℓ secret kskError queryError κ).map
        (extractClientViewWord (Q κ) (2 ^ m κ) (q κ) (msgCoeffs (msg κ))) =
      clientViewEnsemble m Q q b ℓ secret kskError queryError msg κ := by
  rw [clientViewEnsemble, clientViewLaw_eq_map, circularRealEnsemble, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun x => extractClientViewWord_encodeBase _ x.1 x.2)

/-- Pushing `circularHybridEnsemble` forward along `extractClientViewWord` yields
`hybridViewEnsemble`. -/
theorem circularHybridEnsemble_map_extractClientViewWord (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) (κ : ℕ) :
    (circularHybridEnsemble m Q q ℓ secret queryError κ).map
        (extractClientViewWord (Q κ) (2 ^ m κ) (q κ) (msgCoeffs (msg κ))) =
      hybridViewEnsemble m Q q ℓ secret queryError msg κ := by
  rw [hybridViewEnsemble, circularHybridEnsemble, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun x => extractClientViewWord_encodeBase _ x.1 x.2)

/-- Approximate uniform word-level sampler for `encodeKeyBundle` using `ProbComp.sampleModNat` at
precision `q.size + prec`. -/
noncomputable def sampleApproxKeyBundleWord (d ℓ q prec : ℕ) : ProbComp (List Bool) :=
  encList (encList (encList (encList encNat))) <$>
    OracleComp.replicate 2 (OracleComp.replicate ℓ
      (OracleComp.replicate 2 (OracleComp.replicate d (ProbComp.sampleModNat (q.size + prec) q))))

/-- Statistical closeness `4 * ℓ * d / 2 ^ prec` between the exact uniform encoded `KeyBundle`
and `sampleApproxKeyBundleWord`. -/
theorem closeTo_exact_approxKeyBundleWord (d ℓ q prec : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (KeyBundle d q ℓ)).map encodeKeyBundle)
      (ProbComp.eval (sampleApproxKeyBundleWord d ℓ q prec))
      ((((4 * ℓ * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  let enc4 := encList (encList (encList (encList encNat)))
  have hcoeff : CloseTo (PMF.uniformOfFintype (ZMod q))
      ((ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map (Nat.cast : ℕ → ZMod q))
      ((1 : ℝ≥0∞) / 2 ^ prec) :=
    (closeTo_uniform_sampleModNat (q.size + prec) q).mono <| by
      rw [pow_add, mul_comm (2 ^ q.size), ← ENNReal.mul_div_mul_right 1 (2 ^ prec)
        (show (2 : ℝ≥0∞) ^ q.size ≠ 0 by positivity) (by finiteness), one_mul]
      exact ENNReal.div_le_div_right (by exact_mod_cast (Nat.lt_size_self q).le) _
  have hpi := (((hcoeff.iid d).iid 2).iid ℓ).iid 2
  simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, Nat.cast_ofNat] at hpi
  have hlaw := congrArg (PMF.map enc4) (ProbComp.eval_replicateFin_map
    (ProbComp.eval_replicateFin_map (ProbComp.eval_replicateFin_map
      (ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val (q.size + prec) q) d)
        2) ℓ) 2)
  simp only [ProbComp.eval_replicateFin, ProbComp.eval_map, PMF.map_comp, Function.comp_def] at hlaw
  rw [sampleApproxKeyBundleWord, ProbComp.eval_map, hlaw,
    show (PMF.uniformOfFintype (KeyBundle d q ℓ)).map encodeKeyBundle =
      (PMF.uniformOfFintype (Fin 2 → Fin ℓ → Fin 2 → Fin d → ZMod q)).map (fun arr => enc4
        (List.ofFn fun k => List.ofFn fun j => List.ofFn fun c =>
          List.ofFn fun i => (arr k j c i).val)) by relabel_uniform (keyBundleArrayEquiv d q ℓ)]
  refine (hpi.map _).mono ?_
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  simp only [← mul_assoc, div_eq_mul_inv, mul_one]
  rw [show (2 : ℝ≥0∞) * ℓ * 2 * d = 4 * ℓ * d by ring]

/-- `sampleApproxKeyBundleWord` is uniformly strict PPT on polynomial-time parameter schedules. -/
theorem isPPTOn_sampleApproxKeyBundleWord {d ℓ q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxKeyBundleWord (d κ) (ℓ κ) (q κ) κ) := by
  unfold sampleApproxKeyBundleWord
  have hwidth : ComputableInPolyTime (fun κ => (q κ).size + κ) encUnary encUnary := by fun_prop
  have hbase : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat ((q κ).size + κ) (q κ)) :=
    isPPTOn_sampleModNat hwidth hq
  have hconst2 : ComputableInPolyTime (fun _ : ℕ => (2 : ℕ)) encUnary encUnary :=
    ComputableInPolyTime.const 2
  have hrep := (((hbase.replicate hd).replicate hconst2).replicate hℓ).replicate hconst2
  exact hrep.map ((ComputableInPolyTime.id'
    (encIn := encList (encList (encList (encList encNat))))).of_enc_eq fun _ => rfl)

/-- Approximate uniform word-level sampler for `encodeLWEQueries` using `ProbComp.sampleModNat` at
precision `q.size + prec`. -/
private noncomputable def sampleApproxLWEQueriesWord (Q d q prec : ℕ) : ProbComp (List Bool) := do
  let masks ← OracleComp.replicate Q
    (OracleComp.replicate d (ProbComp.sampleModNat (q.size + prec) q))
  let bodies ← OracleComp.replicate Q (ProbComp.sampleModNat (q.size + prec) q)
  return encProd (encList (encList encNat)) (encList encNat) (masks, bodies)

/-- Statistical closeness `(Q * d + Q) / 2 ^ prec` between the exact uniform encoded `LWEQueries`
and `sampleApproxLWEQueriesWord`. -/
private theorem closeTo_exact_approxLWEQueriesWord (Q d q prec : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (LWEQueries Q d q)).map encodeLWEQueries)
      (ProbComp.eval (sampleApproxLWEQueriesWord Q d q prec))
      ((((Q * d + Q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  let coeffLaw : PMF (ZMod q) :=
    (ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map (Nat.cast : ℕ → ZMod q)
  let encArr : (Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q) → List Bool := fun p =>
    encProd (encList (encList encNat)) (encList encNat)
      (List.ofFn fun r => List.ofFn fun j => (p.1 r j).val, List.ofFn fun r => (p.2 r).val)
  have hmask := ((closeTo_uniform_sampleModNat_residue q prec).iid d).iid Q
  have hbody := (closeTo_uniform_sampleModNat_residue q prec).iid Q
  simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] at hmask hbody
  have hrepMask := ProbComp.eval_replicateFin_map
    (ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val (q.size + prec) q) d) Q
  have hrepBody := ProbComp.eval_replicateFin_map
    (ProbComp.eval_sampleModNat_eq_map_val (q.size + prec) q) Q
  simp only [ProbComp.eval_replicateFin, ProbComp.eval_map] at hrepMask hrepBody
  have hUniform : (PMF.uniformOfFintype (LWEQueries Q d q)).map encodeLWEQueries =
      (PMF.uniformOfFintype ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q))).map encArr := by
    relabel_uniform (lweQueriesEquiv Q d q)
  have hSample : ProbComp.eval (sampleApproxLWEQueriesWord Q d q prec) =
      ((PMF.pi fun _ : Fin Q => PMF.pi fun _ : Fin d => coeffLaw).bind fun a =>
        (PMF.pi fun _ : Fin Q => coeffLaw).map fun b => (a, b)).map encArr := by
    unfold sampleApproxLWEQueriesWord
    simp only [pmf_norm, PMF.map, hrepMask, hrepBody, coeffLaw, encArr]
  rw [hUniform, hSample, ← PMF.uniformOfFintype_prod]
  refine ((hmask.bind fun _ _ => hbody.map _).map encArr).mono ?_
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  simp only [div_eq_mul_inv, one_mul]
  ring_nf
  rfl

/-- `sampleApproxLWEQueriesWord` is uniformly strict PPT on polynomial-time parameter schedules. -/
private theorem isPPTOn_sampleApproxLWEQueriesWord {Q d q : ℕ → ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxLWEQueriesWord (Q κ) (d κ) (q κ) κ) := by
  have hwidth : ComputableInPolyTime (fun κ => (q κ).size + κ) encUnary encUnary := by fun_prop
  have hbase : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat ((q κ).size + κ) (q κ)) :=
    isPPTOn_sampleModNat hwidth hq
  realize_ppt [sampleApproxLWEQueriesWord]

/-- Approximate uniform word-level sampler for `encodeClientView`: an approximately uniform encoded
2-KSK key bundle paired with approximately uniform encoded LWE queries. -/
noncomputable def sampleApproxClientViewWord (d Q ℓ q prec : ℕ) : ProbComp (List Bool) := do
  let kbW ← sampleApproxKeyBundleWord d ℓ q prec
  let qsW ← sampleApproxLWEQueriesWord Q d q prec
  return encProd encBits encBits (kbW, qsW)

/-- Statistical closeness `(4 * ℓ * 2 ^ m + (Q * 2 ^ m + Q)) / 2 ^ prec` between the encoded ideal
uniform view `uniformViewLaw` and `sampleApproxClientViewWord`. -/
theorem closeTo_exact_approxClientViewWord (m Q q ℓ prec : ℕ) [NeZero q] :
    CloseTo
      ((uniformViewLaw m Q q ℓ).map encodeClientView)
      (ProbComp.eval (sampleApproxClientViewWord (2 ^ m) Q ℓ q prec))
      ((((4 * ℓ * 2 ^ m + (Q * 2 ^ m + Q) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  have hExact : (uniformViewLaw m Q q ℓ).map encodeClientView =
      ((PMF.uniformOfFintype (KeyBundle (2 ^ m) q ℓ)).map encodeKeyBundle).bind fun kbW =>
        ((PMF.uniformOfFintype (LWEQueries Q (2 ^ m) q)).map encodeLWEQueries).map fun qsW =>
          encProd encBits encBits (kbW, qsW) := by
    rw [uniformViewLaw, ← PMF.uniformOfFintype_prod]
    simp only [encodeClientView, pmf_norm, PMF.map]
  have hApprox : ProbComp.eval (sampleApproxClientViewWord (2 ^ m) Q ℓ q prec) =
      (ProbComp.eval (sampleApproxKeyBundleWord (2 ^ m) ℓ q prec)).bind fun kbW =>
        (ProbComp.eval (sampleApproxLWEQueriesWord Q (2 ^ m) q prec)).map fun qsW =>
          encProd encBits encBits (kbW, qsW) := by
    simp only [sampleApproxClientViewWord, pmf_norm, PMF.map]
  rw [hExact, hApprox]
  refine ((closeTo_exact_approxKeyBundleWord (2 ^ m) ℓ q prec).bind fun kbW _ =>
    (closeTo_exact_approxLWEQueriesWord Q (2 ^ m) q prec).map _).mono ?_
  rw [← ENNReal.coe_add, ← add_div]
  push_cast
  rfl

/-- `sampleApproxClientViewWord` is uniformly strict PPT on polynomial-time parameter schedules. -/
theorem isPPTOn_sampleApproxClientViewWord {d Q ℓ q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPTOn encUnary encBits
      (fun κ => sampleApproxClientViewWord (d κ) (Q κ) (ℓ κ) (q κ) κ) := by
  have hkb := isPPTOn_sampleApproxKeyBundleWord hd hℓ hq
  have hqs := isPPTOn_sampleApproxLWEQueriesWord hQ hd hq
  realize_ppt [sampleApproxClientViewWord]

/-! ### Seeded Views: Plaintexts Determined by an Efficiently Sampled Seed -/

/-- Seeded real view: a seed word drawn by `src κ`, paired with the encoded client view
`clientViewLaw` of the seed-dependent query plaintext vector `msg κ seed`. The seed is part of the
view, so it may carry any side information correlated with the plaintexts (for example a key that
a protocol samples and that determines them). -/
@[expose] noncomputable def seededClientViewEnsemble (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (src : ℕ → ProbComp (List Bool))
    (msg : (κ : ℕ) → List Bool → Fin (Q κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (src κ)).bind fun seed =>
    (clientViewLaw (b κ) (ℓ κ) (secret κ) (kskError κ) (queryError κ) (msg κ seed)).map fun v =>
      encProd encBits encBits (seed, encodeClientView v)

/-- Seeded ideal view: a seed word drawn by `src κ`, paired with an independent encoded uniform
view `uniformViewLaw`. -/
@[expose] noncomputable def seededUniformViewEnsemble (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (src : ℕ → ProbComp (List Bool)) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (src κ)).bind fun seed =>
    (uniformViewLaw (m κ) (Q κ) (q κ) (ℓ κ)).map fun v =>
      encProd encBits encBits (seed, encodeClientView v)

/-- Seeded hybrid view: the seed word paired with an independent uniform key bundle and the real
LWE queries extracted for the seed-dependent plaintext vector. -/
private noncomputable def seededHybridViewEnsemble (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (src : ℕ → ProbComp (List Bool))
    (msg : (κ : ℕ) → List Bool → Fin (Q κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (src κ)).bind fun seed =>
    (hybridBaseLaw (ℓ κ) (secret κ) (queryError κ)).map fun x =>
      encProd encBits encBits
        (seed, encodeClientView
          (x.1, extractLWEQueries (Nat.two_pow_pos (m κ)).ne' (msg κ seed) x.2))

/-- Key-decoupling hop for seeded views: the reduction draws the seed itself and extracts the
client view of the seed-dependent plaintexts from the key-decoupling challenge. -/
private theorem seededClientView_indistinguishable_hybrid
    (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (src : ℕ → ProbComp (List Bool))
    (msg : (κ : ℕ) → List Bool → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hsrc : IsPPTOn encUnary encBits src)
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => msgCoeffs (msg p.1 p.2))
      (encProd encUnary encBits) (encList encNat))
    (hcirc : AutomorphCircularSecure m Q q b ℓ secret kskError queryError) :
    ComputationallyIndistinguishable
      (seededClientViewEnsemble m Q q b ℓ secret kskError queryError src msg)
      (seededHybridViewEnsemble m Q q ℓ secret queryError src msg) := by
  let proc : ℕ → List Bool → ProbComp (List Bool) := fun κ baseW => do
    let seed ← src κ
    return encProd encBits encBits
      (seed, extractClientViewWord (Q κ) (2 ^ m κ) (q κ) (msgCoeffs (msg κ seed)) baseW)
  have hproc : IsPPT encBits proc := by
    realize_ppt [proc]
  have hbind := hcirc.bind hproc
  have hL : (fun κ => (circularRealEnsemble m Q q b ℓ secret kskError queryError κ).bind
        fun baseW => ProbComp.eval (proc κ baseW)) =
      seededClientViewEnsemble m Q q b ℓ secret kskError queryError src msg := by
    funext κ
    simp only [proc, circularRealEnsemble, seededClientViewEnsemble, clientViewLaw_eq_map,
      pmf_norm, PMF.map, Prod.map, id_eq]
    pmf_swap
    rename_i seed x
    rw [← extractClientViewWord_encodeBase _ x.1 x.2]
  have hR : (fun κ => (circularHybridEnsemble m Q q ℓ secret queryError κ).bind
        fun baseW => ProbComp.eval (proc κ baseW)) =
      seededHybridViewEnsemble m Q q ℓ secret queryError src msg := by
    funext κ
    simp only [proc, circularHybridEnsemble, seededHybridViewEnsemble, pmf_norm, PMF.map]
    pmf_swap
    rename_i seed x
    rw [← extractClientViewWord_encodeBase _ x.1 x.2]
  rwa [hL, hR] at hbind

/-- Module-LWE hop for seeded views: the reduction draws the seed and an approximately uniform
key bundle itself (statistical closeness `4 * ℓ * d / 2 ^ κ`) and extracts the LWE queries of the
seed-dependent plaintexts from the rank-1 Module-LWE challenge. -/
private theorem seededHybridView_indistinguishable_uniform
    (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (src : ℕ → ProbComp (List Bool))
    (msg : (κ : ℕ) → List Bool → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hsrc : IsPPTOn encUnary encBits src)
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => msgCoeffs (msg p.1 p.2))
      (encProd encUnary encBits) (encList encNat))
    (hlwe : DecisionModuleLWEWith Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError) :
    ComputationallyIndistinguishable
      (seededHybridViewEnsemble m Q q ℓ secret queryError src msg)
      (seededUniformViewEnsemble m Q q ℓ src) := by
  let mkView (kbL sL : ℕ → PMF (List Bool)) (κ : ℕ) :=
    (kbL κ).bind fun kbW => (sL κ).bind fun sw => (ProbComp.eval (src κ)).map fun seed =>
      encProd encBits encBits
        (seed, encProd encBits encBits
          (kbW, extractLWEQueriesWord (Q κ) (2 ^ m κ) (q κ) (msgCoeffs (msg κ seed)) sw))
  let exactKB κ := (PMF.uniformOfFintype (KeyBundle (2 ^ m κ) (q κ) (ℓ κ))).map encodeKeyBundle
  let approxKB κ := ProbComp.eval (sampleApproxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ)
  let realS := ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError
  let unifS := ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q
  have hG1 : seededHybridViewEnsemble m Q q ℓ secret queryError src msg = mkView exactKB realS :=
    funext fun κ => by
      simp only [seededHybridViewEnsemble, hybridBaseLaw, mkView, exactKB, realS,
        ModuleLWE.realEnsemble, encodeClientView, pmf_norm, PMF.map,
        extractLWEQueriesWord_encodeSample (Nat.two_pow_pos (m κ)).ne']
      pmf_swap
  have hG2 : seededUniformViewEnsemble m Q q ℓ src = mkView exactKB unifS :=
    funext fun κ => by
      rw [seededUniformViewEnsemble]
      simp only [mkView, exactKB, unifS, ModuleLWE.uniformEnsemble, uniformViewLaw,
        ← PMF.uniformOfFintype_prod, encodeClientView, pmf_norm, PMF.map,
        extractLWEQueriesWord_encodeSample (Nat.two_pow_pos (m κ)).ne']
      pmf_swap
      rename_i kb seed
      have hqs := congrArg (PMF.map fun qs => encProd encBits encBits
        (seed, encProd encBits encBits (encodeKeyBundle kb, encodeLWEQueries qs)))
        (extractLWEQueries_uniform_eq (Q := Q κ) (q := q κ) (Nat.two_pow_pos (m κ)).ne'
          (msg κ seed))
      rw [← PMF.uniformOfFintype_prod] at hqs
      simpa only [pmf_norm, PMF.map] using hqs.symm
  have hKB : StatisticallyIndistinguishable exactKB approxKB :=
    ⟨_, by negligible, fun κ => closeTo_exact_approxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ⟩
  let proc : ℕ → List Bool → ProbComp (List Bool) := fun κ sampleW => do
    let kbW ← sampleApproxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ
    let seed ← src κ
    return encProd encBits encBits
      (seed, encProd encBits encBits
        (kbW, extractLWEQueriesWord (Q κ) (2 ^ m κ) (q κ) (msgCoeffs (msg κ seed)) sampleW))
  have hkb := isPPTOn_sampleApproxKeyBundleWord hd hℓ hq
  have hproc : IsPPT encBits proc := by
    realize_ppt [proc]
  have hmap_eq (S : ℕ → PMF (List Bool)) :
      (fun κ => (S κ).bind fun sw => ProbComp.eval (proc κ sw)) = mkView approxKB S :=
    funext fun κ => by
      simp only [proc, mkView, approxKB, pmf_norm, PMF.map]
      pmf_swap
  have hHop := hlwe.encoded.bind hproc
  rw [hmap_eq realS, hmap_eq unifS] at hHop
  rw [hG1, hG2]
  exact ((hKB.bind _).computationallyIndistinguishable.trans hHop).trans
    (hKB.symm.bind _).computationallyIndistinguishable

/-- Seeded pseudorandomness step for InspiRING `(kb, queries)`: under the novel key-decoupling
assumption `AutomorphCircularSecure` and rank-1 `DecisionModuleLWEWith`, for any uniform strict-PPT
seed sampler `src` and any plaintext map `msg` whose coefficient list is polynomial-time
computable from the seed, `seededClientViewEnsemble` (the seed with the client view of
`msg κ seed`) is `ComputationallyIndistinguishable` from `seededUniformViewEnsemble` (the seed with
an independent uniform view). The plaintexts may therefore depend on a key that the surrounding
protocol samples, and the distinguisher may see that key; the fixed-query statements below are the
special case of an empty seed. -/
theorem seededClientView_indistinguishable_uniform_of_automorphCircularSecure
    (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (src : ℕ → ProbComp (List Bool))
    (msg : (κ : ℕ) → List Bool → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hsrc : IsPPTOn encUnary encBits src)
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => msgCoeffs (msg p.1 p.2))
      (encProd encUnary encBits) (encList encNat))
    (hcirc : AutomorphCircularSecure m Q q b ℓ secret kskError queryError)
    (hlwe : DecisionModuleLWEWith Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError) :
    ComputationallyIndistinguishable
      (seededClientViewEnsemble m Q q b ℓ secret kskError queryError src msg)
      (seededUniformViewEnsemble m Q q ℓ src) :=
  (seededClientView_indistinguishable_hybrid m Q q b ℓ secret kskError queryError src msg
      hd hQ hq hsrc hmsg hcirc).trans
    (seededHybridView_indistinguishable_uniform m Q q ℓ secret queryError src msg
      hd hQ hℓ hq hsrc hmsg hlwe)

/-! ### Fixed-Query Statements as the Empty-Seed Case -/

/-- Drop the seed component of a seeded view word. -/
private def dropSeedWord (word : List Bool) : List Bool :=
  ((Decoder.pair Decoder.bits Decoder.bits).decode word).2

/-- `dropSeedWord` is polynomial-time computable. -/
private theorem computableInPolyTime_dropSeedWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => dropSeedWord p.2)
      (encProd encUnary encBits) encBits := by
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  unfold dropSeedWord
  polytime

/-- Dropping the empty seed from `seededClientViewEnsemble` recovers `clientViewEnsemble`. -/
private theorem seededClientViewEnsemble_pure_map_dropSeedWord
    (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) :
    (fun κ => (seededClientViewEnsemble m Q q b ℓ secret kskError queryError
        (fun _ => pure []) (fun κ _ => msg κ) κ).map dropSeedWord) =
      clientViewEnsemble m Q q b ℓ secret kskError queryError msg := by
  funext κ
  simp only [seededClientViewEnsemble, clientViewEnsemble, dropSeedWord, ProbComp.eval_pure,
    PMF.pure_bind, PMF.map_comp, Function.comp_def, Decoder.decode_enc]

/-- Dropping the empty seed from `seededHybridViewEnsemble` recovers `hybridViewEnsemble`. -/
private theorem seededHybridViewEnsemble_pure_map_dropSeedWord
    (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) :
    (fun κ => (seededHybridViewEnsemble m Q q ℓ secret queryError
        (fun _ => pure []) (fun κ _ => msg κ) κ).map dropSeedWord) =
      hybridViewEnsemble m Q q ℓ secret queryError msg := by
  funext κ
  simp only [seededHybridViewEnsemble, hybridViewEnsemble, dropSeedWord, ProbComp.eval_pure,
    PMF.pure_bind, PMF.map_comp, Function.comp_def, Decoder.decode_enc]

/-- Dropping the empty seed from `seededUniformViewEnsemble` recovers `uniformViewEnsemble`. -/
private theorem seededUniformViewEnsemble_pure_map_dropSeedWord
    (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    (fun κ => (seededUniformViewEnsemble m Q q ℓ (fun _ => pure []) κ).map dropSeedWord) =
      uniformViewEnsemble m Q q ℓ := by
  funext κ
  simp only [seededUniformViewEnsemble, uniformViewEnsemble, dropSeedWord, ProbComp.eval_pure,
    PMF.pure_bind, PMF.map_comp, Function.comp_def, Decoder.decode_enc]

/-- Key-decoupling step for InspiRING: under `AutomorphCircularSecure`, `clientViewEnsemble` is
`ComputationallyIndistinguishable` from `hybridViewEnsemble` (independent uniform key bundle paired
with real extracted LWE queries). -/
theorem clientView_indistinguishable_hybrid_of_automorphCircularSecure
    (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat))
    (hcirc : AutomorphCircularSecure m Q q b ℓ secret kskError queryError) :
    ComputationallyIndistinguishable
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg)
      (hybridViewEnsemble m Q q ℓ secret queryError msg) := by
  have h := (seededClientView_indistinguishable_hybrid m Q q b ℓ secret kskError queryError
    (fun _ => pure []) (fun κ _ => msg κ) hd hQ hq (by realize_ppt) (hmsg.comp (.fst _ _))
    hcirc).map (f := fun _ => dropSeedWord) computableInPolyTime_dropSeedWord
  rwa [seededClientViewEnsemble_pure_map_dropSeedWord,
    seededHybridViewEnsemble_pure_map_dropSeedWord] at h

/-- Under standard rank-1 `DecisionModuleLWEWith`, `hybridViewEnsemble` (an independent uniform
2-KSK key bundle paired with real extracted LWE queries for a preselected poly-time computable
vector `msg`) is `ComputationallyIndistinguishable` from `uniformViewEnsemble` for arbitrary nonzero
binary modulus families `q κ` (including odd moduli, via `ProbComp.sampleModNat` with statistical
closeness `4 * ℓ * d / 2 ^ κ`). -/
theorem hybridView_indistinguishable_uniform_of_moduleLWEWith
    (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError) :
    ComputationallyIndistinguishable
      (hybridViewEnsemble m Q q ℓ secret queryError msg)
      (uniformViewEnsemble m Q q ℓ) := by
  have h := (seededHybridView_indistinguishable_uniform m Q q ℓ secret queryError
    (fun _ => pure []) (fun κ _ => msg κ) hd hQ hℓ hq (by realize_ppt) (hmsg.comp (.fst _ _))
    hlwe).map (f := fun _ => dropSeedWord) computableInPolyTime_dropSeedWord
  rwa [seededHybridViewEnsemble_pure_map_dropSeedWord,
    seededUniformViewEnsemble_pure_map_dropSeedWord] at h

/-- Fixed-query pseudorandomness step for InspiRING `(kb, queries)`: under the novel key-decoupling
assumption `AutomorphCircularSecure` and rank-1 `DecisionModuleLWEWith`, `clientViewEnsemble` for
a preselected poly-time computable query plaintext vector `msg` is
`ComputationallyIndistinguishable` from `uniformViewEnsemble`. -/
theorem keyBundle_and_queries_indistinguishable_of_automorphCircularSecure
    (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat))
    (hcirc : AutomorphCircularSecure m Q q b ℓ secret kskError queryError)
    (hlwe : DecisionModuleLWEWith Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError) :
    ComputationallyIndistinguishable
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg)
      (uniformViewEnsemble m Q q ℓ) :=
  (clientView_indistinguishable_hybrid_of_automorphCircularSecure m Q q b ℓ secret kskError
      queryError msg hd hQ hq hmsg hcirc).trans
    (hybridView_indistinguishable_uniform_of_moduleLWEWith m Q q ℓ secret queryError msg
      hd hQ hℓ hq hmsg hlwe)

/-- Fixed-query indistinguishability step for InspiRING: under `AutomorphCircularSecure` and rank-1
`DecisionModuleLWEWith`, any two preselected poly-time computable query plaintext vectors
`msg₀, msg₁` (independent of the sampled key bundle) induce `ComputationallyIndistinguishable`
`(kb, queries)` views. -/
theorem fixedQueries_indistinguishable_of_automorphCircularSecure
    (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg₀ msg₁ : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg₀ : ComputableInPolyTime (fun κ => msgCoeffs (msg₀ κ)) encUnary (encList encNat))
    (hmsg₁ : ComputableInPolyTime (fun κ => msgCoeffs (msg₁ κ)) encUnary (encList encNat))
    (hcirc : AutomorphCircularSecure m Q q b ℓ secret kskError queryError)
    (hlwe : DecisionModuleLWEWith Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError) :
    ComputationallyIndistinguishable
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg₀)
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg₁) :=
  (keyBundle_and_queries_indistinguishable_of_automorphCircularSecure m Q q b ℓ secret kskError
      queryError msg₀ hd hQ hℓ hq hmsg₀ hcirc hlwe).trans
    (keyBundle_and_queries_indistinguishable_of_automorphCircularSecure m Q q b ℓ secret kskError
      queryError msg₁ hd hQ hℓ hq hmsg₁ hcirc hlwe).symm

end

end Cslib.Crypto.RLWE.InspiRING
