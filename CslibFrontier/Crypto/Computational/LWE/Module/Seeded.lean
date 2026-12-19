/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Module
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Module-LWE with a retained public seed

`ModuleLWE.seededSampleLaw` retains the public seed used to expand the module matrix, and draws the
secret and error independently from their supplied laws. Its ideal comparison is the existing
product of the seed law with an independent uniform target. A distinguisher, including the
measurement law of a quantum circuit, consumes either distribution through ordinary `PMF.bind`;
there is no parallel hardness predicate or second continuation framework.

The retained seed may include additional public randomness. For example, pairing a matrix seed with
an independent uniform extra row and expanding to that row followed by a square seeded matrix (or
its transpose) yields the augmented Hashed Module-LWE distribution of
[Almeida et al.][AlmeidaEtAl2024], §4.1, Figure 2 (pp. 8–9). The checked clients reuse the existing
ML-KEM centered-binomial samplers (`Cslib.Crypto.MLKEM.sampleVecCBD`) with separate secret and
error widths so that ML-KEM-512's parameters ([NIST, §8, Table 2][NISTFIPS203]) are expressible,
and pair `seededSampleLaw` with a growing-width native quantum distinguisher via `PMF.bind`.

This module supplies distributional infrastructure only: it does not implement SHAKE expansion,
byte codecs, NTT correspondence, PRF switches, hardness assumptions, or quantum security
reductions.

## Main definitions

* `Cslib.Crypto.ModuleLWE.seededSampleLaw`: joint law of a retained public seed and its noisy
  Module-LWE target.

## Main results

* `Cslib.Crypto.ModuleLWE.seededSampleLaw_map_fst`: the public seed marginal is unchanged.
* `Cslib.Crypto.ModuleLWE.seededSampleLaw_pure`: deterministic seed, secret, and error collapse to
  a point mass at `ModuleLWE.sample`.
* `Cslib.Crypto.ModuleLWE.seededSampleLaw_zero_expand`: under the zero expander, the secret
  marginalizes out and the seeded sample is the independent product of the seed and error laws.
* `Cslib.Crypto.ModuleLWE.seededSampleLaw_uniform_error`: uniform error yields the ideal product
  distribution for any seed law, expander, and secret law.
* `Cslib.Crypto.ModuleLWE.seededSampleLaw_uniform_id_eq_sampleLaw`: identity expansion of a uniform
  matrix recovers `ModuleLWE.sampleLaw`.
* `Cslib.Crypto.ModuleLWE.seededSampleLaw_bind_eq_realGame`,
  `Cslib.Crypto.ModuleLWE.uniform_product_bind_eq_randomGame`,
  `Cslib.Crypto.ModuleLWE.advantage_seededSampleLaw_uniform_id`: specialization of `PMF.bind` to
  the existing typed `ModuleLWE.realGame`, `ModuleLWE.randomGame`, and `ModuleLWE.advantage`.

## References

* [J. B. Almeida et al., *Formally Verifying Kyber: Episode V*][AlmeidaEtAl2024], §4.1, Figure 2
  (pp. 8–9). That source proves classical IND-CPA security for a draft standard; no hardness
  assumption or security reduction is asserted or transferred to quantum adversaries here.
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], §4.2.2
  (Algorithms 7–8, pp. 22–24), §5.1 (Algorithm 13, pp. 28–29), and §8 (Table 2).
-/

@[expose] public section

namespace Cslib.Crypto.ModuleLWE

open Probability
open scoped NNReal

variable {Seed : Type} {m d n q : ℕ}

/-- Joint law of a retained public seed and `expand seed · s + e`, with independent secret and
error draws. Neither the seed law nor the noise laws are required to be uniform or efficiently
sampleable. -/
noncomputable def seededSampleLaw (seedLaw : PMF Seed)
    (expand : Seed → Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q)) : PMF (Seed × (Fin m → Fin n → ZMod q)) := do
  let seed ← seedLaw
  let secret ← secretLaw
  let error ← errorLaw
  return (seed, sample (expand seed) secret error)

/-- Sampling a target does not change the retained public seed's marginal distribution. -/
@[simp, scoped grind =]
theorem seededSampleLaw_map_fst (seedLaw : PMF Seed)
    (expand : Seed → Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q)) :
    (seededSampleLaw seedLaw expand secretLaw errorLaw).map Prod.fst = seedLaw := by
  simp [seededSampleLaw, pmf_norm]

/-- Deterministic seed, secret, and error laws yield the point mass at the corresponding
`ModuleLWE.sample` pair. -/
@[simp, scoped grind =]
theorem seededSampleLaw_pure (seed : Seed)
    (expand : Seed → Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (secret : Fin d → Fin n → ZMod q)
    (error : Fin m → Fin n → ZMod q) :
    seededSampleLaw (PMF.pure seed) expand (PMF.pure secret) (PMF.pure error) =
      PMF.pure (seed, sample (expand seed) secret error) := by
  simp [seededSampleLaw, pmf_norm]

/-- Under the zero expander, the secret marginalizes out and the seeded sample is the
independent product of `seedLaw` and `errorLaw`. -/
@[scoped grind =]
theorem seededSampleLaw_zero_expand (seedLaw : PMF Seed)
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q)) :
    seededSampleLaw seedLaw (fun _ => 0) secretLaw errorLaw =
      (do
        let seed ← seedLaw
        let error ← errorLaw
        return (seed, error)) := by
  have h0 (secret : Fin d → Fin n → ZMod q) :
      moduleSISMap (0 : Matrix (Fin m) (Fin d) (Fin n → ZMod q)) secret = 0 := by
    funext i
    simp [moduleSISMap]
  simp only [seededSampleLaw, sample, h0, zero_add, pmf_norm, PMF.bind_const]

/-- Uniform error makes the target uniform and independent of the retained public seed, regardless
of the deterministic expander or the secret distribution. -/
@[scoped grind =]
theorem seededSampleLaw_uniform_error [NeZero q] (seedLaw : PMF Seed)
    (expand : Seed → Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) :
    seededSampleLaw seedLaw expand secretLaw (PMF.uniformOfFintype _) =
      (do
        let seed ← seedLaw
        let target ← PMF.uniformOfFintype (Fin m → Fin n → ZMod q)
        return (seed, target)) := by
  simp only [seededSampleLaw, pmf_norm]
  congr 1 with seed
  have hmask (secret : Fin d → Fin n → ZMod q) :
      (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).bind
          (fun error => PMF.pure (seed, sample (expand seed) secret error)) =
        (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).bind
          (fun target => PMF.pure (seed, target)) := by
    simpa only [sample] using
      PMF.uniformOfFintype_bind_add_left (moduleSISMap (expand seed) secret)
        (fun target => PMF.pure (seed, target))
  simp only [hmask, PMF.bind_const]

/-- Identity expansion of a uniform matrix recovers `ModuleLWE.sampleLaw`. -/
theorem seededSampleLaw_uniform_id_eq_sampleLaw [NeZero q]
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q)) :
    seededSampleLaw (PMF.uniformOfFintype _) id secretLaw errorLaw =
      sampleLaw secretLaw errorLaw := by
  simp only [seededSampleLaw, sampleLaw, id_eq, pmf_norm]
  pmf_swap

/-- Identity expansion of a uniform matrix specializes `PMF.bind` to `ModuleLWE.realGame` for
arbitrary secret and error laws. This is a distributional identity and asserts no efficiency of the
distinguisher. -/
theorem seededSampleLaw_bind_eq_realGame [NeZero q]
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) →
      (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    (seededSampleLaw (PMF.uniformOfFintype _) id secretLaw errorLaw).bind
        (fun (A, b) => ProbComp.eval (D A b)) = realGame secretLaw errorLaw D := by
  rw [realGame_eq_uniform_bind]
  simp [seededSampleLaw, pmf_norm]

/-- Binding a typed distinguisher over the ideal product of a uniform matrix and an independent
uniform target recovers `ModuleLWE.randomGame`. -/
theorem uniform_product_bind_eq_randomGame [NeZero q]
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) →
      (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ((do
        let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))
        let b ← PMF.uniformOfFintype (Fin m → Fin n → ZMod q)
        return (A, b)).bind fun (A, b) => ProbComp.eval (D A b)) = randomGame D := by
  rw [randomGame_eq, ← PMF.uniformOfFintype_prod]
  simp [pmf_norm]

/-- Comparing `seededSampleLaw` under identity expansion of a uniform matrix against the ideal
uniform product via ordinary `PMF.bind` recovers `ModuleLWE.advantage`. -/
theorem advantage_seededSampleLaw_uniform_id [NeZero q]
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) →
      (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    Game.advantage
        ((seededSampleLaw (PMF.uniformOfFintype _) id secretLaw errorLaw).bind
          fun (A, b) => ProbComp.eval (D A b))
        ((do
          let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))
          let b ← PMF.uniformOfFintype (Fin m → Fin n → ZMod q)
          return (A, b)).bind fun (A, b) => ProbComp.eval (D A b)) =
      advantage secretLaw errorLaw D := by
  rw [seededSampleLaw_bind_eq_realGame, uniform_product_bind_eq_randomGame, advantage]

end Cslib.Crypto.ModuleLWE
