/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TruncatedResources
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ModulusGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial truncation order from a contraction over `A_P`

Theorem D.1 of [OpenAI2026ETH] (p. 53) contracts networks whose entries lie in
`B_{P,ℓ} = (ℤ / 2 ^ P)[V] / (V ^ ℓ)`. This file states its interface for described networks
(`Cslib.Circuits.Frontier.TruncatedContractionAlgorithm`) and assembles it
(`Cslib.Circuits.Frontier.TruncatedContractionAlgorithm.ofCore`) from a native contraction over
`A_P = (ℤ / 2 ^ P)[U] / (f)` of the specialized networks, at the modulus
`f = FastContraction.modulus m` of a network with `m` edges.

**The interface.** One native certificate computes the truncated contraction
(`DescribedNetwork.truncContraction`) from `(P, ℓ, r, G)`, with `P` and `ℓ` in unary. For all
constants `C`, `D` and `d` there is `K` such that, on every network admissible at a size `s ≥ 2`
with constant `C`, precision `1 ≤ P ≤ D s (⌊log₂ s⌋ + 1)` and truncation order
`1 ≤ ℓ ≤ D (s + 1) ^ d`, it takes time at most
`K (n + 1) ^ K 2 ^ (K s / √⌊log₂ s⌋)` and space at most `K (n + 1) ^ K`, for the encoded length `n`
of the input. This is the shape of `Cslib.Complexity.CountingSimulation.ContractionAlgorithm`.

**The assembly** branches on whether the modulus has enough residues for the
`N = (ℓ - 1) k + 1` interpolation points (`Cslib.Circuits.Frontier.truncGuard`):
* if `N ≤ 2 ^ deg f`, it runs the reduction of truncation order `ℓ` to `A_P`
  (`engineCertificate`) around the given contraction over `A_P`
  (`Cslib.Circuits.Frontier.fastTruncCertificate`);
* otherwise it sums directly (`truncDirectCertificate`).

On admissible inputs with at most `C s` vertices, at least `s` edges and polynomial `ℓ`, the first
branch is eventually taken. The modulus already has degree
`2 * 3 ^ ⌊log₂ (4 ⌊log₂ m⌋ + 2)⌋`, which eventually exceeds every fixed multiple of `log₂ m`.
The explicit sufficient threshold is `max (C D) (2 ^ (2 ^ (d + 2)))`
(`Cslib.Circuits.Frontier.truncGuard_of_polynomial_le`). Below it, direct summation costs a
constant factor. The older and smaller linear-order threshold is also retained.

The logarithmic factor in precision and the polynomial truncation range strengthen the stated
range of Theorem D.1. These extensions are proved here; they are not attributed to its statement.

**The hypotheses on the contraction over `A_P`** are those of the interface planned in #1538 for
milestone E1: it is correct on every network at the modulus of its number of edges, and meets the
bound of the interface on the networks admissible for it. The assembly also asks that the
specialized networks of admissible networks be admissible for it, and that the entries be computed
within time `poly(L) 2 ^ O(s)` and polynomial space for the encoded length `L` of the network (for
the small sizes). The reduction itself is ours, not the manuscript's; see
`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/Truncated.lean`.

## Main definitions

* `Cslib.Circuits.Frontier.TruncatedContractionAlgorithm`: the interface.
* `Cslib.Circuits.Frontier.truncGuard`: whether the modulus has enough residues.
* `Cslib.Circuits.Frontier.fastTruncCertificate`: the reduction at the modulus of the network.
* `Cslib.Circuits.Frontier.TruncatedContractionAlgorithm.ofCore`: the assembly.

## Main results

* `Cslib.Circuits.Frontier.truncGuard_polyTime`: the guard is polynomial-time.
* `Cslib.Circuits.Frontier.truncGuard_of_le`: admissible inputs pass the guard from some size on.
* `Cslib.Circuits.Frontier.fastTruncCertificate_correct`: the reduction is correct on guarded
  inputs.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem D.1 (p. 53).
-/

public section

namespace Cslib.Circuits.Frontier

open Turing.MultiTapeTM Cslib.GenericRAM GaloisRingArith

variable {T : Type} {encT : T ↪ List Bool}

/-- **The interface of Theorem D.1 at truncation order `ℓ`** for described networks. One native
certificate computes the truncated contraction from `(P, ℓ, r, G)`, with `P` and `ℓ` in unary. For
all constants `C`, `D`, `d` there is `K` such that, on every network admissible at a size `s ≥ 2`
with constant `C`, precision `1 ≤ P ≤ D s (⌊log₂ s⌋ + 1)` and order `1 ≤ ℓ ≤ D (s + 1) ^ d`, its
time is at most
`K (n + 1) ^ K 2 ^ (K s / √⌊log₂ s⌋)` and its space at most `K (n + 1) ^ K`, where `n` is the
encoded length of the input. Outside admissible inputs the certificate need only be correct. -/
structure TruncatedContractionAlgorithm (encT : T ↪ List Bool) (entry : T → List Bool → List ℕ)
    (Admissible : ℕ → ℕ → ℕ × DescribedNetwork T → Prop) where
  /-- The native truncated contraction. -/
  certificate : NativeCertificate
    (fun ((P, ℓ, _, G) : ℕ × ℕ × ℕ × DescribedNetwork T) => G.truncContraction entry P ℓ)
    (encTrunc encT) (encList encNat)
  /-- Its time and space for logarithmically larger precision and any fixed polynomial
  truncation order. All constants are chosen before the instance. -/
  bound_polynomial : ∀ C D d : ℕ, ∃ K : ℕ, ∀ (s P ℓ r : ℕ) (G : DescribedNetwork T),
    2 ≤ s → 1 ≤ P → P ≤ D * s * (Nat.log 2 s + 1) →
    1 ≤ ℓ → ℓ ≤ D * (s + 1) ^ d → Admissible C s (r, G) →
      certificate.time (P, ℓ, r, G) ≤ K * ((encTrunc encT (P, ℓ, r, G)).length + 1) ^ K *
          2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) ∧
        certificate.space (P, ℓ, r, G) ≤ K * ((encTrunc encT (P, ℓ, r, G)).length + 1) ^ K

/-- The linear precision and truncation range of Theorem D.1 is a special case of the enlarged
range. -/
theorem TruncatedContractionAlgorithm.bound {entry : T → List Bool → List ℕ}
    {Admissible : ℕ → ℕ → ℕ × DescribedNetwork T → Prop}
    (A : TruncatedContractionAlgorithm encT entry Admissible) (C D : ℕ) :
    ∃ K : ℕ, ∀ (s P ℓ r : ℕ) (G : DescribedNetwork T), 2 ≤ s → 1 ≤ P → P ≤ D * s →
      1 ≤ ℓ → ℓ ≤ D * s → Admissible C s (r, G) →
        A.certificate.time (P, ℓ, r, G) ≤ K * ((encTrunc encT (P, ℓ, r, G)).length + 1) ^ K *
          2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) ∧
        A.certificate.space (P, ℓ, r, G) ≤ K * ((encTrunc encT (P, ℓ, r, G)).length + 1) ^ K := by
  obtain ⟨K, hK⟩ := A.bound_polynomial C D 1
  exact ⟨K, fun s P ℓ r G hs hP hPD hℓ hℓD hA => hK s P ℓ r G hs hP
    (hPD.trans (Nat.le_mul_of_pos_right _ (by omega))) hℓ
    (by simpa only [pow_one] using hℓD.trans (Nat.mul_le_mul_left D (Nat.le_succ s))) hA⟩

/-! ### The guard -/

/-- **The guard** at an input `(P, ℓ, r, G)`: the modulus `FastContraction.modulus m` of the network
`G` with `m` edges has at least as many residues as the `(ℓ - 1) k + 1` interpolation points. -/
@[expose] def truncGuard : ℕ × ℕ × ℕ × DescribedNetwork T → Bool
  | (_, ℓ, _, G) =>
    decide (DescribedNetwork.pointCount ℓ G ≤ 2 ^ (FastContraction.modulus G.numEdges).length)

attribute [local fun_prop] FastContraction.modulus_polyTime

/-- **The guard is polynomial-time.** -/
theorem truncGuard_polyTime :
    ComputableInPolyTime (truncGuard (T := T)) (encTrunc encT) encBool := by
  have hpc := ComputableInPolyTime.unary_to_binary.comp (pointCount_polyTime (encT := encT).comp
    (g := fun x : ℕ × ℕ × ℕ × DescribedNetwork T => (([] : List ℕ), x)) (by polytime))
  have h2 := ComputableInPolyTime.binary_two_pow.comp
    (show ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × DescribedNetwork T =>
      (FastContraction.modulus x.2.2.2.numEdges).length) (encTrunc encT) encUnary by polytime)
  exact (ComputableInPolyTime.binary_le' hpc h2).of_enc_eq fun ⟨_, _, _, _⟩ => rfl

/-- **Admissible inputs pass the guard from some size on.** With at most `C s` vertices, at least
`s` edges and `ℓ ≤ D s`, the guard holds once `s ≥ 4 (C D + 1)`: the modulus has degree at least
`4 ⌊log₂ m⌋`, so more than `m ^ 4 / 16 ≥ C D s ^ 2 + 1` residues. -/
theorem truncGuard_of_le {C D s P ℓ r : ℕ} {G : DescribedNetwork T} (hs : 4 * (C * D + 1) ≤ s)
    (hℓ : ℓ ≤ D * s) (hk : G.vertices.length ≤ C * s) (hm : s ≤ G.numEdges) :
    truncGuard (P, ℓ, r, G) = true := by
  simp only [truncGuard, decide_eq_true_eq]
  set m := G.numEdges
  have h4 : m ^ 4 < 2 ^ (4 * Nat.log 2 m) * 16 :=
    calc m ^ 4 < (2 ^ (Nat.log 2 m + 1)) ^ 4 :=
          Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two m) (by norm_num)
      _ = 2 ^ (4 * Nat.log 2 m) * 16 := by rw [← pow_mul]; ring
  have h5 : 2 ^ (4 * Nat.log 2 m) ≤ 2 ^ (FastContraction.modulus m).length :=
    Nat.pow_le_pow_right (by norm_num) (FastContraction.four_mul_log_le_length_modulus m)
  have hsm : s ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hpc : DescribedNetwork.pointCount ℓ G ≤ D * s * (C * s) + 1 := by
    have := Nat.mul_le_mul (show ℓ - 1 ≤ D * s by omega) hk
    simp only [DescribedNetwork.pointCount]; omega
  have hkey : 16 * (D * s * (C * s) + 1) ≤ s ^ 4 := by
    rw [show s ^ 4 = s * s * (s * s) by ring, show D * s * (C * s) = C * D * (s * s) by ring]
    have : 16 * (C * D + 1) ≤ s * s := by nlinarith
    nlinarith
  omega

/-- Every fixed polynomial truncation order eventually passes the same interpolation guard.
The threshold is independent of the network, its precision and its encoding length. -/
theorem truncGuard_of_polynomial_le {C D d s P ℓ r : ℕ} {G : DescribedNetwork T}
    (hs : max (C * D) (2 ^ (2 ^ (d + 2))) ≤ s)
    (hℓ : ℓ ≤ D * (s + 1) ^ d) (hk : G.vertices.length ≤ C * s) (hm : s ≤ G.numEdges) :
    truncGuard (P, ℓ, r, G) = true := by
  simp only [truncGuard, decide_eq_true_eq]
  have hCD : C * D ≤ s := (le_max_left _ _).trans hs
  have hpow : 1 ≤ (s + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hprod : (ℓ - 1) * G.vertices.length ≤ C * D * (s + 1) ^ (d + 1) :=
    calc (ℓ - 1) * G.vertices.length ≤ (D * (s + 1) ^ d) * (C * (s + 1)) :=
          Nat.mul_le_mul (by omega) (hk.trans (Nat.mul_le_mul_left C (Nat.le_succ s)))
      _ = C * D * (s + 1) ^ (d + 1) := by rw [pow_succ]; ring
  calc DescribedNetwork.pointCount ℓ G
      ≤ (C * D + 1) * (s + 1) ^ (d + 1) := by simp only [DescribedNetwork.pointCount]; nlinarith
    _ ≤ (s + 1) ^ (d + 2) := by
        simpa only [pow_succ, mul_comm (s + 1)] using
          Nat.mul_le_mul_right ((s + 1) ^ (d + 1)) (show C * D + 1 ≤ s + 1 by omega)
    _ ≤ (G.numEdges + 1) ^ (d + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2 ^ (FastContraction.modulus G.numEdges).length :=
      FastContraction.pow_le_card_modulus (((le_max_right _ _).trans hs).trans hm)

/-! ### The fast branch -/

/-- The input of the reduction at the modulus of the network. -/
theorem modulusEdges_polyTime :
    ComputableInPolyTime
      (fun ((P, ℓ, r, G) : ℕ × ℕ × ℕ × DescribedNetwork T) =>
        (FastContraction.modulus G.numEdges, (P, ℓ, r, G)))
      (encTrunc encT) (encEngine encT) := by
  polytime [encEngine]

variable {core : ℕ × List ℕ × ℕ × DescribedNetwork (SpecDesc T) → List ℕ}

/-- **The reduction at the modulus of the network**: the native reduction of truncation order `ℓ`
to contractions over `A_P`, with the modulus `FastContraction.modulus m` for `m` edges. -/
@[expose] noncomputable def fastTruncCertificate
    (cc : NativeCertificate core (encCore encT) (encList encNat)) :
    NativeCertificate
      (fun ((P, ℓ, r, G) : ℕ × ℕ × ℕ × DescribedNetwork T) =>
        DescribedNetwork.interpContract core (FastContraction.modulus G.numEdges) P ℓ r G)
      (encTrunc encT) (encList encNat) :=
  ((engineCertificate core cc).comp (NativeCertificate.ofPolyTime modulusEdges_polyTime)).congr
    fun _ => rfl

/-- **The reduction is correct on guarded inputs**, for a contraction over `A_P` that is correct
at the modulus of the number of edges. -/
theorem fastTruncCertificate_correct {entry : T → List Bool → List ℕ}
    (hval : ∀ (P r : ℕ) (G' : DescribedNetwork (SpecDesc T)),
      val P (FastContraction.modulus G'.numEdges) (core (P, FastContraction.modulus G'.numEdges,
        r, G')) =
        G'.contraction fun d bs =>
          val P (FastContraction.modulus G'.numEdges) (specEntry entry d bs))
    (P ℓ r : ℕ) (G : DescribedNetwork T) (hg : truncGuard (P, ℓ, r, G) = true) :
    DescribedNetwork.interpContract core (FastContraction.modulus G.numEdges) P ℓ r G =
      G.truncContraction entry P ℓ := by
  simp only [truncGuard, decide_eq_true_eq] at hg
  refine DescribedNetwork.interpContract_eq (FastContraction.irreducible_modulus _) _ hg
    fun k _ => ?_
  have h := hval P r (DescribedNetwork.specNet P ℓ (FastContraction.modulus G.numEdges)
    (FastContraction.digits (FastContraction.modulus G.numEdges).length k) G)
  rwa [DescribedNetwork.numEdges_specNet] at h

/-! ### The assembly -/

private theorem ofCore_fast_bound {CoreAdm : ℕ → ℕ → ℕ × DescribedNetwork (SpecDesc T) → Prop}
    (cc : NativeCertificate core (encCore encT) (encList encNat))
    {C' D K₀ KE cO cY dY : ℕ} {pM : ℕ → ℕ}
    (hK₀ : ∀ (s P r : ℕ) (G' : DescribedNetwork (SpecDesc T)), 2 ≤ s →
      1 ≤ P → P ≤ D * s * (Nat.log 2 s + 1) → CoreAdm C' s (r, G') →
        cc.time (P, FastContraction.modulus G'.numEdges, r, G') ≤
            K₀ * ((encCore encT (P, FastContraction.modulus G'.numEdges, r, G')).length + 1) ^ K₀ *
              2 ^ (K₀ * s / Nat.sqrt (Nat.log 2 s)) ∧
          cc.space (P, FastContraction.modulus G'.numEdges, r, G') ≤
            K₀ * ((encCore encT (P, FastContraction.modulus G'.numEdges, r, G')).length + 1) ^ K₀)
    (hcO : ∀ q, (encList encNat (core q)).length ≤ cO * (cc.space q + 1))
    (hKE : ∀ fl P ℓ r G B₁ B₂ B₃,
      (∀ k ≤ DescribedNetwork.pointCount ℓ G,
        cc.time (coreInput (fl, P, ℓ, r, G) k) ≤ B₁ ∧
        cc.space (coreInput (fl, P, ℓ, r, G) k) ≤ B₂ ∧
        (encList encNat (core (coreInput (fl, P, ℓ, r, G) k))).length ≤ B₃) →
      (engineCertificate core cc).time (fl, P, ℓ, r, G) ≤
          (DescribedNetwork.pointCount ℓ G + 1) *
            (KE * ((encEngine encT (fl, P, ℓ, r, G)).length + B₃ + 1) ^ KE + B₁) ∧
        (engineCertificate core cc).space (fl, P, ℓ, r, G) ≤
          KE * ((encEngine encT (fl, P, ℓ, r, G)).length + B₃ + 1) ^ KE + B₂)
    (bM : ∀ x,
      (NativeCertificate.ofPolyTime (modulusEdges_polyTime (encT := encT))).time x ≤
        pM (encTrunc encT x).length ∧
      (NativeCertificate.ofPolyTime (modulusEdges_polyTime (encT := encT))).space x ≤
        pM (encTrunc encT x).length)
    (hY : ∀ x : ℕ × ℕ × ℕ × DescribedNetwork T,
      (encEngine encT (FastContraction.modulus x.2.2.2.numEdges, x)).length ≤
        cY * ((encTrunc encT x).length + 1) ^ dY)
    {s P ℓ r : ℕ} {G : DescribedNetwork T}
    (hs : 2 ≤ s) (hP : 1 ≤ P) (hPD : P ≤ D * s * (Nat.log 2 s + 1))
    (hC' : ∀ k, CoreAdm C' s (r, DescribedNetwork.specNet P ℓ (FastContraction.modulus G.numEdges)
      (FastContraction.digits (FastContraction.modulus G.numEdges).length k) G)) :
    let n := (encTrunc encT (P, ℓ, r, G)).length
    let Yf := cY * (n + 1) ^ dY
    let Qf := K₀ * (9 * (Yf + 1) ^ 2 + 1) ^ K₀
    let F1 := pM n + (Yf * Yf + 2) * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf)
    let Xs := 2 ^ (K₀ * s / Nat.sqrt (Nat.log 2 s))
    (fastTruncCertificate cc).time (P, ℓ, r, G) ≤ Xs * F1 ∧
      (fastTruncCertificate cc).space (P, ℓ, r, G) ≤ F1 := by
  intro n Yf Qf F1 Xs
  have hXs1 : 1 ≤ Xs := Nat.one_le_two_pow
  set fl := FastContraction.modulus G.numEdges
  have hLy : (encEngine encT (fl, P, ℓ, r, G)).length ≤ Yf := hY (P, ℓ, r, G)
  have hNy : DescribedNetwork.pointCount ℓ G + 1 ≤ Yf * Yf + 2 := by
    have h1 := pointCount_le (encT := encT) fl P ℓ r G
    have h2 := Nat.mul_le_mul hLy hLy
    omega
  have hcall (k : ℕ) :
      cc.time (coreInput (fl, P, ℓ, r, G) k) ≤ Qf * Xs ∧
        cc.space (coreInput (fl, P, ℓ, r, G) k) ≤ Qf ∧
          (encList encNat (core (coreInput (fl, P, ℓ, r, G) k))).length ≤ cO * (Qf + 1) := by
    have hc := length_encCore_coreInput_le (encT := encT) (fl, P, ℓ, r, G) k
    have hci : coreInput (fl, P, ℓ, r, G) k = (P, FastContraction.modulus
        (DescribedNetwork.specNet P ℓ fl (FastContraction.digits fl.length k) G).numEdges,
        r, DescribedNetwork.specNet P ℓ fl (FastContraction.digits fl.length k) G) := rfl
    rw [hci] at hc ⊢
    obtain ⟨hT, hS⟩ := hK₀ s P r _ hs hP hPD (hC' k)
    have hQ : K₀ * ((encCore encT (P, FastContraction.modulus
        (DescribedNetwork.specNet P ℓ fl (FastContraction.digits fl.length k) G).numEdges,
        r, DescribedNetwork.specNet P ℓ fl (FastContraction.digits fl.length k) G)).length +
          1) ^ K₀ ≤ Qf := by
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      have : 9 * ((encEngine encT (fl, P, ℓ, r, G)).length + 1) ^ 2 ≤ 9 * (Yf + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    have hS' := hS.trans hQ
    refine ⟨hT.trans (Nat.mul_le_mul_right _ hQ), hS', ?_⟩
    exact (hcO _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hS' 1))
  obtain ⟨hTe, hSe⟩ := hKE fl P ℓ r G _ _ _ fun k _ => hcall k
  have hEng : KE * ((encEngine encT (fl, P, ℓ, r, G)).length + cO * (Qf + 1) + 1) ^ KE ≤
      KE * (Yf + cO * (Qf + 1) + 1) ^ KE :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hMt : (NativeCertificate.ofPolyTime modulusEdges_polyTime).time (P, ℓ, r, G) ≤ pM n :=
    (bM (P, ℓ, r, G)).1
  have hMs : (NativeCertificate.ofPolyTime modulusEdges_polyTime).space (P, ℓ, r, G) ≤ pM n :=
    (bM (P, ℓ, r, G)).2
  refine ⟨?_, ?_⟩
  · simp only [fastTruncCertificate, NativeCertificate.congr, NativeCertificate.comp_time]
    change (NativeCertificate.ofPolyTime modulusEdges_polyTime).time (P, ℓ, r, G) +
      (engineCertificate core cc).time (fl, P, ℓ, r, G) ≤ _
    have hTe' := hTe.trans (Nat.mul_le_mul hNy (Nat.add_le_add_right hEng _))
    have e1 : (Yf * Yf + 2) * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf * Xs) ≤
        Xs * ((Yf * Yf + 2) * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf)) := by
      have h1 : KE * (Yf + cO * (Qf + 1) + 1) ^ KE ≤
          Xs * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE) := Nat.le_mul_of_pos_left _ hXs1
      calc (Yf * Yf + 2) * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf * Xs)
          ≤ (Yf * Yf + 2) * (Xs * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE) + Qf * Xs) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = Xs * ((Yf * Yf + 2) * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf)) := by ring
    have e2 : pM n ≤ Xs * pM n := Nat.le_mul_of_pos_left _ hXs1
    have e3 : Xs * F1 = Xs * pM n +
        Xs * ((Yf * Yf + 2) * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf)) := by
      simp only [F1]; ring
    omega
  · simp only [fastTruncCertificate, NativeCertificate.congr, NativeCertificate.comp_space]
    change (NativeCertificate.ofPolyTime modulusEdges_polyTime).space (P, ℓ, r, G) +
      (engineCertificate core cc).space (fl, P, ℓ, r, G) ≤ _
    have h1 : KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf ≤
        (Yf * Yf + 2) * (KE * (Yf + cO * (Qf + 1) + 1) ^ KE + Qf) :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [F1]
    omega

private theorem ofCore_direct_bound {entry : T → List Bool → List ℕ}
    (ce : NativeCertificate (fun q : T × List Bool => entry q.1 q.2) (encProd encT encBits)
      (encList encNat))
    {C D dℓ Ke Kd s P ℓ r : ℕ} {G : DescribedNetwork T}
    (hKe : ∀ v ∈ G.vertices, ∀ bs : List Bool, bs.length = v.1.length →
      ce.time (v.2, bs) ≤
          Ke * ((DescribedNetwork.encDescribed encT G).length + 1) ^ Ke * 2 ^ (Ke * s) ∧
        ce.space (v.2, bs) ≤ Ke * ((DescribedNetwork.encDescribed encT G).length + 1) ^ Ke)
    (hKd : ∀ B₁ B₂,
      (∀ v ∈ G.vertices, ∀ bs : List Bool, bs.length = v.1.length →
        ce.time (v.2, bs) ≤ B₁ ∧ ce.space (v.2, bs) ≤ B₂) →
      (truncDirectCertificate entry ce).time (P, ℓ, r, G) ≤
          Kd * ((encTrunc encT (P, ℓ, r, G)).length + B₂ + 1) ^ Kd * 2 ^ G.numEdges * (B₁ + 1) ∧
        (truncDirectCertificate entry ce).space (P, ℓ, r, G) ≤
          Kd * ((encTrunc encT (P, ℓ, r, G)).length + B₂ + 1) ^ Kd)
    (hsm : s ≤ G.numEdges) (hmC : G.numEdges ≤ C * s) (hkC : G.vertices.length ≤ C * s)
    (hℓD : ℓ ≤ D * (s + 1) ^ dℓ) (hg : truncGuard (P, ℓ, r, G) = false) :
    let n := (encTrunc encT (P, ℓ, r, G)).length
    let s₀ := max (C * D) (2 ^ (2 ^ (dℓ + 2)))
    let Ef := Ke * (n + 1) ^ Ke
    let F2 := Kd * (n + Ef + 1) ^ Kd * 2 ^ (C * s₀) * (Ef * 2 ^ (Ke * s₀) + 1)
    (truncDirectCertificate entry ce).time (P, ℓ, r, G) ≤ F2 ∧
      (truncDirectCertificate entry ce).space (P, ℓ, r, G) ≤ F2 := by
  intro n s₀ Ef F2
  have hss : s < s₀ := by
    by_contra h
    have := truncGuard_of_polynomial_le (P := P) (r := r)
      (show max (C * D) (2 ^ (2 ^ (dℓ + 2))) ≤ s by omega) hℓD hkC hsm
    rw [this] at hg
    exact Bool.noConfusion hg
  have hL : (DescribedNetwork.encDescribed encT G).length ≤ n := by enc_len [n, encTrunc]
  have hEf : Ke * ((DescribedNetwork.encDescribed encT G).length + 1) ^ Ke ≤ Ef :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h2s : 2 ^ (Ke * s) ≤ 2 ^ (Ke * s₀) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hss.le)
  obtain ⟨hT, hS⟩ := hKd (Ef * 2 ^ (Ke * s₀)) Ef fun v hv bs hbs => by
    obtain ⟨h1, h2⟩ := hKe v hv bs hbs
    exact ⟨h1.trans (Nat.mul_le_mul hEf h2s), h2.trans hEf⟩
  have h2m : 2 ^ G.numEdges ≤ 2 ^ (C * s₀) :=
    Nat.pow_le_pow_right (by norm_num) (hmC.trans (Nat.mul_le_mul_left _ hss.le))
  refine ⟨hT.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2m)), hS.trans ?_⟩
  simp only [F2]
  have h1 : 1 ≤ 2 ^ (C * s₀) * (Ef * 2 ^ (Ke * s₀) + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc Kd * (n + Ef + 1) ^ Kd ≤ Kd * (n + Ef + 1) ^ Kd *
        (2 ^ (C * s₀) * (Ef * 2 ^ (Ke * s₀) + 1)) := Nat.le_mul_of_pos_right _ h1
    _ = _ := by ring

section Assembly

variable {entry : T → List Bool → List ℕ}
  {Adm : ℕ → ℕ → ℕ × DescribedNetwork T → Prop}
  {CoreAdm : ℕ → ℕ → ℕ × DescribedNetwork (SpecDesc T) → Prop}
  (cc : NativeCertificate core (encCore encT) (encList encNat))
  (hval : ∀ (P r : ℕ) (G' : DescribedNetwork (SpecDesc T)),
    val P (FastContraction.modulus G'.numEdges) (core (P, FastContraction.modulus G'.numEdges,
      r, G')) =
      G'.contraction fun d bs =>
        val P (FastContraction.modulus G'.numEdges) (specEntry entry d bs))
  (hcore : ∀ C D : ℕ, ∃ K : ℕ, ∀ (s P r : ℕ) (G' : DescribedNetwork (SpecDesc T)), 2 ≤ s →
    1 ≤ P → P ≤ D * s * (Nat.log 2 s + 1) → CoreAdm C s (r, G') →
      cc.time (P, FastContraction.modulus G'.numEdges, r, G') ≤
          K * ((encCore encT (P, FastContraction.modulus G'.numEdges, r, G')).length + 1) ^ K *
            2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) ∧
        cc.space (P, FastContraction.modulus G'.numEdges, r, G') ≤
          K * ((encCore encT (P, FastContraction.modulus G'.numEdges, r, G')).length + 1) ^ K)
  (htransfer : ∀ C D d : ℕ, ∃ C' : ℕ, ∀ (s P ℓ r k : ℕ) (G : DescribedNetwork T), 2 ≤ s →
    1 ≤ P → P ≤ D * s * (Nat.log 2 s + 1) →
    1 ≤ ℓ → ℓ ≤ D * (s + 1) ^ d → Adm C s (r, G) →
      CoreAdm C' s (r, DescribedNetwork.specNet P ℓ (FastContraction.modulus G.numEdges)
        (FastContraction.digits (FastContraction.modulus G.numEdges).length k) G))
  (ce : NativeCertificate (fun q : T × List Bool => entry q.1 q.2) (encProd encT encBits)
    (encList encNat))
  (hentry : ∀ C : ℕ, ∃ K : ℕ, ∀ (s r : ℕ) (G : DescribedNetwork T), Adm C s (r, G) →
    ∀ v ∈ G.vertices, ∀ bs : List Bool, bs.length = v.1.length →
      ce.time (v.2, bs) ≤
          K * ((DescribedNetwork.encDescribed encT G).length + 1) ^ K * 2 ^ (K * s) ∧
        ce.space (v.2, bs) ≤ K * ((DescribedNetwork.encDescribed encT G).length + 1) ^ K)
  (hshape : ∀ C s r G, Adm C s (r, G) →
    s ≤ G.numEdges ∧ G.numEdges ≤ C * s ∧ G.vertices.length ≤ C * s)

private noncomputable def guardedTruncCertificate : NativeCertificate
    (fun ((P, ℓ, _, G) : ℕ × ℕ × ℕ × DescribedNetwork T) => G.truncContraction entry P ℓ)
    (encTrunc encT) (encList encNat) :=
  (NativeCertificate.branch (NativeCertificate.ofPolyTime truncGuard_polyTime)
    (fastTruncCertificate cc) (truncDirectCertificate entry ce)).congr fun ⟨P, ℓ, r, G⟩ => by
      split
      · next h => exact fastTruncCertificate_correct hval P ℓ r G h
      · rfl

include hcore htransfer hentry hshape in
private theorem ofCore_bound_polynomial (C D dℓ : ℕ) :
    let cert := guardedTruncCertificate cc hval ce
    ∃ K : ℕ, ∀ (s P ℓ r : ℕ) (G : DescribedNetwork T), 2 ≤ s → 1 ≤ P →
      P ≤ D * s * (Nat.log 2 s + 1) → 1 ≤ ℓ → ℓ ≤ D * (s + 1) ^ dℓ → Adm C s (r, G) →
        cert.time (P, ℓ, r, G) ≤
            K * ((encTrunc encT (P, ℓ, r, G)).length + 1) ^ K *
              2 ^ (K * s / Nat.sqrt (Nat.log 2 s)) ∧
          cert.space (P, ℓ, r, G) ≤ K * ((encTrunc encT (P, ℓ, r, G)).length + 1) ^ K := by
  obtain ⟨C', hC'⟩ := htransfer C D dℓ
  obtain ⟨K₀, hK₀⟩ := hcore C' D
  obtain ⟨Ke, hKe⟩ := hentry C
  obtain ⟨Kd, hKd⟩ := truncDirectCertificate_le entry ce
  obtain ⟨KE, hKE⟩ := engineCertificate_le (encT := encT) core cc
  obtain ⟨cO, -, hcO⟩ := cc.computes
  obtain ⟨pg, hpg, mg, bg⟩ := exists_mono_poly_cert (truncGuard_polyTime (encT := encT))
  obtain ⟨pM, hpM, mM, bM⟩ := exists_mono_poly_cert (modulusEdges_polyTime (encT := encT))
  obtain ⟨cY, dY, hY⟩ := (modulusEdges_polyTime (encT := encT)).polyBounded_length.exists_le
  set s₀ := max (C * D) (2 ^ (2 ^ (dℓ + 2)))
  let Yf : ℕ → ℕ := fun n => cY * (n + 1) ^ dY
  let Qf : ℕ → ℕ := fun n => K₀ * (9 * (Yf n + 1) ^ 2 + 1) ^ K₀
  let F1 : ℕ → ℕ := fun n => pM n + (Yf n * Yf n + 2) *
    (KE * (Yf n + cO * (Qf n + 1) + 1) ^ KE + Qf n)
  let Ef : ℕ → ℕ := fun n => Ke * (n + 1) ^ Ke
  let F2 : ℕ → ℕ := fun n =>
    Kd * (n + Ef n + 1) ^ Kd * 2 ^ (C * s₀) * (Ef n * 2 ^ (Ke * s₀) + 1)
  let F : ℕ → ℕ := fun n => pg n + F1 n + F2 n
  have hFp : PolyBounded id F := by growth_poly
  obtain ⟨KF, hKF⟩ := hFp.exists_le_succ_pow
  refine ⟨KF + K₀, fun s P ℓ r G hs hP hPD hℓ hℓD hA => ?_⟩
  obtain ⟨hsm, hmC, hkC⟩ := hshape C s r G hA
  set n := (encTrunc encT (P, ℓ, r, G)).length
  set Xs := 2 ^ (K₀ * s / Nat.sqrt (Nat.log 2 s))
  have hXs1 : 1 ≤ Xs := Nat.one_le_two_pow
  have hFn : F n ≤ (KF + K₀) * (n + 1) ^ (KF + K₀) := hKF _ (Nat.le_add_right _ _) n
  have hK : (KF + K₀) * (n + 1) ^ (KF + K₀) * Xs ≤ (KF + K₀) * (n + 1) ^ (KF + K₀) *
      2 ^ ((KF + K₀) * s / Nat.sqrt (Nat.log 2 s)) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))))
  have hgt : (NativeCertificate.ofPolyTime truncGuard_polyTime).time (P, ℓ, r, G) ≤ pg n :=
    (bg (P, ℓ, r, G)).1
  have hgs : (NativeCertificate.ofPolyTime truncGuard_polyTime).space (P, ℓ, r, G) ≤ pg n :=
    (bg (P, ℓ, r, G)).2
  have hfast : truncGuard (P, ℓ, r, G) = true →
      (fastTruncCertificate cc).time (P, ℓ, r, G) ≤ Xs * F1 n ∧
        (fastTruncCertificate cc).space (P, ℓ, r, G) ≤ F1 n := fun _ =>
    ofCore_fast_bound cc hK₀ hcO hKE bM hY hs hP hPD fun k => hC' s P ℓ r k G hs hP hPD hℓ hℓD hA
  have hdirect : truncGuard (P, ℓ, r, G) = false →
      (truncDirectCertificate entry ce).time (P, ℓ, r, G) ≤ F2 n ∧
        (truncDirectCertificate entry ce).space (P, ℓ, r, G) ≤ F2 n := fun hg =>
    ofCore_direct_bound ce (hKe s r G hA) (hKd P ℓ r G) hsm hmC hkC hℓD hg
  refine ⟨?_, ?_⟩
  · simp only [guardedTruncCertificate, NativeCertificate.congr, NativeCertificate.branch_time]
    have hF : pg n + Xs * F1 n + F2 n ≤ Xs * F n := by
      have h1 : pg n ≤ Xs * pg n := Nat.le_mul_of_pos_left _ hXs1
      have h2 : F2 n ≤ Xs * F2 n := Nat.le_mul_of_pos_left _ hXs1
      have e : Xs * F n = Xs * pg n + Xs * F1 n + Xs * F2 n := by
        simp only [F, Nat.mul_add]
      omega
    have hFX : Xs * F n ≤ (KF + K₀) * (n + 1) ^ (KF + K₀) * Xs := by
      rw [Nat.mul_comm Xs]
      exact Nat.mul_le_mul_right _ hFn
    split
    · next hg =>
      have := (hfast hg).1
      omega
    · next hg =>
      have := (hdirect (by simpa using hg)).1
      omega
  · simp only [guardedTruncCertificate, NativeCertificate.congr, NativeCertificate.branch_space]
    have hF : pg n + F1 n + F2 n ≤ F n := le_rfl
    split
    · next hg =>
      have := (hfast hg).2
      omega
    · next hg =>
      have := (hdirect (by simpa using hg)).2
      omega

/-- **Reduction of truncation order `ℓ` to contraction over `A_P`.** Let `cc` be a native
contraction over `A_P` of specialized networks that is correct on every network at the modulus
`FastContraction.modulus m` of its number `m` of edges (`hval`) and meets the interface's bound on
the networks admissible for it (`hcore`, for an admissibility `CoreAdm`). Suppose that the networks
specialized at the digit points of admissible networks are admissible for it (`htransfer`), that
admissible networks have between `s` and `C s` edges and at most `C s` vertices (`hshape`), and
that the entries take time `K (L + 1) ^ K 2 ^ (K s)` and space `K (L + 1) ^ K` on admissible
networks of encoded length `L` (`hentry`). Then branching on `truncGuard` to the reduction around
`cc` or to direct summation is a truncated contraction algorithm. -/
noncomputable def TruncatedContractionAlgorithm.ofCore :
    TruncatedContractionAlgorithm encT entry Adm where
  certificate := guardedTruncCertificate cc hval ce
  bound_polynomial := ofCore_bound_polynomial cc hval hcore htransfer ce hentry hshape

end Assembly

end Cslib.Circuits.Frontier
